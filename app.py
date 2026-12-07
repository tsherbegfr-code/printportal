#!/usr/bin/env python3
"""PrintPortal - portail d'impression web pour Canon MAXIFY MB2150 via CUPS."""
import atexit, base64, gzip, hashlib, os, queue, re, secrets, shutil, signal, sqlite3, subprocess
import tempfile, threading, time, uuid
from datetime import datetime
from functools import lru_cache, wraps
from flask import (Flask, g, redirect, request, session, url_for, flash, abort,
                   send_file, jsonify, Response)
from werkzeug.security import generate_password_hash, check_password_hash

PRINTER = os.environ.get("PRINTER", "Canon_MB2150")      # nom CUPS
DEFAULT_PW = os.environ.get("DEFAULT_PW", "bruyez")  # mot de passe par défaut
ADMIN_USER = os.environ.get("ADMIN_USER", "admin")
BASE = os.path.dirname(os.path.abspath(__file__))
DATA = os.environ.get("DATA_DIR") or BASE                # dossier persistant (volume Docker sur Umbrel)
os.makedirs(DATA, exist_ok=True)
DB = os.path.join(DATA, "portal.db")
UPLOADS = os.path.join(DATA, "uploads")
# formats envoyés tels quels à CUPS
DIRECT = {"pdf", "jpg", "jpeg", "png", "txt"}
# formats convertis en PDF par LibreOffice
OFFICE = {"doc", "docx", "docm", "dot", "dotx", "odt", "ott", "fodt", "rtf", "wps", "wpd", "pages",
          "xls", "xlsx", "xlsm", "ods", "ots", "fods", "csv", "tsv", "numbers",
          "ppt", "pptx", "pptm", "pps", "ppsx", "odp", "otp", "fodp", "key",
          "odg", "fodg", "vsd", "vsdx", "pub"}
# images converties en PDF par Pillow
IMAGES = {"gif", "bmp", "tif", "tiff", "webp", "heic", "heif"}
# fichiers texte imprimés comme du .txt
TEXT = {"md", "log", "json", "xml", "yml", "yaml", "ini", "cfg", "conf", "py", "js", "css",
        "sh", "sql", "c", "h", "cpp", "java", "php", "lua"}
ALLOWED = DIRECT | OFFICE | IMAGES | TEXT
ACCEPT = ",".join("." + e for e in sorted(ALLOWED))
SOFFICE = os.environ.get("SOFFICE") or shutil.which("soffice") or shutil.which("libreoffice")
CONVERT_SLOTS = threading.Semaphore(2)   # 2 conversions d'images simultanées maximum
CACHE = os.path.join(UPLOADS, "cache")     # PDF convertis, réutilisés entre aperçu et impression
CACHE_LOCKS = [threading.Lock() for _ in range(16)]
# 2 profils LibreOffice réutilisés : évite d'en recréer un (lent) à chaque conversion
PROFILE_ROOT = tempfile.mkdtemp(prefix="printportal-lo-")
atexit.register(shutil.rmtree, PROFILE_ROOT, True)
PROFILES = queue.Queue()
for _n in range(2): PROFILES.put(os.path.join(PROFILE_ROOT, str(_n)))
MAX_COPIES, MAX_PER_DAY = 20, 50

def secret_key():
    """SECRET_KEY de l'environnement, sinon une clé aléatoire générée une fois et gardée dans DATA."""
    k = os.environ.get("SECRET_KEY")
    if k: return k
    p = os.path.join(DATA, ".secret_key")
    try:
        with open(p) as fh: return fh.read().strip()
    except OSError:
        k = secrets.token_hex(32)
        with open(p, "w") as fh: fh.write(k)
        os.chmod(p, 0o600)
        return k

app = Flask(__name__)
app.config.update(
    SECRET_KEY=secret_key(),
    MAX_CONTENT_LENGTH=25 * 1024 * 1024,
    SESSION_COOKIE_HTTPONLY=True, SESSION_COOKIE_SAMESITE="Lax",
    SESSION_COOKIE_SECURE=os.environ.get("HTTPS", "1") == "1")
os.makedirs(CACHE, exist_ok=True)


# ---------- base de données ----------
def db():
    if "db" not in g:
        g.db = sqlite3.connect(DB, timeout=10)
        g.db.row_factory = sqlite3.Row
        g.db.execute("PRAGMA synchronous=NORMAL")
    return g.db

@app.teardown_appcontext
def close_db(_):
    d = g.pop("db", None)
    if d: d.close()

def init_db():
    c = sqlite3.connect(DB)
    c.executescript("""
    CREATE TABLE IF NOT EXISTS users(id INTEGER PRIMARY KEY, username TEXT UNIQUE,
      pw TEXT, is_admin INTEGER DEFAULT 0, active INTEGER DEFAULT 1, must_change INTEGER DEFAULT 1);
    CREATE TABLE IF NOT EXISTS jobs(id INTEGER PRIMARY KEY, user_id INTEGER, username TEXT,
      filename TEXT, cups_id TEXT, copies INTEGER, options TEXT, created TEXT, error TEXT);
    CREATE INDEX IF NOT EXISTS jobs_user_created ON jobs(user_id, created);
    CREATE INDEX IF NOT EXISTS jobs_user_id ON jobs(user_id, id);
    CREATE TABLE IF NOT EXISTS settings(key TEXT PRIMARY KEY, value TEXT);
    PRAGMA journal_mode=WAL;
    """)
    if not c.execute("SELECT 1 FROM users WHERE username=?", (ADMIN_USER,)).fetchone():
        c.execute("INSERT INTO users(username,pw,is_admin) VALUES(?,?,1)",
                  (ADMIN_USER, generate_password_hash(DEFAULT_PW)))
    c.commit(); c.close()


# ---------- auth / csrf ----------
def csrf():
    if "csrf" not in session: session["csrf"] = secrets.token_hex(16)
    return session["csrf"]
app.jinja_env.globals["csrf"] = csrf

@app.before_request
def check_csrf():
    if request.method == "POST" and request.form.get("csrf") != session.get("csrf"):
        abort(400, "CSRF")

def me():
    if "uid" not in session: return None
    if "me" in g: return g.me                # une seule requête SQL par page
    u = db().execute("SELECT * FROM users WHERE id=? AND active=1", (session["uid"],)).fetchone()
    if not u: session.clear()
    g.me = u
    return u

def login_required(admin=False):
    def deco(f):
        @wraps(f)
        def w(*a, **k):
            u = me()
            if not u: return redirect(url_for("login"))
            if u["must_change"] and request.endpoint not in ("password", "logout"):
                return redirect(url_for("password"))
            if admin and not u["is_admin"]: abort(403)
            g.user = u
            return f(*a, **k)
        return w
    return deco

fails = {}
def throttled(ip):
    n, t = fails.get(ip, (0, 0))
    return n >= 5 and datetime.now().timestamp() - t < 300


# ---------- CUPS ----------
cups_cache = {}

def cups(*args):
    hit = cups_cache.get(args)
    if hit and time.monotonic() - hit[0] < 5: return hit[1]
    try:
        out = subprocess.run(args, capture_output=True, text=True, timeout=4).stdout
    except Exception:
        out = ""
    cups_cache[args] = (time.monotonic(), out)
    return out

def printer():
    """Imprimante utilisée par le portail : celle choisie par l'admin, sinon la variable PRINTER."""
    if "printer" not in g:
        r = db().execute("SELECT value FROM settings WHERE key='printer'").fetchone()
        g.printer = r["value"] if r else PRINTER
    return g.printer

def set_printer(name):
    db().execute("INSERT INTO settings(key,value) VALUES('printer',?) "
                 "ON CONFLICT(key) DO UPDATE SET value=excluded.value", (name,))
    db().commit()
    g.printer = name

def state_label(text):
    if "idle" in text: return "Prête"
    if "printing" in text: return "Impression en cours"
    if "disabled" in text: return "Désactivée"
    return "inconnu"

def printer_status():
    out = cups("lpstat", "-p", printer())
    return state_label(out), out.strip()

def active_jobs():
    return set(re.findall(r"^(\S+)\s", cups("lpstat", "-W", "not-completed", "-o", printer()), re.M))

def list_printers():
    """[(nom, état, adresse)] des imprimantes connues de CUPS."""
    uris = dict(re.findall(r"^device for (\S+): (.*)$", cups("lpstat", "-v"), re.M))
    out = cups("lpstat", "-p")
    return [(m.group(1), state_label(m.group(2)), uris.get(m.group(1), ""))
            for m in re.finditer(r"^printer (\S+) (.*?)(?=^printer |\Z)", out, re.M | re.S)]

LPADMIN = shutil.which("lpadmin") or "/usr/sbin/lpadmin"
ADMIN_SOCK = os.environ.get("CUPS_ADMIN_SERVER", "/run/cups/cups.sock")

def cups_env():
    """Passe par le socket local de CUPS s'il existe : CUPS y reconnaît le conteneur sans mot de passe."""
    env = dict(os.environ)
    if os.path.exists(ADMIN_SOCK): env["CUPS_SERVER"] = ADMIN_SOCK
    return env

def cups_admin(*args):
    """Lance lpadmin par le socket local de CUPS (dossier partagé entre les deux conteneurs) :
    pas de mot de passe ni de HTTPS à gérer. Renvoie (ok, message)."""
    env = cups_env()
    try:
        r = subprocess.run([LPADMIN, *args], capture_output=True, text=True, timeout=90,
                           stdin=subprocess.DEVNULL, env=env)
        ok, msg = r.returncode == 0, (r.stderr or r.stdout).strip()
    except (OSError, subprocess.TimeoutExpired) as e:
        ok, msg = False, "lpadmin n'a pas répondu (%s)." % type(e).__name__
    cups_cache.clear()
    return ok, msg[:300]


# ---------- conversion ----------
class ConversionError(Exception):
    pass

def file_ext(f):
    return f.filename.rsplit(".", 1)[-1].lower() if f and "." in f.filename else ""

def office_to_pdf(src, workdir):
    if not SOFFICE: raise ConversionError("LibreOffice n'est pas installé sur le serveur.")
    profile = PROFILES.get()                  # attend qu'un des 2 profils soit libre
    ok = False
    try:
        cmd = [SOFFICE, "-env:UserInstallation=file://" + profile,
               "--headless", "--norestore", "--convert-to", "pdf", "--outdir", workdir, src]
        proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
        try:
            proc.wait(timeout=90)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL); proc.wait()
            raise ConversionError("Conversion trop longue.")
        out = os.path.splitext(src)[0] + ".pdf"
        if not os.path.exists(out): raise ConversionError("Impossible de convertir ce fichier (abîmé ou protégé ?).")
        ok = True
        return out
    finally:
        if not ok: shutil.rmtree(profile, ignore_errors=True)   # profil peut-être abîmé
        PROFILES.put(profile)

def image_to_pdf(src, ext):
    try:
        from PIL import Image, ImageOps, ImageSequence
        if ext in ("heic", "heif"):
            from pillow_heif import register_heif_opener
            register_heif_opener()
        pages = []
        with Image.open(src) as im:
            for n, frame in enumerate(ImageSequence.Iterator(im)):
                if n >= (1 if ext == "gif" else 50): break
                rgba = ImageOps.exif_transpose(frame).convert("RGBA")
                white = Image.new("RGBA", rgba.size, "white")
                pages.append(Image.alpha_composite(white, rgba).convert("RGB"))
        out = os.path.splitext(src)[0] + ".pdf"
        pages[0].save(out, "PDF", save_all=True, append_images=pages[1:], resolution=150)
        return out
    except ImportError:
        raise ConversionError("Module image manquant sur le serveur (pillow / pillow-heif).")
    except Exception:
        raise ConversionError("Image illisible ou trop grande.")

def prepare(f, ext):
    """Enregistre l'envoi et renvoie le chemin d'un fichier imprimable dans UPLOADS."""
    name = uuid.uuid4().hex                     # jamais le nom client
    if ext in DIRECT or ext in TEXT:
        path = os.path.join(UPLOADS, name + "." + (ext if ext in DIRECT else "txt"))
        f.save(path)
        return path
    with tempfile.TemporaryDirectory() as tmp:
        src = os.path.join(tmp, name + "." + ext)
        f.save(src)
        h = hashlib.sha256(ext.encode() + b"\0")
        with open(src, "rb") as fh:
            for block in iter(lambda: fh.read(1 << 20), b""): h.update(block)
        key = h.hexdigest()
        cached = os.path.join(CACHE, key + ".pdf")
        dest = os.path.join(UPLOADS, name + ".pdf")
        with CACHE_LOCKS[int(key[0], 16)]:     # pas deux conversions du même fichier
            if not os.path.exists(cached):
                if ext in OFFICE: pdf = office_to_pdf(src, tmp)
                else:
                    with CONVERT_SLOTS: pdf = image_to_pdf(src, ext)
                shutil.move(pdf, cached + ".part")
                os.replace(cached + ".part", cached)
            shutil.copyfile(cached, dest)
        return dest

def sweep():
    """Supprime les envois de plus de 10 min et le cache de plus de 15 min."""
    while True:
        for folder, age in ((UPLOADS, 600), (CACHE, 900)):
            for e in os.scandir(folder):
                try:
                    if e.is_file() and time.time() - e.stat().st_mtime > age: os.remove(e.path)
                except OSError: pass
        time.sleep(60)


# ---------- UI ----------
BASE_HTML = """<!doctype html><html lang="fr"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover"><meta name="theme-color" content="#0b1026"><title>PrintPortal</title>
<link rel="icon" type="image/png" href="{{ logo_url }}"><link rel="apple-touch-icon" href="{{ logo_url }}">
<link rel="stylesheet" href="{{ css_url }}">
<script type="speculationrules">{"prefetch":[{"where":{"selector_matches":"nav a"},"eagerness":"moderate"}]}</script>
</head><body>
<header><div class="w"><a class="logo" href="/"><img src="{{ logo_url }}" alt="" width="34" height="34">PrintPortal<small>pour Canon MAXIFY</small></a><div class="sp"></div>
{% if user %}<span class="who">{{ user.username }}{% if user.is_admin %} <span class="pill" style="color:var(--ac)">admin</span>{% endif %}</span>
<form method="post" action="{{ url_for('logout') }}" style="margin:0"><input type="hidden" name="csrf" value="{{ csrf() }}" style="display:none"><button class="s">Déconnexion</button></form>{% endif %}</div></header>
{% if user %}<nav><div class="w">
<a href="{{ url_for('home') }}" class="{{ 'on' if page=='home' }}">Imprimer</a>
<a href="{{ url_for('history') }}" class="{{ 'on' if page=='history' }}">Historique</a>
{% if user.is_admin %}<a href="{{ url_for('admin') }}" class="{{ 'on' if page=='admin' }}">Utilisateurs</a>
<a href="{{ url_for('alljobs') }}" class="{{ 'on' if page=='alljobs' }}">Toutes les tâches</a>
<a href="{{ url_for('printers') }}" class="{{ 'on' if page=='printers' }}">Imprimantes</a>{% endif %}
<a href="{{ url_for('password') }}" class="{{ 'on' if page=='pw' }}">Mot de passe</a></div></nav>{% endif %}
<main class="w">{% for c,m in get_flashed_messages(with_categories=true) %}<div class="flash {{ c }}">{{ m }}</div>{% endfor %}
{{ body|safe }}</main>
{% if user %}<footer><div class="w"><b>Activité récente</b>
{% for j in recent %}<div class="r"><span class="d">{{ j.created }}</span><span>{{ j.username }}</span><span>{{ j.filename }}</span>
{% if j.error %}<span class="er">Erreur</span>{% else %}<span class="ok">Envoyé · {{ j.cups_id }}</span>{% endif %}</div>{% endfor %}</div></footer>{% endif %}
<script src="{{ js_url }}" defer></script>
</body></html>"""

def page(body_tpl, name="", **ctx):
    u = me()
    recent = []
    if u:
        q = "SELECT * FROM jobs " + ("" if u["is_admin"] else "WHERE user_id=%d " % u["id"]) + "ORDER BY id DESC LIMIT 12"
        recent = db().execute(q).fetchall()
    body = render(body_tpl, user=u, **ctx)
    return render(BASE_HTML, body=body, user=u, page=name, recent=recent)

def hidden(): return '<input type="hidden" name="csrf" value="{{ csrf() }}">'


# ---------- aperçu avant impression (rendu dans le navigateur) ----------
PREVIEW_JS = """<script>const CONVERT = {{ convert|tojson }}, TEXT = {{ text|tojson }};</script>
<script src="{{ preview_url }}" defer></script>"""

# ---------- fichiers statiques ----------
CSS = """:root{--bg1:#dfe9ff;--bg2:#f3e4ff;--bg3:#ffe9e0;--tx:#1c1c1e;--mu:#6e6e73;--ac:#0a84ff;--ac2:#5e5ce6;--ok:#248a3d;--er:#d70015;
--gl:rgba(255,255,255,.58);--gl2:rgba(255,255,255,.4);--pn:var(--gl);--pn2:rgba(120,120,128,.1);--bd:rgba(255,255,255,.65);--ln:rgba(60,60,67,.14);--in:rgba(255,255,255,.7);
--sh:0 8px 32px rgba(31,38,135,.12),0 1px 0 rgba(255,255,255,.7) inset;--r:22px;color-scheme:light dark}
@media(prefers-color-scheme:dark){:root:not([data-theme="light"]){--bg1:#0b1026;--bg2:#2a1450;--bg3:#0e3a52;--tx:#f5f5f7;--mu:#a1a1a8;--ac:#0a84ff;--ac2:#7d7aff;--ok:#32d74b;--er:#ff6961;
--gl:rgba(44,44,52,.55);--gl2:rgba(60,60,70,.4);--pn2:rgba(255,255,255,.07);--bd:rgba(255,255,255,.13);--ln:rgba(255,255,255,.12);--in:rgba(0,0,0,.28);--sh:0 10px 40px rgba(0,0,0,.35),0 1px 0 rgba(255,255,255,.12) inset}}
:root[data-theme="dark"]{--bg1:#0b1026;--bg2:#2a1450;--bg3:#0e3a52;--tx:#f5f5f7;--mu:#a1a1a8;--ac:#0a84ff;--ac2:#7d7aff;--ok:#32d74b;--er:#ff6961;--gl:rgba(44,44,52,.55);--gl2:rgba(60,60,70,.4);--pn2:rgba(255,255,255,.07);--bd:rgba(255,255,255,.13);--ln:rgba(255,255,255,.12);--in:rgba(0,0,0,.28);--sh:0 10px 40px rgba(0,0,0,.35),0 1px 0 rgba(255,255,255,.12) inset}
*{box-sizing:border-box}html{-webkit-text-size-adjust:100%;background:var(--bg1)}
body{margin:0;color:var(--tx);font:15px/1.5 -apple-system,BlinkMacSystemFont,"SF Pro Text","SF Pro Display","Inter","Segoe UI",Roboto,"Helvetica Neue",Arial,sans-serif;-webkit-font-smoothing:antialiased;min-height:100vh;display:flex;flex-direction:column;padding-bottom:env(safe-area-inset-bottom,0px)}
body::before{content:"";position:fixed;inset:0;z-index:-1;background:radial-gradient(60% 50% at 15% 10%,var(--bg2),transparent 70%),radial-gradient(55% 55% at 90% 20%,var(--bg3),transparent 70%),radial-gradient(70% 60% at 50% 100%,color-mix(in srgb,var(--ac) 28%,transparent),transparent 70%),var(--bg1)}
.w{width:100%;max-width:1100px;margin:0 auto;padding:0 max(clamp(14px,3vw,28px),env(safe-area-inset-left,0px))}
header,nav,.card,.hero,footer .w,.flash,.pv{-webkit-backdrop-filter:blur(28px) saturate(180%);backdrop-filter:blur(28px) saturate(180%)}
header{position:sticky;top:0;z-index:6;background:var(--gl);border-bottom:1px solid var(--bd);padding-top:env(safe-area-inset-top,0px);box-shadow:0 1px 0 var(--ln)}
header .w{display:flex;align-items:center;gap:14px;min-height:60px}
.logo{display:inline-flex;align-items:center;gap:10px;font-size:19px;font-weight:700;letter-spacing:-.4px;color:var(--tx);text-decoration:none}
.logo img{border-radius:9px;display:block;box-shadow:0 2px 8px rgba(0,0,0,.25)}
.logo small{font-size:12px;font-weight:500;letter-spacing:0;margin-left:4px;color:var(--mu)}
.sp{flex:1}.who{font-size:13px;white-space:nowrap;color:var(--mu)}
header button,header button.s{background:var(--pn2);color:var(--ac);border:0;padding:7px 14px;font-size:13px;font-weight:600}
nav{position:sticky;top:calc(61px + env(safe-area-inset-top,0px));z-index:5;background:transparent;border:0;-webkit-backdrop-filter:none;backdrop-filter:none;padding:14px 0 14px}
nav .w{display:flex;overflow-x:auto;scrollbar-width:none}nav .w::-webkit-scrollbar{display:none}
nav .w{gap:2px;width:max-content;max-width:calc(100% - 2*clamp(14px,3vw,28px));margin:0 auto;padding:4px;border-radius:999px;background:var(--gl);border:1px solid var(--bd);box-shadow:var(--sh);-webkit-backdrop-filter:blur(28px) saturate(180%);backdrop-filter:blur(28px) saturate(180%)}
nav a{padding:8px 16px;color:var(--tx);text-decoration:none;white-space:nowrap;border-radius:999px;font-size:14px;font-weight:500}
nav a:hover{background:var(--pn2)}nav a.on{background:var(--ac);color:#fff;font-weight:600;box-shadow:0 2px 10px color-mix(in srgb,var(--ac) 45%,transparent)}
main{flex:1;padding-top:22px;padding-bottom:22px}
.hero{background:linear-gradient(135deg,color-mix(in srgb,var(--ac) 80%,#000 0%),var(--ac2));color:#fff;border:1px solid rgba(255,255,255,.35);border-radius:var(--r);box-shadow:var(--sh),0 12px 36px color-mix(in srgb,var(--ac) 35%,transparent);padding:24px clamp(18px,3vw,30px);display:flex;flex-wrap:wrap;gap:12px;justify-content:space-between;align-items:center;margin-bottom:18px}
.hero small{color:rgba(255,255,255,.8);font-size:12px;font-weight:500}.hero h1{margin:2px 0 0;font-weight:700;font-size:clamp(22px,4.5vw,32px);letter-spacing:-.6px}
.st{background:rgba(255,255,255,.2);border:1px solid rgba(255,255,255,.3);padding:6px 14px;border-radius:999px;font-size:13px;font-weight:600}.st.ok{color:#d6ffe0}.st.er{color:#ffd0cc}
.card{background:var(--gl);border:1px solid var(--bd);border-radius:var(--r);box-shadow:var(--sh);margin-bottom:18px;overflow-x:auto}
.card h3{margin:0;padding:16px 20px 4px;font-size:17px;font-weight:700;letter-spacing:-.3px}
.card .b{padding:14px 20px 20px}.grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,200px),1fr));gap:14px}
label{display:block;color:var(--mu);font-size:13px;font-weight:500;margin:0 0 6px}
input,select{width:100%;background:var(--in);color:var(--tx);border:1px solid var(--ln);border-radius:14px;padding:11px 14px;font:inherit;font-size:16px}
input:focus,select:focus{outline:3px solid color-mix(in srgb,var(--ac) 45%,transparent);outline-offset:0;border-color:var(--ac)}input[type=checkbox]{width:auto;margin-right:6px;accent-color:var(--ac)}
button,.btn{background:var(--ac);color:#fff;border:0;border-radius:999px;padding:11px 24px;font:inherit;font-weight:600;cursor:pointer;text-decoration:none;display:inline-block;box-shadow:0 4px 14px color-mix(in srgb,var(--ac) 35%,transparent)}
button.s{background:var(--pn2);color:var(--ac);box-shadow:none;font-weight:600;padding:8px 14px;font-size:13px}
button.d{background:color-mix(in srgb,var(--er) 14%,transparent);color:var(--er);box-shadow:none;padding:8px 14px;font-size:13px}
button:hover{filter:brightness(1.07)}button:active{transform:scale(.97)}button:focus-visible,a:focus-visible{outline:3px solid color-mix(in srgb,var(--ac) 50%,transparent);outline-offset:2px}
.drop{border:2px dashed color-mix(in srgb,var(--ac) 45%,transparent);border-radius:18px;padding:26px 14px;text-align:center;color:var(--mu);background:var(--pn2)}.drop input{max-width:100%;border:0;background:none}
input::file-selector-button{background:var(--ac);color:#fff;border:0;border-radius:999px;padding:8px 16px;margin-right:12px;font:inherit;font-weight:600;cursor:pointer}
table{width:100%;border-collapse:collapse;min-width:560px}th,td{text-align:left;padding:11px 14px;border-bottom:1px solid var(--ln);font-size:14px}
tr:last-child td{border-bottom:0}th{color:var(--mu);font-size:12px;font-weight:600;text-transform:uppercase;letter-spacing:.4px}
.pill{padding:2px 10px;border-radius:999px;font-size:12px;font-weight:600;background:var(--pn2)}
.ok{color:var(--ok)}.er{color:var(--er)}.ac{color:var(--ac)}
.flash{padding:12px 16px;margin-bottom:16px;border-radius:16px;background:var(--gl);border:1px solid var(--bd);box-shadow:var(--sh);border-left:4px solid var(--ok)}.flash.error{border-left-color:var(--er)}
.login{max-width:400px;margin:6vh auto 0}.login h3{text-align:center}
footer{padding:0 0 16px;color:var(--mu);font-size:13px}footer .w{padding-top:14px;padding-bottom:14px;background:var(--gl);border:1px solid var(--bd);border-radius:var(--r);box-shadow:var(--sh);width:calc(100% - 2*clamp(14px,3vw,28px));max-width:1072px}
footer b{color:var(--tx);font-weight:700}footer .r{padding:4px 0;display:flex;flex-wrap:wrap;gap:4px 14px}footer .d{opacity:.7}
.pv{display:flex;flex-direction:column;align-items:center;gap:16px;max-height:70vh;overflow:auto;padding:18px;background:var(--pn2);border-radius:18px}
.sheet{position:relative;flex:none;width:min(100%,380px);background:#fff;color:#000;box-shadow:0 8px 28px rgba(0,0,0,.28);border-radius:4px;overflow:hidden}
.sheet canvas,.sheet img{position:absolute;left:50%;top:50%;transform:translate(-50%,-50%)}
.sheet pre{margin:0;padding:6%;font:9px/1.35 monospace;white-space:pre-wrap;word-break:break-all;height:100%;overflow:hidden}
.pv.mono .sheet{filter:grayscale(1)}.cap{font-size:12px;color:var(--mu);margin-top:-10px}
.w{padding-left:max(clamp(14px,3vw,28px),env(safe-area-inset-left,0px));padding-right:max(clamp(14px,3vw,28px),env(safe-area-inset-right,0px))}
.drop input{width:100%}td,.r span,.hero h1,.flash,#pvinfo{overflow-wrap:anywhere}
@media(min-width:1000px){.printform.has-pv{display:grid;grid-template-columns:minmax(0,1.2fr) minmax(0,1fr);gap:18px;align-items:start}}
@media(max-width:640px){
.logo small,.who{display:none}.card .b{padding:12px 16px 16px}
header .w{min-height:54px}nav{top:calc(55px + env(safe-area-inset-top,0px));padding-top:10px}
nav a{padding:8px 13px;font-size:13px}
main{padding-top:14px;padding-bottom:6px}.hero{padding:18px;margin-bottom:14px}.card{margin-bottom:14px}
.card .b button:not(.s):not(.d),.card .b .grid button{width:100%}
button,input,select{min-height:44px}input[type=checkbox]{min-height:0;width:20px!important;height:20px;vertical-align:middle}
.pv{max-height:60vh;padding:12px}button.d,button.s{margin:2px 0}
table,tbody,tr,td{display:block;width:100%;min-width:0}tr:first-child{display:none}
tr{padding:8px 0;border-bottom:1px solid var(--ln)}tr:last-child{border-bottom:0}
td{display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:6px;border:0;padding:4px 14px;text-align:right}
td[data-l]::before{content:attr(data-l);color:var(--mu);font-size:13px;text-align:left}
td form{display:flex!important;flex-wrap:wrap;gap:8px;width:100%}td form button{flex:1}
}
@media(prefers-reduced-motion:no-preference){nav a,button{transition:background .2s,color .2s,filter .15s,transform .12s}}
@supports not (backdrop-filter:blur(1px)){header,.card,footer .w,.flash{background:var(--bg1)}}
@view-transition{navigation:auto}
button:disabled{opacity:.6;cursor:wait}
.sheet{content-visibility:auto}
"""

APP_JS = """document.querySelectorAll('table').forEach(t => {
  const h = [...t.querySelectorAll('th')].map(x => x.textContent);
  t.querySelectorAll('tr').forEach(r => [...r.querySelectorAll('td')].forEach((d, i) => {
    if (h[i] && d.colSpan === 1) d.dataset.l = h[i];
  }));
});
const on = document.querySelector('nav a.on');
if (on) on.parentNode.scrollLeft = on.offsetLeft - 40;
"""

PREVIEW_SCRIPT = """(() => {
const $ = s => document.querySelector(s);
const field = n => $('[name="' + n + '"]');
const pv = $('#pv'), card = $('#pvcard'), info = $('#pvinfo');
const SIZES = {A4:[210,297], A5:[148,210], Letter:[216,279], A3:[297,420], '4x6':[102,152]};
const MAX_PREVIEW = 30;
let doc = null, run = 0, timer;

const PDFJS = 'https://cdnjs.cloudflare.com/ajax/libs/pdf.js/3.11.174/';
let lib, observer, abort;

// pdf.js n'est téléchargé que si un aperçu en a besoin
function pdfjs() {
  return lib || (lib = new Promise((ok, ko) => {
    const s = document.createElement('script');
    s.src = PDFJS + 'pdf.min.js';
    s.onload = () => { pdfjsLib.GlobalWorkerOptions.workerSrc = PDFJS + 'pdf.worker.min.js'; ok(); };
    s.onerror = () => { lib = null; ko(); };
    document.head.appendChild(s);
  }));
}

async function load() {
  const id = ++run, f = field('file').files[0];
  if (abort) abort.abort();
  abort = new AbortController();
  if (observer) observer.disconnect();
  doc = null; pv.textContent = ''; card.hidden = !f;
  card.parentNode.classList.toggle('has-pv', !!f);
  if (!f) return;
  info.textContent = "Chargement de l'aperçu…";
  const ext = f.name.split('.').pop().toLowerCase();
  try {
    let d;
    const converted = CONVERT.includes(ext);
    if (ext === 'pdf' || converted) {
      let data;
      if (converted) {
        info.textContent = 'Conversion en cours…';
        const body = new FormData();
        body.append('csrf', field('csrf').value); body.append('file', f);
        const res = await fetch('/preview', {method: 'POST', body, signal: abort.signal});
        if (id !== run) return;
        if (res.status === 422) { info.textContent = await res.text(); return; }
        if (!res.ok || res.redirected) throw new Error('conversion');
        data = await res.arrayBuffer();
      } else data = await f.arrayBuffer();
      await pdfjs();
      const pdf = await pdfjsLib.getDocument({data, isEvalSupported: false}).promise;
      d = {type: 'pdf', pdf, n: pdf.numPages, pages: {}};
    } else if (['jpg','jpeg','png'].includes(ext)) {
      const img = new Image();
      img.src = URL.createObjectURL(f);
      await img.decode();
      d = {type: 'img', img, n: 1};
    } else if (TEXT.includes(ext)) {
      d = {type: 'txt', text: (await f.slice(0, 20000).text()), n: 1};
    } else throw new Error('format');
    if (id !== run) return;
    doc = d; draw();
  } catch (e) {
    if (id === run) info.textContent = "Aperçu impossible (fichier protégé, abîmé ou non pris en charge).";
  }
}

function pageList(n) {
  const v = field('pages').value.trim(), all = [...Array(n)].map((_, i) => i + 1);
  if (!v) return all;
  const keep = new Set();
  for (const part of v.split(',')) {
    const m = part.trim().match(/^(\\d*)(-?)(\\d*)$/);
    if (!m || (!m[1] && !m[3])) return null;
    const a = +(m[1] || 1), b = m[2] ? +(m[3] || n) : a;
    if (a < 1 || b < a) return null;
    for (let p = a; p <= Math.min(b, n); p++) keep.add(p);
  }
  return [...keep].sort((x, y) => x - y);
}

function sheet(landscape) {
  let [w, h] = SIZES[field('media').value];
  if (landscape) [w, h] = [h, w];
  const el = document.createElement('div');
  el.className = 'sheet'; el.style.aspectRatio = w + '/' + h;
  pv.appendChild(el);
  return {el, w, h};
}

// taille du contenu en % de la feuille
function place(node, ratio, s, scale) {
  const sr = s.w / s.h;
  node.style.width = (ratio > sr ? 100 : 100 * ratio / sr) * scale + '%';
  node.style.height = (ratio > sr ? 100 * sr / ratio : 100) * scale + '%';
  node.style.maxWidth = 'none';
}

function caption(t) {
  const c = document.createElement('div'); c.className = 'cap'; c.textContent = t; pv.appendChild(c);
}

async function draw() {
  if (!doc) return;
  const id = ++run, d = doc;
  if (observer) observer.disconnect();
  pv.textContent = '';
  pv.classList.toggle('mono', field('color').value === 'mono');
  const list = pageList(d.n);
  if (!list || !list.length) { info.textContent = 'Sélection de pages invalide.'; return; }
  const copies = Math.max(1, Math.min(20, parseInt(field('copies').value) || 1));
  const duplex = field('sides').value !== 'one';
  const sheets = (duplex ? Math.ceil(list.length / 2) : list.length) * copies;
  info.textContent = d.type === 'txt'
    ? 'Aperçu indicatif du texte : la mise en page réelle peut différer.'
    : list.length + ' page(s) × ' + copies + ' copie(s) = ' + sheets + ' feuille(s) · ' +
      (duplex ? 'recto-verso' : 'recto') + ' · ' + field('media').value +
      (list.length > MAX_PREVIEW ? ' · aperçu limité à ' + MAX_PREVIEW + ' pages' : '');

  if (d.type === 'txt') {
    const pre = document.createElement('pre'); pre.textContent = d.text; sheet(false).el.appendChild(pre);
  } else if (d.type === 'img') {
    const r = d.img.naturalWidth / d.img.naturalHeight, s = sheet(r > 1);
    const img = d.img.cloneNode(); img.alt = "Aperçu de l'image";
    place(img, r, s, field('fit').checked ? 1 : .8);
    s.el.appendChild(img);
    if (!field('fit').checked) caption('Sans ajustement, la taille imprimée est indicative.');
  } else {
    const first = await d.pdf.getPage(list[0]);
    if (id !== run) return;
    const v = first.getViewport({scale: 1});
    // seules les pages visibles sont dessinées, puis gardées en mémoire
    observer = new IntersectionObserver(entries => entries.forEach(e => {
      if (!e.isIntersecting) return;
      observer.unobserve(e.target);
      render(d, +e.target.dataset.page, e.target);
    }), {root: pv, rootMargin: '300px'});
    for (const num of list.slice(0, MAX_PREVIEW)) {
      const s = sheet(v.width > v.height);
      s.el.dataset.page = num; observer.observe(s.el);
      caption('Page ' + num + ' / ' + d.n);
    }
  }
}

async function render(d, num, el) {
  if (!d.pages[num]) d.pages[num] = (async () => {
    const page = await d.pdf.getPage(num);
    const base = page.getViewport({scale: 1});
    const vp = page.getViewport({scale: 800 / Math.max(base.width, base.height)});
    const c = document.createElement('canvas'); c.width = vp.width; c.height = vp.height;
    await page.render({canvasContext: c.getContext('2d'), viewport: vp}).promise;
    return {c, w: base.width, h: base.height};
  })();
  const {c, w, h} = await d.pages[num];
  if (!el.isConnected || d !== doc) return;
  const [a, b] = SIZES[field('media').value], land = w > h;
  el.style.aspectRatio = land ? b + '/' + a : a + '/' + b;
  place(c, w / h, {w: land ? b : a, h: land ? a : b}, 1);
  el.appendChild(c);
}

field('file').addEventListener('change', load);
for (const n of ['copies','color','sides','media','pages','fit'])
  field(n).addEventListener('input', () => { clearTimeout(timer); timer = setTimeout(draw, 250); });
// retour visuel immédiat et pas de double envoi
const form = $('.printform'), button = form.querySelector('button');
const label = button.textContent;
form.addEventListener('submit', () => { button.disabled = true; button.textContent = 'Envoi en cours…'; });
addEventListener('pageshow', () => { button.disabled = false; button.textContent = label; });
// l'état de l'imprimante arrive après l'affichage de la page
fetch('/status').then(r => r.json()).then(j => {
  const el = $('.st'); el.textContent = '● ' + j.st; el.className = 'st ' + j.cls;
}).catch(() => {});
})();
"""

LOGO_PNG = base64.b64decode(
    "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")

ASSETS = {}
def asset(name, content, mime):
    data = content if isinstance(content, bytes) else content.encode()
    stem, ext = name.split(".")
    path = f"{stem}.{hashlib.sha256(data).hexdigest()[:10]}.{ext}"   # change si le contenu change
    ASSETS[path] = (data, mime)
    return "/a/" + path

app.jinja_env.globals.update(
    css_url=asset("app.css", CSS, "text/css"),
    js_url=asset("app.js", APP_JS, "text/javascript"),
    preview_url=asset("preview.js", PREVIEW_SCRIPT, "text/javascript"),
    logo_url=asset("logo.png", LOGO_PNG, "image/png"))

@app.get("/a/<path>")
def static_asset(path):
    if path not in ASSETS: abort(404)
    data, mime = ASSETS[path]
    return Response(data, mimetype=mime, headers={"Cache-Control": "public, max-age=31536000, immutable"})

@app.after_request
def compress(r):
    if (r.status_code == 200 and not r.direct_passthrough and "gzip" in request.accept_encodings
            and r.mimetype in ("text/html", "text/css", "text/javascript", "application/json")):
        data = r.get_data()
        if len(data) > 500:
            r.set_data(gzip.compress(data, 5))
            r.headers["Content-Encoding"] = "gzip"
        r.vary.add("Accept-Encoding")
    return r

# ---------- gabarits compilés une seule fois ----------
@lru_cache(maxsize=32)
def template(source):
    return app.jinja_env.from_string(source)

def render(source, **ctx):
    app.update_template_context(ctx)
    return template(source).render(ctx)


# ---------- routes ----------
@app.route("/login", methods=["GET", "POST"])
def login():
    if request.method == "POST":
        ip = request.headers.get("CF-Connecting-IP") or request.headers.get("X-Real-IP") or request.remote_addr
        if throttled(ip):
            flash("Trop de tentatives, réessaie dans 5 minutes.", "error")
        else:
            u = db().execute("SELECT * FROM users WHERE username=? AND active=1",
                             (request.form["username"].strip(),)).fetchone()
            if u and check_password_hash(u["pw"], request.form["password"]):
                fails.pop(ip, None); session.clear(); session["uid"] = u["id"]
                return redirect(url_for("home"))
            n = fails.get(ip, (0, 0))[0] + 1
            fails[ip] = (n, datetime.now().timestamp())
            flash("Identifiants incorrects.", "error")
    return page("""<div class="card login"><div style="text-align:center;padding:18px 0 0"><img src="{{ logo_url }}" alt="PrintPortal" width="72" height="72" style="border-radius:16px"></div><h3>Connexion</h3><div class="b"><form method="post">""" + hidden() + """
<label>Utilisateur</label><input name="username" autofocus required><br><br>
<label>Mot de passe</label><input name="password" type="password" required><br><br>
<button style="width:100%">Se connecter</button></form></div></div>""")

@app.post("/logout")
def logout():
    session.clear(); return redirect(url_for("login"))

@app.route("/password", methods=["GET", "POST"])
@login_required()
def password():
    if request.method == "POST":
        a, b = request.form["new"], request.form["new2"]
        if not check_password_hash(g.user["pw"], request.form["old"]): flash("Ancien mot de passe incorrect.", "error")
        elif a != b or len(a) < 8: flash("8 caractères minimum et les deux champs identiques.", "error")
        elif a == DEFAULT_PW: flash("Choisis un mot de passe différent de celui par défaut.", "error")
        else:
            db().execute("UPDATE users SET pw=?, must_change=0 WHERE id=?", (generate_password_hash(a), g.user["id"]))
            db().commit(); flash("Mot de passe modifié.", "ok"); return redirect(url_for("home"))
    return page("""<div class="card" style="max-width:420px"><h3>Changer le mot de passe</h3><div class="b"><form method="post">""" + hidden() + """
<label>Ancien</label><input type="password" name="old" required><br><br>
<label>Nouveau</label><input type="password" name="new" required><br><br>
<label>Confirmer</label><input type="password" name="new2" required><br><br><button>Enregistrer</button></form></div></div>""", "pw")

@app.route("/", methods=["GET", "POST"])
@login_required()
def home():
    if request.method == "POST":
        f = request.files.get("file")
        ext = file_ext(f)
        try: copies = max(1, min(MAX_COPIES, int(request.form.get("copies", 1))))
        except ValueError: copies = 1
        today = db().execute("SELECT COALESCE(SUM(copies),0) FROM jobs WHERE user_id=? AND created>=? AND error IS NULL",
                             (g.user["id"], datetime.now().strftime("%Y-%m-%d"))).fetchone()[0]
        if not f or ext not in ALLOWED: flash("Format de fichier non pris en charge.", "error")
        elif today + copies > MAX_PER_DAY and not g.user["is_admin"]: flash(f"Quota journalier atteint ({MAX_PER_DAY}).", "error")
        else:
            try: path = prepare(f, ext)
            except ConversionError as e:
                flash(str(e), "error"); return redirect(url_for("home"))
            opts = []
            color = request.form.get("color") == "color"
            opts += ["-o", "print-color-mode=" + ("color" if color else "monochrome")]
            sides = {"one": "one-sided", "long": "two-sided-long-edge", "short": "two-sided-short-edge"}.get(request.form.get("sides"), "one-sided")
            opts += ["-o", "sides=" + sides]
            media = request.form.get("media")
            if media in ("A4", "A5", "Letter", "4x6", "A3"): opts += ["-o", "media=" + media]
            if request.form.get("quality") == "draft": opts += ["-o", "print-quality=3"]
            pr = request.form.get("pages", "").strip()
            if pr and re.fullmatch(r"[0-9,\-]{1,40}", pr): opts += ["-P", pr]
            if (ext in IMAGES or ext in ("jpg", "jpeg", "png")) and request.form.get("fit"): opts += ["-o", "fit-to-page"]
            safe_name = re.sub(r"[^\w.\- ]", "_", f.filename)[:80]
            title = f"{g.user['username']} - {safe_name}"
            # Pas de -U : avec un autre nom, lp ne peut pas s'authentifier ("lp: Unauthorized").
            # Le nom du compte du portail reste visible dans le titre de la tâche.
            cmd = ["lp", "-d", printer(), "-t", title, "-n", str(copies)] + opts + [path]
            try:
                r = subprocess.run(cmd, capture_output=True, text=True, timeout=30, env=cups_env(),
                                   stdin=subprocess.DEVNULL)
                m = re.search(r"request id is (\S+)", r.stdout)
                err = None if m else (r.stderr.strip() or "Échec lp")
            except (OSError, subprocess.TimeoutExpired):
                m, err = None, "Échec lp (CUPS ne répond pas)"
            cups_cache.clear()
            db().execute("INSERT INTO jobs(user_id,username,filename,cups_id,copies,options,created,error) VALUES(?,?,?,?,?,?,?,?)",
                         (g.user["id"], g.user["username"], safe_name, m.group(1) if m else None, copies,
                          " ".join(opts), datetime.now().strftime("%Y-%m-%d %H:%M:%S"), err))
            db().commit()
            flash(("Envoyé à l'imprimante : " + m.group(1)) if m else "Erreur : " + err, "ok" if m else "error")
            return redirect(url_for("home"))
    return page("""
<div class="hero"><div><small>Imprimante connectée</small><h1>{{ pname }}</h1></div><span class="st">● Vérification…</span></div>
<form class="printform" method="post" enctype="multipart/form-data">""" + hidden() + """
<div class="card"><h3>Nouvelle impression</h3><div class="b">
<div class="drop"><input type="file" name="file" accept="{{ accept }}" required><br><small>PDF, Word, Excel, PowerPoint, OpenDocument, images, texte · 25 Mo max</small></div><br>
<div class="grid">
<div><label>Copies</label><input type="number" name="copies" value="1" min="1" max="20"></div>
<div><label>Couleur</label><select name="color"><option value="mono">Noir &amp; blanc</option><option value="color">Couleur</option></select></div>
<div><label>Recto / verso</label><select name="sides"><option value="one">Recto</option><option value="long">Recto-verso (bord long)</option><option value="short">Recto-verso (bord court)</option></select></div>
<div><label>Format</label><select name="media"><option>A4</option><option>A5</option><option>Letter</option><option>A3</option><option value="4x6">10x15 (4x6)</option></select></div>
<div><label>Qualité</label><select name="quality"><option value="normal">Normale</option><option value="draft">Brouillon (économie d'encre)</option></select></div>
<div><label>Pages (ex: 1-3,5)</label><input name="pages" placeholder="toutes"></div>
</div><br><label><input type="checkbox" name="fit" checked style="width:auto"> Ajuster les images à la page</label><br>
<button>🖨️ Imprimer</button></div></div>
<div class="card" id="pvcard" hidden><h3>Aperçu</h3><div class="b"><p id="pvinfo" style="margin-top:0;color:var(--mu)" aria-live="polite"></p><div class="pv" id="pv"></div></div></div></form>""" + PREVIEW_JS, "home", pname=printer().replace("_", " "), accept=ACCEPT,
                convert=sorted(OFFICE | IMAGES), text=sorted(TEXT | {"txt"}))

@app.get("/status")
@login_required()
def status():
    st = printer_status()[0]
    return jsonify(st=st, cls="ok" if st in ("Prête", "Impression en cours") else "er")

@app.post("/preview")
@login_required()
def preview():
    f = request.files.get("file")
    ext = file_ext(f)
    if ext not in OFFICE | IMAGES: return "Format non pris en charge.", 415
    try: path = prepare(f, ext)
    except ConversionError as e: return str(e), 422
    out = open(path, "rb")
    os.remove(path)              # le fichier reste lisible jusqu'à la fin de l'envoi
    return send_file(out, mimetype="application/pdf", max_age=0)

def jobs_table(rows, show_user):
    act = active_jobs()
    return render("""<table><tr><th>Date</th>{% if su %}<th>Utilisateur</th>{% endif %}<th>Fichier</th><th>Copies</th><th>ID CUPS</th><th>État</th></tr>
{% for j in rows %}<tr><td>{{ j.created }}</td>{% if su %}<td>{{ j.username }}</td>{% endif %}<td>{{ j.filename }}</td><td>{{ j.copies }}</td><td>{{ j.cups_id or '-' }}</td>
<td>{% if j.error %}<span class="er">Erreur</span>{% elif j.cups_id in act %}<span class="ac">En cours</span>{% else %}<span class="ok">Terminé</span>{% endif %}</td></tr>
{% else %}<tr><td colspan="6" style="color:var(--mu)">Aucune tâche.</td></tr>{% endfor %}</table>""", rows=rows, su=show_user, act=act)

@app.route("/history")
@login_required()
def history():
    rows = db().execute("SELECT * FROM jobs WHERE user_id=? ORDER BY id DESC LIMIT 200", (g.user["id"],)).fetchall()
    return page('<div class="card"><h3>Mon historique</h3>{{ t|safe }}</div>', "history", t=jobs_table(rows, False))

@app.route("/jobs")
@login_required(admin=True)
def alljobs():
    rows = db().execute("SELECT * FROM jobs ORDER BY id DESC LIMIT 500").fetchall()
    return page('<div class="card"><h3>Toutes les tâches</h3>{{ t|safe }}</div>', "alljobs", t=jobs_table(rows, True))

@app.route("/admin", methods=["GET", "POST"])
@login_required(admin=True)
def admin():
    if request.method == "POST":
        a, uid = request.form["action"], request.form.get("uid")
        if a == "create":
            name = request.form["username"].strip()
            if not re.fullmatch(r"[A-Za-z0-9_.-]{2,32}", name): flash("Nom invalide (lettres, chiffres, _ . -).", "error")
            else:
                try:
                    db().execute("INSERT INTO users(username,pw,is_admin) VALUES(?,?,?)",
                                 (name, generate_password_hash(DEFAULT_PW), 1 if request.form.get("admin") else 0))
                    db().commit(); flash(f"Utilisateur « {name} » créé (mot de passe par défaut, à changer à la 1re connexion).", "ok")
                except sqlite3.IntegrityError: flash("Ce nom existe déjà.", "error")
        elif uid and int(uid) != g.user["id"]:
            if a == "reset":
                db().execute("UPDATE users SET pw=?, must_change=1 WHERE id=?", (generate_password_hash(DEFAULT_PW), uid)); flash("Mot de passe réinitialisé.", "ok")
            elif a == "toggle": db().execute("UPDATE users SET active=1-active WHERE id=?", (uid,))
            elif a == "delete": db().execute("DELETE FROM users WHERE id=?", (uid,)); flash("Utilisateur supprimé.", "ok")
            db().commit()
        return redirect(url_for("admin"))
    users = db().execute("SELECT u.*,(SELECT COUNT(*) FROM jobs WHERE user_id=u.id) n FROM users u ORDER BY username").fetchall()
    return page("""<div class="card"><h3>Créer un utilisateur</h3><div class="b"><form method="post" class="grid" style="align-items:end">""" + hidden() + """
<input type="hidden" name="action" value="create"><div><label>Nom d'utilisateur</label><input name="username" required></div>
<div><label><input type="checkbox" name="admin" style="width:auto"> Administrateur</label><button>Créer</button></div></form>
<p style="color:var(--mu);margin-bottom:0">Mot de passe initial : celui par défaut. Changement obligatoire à la première connexion.</p></div></div>
<div class="card"><h3>Utilisateurs</h3><table><tr><th>Nom</th><th>Rôle</th><th>Impressions</th><th>Statut</th><th></th></tr>
{% for u in users %}<tr><td>{{ u.username }}</td><td>{{ 'admin' if u.is_admin else 'utilisateur' }}</td><td>{{ u.n }}</td>
<td>{% if u.active %}<span class="ok">actif</span>{% else %}<span class="er">désactivé</span>{% endif %}</td><td>
{% if u.id != user.id %}<form method="post" style="display:inline">""" + hidden() + """<input type="hidden" name="uid" value="{{ u.id }}">
<button class="s" name="action" value="reset">Réinit. mdp</button> <button class="s" name="action" value="toggle">{{ 'Désactiver' if u.active else 'Activer' }}</button>
<button class="d" name="action" value="delete" onclick="return confirm('Supprimer ?')">Supprimer</button></form>{% endif %}</td></tr>{% endfor %}</table></div>""", "admin", users=users)

NAME_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9_-]{0,39}")
HOST_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9.-]{0,251}")

@app.route("/printers", methods=["GET", "POST"])
@login_required(admin=True)
def printers():
    if request.method == "POST":
        a, known = request.form.get("action"), {p[0] for p in list_printers()}
        if a == "add":
            name = request.form.get("name", "").strip().replace(" ", "_")
            host = request.form.get("host", "").strip()
            if not NAME_RE.fullmatch(name): flash("Nom invalide (lettres, chiffres, _ et -, 40 caractères max).", "error")
            elif not HOST_RE.fullmatch(host): flash("Adresse IP ou nom d'hôte invalide.", "error")
            elif name in known: flash("Une imprimante porte déjà ce nom.", "error")
            else:
                # IPP Everywhere : pas de pilote à installer, CUPS interroge l'imprimante
                ok, msg = cups_admin("-p", name, "-E", "-v", "ipp://%s/ipp/print" % host, "-m", "everywhere")
                if ok:
                    if request.form.get("use") or printer() not in known: set_printer(name)
                    flash("Imprimante « %s » ajoutée." % name, "ok")
                else:
                    flash("Échec de l'ajout : " + (msg or "CUPS a refusé la commande."), "error")
        elif a in ("use", "delete") and request.form.get("name") in known:
            name = request.form["name"]
            if a == "use":
                set_printer(name); flash("« %s » est maintenant l'imprimante du portail." % name, "ok")
            else:
                ok, msg = cups_admin("-x", name)
                flash("Imprimante « %s » supprimée." % name if ok else "Échec : " + msg, "ok" if ok else "error")
        return redirect(url_for("printers"))
    return page("""<div class="card"><h3>Ajouter une imprimante</h3><div class="b">
<form method="post" class="grid" style="align-items:end">""" + hidden() + """<input type="hidden" name="action" value="add">
<div><label>Nom</label><input name="name" placeholder="Canon_MB2150" maxlength="40" required></div>
<div><label>Adresse IP de l'imprimante</label><input name="host" placeholder="192.168.1.50" required></div>
<div><label><input type="checkbox" name="use" checked style="width:auto"> Utiliser pour le portail</label><button>Ajouter</button></div></form>
<p style="color:var(--mu);margin-bottom:0">L'imprimante doit être allumée et sur le même réseau que ton serveur. Elle est ajoutée en mode « IPP Everywhere » (sans pilote).</p></div></div>
<div class="card"><h3>Imprimantes</h3><table><tr><th>Nom</th><th>Adresse</th><th>État</th><th></th></tr>
{% for p in printers %}<tr><td>{{ p[0] }}{% if p[0] == active %} <span class="pill">active</span>{% endif %}</td><td>{{ p[2] }}</td><td>{{ p[1] }}</td><td>
<form method="post" style="display:inline">""" + hidden() + """<input type="hidden" name="name" value="{{ p[0] }}">
{% if p[0] != active %}<button class="s" name="action" value="use">Utiliser</button> {% endif %}<button class="d" name="action" value="delete" onclick="return confirm('Supprimer ?')">Supprimer</button></form></td></tr>
{% else %}<tr><td colspan="4" style="color:var(--mu)">Aucune imprimante.</td></tr>{% endfor %}</table></div>""",
                "printers", printers=list_printers(), active=printer())

init_db()
threading.Thread(target=sweep, daemon=True).start()

if __name__ == "__main__":
    app.run(host=os.environ.get("HOST", "127.0.0.1"), port=int(os.environ.get("PORT", 8080)), threaded=True)
