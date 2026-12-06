FROM python:3.12-slim-bookworm

# cups-client : lp / lpstat (parlent au serveur CUPS via CUPS_SERVER)
# libreoffice-* : conversion Word / Excel / PowerPoint -> PDF
RUN apt-get update && apt-get install -y --no-install-recommends \
        cups-client \
        libreoffice-core libreoffice-writer libreoffice-calc libreoffice-impress libreoffice-draw \
        fonts-liberation fonts-dejavu-core \
    && rm -rf /var/lib/apt/lists/*

WORKDIR /app
COPY requirements.txt .
RUN pip install --no-cache-dir -r requirements.txt
COPY app.py .

ENV DATA_DIR=/data \
    HTTPS=0 \
    HOME=/tmp
VOLUME /data
EXPOSE 8080

# 1 seul process : l'app garde des états en mémoire (anti brute-force, cache CUPS, profils LibreOffice)
CMD ["gunicorn", "-w", "1", "-k", "gthread", "--threads", "8", "--timeout", "180", "-b", "0.0.0.0:8080", "app:app"]
