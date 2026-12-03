FROM ubuntu:24.04

RUN apt-get update && \
    apt-get install -y tor nginx python3 && \
    rm -rf /var/lib/apt/lists/*

# نسخ صفحة الموقع لمجلد Nginx الافتراضي
COPY index.html /var/www/html/index.html

# نسخ إعدادات Tor وسكربت التشغيل
COPY torrc /etc/tor/torrc
COPY start.sh /start.sh
RUN chmod +x /start.sh

CMD ["/start.sh"]
