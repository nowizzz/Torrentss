#!/bin/bash
service nginx start
tor -f /etc/tor/torrc &

# انتظار توليد رابط .onion
while [ ! -f /var/lib/tor/hidden_service/hostname ]; do
  sleep 1
done

echo "========================================="
echo "رابط موقعك على Tor هو:"
cat /var/lib/tor/hidden_service/hostname
echo "========================================="

# تشغيل سيرفر خفيف على بورت Render لإبقاء الحاوية نشطة واستقبال UptimeRobot
python3 -m http.server ${PORT:-10000} --directory /var/www/html
