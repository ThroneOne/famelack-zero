#!/bin/sh
# Read-only CardputerZero hardware probe for Famelack TV.
# Run on the device (SSH or local CLI):  sh hardware-probe.sh
# It only reads system state; it installs and changes nothing.
# Paste the whole output back to MuseBruce.

echo "== system =="
uname -a
cat /etc/os-release 2>/dev/null | head -n 5
echo "uptime: $(uptime 2>/dev/null)"
free -m 2>/dev/null | head -n 3
df -h / 2>/dev/null | tail -n 1

echo "== os / launcher markers =="
ls -d /usr/share/APPLaunch 2>/dev/null || echo "no /usr/share/APPLaunch"
ls /usr/share/APPLaunch/applications 2>/dev/null | head -n 20
ls -d /opt/gh0st /usr/share/gh0st "$HOME/.config/gh0st" 2>/dev/null || echo "no obvious Gh0st markers"

echo "== framebuffer =="
cat /proc/fb 2>/dev/null || echo "no /proc/fb"
ls -l /dev/fb* 2>/dev/null || echo "no /dev/fb*"
for fb in /sys/class/graphics/fb*; do
  [ -d "$fb" ] || continue
  echo "$fb name=$(cat "$fb/name" 2>/dev/null) virtual_size=$(cat "$fb/virtual_size" 2>/dev/null) bpp=$(cat "$fb/bits_per_pixel" 2>/dev/null) stride=$(cat "$fb/stride" 2>/dev/null)"
done

echo "== drm / hdmi =="
ls -l /dev/dri 2>/dev/null || echo "no /dev/dri"
for s in /sys/class/drm/*/status; do
  [ -f "$s" ] && echo "$s: $(cat "$s" 2>/dev/null)"
done

echo "== keyboard / input =="
echo "LV_LINUX_KEYBOARD_DEVICE=${LV_LINUX_KEYBOARD_DEVICE:-unset}"
echo "APPLAUNCH_LINUX_KEYBOARD_DEVICE=${APPLAUNCH_LINUX_KEYBOARD_DEVICE:-unset}"
ls -l /dev/input 2>/dev/null
ls -l /dev/input/by-path 2>/dev/null
grep -E "^N:|^H:" /proc/bus/input/devices 2>/dev/null

echo "== players / python =="
for c in mpv ffplay ffmpeg python3; do
  p=$(command -v "$c" 2>/dev/null) && echo "$c: $p" || echo "$c: NOT FOUND"
done
mpv --version 2>/dev/null | head -n 1
python3 -c "import PIL; print('Pillow', PIL.__version__)" 2>&1

echo "== audio =="
aplay -l 2>/dev/null | head -n 10 || echo "aplay unavailable"
ls -l /dev/snd 2>/dev/null || echo "no /dev/snd"

echo "== network =="
ip -brief addr 2>/dev/null || ifconfig 2>/dev/null | head -n 20

echo "== done =="
