#!/bin/sh
# Build famelack-zero_<version>_all.deb (pure Python, arch-independent).
set -e
cd "$(dirname "$0")"
VERSION=$(python3 -c "import json;print(json.load(open('app-builder.json'))['version'])")
ROOT=$(mktemp -d)
trap 'rm -rf "$ROOT"' EXIT

mkdir -p "$ROOT/DEBIAN" \
  "$ROOT/usr/share/APPLaunch/applications" \
  "$ROOT/usr/share/APPLaunch/bin" \
  "$ROOT/usr/share/APPLaunch/share/images" \
  "$ROOT/usr/share/famelack-zero/fonts" \
  "$ROOT/usr/share/doc/famelack-zero"

cat > "$ROOT/DEBIAN/control" <<EOF
Package: famelack-zero
Version: $VERSION
Section: video
Priority: optional
Architecture: all
Depends: python3, python3-pil, fonts-dejavu-core, ffmpeg
Conflicts: famelack-tv
Replaces: famelack-tv
Maintainer: ThroneOne <ThroneOne@users.noreply.github.com>
Description: Famelack Zero for CardputerZero
 Browse and play online TV channels from the Famelack public dataset
 by country and category, with favorites and search.
EOF

install -m 755 app/famelack_tv.py "$ROOT/usr/share/APPLaunch/bin/famelack-zero"
install -m 644 assets/famelack-zero.png "$ROOT/usr/share/APPLaunch/share/images/famelack-zero.png"
install -m 644 assets/fonts/AtkinsonHyperlegible-Regular.ttf assets/fonts/AtkinsonHyperlegible-Bold.ttf "$ROOT/usr/share/famelack-zero/fonts/"
install -m 644 assets/fonts/OFL.txt "$ROOT/usr/share/doc/famelack-zero/font-OFL.txt"

cat > "$ROOT/usr/share/APPLaunch/applications/famelack-zero.desktop" <<'EOF'
[Desktop Entry]
Name=Famelack Zero
Comment=Online TV by country and category
Exec=python3 /usr/share/APPLaunch/bin/famelack-zero
Icon=share/images/famelack-zero.png
Terminal=false
Type=Application
Categories=AudioVideo;Network;
X-Gh0st-Permissions=network
EOF

cat > "$ROOT/usr/share/doc/famelack-zero/copyright" <<'EOF'
Famelack Zero is MIT licensed.
Font: Atkinson Hyperlegible, SIL OFL 1.1 (see font-OFL.txt).
Country borders: datasets/geo-countries, ODbL.
Station data: Famelack public dataset (MIT), https://github.com/famelack/famelack-data
Streams belong to their respective broadcasters.
EOF

mkdir -p dist
find "$ROOT" -type d -exec chmod 755 {} +
chmod 644 "$ROOT/usr/share/APPLaunch/applications/famelack-zero.desktop" \
  "$ROOT/usr/share/doc/famelack-zero/copyright"
dpkg-deb --build --root-owner-group "$ROOT" "dist/famelack-zero_${VERSION}_all.deb"
echo "Built dist/famelack-zero_${VERSION}_all.deb"
