# Famelack Zero

Browse and watch 7,200+ live TV channels from the
[Famelack public dataset](https://github.com/famelack/famelack-data) (MIT),
by country and category, with favorites and search — on the
**M5Stack CardputerZero** pocket Linux computer (stock APPLaunch and
Gh0st OS).

![Home](assets/screenshot-home.png)
![Countries](assets/screenshot-countries.png)
![Channels](assets/screenshot-channels.png)

Unofficial app; not affiliated with Famelack LLC. Channel streams are
provided by third parties via the Famelack dataset; availability varies
and some streams may not play.

## Features

- **Countries** with a vector globe that zooms to the selected country
  (solid land, borders, selected country highlighted), plus a slowly
  spinning transparent globe on the home screen
- **Categories** and per-list **search** (press `S` inside any list)
- **Favorites** (max 15), toggled instantly with Tab; the same channel
  can never be added twice, even from different lists
- Wrap-around lists, one-row scroll margin, permanent on-screen key
  instructions for every screen
- Dyslexia-readable UI: bundled Atkinson Hyperlegible, large rows,
  letter spacing, shape + color state markers (★ favorite, × failed,
  ▶ playing)
- Failed channels are marked red and remembered across restarts until
  a retry plays; 6-hour dataset cache
- Streams are probed before playing (favorites and recently played
  channels skip the probe), and the smallest suitable rendition is
  decoded to keep audio and video in sync on the small CPU

## Keys

| Key | Action |
|---|---|
| Up / Down | Move (lists wrap around) |
| Left / Right | Page |
| Enter | Open / play / stop |
| Tab or `f` | Add/remove favorite |
| `S` | Search inside the current list |
| Esc | Stop playback / clear search / back |
| `q` (home) | Quit |

## Install

Download the `.deb` from Releases (or build it, below), copy it to the
device, and install:

```sh
sudo apt install ~/famelack-zero_<version>_all.deb
```

Upgrades install in place and preserve favorites and cache; close the
app first. Dependencies: `python3`, `python3-pil`, `fonts-dejavu-core`,
`ffmpeg`.

## How it works

- Single-file Python app (`app/famelack_tv.py`), Pillow framebuffer UI
  at 320×170, evdev keyboard input, no root.
- Channel data is fetched per country/category from GitHub raw and
  cached in `~/.cache/famelack-zero` (6 h). Nothing is bundled.
- Playback is an `ffmpeg` subprocess writing RGB565 to the panel
  framebuffer (`/dev/fb_lcd`) plus PulseAudio, with native-speed
  reading (`-re`), a small PulseAudio buffer, audio resync
  (`aresample=async`) and a 150 ms video delay to keep sound and
  picture together. A watchdog retries once without sound if a stream
  stalls, then marks the channel failed.
- Favorites, failed marks and recent-channel trust persist in
  `~/.local/state/famelack-zero/`.

## Build

```sh
./build-deb.sh   # -> dist/famelack-zero_<version>_all.deb
```

## Test on desktop

```sh
printf 'wait 2000\ndown\nenter\n' | python3 app/famelack_tv.py --sim frames
```

Frames are saved as 320×170 PNGs. Keys on stdin, one per line:
`up down left right enter esc backspace f q` or single characters.

## License

MIT. Bundled Atkinson Hyperlegible font is under the SIL Open Font
License 1.1 (see `assets/fonts/OFL.txt`). Channel data © Famelack
contributors, MIT.
