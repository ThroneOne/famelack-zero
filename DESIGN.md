---
colors:
  bg: "#16181f"        # warm dark slate canvas; never pure black
  bar: "#212531"       # header/footer bars
  fg: "#f2f0e9"        # warm off-white primary text (less glare)
  row: "#d0d4de"       # unselected rows, still clearly readable
  dim: "#b0b6c4"       # secondary text, >7:1 on bg
  accent: "#ffb020"    # selection edge, scrollbar, favorite star ONLY
  selection: "#364260" # selected row fill
  playing: "#50d68c"   # playing state ONLY
  failed: "#ff8074"    # failed channel, always with an x marker
typography:
  font: Atkinson Hyperlegible (bundled, OFL) - distinct letterforms
        for dyslexic/low-vision readers; DejaVu fallback
  title: {size: 16, weight: bold}
  row: {size: 14, selected: bold}
  small: {size: 12}
  tracking: +0.7px letter spacing; left-aligned; no italics
spacing: {row_height: 20, rows_visible: 6, scroll_margin: 1}
---
# Famelack Zero design contract
Reference: a pocket TV guide, not a media-center dashboard; calm and
grown-up, not childish - one accent, geometric icons, no emoji.
Readability first (dyslexia-friendly): larger type, fewer rows,
letter spacing, generous line height, high contrast without glare,
states shown by shape + color (star favorite, > playing, x failed),
never color alone. Truncate with ellipsis by pixel width.
Rules: selection never on first/last row; every state visible
(loading/playing/failed/empty); Tab favorites, Esc stops then backs;
position n/total always shown in lists.
Prohibitions: no decorative color, no animation blocking input,
no text below 12px, no hover-only affordance (there is no hover).
