#!/usr/bin/env bash
# Renders the README architecture diagram:
#   docs/assets/architecture/render.sh
# Writes docs/assets/architecture-light.webp and docs/assets/architecture-dark.webp
# from index.html beside this script.
#
# The page draws its wires once the web fonts load, then reports its own height and
# any layout problems on <body>. A --dump-dom pass reads those attributes, so the
# screenshot is cut to the content and a broken layout fails the render instead of
# shipping. Needs Google Chrome (or chromium) and cwebp. ARCH_KEEP=<dir> keeps the PNGs.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
page="file://$here/index.html"
width=1600
scale=3
keep_dir=${ARCH_KEEP:-}

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

chrome="/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
for candidate in google-chrome google-chrome-stable chromium; do
  if command -v "$candidate" >/dev/null 2>&1; then
    chrome=$candidate
    break
  fi
done
cwebp=$(command -v cwebp || echo /opt/homebrew/bin/cwebp)

headless() {
  "$chrome" --headless=new --disable-gpu --hide-scrollbars \
    --force-device-scale-factor="$scale" --virtual-time-budget=10000 "$@" 2>/dev/null
}

# Prints the value of a data-* attribute on <body>, or nothing.
body_attr() {
  tr '\n' ' ' < "$1" | grep -o "<body[^>]*>" | grep -o "data-$2=\"[^\"]*\"" | sed 's/^[^"]*"//; s/"$//' || true
}

for theme in light dark; do
  dom=$work/$theme.html
  headless --window-size="$width,3000" --dump-dom "$page?theme=$theme" > "$dom"
  if [ "$(body_attr "$dom" ready)" != 1 ]; then
    echo "render.sh: $theme: the web fonts did not load, so the layout would use fallback metrics" >&2
    exit 1
  fi
  problems=$(body_attr "$dom" problems)
  if [ -n "$problems" ]; then
    echo "render.sh: $theme: $problems" >&2
    exit 1
  fi
  height=$(body_attr "$dom" height)
  if [ -z "$height" ]; then
    echo "render.sh: $theme: the page did not report its height" >&2
    exit 1
  fi

  png=$work/architecture-$theme.png
  headless --window-size="$width,$height" --screenshot="$png" "$page?theme=$theme"
  "$cwebp" -quiet -q 92 -m 6 "$png" -o "$root/docs/assets/architecture-$theme.webp"
  echo "docs/assets/architecture-$theme.webp: $((width * scale))x$((height * scale))"
done

if [ -n "$keep_dir" ]; then
  mkdir -p "$keep_dir"
  cp "$work"/architecture-*.png "$keep_dir/"
fi
