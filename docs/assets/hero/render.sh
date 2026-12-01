#!/usr/bin/env bash
# Renders the README hero from a real run of the caught-bluff example:
#   docs/assets/hero/render.sh
# Writes docs/assets/hero-light.webp, docs/assets/hero-dark.webp and
# docs/assets/hero/caught-bluff-output.txt.
#
# examples/rust-semver/bluff/lib.rs replaces src/lib.rs in a temporary copy of
# the example. Its own unit tests pass, then tests/oracle_parity.rs compares it
# with the compiled Lean oracle and fails. Nothing runs inside the checkout:
# the copy has its own CARGO_TARGET_DIR, so a build elsewhere in the
# repository is never disturbed.
#
# If a bluffproof binary exists (BLUFFPROOF_BIN, else target/release/bluffproof)
# it also runs `bluffproof verify --require-suites` on a second copy, and the
# hero shows that report. HERO_SKIP_VERIFY=1 skips it.
#
# Needs cargo, Google Chrome and cwebp. The Lean oracle is built with lake when
# examples/rust-semver/formal/.lake/build/bin/bluffproof-oracle is missing.
# HERO_KEEP=<dir> keeps the raw runs, hero.html and the PNGs there.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
example=$root/examples/rust-semver
keep_dir=${HERO_KEEP:-}
if [ -n "$keep_dir" ]; then
  mkdir -p "$keep_dir"
  keep_dir=$(cd "$keep_dir" && pwd -P)
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
runs=$work/runs
mkdir -p "$runs"

# The pinned Lean toolchain: this checkout's .elan (bluffproof toolchain --local), else the user's.
elan=$root/.elan
[ -d "$elan/bin" ] || elan=${ELAN_HOME:-$HOME/.elan}
cp -Rp "$example/formal" "$work/formal"
(cd "$work/formal" && ELAN_HOME=$elan PATH="$elan/bin:$PATH" lake build >/dev/null)
oracle=$work/formal/.lake/build/bin/bluffproof-oracle
export BLUFFPROOF_ORACLE_BIN=$oracle

# The bluff crate: the example's manifest and tests, bluff/lib.rs as src/lib.rs.
crate=$work/bluff-crate
mkdir -p "$crate/src"
cp "$example/Cargo.toml" "$example/Cargo.lock" "$crate/"
cp -R "$example/tests" "$crate/tests"
cp "$example/bluff/lib.rs" "$crate/src/lib.rs"

export CARGO_TERM_COLOR=never CARGO_TARGET_DIR=$work/target
cd "$crate"

if ! cargo test --lib > "$runs/unit.txt" 2>&1; then
  cat "$runs/unit.txt"
  echo "render.sh: the bluff's own unit tests must pass" >&2
  exit 1
fi
if BLUFFPROOF_ORACLE_BIN=$oracle cargo test --test oracle_parity > "$runs/parity.txt" 2>&1; then
  cat "$runs/parity.txt"
  echo "render.sh: the Lean oracle did not catch the bluff" >&2
  exit 1
fi

bluffproof=${BLUFFPROOF_BIN:-$root/target/release/bluffproof}
if [ -x "$bluffproof" ] && [ -z "${HERO_SKIP_VERIFY:-}" ]; then
  verify=$work/bluff-verify
  mkdir -p "$verify/src"
  cp -Rp "$example/formal" "$example/specs" "$example/tests" "$verify/"
  cp "$example/Cargo.toml" "$example/Cargo.lock" "$verify/"
  cp "$example/bluff/lib.rs" "$verify/src/lib.rs"
  cd "$verify"
  if ELAN_HOME=$elan PATH="$elan/bin:$PATH" "$bluffproof" verify --require-suites > "$runs/verify.txt" 2>&1; then
    cat "$runs/verify.txt"
    echo "render.sh: bluffproof verify passed on the bluff" >&2
    exit 1
  fi
  if ! grep -q "minimal failing input" "$runs/verify.txt"; then
    cat "$runs/verify.txt"
    echo "render.sh: bluffproof verify failed, but not on the counterexample" >&2
    exit 1
  fi
fi

python3 -B "$here/build.py" "$runs"

chrome="/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
for candidate in google-chrome google-chrome-stable chromium; do
  command -v "$candidate" >/dev/null 2>&1 && chrome=$candidate && break
done
for theme in light dark; do
  "$chrome" --headless=new --disable-gpu --hide-scrollbars \
    --allow-file-access-from-files --force-device-scale-factor=3 \
    --window-size=1600,1136 --virtual-time-budget=10000 \
    --screenshot="$work/hero-$theme.png" "file://$here/hero.html?theme=$theme" 2>/dev/null
  cwebp -quiet -q 90 -m 6 "$work/hero-$theme.png" -o "$root/docs/assets/hero-$theme.webp"
done
if [ -n "$keep_dir" ]; then
  cp -R "$runs" "$work"/hero-*.png "$keep_dir/"
  mv "$here/hero.html" "$keep_dir/"
else
  rm "$here/hero.html"
fi
