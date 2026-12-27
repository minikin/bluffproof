#!/usr/bin/env bash
# Wall and CPU time of each verification stage, for a clean run and a run with no change.
# It prints numbers only and never fails on a slow run. Each project is copied to a temporary
# directory, so the checkout and its build directories are left alone.
set -euo pipefail

usage() {
  cat <<'USAGE'
usage: scripts/bench.sh [--suites] [--example <name>] [--example-only]

  --suites          also time `verify --require-suites` (needs Node and Python dependencies)
  --example <name>  directory under examples/ to measure (default: rust-semver)
  --example-only    skip the repository root, which builds 36 specs

BLUFFPROOF_BIN names the binary to measure; without it a release build is made.
BLUFFPROOF_ELAN_HOME names the Lean installation.
USAGE
}

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
suites=0 root=1 example=rust-semver
while [[ $# -gt 0 ]]; do
  case "$1" in
    --suites) suites=1 ;;
    --example-only) root=0 ;;
    --example)
      example="${2:?--example needs a name}"
      shift
      ;;
    -h | --help)
      usage
      exit 0
      ;;
    *)
      usage >&2
      exit 2
      ;;
  esac
  shift
done
if [[ ! -d "$REPO_ROOT/examples/$example" ]]; then
  echo "error: no example at examples/$example" >&2
  exit 2
fi

if [[ -n "${BLUFFPROOF_ELAN_HOME:-}" ]]; then
  export ELAN_HOME="$BLUFFPROOF_ELAN_HOME"
  export PATH="$ELAN_HOME/bin:$PATH"
elif [[ -d "$REPO_ROOT/.elan/bin" ]]; then
  export ELAN_HOME="$REPO_ROOT/.elan"
  export PATH="$ELAN_HOME/bin:$PATH"
fi
command -v lake >/dev/null || {
  echo "error: 'lake' not found; run 'bluffproof toolchain --local'" >&2
  exit 1
}

bin="${BLUFFPROOF_BIN:-}"
if [[ -z "$bin" ]]; then
  (cd "$REPO_ROOT" && cargo build --release --quiet --locked -p bluffproof)
  target_dir="${CARGO_TARGET_DIR:-target}"
  [[ "$target_dir" == /* ]] || target_dir="$REPO_ROOT/$target_dir"
  bin="$target_dir/release/bluffproof"
fi
# An override would make parity run a stale oracle instead of the one built here.
unset BLUFFPROOF_ORACLE_BIN LEAN_ORACLE_BIN

work="$(mktemp -d "${TMPDIR:-/tmp}/bluffproof-bench.XXXXXX")"
trap 'rm -rf "$work"' EXIT

load() {
  uptime | sed 's/.*load average[s]*: *//'
}

# stage <run> <label> <directory> <command...>
stage() {
  local run="$1" label="$2" dir="$3" status=ok
  shift 3
  local TIMEFORMAT='%R %U %S'
  # The braces keep the redirection off `time`, whose report goes to the outer one.
  { time { (cd "$dir" && "$@") >"$work/output" 2>&1; }; } 2>"$work/time" || status=FAILED
  awk -v run="$run" -v label="$label" -v status="$status" \
    '{ printf "  %-10s %-28s wall %8.1fs  cpu %8.1fs  %s\n", run, label, $1, $2 + $3, status }' \
    "$work/time"
  if [[ "$status" != ok ]]; then
    tail -n 20 "$work/output" >&2
    failed=1
  fi
}

# Tracked and new files, without ignored build output.
copy_project() {
  mkdir -p "$2"
  (cd "$1" && git ls-files -z --cached --others --exclude-standard |
    while IFS= read -r -d '' file; do
      if [[ -e "$file" ]]; then printf '%s\0' "$file"; fi
    done | tar --null -T - -cf -) | tar -C "$2" -xf -
  local deps
  for deps in node_modules .venv; do
    if [[ -e "$1/$deps" ]]; then ln -s "$1/$deps" "$2/$deps"; fi
  done
}

bench() {
  local name="$1" source="$2" copy="$work/$1" cache="$work/cache/$1"
  export XDG_CACHE_HOME="$cache"
  echo "$name (load before: $(load))"

  rm -rf "$copy" "$cache"
  copy_project "$source" "$copy"
  stage "clean" "lake build" "$copy/formal" lake build
  stage "no-change" "lake build" "$copy/formal" lake build

  rm -rf "$copy" "$cache"
  copy_project "$source" "$copy"
  stage "clean" "verify --proof-only" "$copy" "$bin" verify --proof-only
  stage "no-change" "verify --proof-only" "$copy" "$bin" verify --proof-only

  if [[ "$suites" == 1 ]]; then
    rm -rf "$copy" "$cache"
    copy_project "$source" "$copy"
    local run
    for run in clean no-change; do
      stage "$run" "verify --require-suites" "$copy" \
        env CARGO_TARGET_DIR="$copy/target" PATH="$copy/.venv/bin:$PATH" \
        "$bin" verify --require-suites --json-output "$work/report.json"
      # One line per suite; the report is pretty-printed, one key per line.
      awk '/"language":/ { gsub(/[",]/, ""); name = $2 }
        /"durationMs":/ && name != "" { gsub(/,/, ""); printf "  %-10s   suite %-20s wall %8.1fs\n", run, name, $2 / 1000; name = "" }' \
        run="$run" "$work/report.json" 2>/dev/null || true
      rm -f "$work/report.json"
    done
  fi
}

failed=0
echo "bluffproof: $bin"
echo "cores: $(getconf _NPROCESSORS_ONLN)  load: $(load)"
if [[ "$root" == 1 ]]; then
  bench "repository root" "$REPO_ROOT"
fi
bench "examples/$example" "$REPO_ROOT/examples/$example"
echo "load after: $(load)"
exit "$failed"
