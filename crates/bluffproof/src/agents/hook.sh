#!/bin/sh
set -eu

repo_root=$(CDPATH='' cd -- "$(dirname -- "$0")/../.." && pwd)
bin=
local_release=
local_debug=
if [ -f "$repo_root/crates/bluffproof/Cargo.toml" ]; then
    local_release="$repo_root/target/release/bluffproof"
    local_debug="$repo_root/target/debug/bluffproof"
fi
for candidate in "${BLUFFPROOF_BIN:-}" "$local_release" "$local_debug" bluffproof "${HOME:+$HOME/.cargo/bin/bluffproof}"
do
    [ -n "$candidate" ] || continue
    if command -v "$candidate" >/dev/null 2>&1 \
        && "$candidate" hook --help </dev/null >/dev/null 2>&1
    then
        bin=$candidate
        break
    fi
done

if [ -z "$bin" ]; then
    cat >/dev/null 2>&1 || true
    case "${1:-}:${2:-}" in
        antigravity:PreToolUse) printf '{"decision":"allow"}\n' ;;
        antigravity:Stop) printf '{"decision":"stop"}\n' ;;
        *) printf '{}\n' ;;
    esac
    exit 0
fi
exec "$bin" hook --agent "$1" --event "$2"
