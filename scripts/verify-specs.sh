#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

if [[ -n "${BLUFFPROOF_ELAN_HOME:-}" ]]; then
  if [[ "$BLUFFPROOF_ELAN_HOME" != /* ]]; then
    echo "error: BLUFFPROOF_ELAN_HOME must be an absolute path" >&2
    exit 2
  fi
  export ELAN_HOME="$BLUFFPROOF_ELAN_HOME"
  export PATH="$ELAN_HOME/bin:$PATH"
elif [[ -d "$REPO_ROOT/.elan/bin" ]]; then
  export ELAN_HOME="$REPO_ROOT/.elan"
  export PATH="$REPO_ROOT/.elan/bin:$PATH"
elif [[ -d "$HOME/.elan/bin" ]]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

TOOLCHAIN="leanprover/lean4:stable"
if [[ -f "$REPO_ROOT/formal/lean-toolchain" ]]; then
  TOOLCHAIN="$(tr -d '[:space:]' < "$REPO_ROOT/formal/lean-toolchain")"
fi

if ! command -v lake >/dev/null 2>&1; then
  echo "error: 'lake' not found. Run 'cargo run --locked -p bluffproof -- toolchain --local' to install Lean 4 ($TOOLCHAIN)." >&2
  exit 1
fi

if ! command -v cargo >/dev/null 2>&1; then
  echo "error: 'cargo' not found. Install Rust from https://rustup.rs" >&2
  exit 1
fi

exec cargo run --quiet --locked -p bluffproof -- verify "$@"
