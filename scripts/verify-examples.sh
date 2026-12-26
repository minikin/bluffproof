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

cargo build --locked -p bluffproof
target_dir="${CARGO_TARGET_DIR:-target}"
[[ "$target_dir" == /* ]] || target_dir="$REPO_ROOT/$target_dir"
BLUFFPROOF_BIN="$target_dir/debug/bluffproof"

echo "==> Verifying examples/rust-semver"
(
  cd "$REPO_ROOT/examples/rust-semver"
  cargo fmt --check
  cargo clippy --all-targets --all-features -- -D warnings
  "$BLUFFPROOF_BIN" verify --require-suites
)

echo "==> Verifying examples/typescript-lru-cache"
(
  cd "$REPO_ROOT/examples/typescript-lru-cache"
  if [[ ! -x node_modules/.bin/vitest ]]; then
    npm ci
  fi
  ./node_modules/.bin/tsc --noEmit
  "$BLUFFPROOF_BIN" verify --require-suites
)

echo "==> Verifying examples/python-cidr-acl"
(
  cd "$REPO_ROOT/examples/python-cidr-acl"
  if [[ ! -x .venv/bin/pytest ]]; then
    uv venv .venv
    uv pip install --python .venv/bin/python -e ".[dev]"
  fi
  "$BLUFFPROOF_BIN" verify --require-suites
)

echo "==> Verifying examples/bdd-access"
(
  cd "$REPO_ROOT/examples/bdd-access"
  "$BLUFFPROOF_BIN" compile --check
  cargo fmt --check
  cargo clippy --all-targets --all-features -- -D warnings
  "$BLUFFPROOF_BIN" verify --require-suites
)

echo "==> Verifying examples/bdd-rate-limit"
(
  cd "$REPO_ROOT/examples/bdd-rate-limit"
  "$BLUFFPROOF_BIN" compile --check
  "$BLUFFPROOF_BIN" agents --check
  cargo fmt --check
  cargo clippy --all-targets --all-features -- -D warnings
  "$BLUFFPROOF_BIN" verify --require-suites
)

echo "==> Verifying examples/openspec-shipping"
(
  cd "$REPO_ROOT/examples/openspec-shipping"
  "$BLUFFPROOF_BIN" compile --check
  cargo fmt --check
  cargo clippy --all-targets --all-features -- -D warnings
  "$BLUFFPROOF_BIN" verify --require-suites
)

echo "==> Verifying examples/go-rate-limit"
(
  cd "$REPO_ROOT/examples/go-rate-limit"
  "$BLUFFPROOF_BIN" compile --check
  unformatted="$(gofmt -l .)"
  if [[ -n "$unformatted" ]]; then
    echo "error: run gofmt -w on: $unformatted" >&2
    exit 1
  fi
  go vet ./...
  "$BLUFFPROOF_BIN" verify --require-suites
)

echo "==> Verifying examples/python-lease"
(
  cd "$REPO_ROOT/examples/python-lease"
  "$BLUFFPROOF_BIN" compile --check
  "$BLUFFPROOF_BIN" verify --require-suites
)

echo "==> Verifying examples/openspec-refunds"
(
  cd "$REPO_ROOT/examples/openspec-refunds"
  "$BLUFFPROOF_BIN" compile --check
  "$BLUFFPROOF_BIN" verify --require-suites
)

echo "==> Verifying examples/openspec-subscription"
(
  cd "$REPO_ROOT/examples/openspec-subscription"
  "$BLUFFPROOF_BIN" compile --check
  "$BLUFFPROOF_BIN" verify --require-suites
)

echo "==> Verifying examples/openspec-permissions"
(
  cd "$REPO_ROOT/examples/openspec-permissions"
  "$BLUFFPROOF_BIN" compile --check
  unformatted="$(gofmt -l .)"
  if [[ -n "$unformatted" ]]; then
    echo "error: run gofmt -w on: $unformatted" >&2
    exit 1
  fi
  go vet ./...
  "$BLUFFPROOF_BIN" verify --require-suites
)
