#!/usr/bin/env bash
# Runs the Rust tests, and fails when a function that was added or edited since the merge base
# with a revision (default: origin/main) scores above the threshold in .cargo-crap.toml.
#
# Usage: scripts/crap.sh [REVISION]
# Needs cargo-crap 0.12 or later and cargo-llvm-cov.
set -euo pipefail

cd "$(dirname "$0")/.."
base=${1:-origin/main}

# Coverage builds everything a second time, so it runs only when it can change the verdict. The
# plan exits 1 when it can, and 2 when it cannot compare, as an older cargo-crap also does.
plan=0
cargo crap --workspace --base "$base" --coverage-plan || plan=$?
case "$plan" in
    0) exec cargo test --workspace --locked ;;
    1) ;;
    *) exit "$plan" ;;
esac
cargo llvm-cov --workspace --locked --lcov --output-path lcov.info
cargo crap --workspace --lcov lcov.info --base "$base" --fail-changed
