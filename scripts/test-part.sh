#!/usr/bin/env bash
# Runs one of two halves of the Rust tests, for a runner that needs too long for all of them.
# `parity` runs the slow test files listed below, and `rest` every other test, new files included.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

parity=" oracle_parity_layouts parity_bugs parity_evidence parity_inputs proof_cache typed_fields "

part="${1:-}"
targets=()
for file in crates/bluffproof/tests/*.rs; do
    name=$(basename "$file" .rs)
    case "$parity" in
        *" $name "*) half=parity ;;
        *) half=rest ;;
    esac
    if [[ "$half" == "$part" ]]; then
        targets+=(--test "$name")
    fi
done

status=0
case "$part" in
    parity) ;;
    rest)
        targets+=(--bins)
        cargo test --locked --no-fail-fast -p bluffproof-specs || status=$?
        ;;
    *)
        echo "usage: $0 parity|rest" >&2
        exit 2
        ;;
esac
cargo test --locked --no-fail-fast -p bluffproof "${targets[@]}" || status=$?
exit "$status"
