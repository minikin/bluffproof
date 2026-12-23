#!/usr/bin/env bash
# Runs a part of the Rust tests, for a runner that needs too long for all of them.
#
#   system  what depends on the operating system: files, paths, links and processes
#   parity  the slow test files listed below
#   rest    every test that `parity` leaves out, new files included
#
# `parity` and `rest` together are all tests. `system` repeats some of them for a quick answer.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

system=" check_approved compile_snapshot compile_transaction docs feature_reading guard_and_cli
 json_report output plan spec_diff supply_chain untrusted_project "
parity=" go_parity oracle_parity_layouts parity_bugs parity_evidence parity_inputs proof_cache stateful_parity typed_fields "

part="${1:-}"
case "$part" in
    system | parity | rest) ;;
    *)
        echo "usage: $0 system|parity|rest" >&2
        exit 2
        ;;
esac

targets=()
for file in crates/bluffproof/tests/*.rs; do
    name=$(basename "$file" .rs)
    in_system=false
    in_parity=false
    if [[ "$system" == *[[:space:]]"$name"[[:space:]]* ]]; then in_system=true; fi
    if [[ "$parity" == *[[:space:]]"$name"[[:space:]]* ]]; then in_parity=true; fi
    case "$part:$in_system:$in_parity" in
        system:true:* | parity:*:true | rest:*:false) targets+=(--test "$name") ;;
    esac
done

status=0
if [[ "$part" != parity ]]; then
    targets+=(--bins)
fi
if [[ "$part" == rest ]]; then
    cargo test --locked --no-fail-fast -p bluffproof-specs || status=$?
fi
cargo test --locked --no-fail-fast -p bluffproof "${targets[@]}" || status=$?
if [[ "$part" == system ]]; then
    cargo test --locked --no-fail-fast -p bluffproof --test bdd_and_hooks hook_ || status=$?
    cargo test --locked --no-fail-fast -p bluffproof --test oracle_parity_layouts a_fresh_run || status=$?
fi
exit "$status"
