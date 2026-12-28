#!/usr/bin/env bash
# Runs a part of the Rust tests, so that several machines can share them.
#
# Usage: scripts/test-part.sh PART [LCOV_FILE]
# With a file, the tests run with cargo-llvm-cov, which writes their coverage there.
#
#   system  what depends on the operating system: files, paths, links and processes
#   parity  the slow test files that compare real code with a model
#   proofs  the slow test files about the proof checks
#   score   the slow test file about the strength score
#   rules   the slow test files about weak rules and `prove`
#   rest    every test that `parity`, `proofs`, `score` and `rules` leave out, new files included
#
# `parity`, `proofs`, `score`, `rules` and `rest` together are all tests. `system` repeats some of them for a quick answer.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

system=" check_approved compile_snapshot compile_transaction docs feature_reading guard_and_cli
 json_report output plan spec_diff supply_chain untrusted_project "
parity=" go_parity oracle_parity_layouts parity_bugs parity_evidence parity_inputs typed_fields "
# `proof_cache` alone takes from 13 to 30 minutes, depending on the machine.
proofs=" proof_audit proof_cache ranges stateful_audit "
score=" strength "
rules=" prove weak_rules "

part="${1:-}"
coverage="${2:-}"
case "$part" in
    system | parity | proofs | score | rules | rest) ;;
    *)
        echo "usage: $0 system|parity|proofs|score|rules|rest [LCOV_FILE]" >&2
        exit 2
        ;;
esac

run=(cargo test)
if [[ -n "$coverage" ]]; then
    run=(cargo llvm-cov --no-report)
    cargo llvm-cov clean --workspace
fi

listed_in() {
    [[ "$1" == *[[:space:]]"$2"[[:space:]]* ]]
}

targets=()
for file in crates/bluffproof/tests/*.rs; do
    name=$(basename "$file" .rs)
    case "$part" in
        system) listed_in "$system" "$name" || continue ;;
        parity) listed_in "$parity" "$name" || continue ;;
        proofs) listed_in "$proofs" "$name" || continue ;;
        score) listed_in "$score" "$name" || continue ;;
        rules) listed_in "$rules" "$name" || continue ;;
        rest) if listed_in "$parity$proofs$score$rules" "$name"; then continue; fi ;;
    esac
    targets+=(--test "$name")
done

status=0
if [[ "$part" == system || "$part" == rest ]]; then
    targets+=(--bins)
fi
if [[ "$part" == rest ]]; then
    "${run[@]}" --locked --no-fail-fast -p bluffproof-specs || status=$?
fi
"${run[@]}" --locked --no-fail-fast -p bluffproof "${targets[@]}" || status=$?
if [[ "$part" == system ]]; then
    "${run[@]}" --locked --no-fail-fast -p bluffproof --test bdd_and_hooks hook_ || status=$?
    "${run[@]}" --locked --no-fail-fast -p bluffproof --test oracle_parity_layouts a_fresh_run || status=$?
fi
if [[ -n "$coverage" ]]; then
    # Without --workspace, the report holds only the package in the root directory.
    cargo llvm-cov report --workspace --lcov --output-path "$coverage" || status=$?
    if ! grep -q '^SF:.*crates/bluffproof/src/main.rs$' "$coverage"; then
        echo "error: $coverage has no coverage of the bluffproof crate" >&2
        exit 1
    fi
fi
exit "$status"
