#!/usr/bin/env bash
# Reads formal/lean-toolchain and writes what the cache keys of the Action need. elan accepts a
# URL or a path as a toolchain, and would run what it finds there. So only an official release
# passes, by the rule `bluffproof verify` uses (`check_toolchain` in lake_policy.rs).
set -euo pipefail

fail() {
    echo "::error::$1"
    exit "${2:-1}"
}

[[ -s formal/lean-toolchain ]] ||
    fail "Bluffproof requires formal/lean-toolchain in the working directory to verify Lean proofs."
version=$(cat formal/lean-toolchain)
version="${version#"${version%%[![:space:]]*}"}"
version="${version%"${version##*[![:space:]]}"}"
release='v?[0-9]+\.[0-9]+\.[0-9]+(-rc[0-9]+)?'
nightly='nightly-[0-9]{4}-[0-9]{2}-[0-9]{2}'
[[ "$version" =~ ^(leanprover/lean4:)?(stable|beta|nightly|$release|$nightly)$ ]] ||
    fail "formal/lean-toolchain does not name an official Lean release. Use one such as leanprover/lean4:v4.36.0."

[[ -z "${BLUFFPROOF_ELAN_HOME:-}" || "$BLUFFPROOF_ELAN_HOME" == /* ]] ||
    fail "BLUFFPROOF_ELAN_HOME must be an absolute path" 2
elan_home="${BLUFFPROOF_ELAN_HOME:-${ELAN_HOME:-$HOME/.elan}}"
[[ "$elan_home" != *$'\n'* && "$elan_home" != *$'\r'* ]] ||
    fail "The elan cache path must fit on one line" 2

elan_install="$(dirname "$0")/../../crates/bluffproof/src/elan-install.sh"
{
    echo "version=$version"
    echo "elan-version=$(sed -n 's/^ELAN_VERSION=//p' "$elan_install")"
    # A cache key cannot contain a comma.
    echo "directory-key=${WORKING_DIRECTORY//,/_}"
} >> "$GITHUB_OUTPUT"
