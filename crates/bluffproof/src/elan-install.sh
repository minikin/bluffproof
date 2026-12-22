#!/bin/sh
# Installs elan from a pinned release, after checking the archive's SHA-256, then installs a
# Lean toolchain. `bluffproof toolchain` embeds this file and action.yml runs it, so it is the
# only copy of the elan version and checksums.
#
# Usage: sh elan-install.sh <lean-toolchain>
# elan goes into $ELAN_HOME, or ~/.elan when that is unset.
#
# To move to another elan release, download its four archives from GitHub and replace
# ELAN_VERSION and every checksum below with the output of `sha256sum`.
set -eu

ELAN_VERSION=v4.5.0
toolchain=${1:?usage: elan-install.sh <lean-toolchain>}

case "$(uname -s)-$(uname -m)" in
    Linux-x86_64)
        target=x86_64-unknown-linux-gnu
        expected=797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4 ;;
    Linux-aarch64 | Linux-arm64)
        target=aarch64-unknown-linux-gnu
        expected=bcbd317af7c5b6a14c55cbaa601045f4bd2513ec36ae38cc0764bd894e270695 ;;
    Darwin-x86_64)
        target=x86_64-apple-darwin
        expected=bc2d0b6e303237480fe03080469f758748775a3f84d84c979e6ecce0517f425e ;;
    Darwin-arm64 | Darwin-aarch64)
        target=aarch64-apple-darwin
        expected=168e74a381e01c4d6d322f04dc72ab08fec416cbfb3aaa7805f209231f61acf6 ;;
    *)
        echo "error: no pinned elan $ELAN_VERSION build for $(uname -s) $(uname -m). Install elan from https://github.com/leanprover/elan, then run this again." >&2
        exit 1 ;;
esac

dir=$(mktemp -d "${TMPDIR:-/tmp}/bluffproof-elan.XXXXXX")
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM

archive="$dir/elan-$target.tar.gz"
curl -fsSL --retry 3 --proto '=https' --tlsv1.2 -o "$archive" \
    "https://github.com/leanprover/elan/releases/download/$ELAN_VERSION/elan-$target.tar.gz"

if command -v sha256sum >/dev/null 2>&1; then
    actual=$(sha256sum <"$archive")
elif command -v shasum >/dev/null 2>&1; then
    actual=$(shasum -a 256 <"$archive")
else
    echo "error: cannot check the elan download. Install sha256sum or shasum, then run this again." >&2
    exit 1
fi
actual=${actual%% *}
if [ "$actual" != "$expected" ]; then
    echo "error: checksum mismatch for elan-$target.tar.gz from release $ELAN_VERSION: expected $expected, got $actual. Nothing was installed." >&2
    exit 1
fi

tar xzf "$archive" -C "$dir" elan-init
"$dir/elan-init" -y --no-modify-path --default-toolchain "$toolchain"
