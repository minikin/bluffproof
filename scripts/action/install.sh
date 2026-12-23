#!/usr/bin/env bash
set -euo pipefail

binary=${BLUFFPROOF_BINARY:-}
version=${BLUFFPROOF_VERSION:-}
source_install=false
while (($#)); do
    case "$1" in
        --binary) binary=${2:?--binary requires a path}; shift 2 ;;
        --version) version=${2:?--version requires a version}; shift 2 ;;
        --source) source_install=true; shift ;;
        *) echo "Unknown installer option: $1" >&2; exit 2 ;;
    esac
done

publish_path() {
    local path=$1
    if [[ "$path" == *$'\n'* || "$path" == *$'\r'* ]]; then
        echo 'Invalid newline in binary path' >&2
        exit 1
    fi
    if [[ -n ${GITHUB_OUTPUT:-} ]]; then printf 'binary=%s\n' "$path" >> "$GITHUB_OUTPUT"; fi
    printf '%s\n' "$path"
}

if [[ -n "$binary" ]]; then
    [[ -f "$binary" && -x "$binary" ]] || { echo "Expected executable at $binary" >&2; exit 1; }
    publish_path "$(cd "$(dirname "$binary")" && pwd -P)/$(basename "$binary")"
    exit 0
fi

# The checksums come from the same place as the archive. The attestation says that the release
# workflow of the repository built it, and is signed elsewhere.
check_attestation() {
    local archive=$1
    # Archives of 0.1.0 have none.
    if [[ "$tag" == v0.1.0 ]]; then return; fi
    if ! command -v gh >/dev/null || ! gh attestation verify --help >/dev/null 2>&1; then
        echo "The build provenance of $archive is not checked, because that needs the GitHub CLI 2.49 or later" >&2
        return
    fi
    if ! gh auth status --hostname github.com >/dev/null 2>&1; then
        echo "The build provenance of $archive is not checked, because gh is not logged in to github.com" >&2
        return
    fi
    if ! GH_HOST=github.com gh attestation verify "$archive" --repo minikin/bluffproof \
        --signer-workflow minikin/bluffproof/.github/workflows/release.yml >&2; then
        echo "No valid attestation shows that the release workflow built $archive, so it is not installed" >&2
        exit 1
    fi
}

os=${RUNNER_OS:-$(uname -s)}
case "$os" in
    Windows|MINGW*|MSYS*|CYGWIN*)
        echo "Bluffproof supports Linux, macOS, and WSL2; native Windows is not supported." >&2
        exit 2
        ;;
esac

if [[ -z "$version" ]]; then
    # The manifest travels with the Action even when its ref is a moving major tag or a SHA.
    manifest="$(dirname "$0")/../../crates/bluffproof/Cargo.toml"
    version=$(sed -nE '/^\[package\]$/,/^\[/s/^version = "([^"]+)"$/\1/p' "$manifest")
fi
tag=v${version#v}
if [[ ! $tag =~ ^v[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?$ ]]; then
    echo "Expected a release version such as v1.2.3, got '$version'" >&2
    exit 2
fi

dir=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/bluffproof-install.XXXXXX")
cd "$dir"
arch=${RUNNER_ARCH:-$(uname -m)}
exe=bluffproof
target=''
case "$os/$arch" in
    Linux/X64|Linux/x86_64) target=x86_64-unknown-linux-gnu ;;
    Linux/ARM64|Linux/aarch64) target=aarch64-unknown-linux-gnu ;;
    macOS/X64|Darwin/x86_64) target=x86_64-apple-darwin ;;
    macOS/ARM64|Darwin/arm64) target=aarch64-apple-darwin ;;
esac
if [[ $os == Linux && -n "$target" ]] && ! getconf GNU_LIBC_VERSION >/dev/null 2>&1; then
    target=''
fi
if [[ -n "$target" && "$source_install" == false ]]; then
    archive="bluffproof-$tag-$target.tar.gz"
    url="https://github.com/minikin/bluffproof/releases/download/$tag"
    curl_args=(--silent --show-error --location --retry 3 --proto '=https')
    status=$(curl "${curl_args[@]}" -w '%{http_code}' -o "$archive" "$url/$archive")
    case "$status" in
        200)
            curl "${curl_args[@]}" --fail -o SHA256SUMS "$url/SHA256SUMS"
            expected=$(awk -v f="$archive" '{ h = substr($0, 1, 64); s = substr($0, 65, 2) } length(h) == 64 && h !~ /[^0-9a-fA-F]/ && (s == "  " || s == " *") && substr($0, 67) == f { print h; n++ } END { exit (n == 1 ? 0 : 1) }' SHA256SUMS) || { echo "Missing or ambiguous checksum for $archive" >&2; exit 1; }
            if command -v sha256sum >/dev/null; then
                printf '%s  %s\n' "$expected" "$archive" | sha256sum -c - >&2
            else
                printf '%s  %s\n' "$expected" "$archive" | shasum -a 256 -c - >&2
            fi
            check_attestation "$archive"
            tar xzf "$archive" "$exe"
            [[ -f "$exe" && -x "$exe" ]]
            publish_path "$PWD/$exe"
            exit 0
            ;;
        404) echo "No archive $archive in release $tag" >&2 ;;
        *) echo "Archive download failed (HTTP $status)" >&2; exit 1 ;;
    esac
fi

echo "Installing bluffproof from source at $tag" >&2
cargo install --locked --git https://github.com/minikin/bluffproof --tag "$tag" --root "$dir" bluffproof
publish_path "$dir/bin/$exe"
