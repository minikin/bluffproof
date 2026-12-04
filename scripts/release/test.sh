#!/usr/bin/env bash
# Tests for prep.sh. Needs Bash, Perl and the coreutils. Each case runs the
# script on a copy of the files a release edits, never on the checkout, and with
# the Bash that runs this file, so /bin/bash test.sh covers Bash 3.2.
set -u
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd "$here/../.." && pwd)"
prep="$here/prep.sh"
url=https://github.com/minikin/bluffproof

failures=0
check() {
    local name="$1" expected="$2" actual="$3"
    if [ "$expected" = "$actual" ]; then
        echo "ok   $name"
    else
        echo "FAIL $name: expected '$expected', got '$actual'"
        failures=$((failures + 1))
    fi
}

files="crates/bluffproof/Cargo.toml Cargo.lock README.md docs/install.md docs/guides/github-action.md docs/guides/agents.md"
current="$(awk -F'"' '/^version = /{print $2; exit}' "$repo/crates/bluffproof/Cargo.toml")"
IFS=. read -r major minor _ <<< "$current"
next="$major.$((minor + 1)).0"

# A copy of the release files. The CHANGELOG is written here rather than copied,
# so every case starts from a known history whatever the real one holds.
fixture() {
    local dir
    dir="$(mktemp -d)" || exit 1
    for f in $files; do
        mkdir -p "$dir/$(dirname "$f")"
        cp "$repo/$f" "$dir/$f"
    done
    echo "$dir"
}

released_changelog() {
    cat <<EOF
# Changelog

## [Unreleased]

### Fixed

- Something.

## [$current] - 2026-12-04

### Added

- The first release.

[Unreleased]: $url/compare/v$current...HEAD
[$current]: $url/releases/tag/v$current
EOF
}

first_changelog() {
    cat <<EOF
# Changelog

## [Unreleased]

### Added

- The first release.

[Unreleased]: $url/commits/main
EOF
}

snapshot() {
    local dir="$1" f
    for f in $files CHANGELOG.md; do cat "$dir/$f"; done | cksum
}

# A release bumps every place the version is written and dates the CHANGELOG.
dir="$(fixture)"
released_changelog > "$dir/CHANGELOG.md"
(cd "$dir" && "$BASH" "$prep" "$next" 2031-02-03 > /dev/null)
check "a release succeeds" "0" "$?"
check "the CLI manifest" "$next" "$(awk -F'"' '/^version = /{print $2; exit}' "$dir/crates/bluffproof/Cargo.toml")"
check "the lock entry" "1" "$(grep -A1 '^name = "bluffproof"$' "$dir/Cargo.lock" | grep -c "^version = \"$next\"$")"
check "the README archive tag" "1" "$(grep -c "^tag=v$next$" "$dir/README.md")"
check "the README pinned Action" "1" "$(grep -c "\`@v$next\`" "$dir/README.md")"
check "the install guide" "3" "$(grep -c -e "^tag=v$next$" -e "--tag v$next bluffproof" -e "For release \`v$next\`" "$dir/docs/install.md")"
check "the Action guide" "1" "$(grep -c "\`@v$next\` or a commit SHA" "$dir/docs/guides/github-action.md")"
check "the stamp example" "1" "$(grep -c "\"version\":\"$next\"}" "$dir/docs/guides/agents.md")"
check "no edited line names the old release" "0" \
    "$(cat "$dir/README.md" "$dir/docs/install.md" "$dir/docs/guides/github-action.md" | grep -c -e "^tag=v$current$" -e "@v$current\`" -e "--tag v$current " -e "release \`v$current\`")"
check "the dated heading follows an empty Unreleased" "## [Unreleased]||## [$next] - 2031-02-03|" \
    "$(grep -A3 '^## \[Unreleased\]$' "$dir/CHANGELOG.md" | tr '\n' '|' | cut -d'|' -f1-4)"
check "the Unreleased link compares from the new tag" "1" \
    "$(grep -c "^\[Unreleased\]: $url/compare/v$next\.\.\.HEAD$" "$dir/CHANGELOG.md")"
check "the new version's link compares the two tags" "1" \
    "$(grep -c "^\[$next\]: $url/compare/v$current\.\.\.v$next$" "$dir/CHANGELOG.md")"
check "the old version's link is kept" "1" "$(grep -c "^\[$current\]: " "$dir/CHANGELOG.md")"
rm -rf "$dir"

# The first release keeps the manifests' version and links its tag.
dir="$(fixture)"
first_changelog > "$dir/CHANGELOG.md"
(cd "$dir" && "$BASH" "$prep" "$current" 2026-12-05 > /dev/null)
check "the first release succeeds" "0" "$?"
check "and keeps the version" "$current" "$(awk -F'"' '/^version = /{print $2; exit}' "$dir/crates/bluffproof/Cargo.toml")"
check "and dates the CHANGELOG" "1" "$(grep -c "^## \[$current\] - 2026-12-05$" "$dir/CHANGELOG.md")"
check "and links the release tag" "1" "$(grep -c "^\[$current\]: $url/releases/tag/v$current$" "$dir/CHANGELOG.md")"
check "and compares Unreleased from it" "1" "$(grep -c "^\[Unreleased\]: $url/compare/v$current\.\.\.HEAD$" "$dir/CHANGELOG.md")"
rm -rf "$dir"
dir="$(fixture)"
first_changelog > "$dir/CHANGELOG.md"
before="$(snapshot "$dir")"
(cd "$dir" && "$BASH" "$prep" "$next" > /dev/null 2>&1)
check "a first release with another version fails" "1" "$?"
check "and changes no file" "$before" "$(snapshot "$dir")"
rm -rf "$dir"

# Nothing to release: an empty [Unreleased] is refused, and no file changes.
dir="$(fixture)"
released_changelog | perl -0pe 's/^## \[Unreleased\]\n.*?(?=^## \[)/## [Unreleased]\n\n/ms' > "$dir/CHANGELOG.md"
before="$(snapshot "$dir")"
(cd "$dir" && "$BASH" "$prep" "$next" > /dev/null 2>&1)
check "an empty Unreleased fails" "1" "$?"
check "and changes no file" "$before" "$(snapshot "$dir")"
rm -rf "$dir"

# A file whose layout no longer matches stops the run before any file changes.
dir="$(fixture)"
released_changelog > "$dir/CHANGELOG.md"
perl -0pi -e 's/^tag=v.*\n//m' "$dir/docs/install.md"
before="$(snapshot "$dir")"
(cd "$dir" && "$BASH" "$prep" "$next" > /dev/null 2>&1)
check "a changed layout fails" "1" "$?"
check "and changes no file" "$before" "$(snapshot "$dir")"
rm -rf "$dir"

# A notes section that is only a heading has nothing to release.
dir="$(fixture)"
released_changelog | perl -0pe 's/^## \[Unreleased\]\n.*?(?=^## \[)/## [Unreleased]\n\n## Maintenance policy\n\n/ms' > "$dir/CHANGELOG.md"
(cd "$dir" && "$BASH" "$prep" "$next" > /dev/null 2>&1)
check "a heading alone under Unreleased fails" "1" "$?"
rm -rf "$dir"
dir="$(fixture)"
released_changelog | perl -0pe 's/^- Something\.\n//m' > "$dir/CHANGELOG.md"
(cd "$dir" && "$BASH" "$prep" "$next" > /dev/null 2>&1)
check "an empty subsection under Unreleased fails" "1" "$?"
rm -rf "$dir"

# A lock entry that disagrees with the manifest is not left behind.
dir="$(fixture)"
released_changelog > "$dir/CHANGELOG.md"
perl -0pi -e 's/^(name = "bluffproof"\n)version = ".*?"$/$1version = "0.0.0-stale"/m' "$dir/Cargo.lock"
before="$(snapshot "$dir")"
(cd "$dir" && "$BASH" "$prep" "$next" > /dev/null 2>&1)
check "a stale lock entry fails" "1" "$?"
check "and changes no file" "$before" "$(snapshot "$dir")"
rm -rf "$dir"

# Only the documented pin moves, and a second copy of it stops the run.
dir="$(fixture)"
released_changelog > "$dir/CHANGELOG.md"
# shellcheck disable=SC2016
printf '\nAn old workflow pinned `@v%s`.\n' "$current" >> "$dir/README.md"
(cd "$dir" && "$BASH" "$prep" "$next" > /dev/null)
check "another mention of the old pin stays" "1" "$(grep -c "pinned \`@v$current\`" "$dir/README.md")"
rm -rf "$dir"
dir="$(fixture)"
released_changelog > "$dir/CHANGELOG.md"
# shellcheck disable=SC2016
printf '\n`@v%s` or a release commit SHA\n' "$current" >> "$dir/README.md"
before="$(snapshot "$dir")"
(cd "$dir" && "$BASH" "$prep" "$next" > /dev/null 2>&1)
check "two documented pins fail" "1" "$?"
check "and change no file" "$before" "$(snapshot "$dir")"
rm -rf "$dir"

# A write that fails after others succeeded restores every file. Root ignores
# the read-only directory, so the case only runs for other users.
if [ "$(id -u)" != 0 ]; then
    dir="$(fixture)"
    released_changelog > "$dir/CHANGELOG.md"
    before="$(snapshot "$dir")"
    chmod a-w "$dir/docs/guides"
    (cd "$dir" && "$BASH" "$prep" "$next" > /dev/null 2>&1)
    check "a failed late write fails" "1" "$?"
    chmod u+w "$dir/docs/guides"
    check "and restores every file" "$before" "$(snapshot "$dir")"
    check "and leaves no staging directory" "" "$(cd "$dir" && ls -d .release-prep.* 2>/dev/null)"
    rm -rf "$dir"
fi

# Arguments that are not a version or a date, or that repeat a release, are refused.
dir="$(fixture)"
released_changelog > "$dir/CHANGELOG.md"
(cd "$dir" && "$BASH" "$prep" "v$next" > /dev/null 2>&1)
check "a leading v fails" "2" "$?"
(cd "$dir" && "$BASH" "$prep" "$next" 03/02/2031 > /dev/null 2>&1)
check "a date in another form fails" "2" "$?"
(cd "$dir" && "$BASH" "$prep" > /dev/null 2>&1)
check "no version fails" "2" "$?"
(cd "$dir" && "$BASH" "$prep" "$current" > /dev/null 2>&1)
check "the released version fails" "1" "$?"
(cd "$dir" && "$BASH" "$prep" "0$next" > /dev/null 2>&1)
check "a leading zero fails" "2" "$?"
(cd "$dir" && "$BASH" "$prep" "$next" 2031-02-03 extra > /dev/null 2>&1)
check "a third argument fails" "2" "$?"
perl -0pi -e 's/^(\[Unreleased\]: .*\n)/$1\[0.0.1]: old\n/m; s/^(## \[\Q'"$current"'\E\] .*\n)/## [0.0.1] - 2026-01-01\n\n- Old.\n\n$1/m' "$dir/CHANGELOG.md"
(cd "$dir" && "$BASH" "$prep" 0.0.1 > /dev/null 2>&1)
check "an older released version fails" "1" "$?"
if [ "$minor" -gt 0 ]; then
    (cd "$dir" && "$BASH" "$prep" "$major.$((minor - 1)).5" > /dev/null 2>&1)
    check "a version older than the manifest's fails" "1" "$?"
fi
rm -rf "$dir"

if [ "$failures" -gt 0 ]; then
    echo "$failures failure(s)"
    exit 1
fi
echo "all passed"
