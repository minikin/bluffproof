#!/usr/bin/env bash
# Prepare a release commit: write the new version everywhere a release writes it
# and date the CHANGELOG's [Unreleased] work. Run from the repository root:
#
#   scripts/release/prep.sh 0.2.0 [2027-01-15]
#
# The date defaults to today. The first release keeps the version the manifests
# already carry, so the current version is accepted while CHANGELOG.md has no
# released section. Every edit runs on a staging copy and is checked before any
# file is replaced, so a file whose layout changed stops the script with the
# tree untouched rather than leaving a release that names two versions.
# The perl expressions are single-quoted on purpose: perl reads $ENV{...}.
# shellcheck disable=SC2016
set -euo pipefail

die() {
    echo "release prep: $1" >&2
    exit "${2:-1}"
}

version="${1:-}"
date="${2:-$(date +%Y-%m-%d)}"
[[ "$version" =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ]] || die "usage: prep.sh <X.Y.Z> [YYYY-MM-DD], got version '$version'" 2
[[ "$date" =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}$ ]] || die "the date must be YYYY-MM-DD, got '$date'" 2

manifest=crates/bluffproof/Cargo.toml
[ -f "$manifest" ] || die "run from the repository root: $manifest not found"
old="$(awk -F'"' '/^version = /{print $2; exit}' "$manifest")"
[ -n "$old" ] || die "no version line in $manifest"

if grep -qE '^## \[[0-9]+\.[0-9]+\.[0-9]+\]' CHANGELOG.md; then
    first=false
    [ "$old" != "$version" ] || die "$manifest already says $version"
else
    first=true
    [ "$old" = "$version" ] || die "the first release must be the version the manifests carry, $old"
fi

# Only lines with text count: the section is blank between releases.
unreleased="$(awk '/^## \[Unreleased\]/{f=1; next} /^## \[/{f=0} /^\[Unreleased\]:/{f=0} f && NF' CHANGELOG.md)"
[ -n "$unreleased" ] || die "CHANGELOG.md has nothing under [Unreleased] to release"

files="$manifest Cargo.lock README.md docs/install.md docs/guides/github-action.md docs/guides/agents.md CHANGELOG.md"
stage="$(mktemp -d)"
trap 'rm -rf "$stage"' EXIT
for f in $files; do
    [ -f "$f" ] || die "$f not found"
    mkdir -p "$stage/$(dirname "$f")"
    cp "$f" "$stage/$f"
done

export OLD="$old" NEW="$version" DATE="$date"

# Edit the staged `file` with the perl substitution `expr`, then require
# `marker` (a fixed string) in the result.
edit() {
    local file="$stage/$1" expr="$2" marker="$3"
    perl -0pi -e "$expr" "$file"
    grep -qF -- "$marker" "$file" || die "$1: the edit did not apply; has its layout changed?"
}

edit "$manifest" 's/^version = "\Q$ENV{OLD}\E"$/version = "$ENV{NEW}"/m' "version = \"$version\""
edit Cargo.lock 's/^(name = "bluffproof"\n)version = "\Q$ENV{OLD}\E"$/$1version = "$ENV{NEW}"/m' \
    "name = \"bluffproof\"
version = \"$version\""
edit README.md 's/^tag=v\Q$ENV{OLD}\E$/tag=v$ENV{NEW}/m' "tag=v$version"
edit README.md 's/`\@v\Q$ENV{OLD}\E`/`\@v$ENV{NEW}`/' "\`@v$version\`"
edit docs/install.md 's/^tag=v\Q$ENV{OLD}\E$/tag=v$ENV{NEW}/m' "tag=v$version"
edit docs/install.md 's/--tag v\Q$ENV{OLD}\E bluffproof/--tag v$ENV{NEW} bluffproof/' "--tag v$version bluffproof"
edit docs/install.md 's/For release `v\Q$ENV{OLD}\E`/For release `v$ENV{NEW}`/' "For release \`v$version\`"
edit docs/guides/github-action.md 's/`\@v\Q$ENV{OLD}\E` or a commit SHA/`\@v$ENV{NEW}` or a commit SHA/' "\`@v$version\` or a commit SHA"
edit docs/guides/agents.md 's/"verifier":\{"rules":(\d+),"version":"\Q$ENV{OLD}\E"\}/"verifier":{"rules":$1,"version":"$ENV{NEW}"}/' "\"version\":\"$version\"}"
edit CHANGELOG.md 's/^## \[Unreleased\]\n/## [Unreleased]\n\n## [$ENV{NEW}] - $ENV{DATE}\n/m' "## [$version] - $date"
if [ "$first" = true ]; then
    edit CHANGELOG.md 's{^\[Unreleased\]: (\S+)/commits/main$}{[Unreleased]: $1/compare/v$ENV{NEW}...HEAD\n[$ENV{NEW}]: $1/releases/tag/v$ENV{NEW}}m' \
        "[$version]: "
else
    edit CHANGELOG.md 's{^\[Unreleased\]: (\S+)/compare/v\Q$ENV{OLD}\E\.\.\.HEAD$}{[Unreleased]: $1/compare/v$ENV{NEW}...HEAD\n[$ENV{NEW}]: $1/compare/v$ENV{OLD}...v$ENV{NEW}}m' \
        "[$version]: "
fi

for f in $files; do
    cp "$stage/$f" "$f"
done

if [ "$first" = true ]; then
    summary="Dated the CHANGELOG's first release, $version, $date."
else
    summary="Bumped $old to $version and dated the CHANGELOG $date."
fi
cat <<EOF
$summary
Left for you:
  - a summary paragraph under "## [$version] - $date" in CHANGELOG.md
  - just check and just verify-examples, then a "chore(release): $version" pull request
  - after it merges: tag v$version on main and push the tag
EOF
