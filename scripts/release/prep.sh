#!/usr/bin/env bash
# Prepare a release commit: write the new version everywhere a release writes it
# and date the CHANGELOG's [Unreleased] work. Run from the repository root:
#
#   scripts/release/prep.sh 0.2.0 [2027-01-15]
#
# The date defaults to today. The first release keeps the version the manifests
# already carry, so the current version is accepted while CHANGELOG.md has no
# released section. Every edit runs on a staging copy and must replace exactly
# one match. Files are then swapped in by rename, and a failed swap restores the
# originals, so the tree never names two versions.
# The perl expressions are single-quoted on purpose: perl reads $ENV{...}.
# shellcheck disable=SC2016
set -euo pipefail

die() {
    echo "release prep: $1" >&2
    exit "${2:-1}"
}

[ "$#" -le 2 ] || die "usage: prep.sh <X.Y.Z> [YYYY-MM-DD], got $# arguments" 2
version="${1:-}"
date="${2:-$(date +%Y-%m-%d)}"
# Cargo rejects a leading zero in any numeric part.
part='(0|[1-9][0-9]*)'
[[ "$version" =~ ^$part\.$part\.$part$ ]] || die "usage: prep.sh <X.Y.Z> [YYYY-MM-DD], got version '$version'" 2
[[ "$date" =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}$ ]] || die "the date must be YYYY-MM-DD, got '$date'" 2

manifest=crates/bluffproof/Cargo.toml
[ -f "$manifest" ] || die "run from the repository root: $manifest not found"
[ -f CHANGELOG.md ] || die "run from the repository root: CHANGELOG.md not found"
old="$(awk -F'"' '/^version = /{print $2; exit}' "$manifest")"
[ -n "$old" ] || die "no version line in $manifest"

# 0 when $1 sorts after $2 as X.Y.Z.
newer() {
    local a1 a2 a3 b1 b2 b3
    IFS=. read -r a1 a2 a3 <<< "$1"
    IFS=. read -r b1 b2 b3 <<< "$2"
    [ "$a1" -ne "$b1" ] && { [ "$a1" -gt "$b1" ]; return; }
    [ "$a2" -ne "$b2" ] && { [ "$a2" -gt "$b2" ]; return; }
    [ "$a3" -gt "$b3" ]
}

released="$(sed -n 's/^## \[\([0-9][0-9.]*\)\].*/\1/p' CHANGELOG.md)"
if [ -z "$released" ]; then
    first=true
    [ "$old" = "$version" ] || die "the first release must be the version the manifests carry, $old"
else
    first=false
    for r in $released; do
        [ "$r" != "$version" ] || die "CHANGELOG.md already has a $version release"
        newer "$version" "$r" || die "$version is not newer than the released $r"
    done
    newer "$version" "$old" || die "$version is not newer than $manifest's $old"
fi

# Only lines with text that are not headings count, up to the next section or
# the link references, so a bare `### Added` is nothing to release.
unreleased="$(awk '/^## \[Unreleased\]/{f=1; next} /^## /{f=0} /^\[[^]]+\]: /{f=0} f && NF && !/^#/' CHANGELOG.md)"
[ -n "$unreleased" ] || die "CHANGELOG.md has nothing under [Unreleased] to release"

files="$manifest Cargo.lock README.md docs/install.md docs/guides/github-action.md docs/guides/agents.md CHANGELOG.md"
# Inside the checkout, so the swap below is a rename on one filesystem.
stage="$(mktemp -d ./.release-prep.XXXXXX)"
trap 'rm -rf "$stage"' EXIT
for f in $files; do
    [ -f "$f" ] || die "$f not found"
    mkdir -p "$stage/new/$(dirname "$f")" "$stage/orig/$(dirname "$f")"
    cp -p "$f" "$stage/new/$f"
    cp -p "$f" "$stage/orig/$f"
done

export OLD="$old" NEW="$version" DATE="$date"

# Apply the perl substitution `expr` to the staged `file`. It must replace
# exactly one match, so a moved line or a second look-alike stops the run.
edit() {
    local file="$1" expr="$2" count
    count="$(perl -0777 -ne '$n = ('"$expr"'); print $n + 0' "$stage/new/$file")"
    [ "$count" = 1 ] || die "$file: expected one match, found $count; has its layout changed?"
    perl -0777 -pi -e "$expr" "$stage/new/$file"
}

edit "$manifest" 's/^version = "\Q$ENV{OLD}\E"$/version = "$ENV{NEW}"/mg'
edit Cargo.lock 's/^(name = "bluffproof"\n)version = "\Q$ENV{OLD}\E"$/$1version = "$ENV{NEW}"/mg'
edit README.md 's/^tag=v\Q$ENV{OLD}\E$/tag=v$ENV{NEW}/mg'
edit README.md 's/`\@v\Q$ENV{OLD}\E` or a release commit SHA/`\@v$ENV{NEW}` or a release commit SHA/g'
edit docs/install.md 's/^tag=v\Q$ENV{OLD}\E$/tag=v$ENV{NEW}/mg'
edit docs/install.md 's/--tag v\Q$ENV{OLD}\E bluffproof/--tag v$ENV{NEW} bluffproof/g'
edit docs/install.md 's/For release `v\Q$ENV{OLD}\E`/For release `v$ENV{NEW}`/g'
edit docs/guides/github-action.md 's/`\@v\Q$ENV{OLD}\E` or a commit SHA of a release/`\@v$ENV{NEW}` or a commit SHA of a release/g'
edit docs/guides/agents.md 's/"verifier":\{"rules":(\d+),"version":"\Q$ENV{OLD}\E"\}/"verifier":{"rules":$1,"version":"$ENV{NEW}"}/g'
edit CHANGELOG.md 's/^## \[Unreleased\]\n/## [Unreleased]\n\n## [$ENV{NEW}] - $ENV{DATE}\n/mg'
if [ "$first" = true ]; then
    edit CHANGELOG.md 's{^\[Unreleased\]: (\S+)/commits/main$}{[Unreleased]: $1/compare/v$ENV{NEW}...HEAD\n[$ENV{NEW}]: $1/releases/tag/v$ENV{NEW}}mg'
else
    edit CHANGELOG.md 's{^\[Unreleased\]: (\S+)/compare/v\Q$ENV{OLD}\E\.\.\.HEAD$}{[Unreleased]: $1/compare/v$ENV{NEW}...HEAD\n[$ENV{NEW}]: $1/compare/v$ENV{OLD}...v$ENV{NEW}}mg'
fi

restore() {
    local f
    for f in $files; do
        cmp -s "$stage/orig/$f" "$f" || cp -p "$stage/orig/$f" "$f" || echo "release prep: could not restore $f" >&2
    done
}
for f in $files; do
    if ! mv -f "$stage/new/$f" "$f"; then
        restore
        die "could not write $f; restored every file"
    fi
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
