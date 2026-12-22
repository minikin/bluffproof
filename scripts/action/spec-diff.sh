#!/usr/bin/env bash
# Writes the spec diff of a pull request as Markdown and reports its path and result to
# GITHUB_OUTPUT. The result is clean, weakening, or unavailable when nothing was compared.
# It never fails on its own: the last step of the Action applies fail-on-weakening.
set -euo pipefail

diff_file=$(mktemp -d "$RUNNER_TEMP/bluffproof-diff.XXXXXX")/diff.md
export GIT_TERMINAL_PROMPT=0

base=${BASE_SHA:-}
head=$(git rev-parse --verify --quiet 'HEAD^{commit}' || true)
if [[ -n "$head" && "$head" == "${GITHUB_SHA:-}" ]]; then
    # GitHub checks out a merge of the pull request into its base branch. The first parent is the
    # exact base of that merge, and the commit names it even in a depth-1 clone.
    parents=$(git cat-file commit "$head" | sed -n -e '1,/^$/s/^parent //p')
    if [[ "$parents" == *$'\n'* ]]; then base=${parents%%$'\n'*}; fi
fi

result=unavailable
if [[ -n "$head" && "$base" =~ ^([0-9a-f]{40}|[0-9a-f]{64})$ ]]; then
    if ! git cat-file -e "$base^{commit}" 2>/dev/null; then
        fetch=(-c core.hooksPath=/dev/null fetch --quiet --no-tags --no-recurse-submodules)
        if [[ "$(git rev-parse --is-shallow-repository)" == true ]]; then fetch+=(--depth=1); fi
        git "${fetch[@]}" origin "$base" || echo "Could not fetch the base commit $base" >&2
    fi
    # The commit under review, not the files earlier steps of the job may have rewritten.
    args=(diff --base "$base" --head "$head" --format github --fail-on-weakening)
    if [[ -n "${CONFIG:-}" ]]; then args+=(--config "$CONFIG"); fi
    code=0
    "$CLI" "${args[@]}" > "$diff_file" || code=$?
    if [[ -s "$diff_file" ]]; then
        case "$code" in
            0) result=clean ;;
            14) result=weakening ;;
        esac
    fi
fi

case "$result" in
    weakening)
        echo "::warning title=Bluffproof spec diff::This pull request removes, changes or loosens something Bluffproof checks. See the job summary."
        ;;
    unavailable)
        echo "::warning title=Bluffproof spec diff::The specs could not be compared with the base commit. Set fetch-depth: 0 on actions/checkout. The step log has the reason."
        cat > "$diff_file" <<'MARKDOWN'
### Spec diff: not available

**Warning:** the specs could not be compared with the base commit, so removed or weakened specs are not shown. Set `fetch-depth: 0` on `actions/checkout`. The step log has the reason.
MARKDOWN
        ;;
esac
printf 'path=%s\nresult=%s\n' "$diff_file" "$result" >> "$GITHUB_OUTPUT"
