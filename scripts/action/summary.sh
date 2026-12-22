#!/usr/bin/env bash
# Appends the spec diff and the verification report to the job summary. Only the Markdown formats
# are written for GitHub to render. A human or JSON report can hold any text a test printed, so it
# goes into a code block whose fence is longer than any run of backticks in it.
set -euo pipefail

if [[ -f "${SPEC_DIFF_PATH:-}" ]]; then
    cat "$SPEC_DIFF_PATH" >> "$GITHUB_STEP_SUMMARY"
    echo >> "$GITHUB_STEP_SUMMARY"
fi
[[ -f "${REPORT_PATH:-}" ]] || exit 0
case "${FORMAT:-}" in
    markdown | pr-comment) cat "$REPORT_PATH" >> "$GITHUB_STEP_SUMMARY" ;;
    *)
        fence='```'
        while grep -qF -- "$fence" "$REPORT_PATH"; do fence+='`'; done
        language=text
        if [[ "${FORMAT:-}" == json ]]; then language=json; fi
        {
            printf '%s%s\n' "$fence" "$language"
            cat "$REPORT_PATH"
            printf '\n%s\n' "$fence"
        } >> "$GITHUB_STEP_SUMMARY"
        ;;
esac
