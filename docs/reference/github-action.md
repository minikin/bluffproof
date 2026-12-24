# GitHub Action inputs and outputs

Settings and results of `minikin/bluffproof@v1`. The guide is
[GitHub Action](../guides/github-action.md). This page describes `main`, which can be
ahead of the release that `@v1` points at. The guide lists what release 0.1.0 lacks.

## Inputs

| Input | Default | Effect |
|---|---|---|
| `require-suites` | `"true"` | Pass `--require-suites`, so a run in which no suite is selected fails. Set `"false"` to omit the flag (if `.bluffproof.toml` sets `require_suites = true`, suites are still required, so use `proof-only: "true"` to skip them). |
| `proof-only` | `"false"` | Pass `--proof-only` instead of `--require-suites` to run Lean stages only and skip suites (still reads `.bluffproof.toml` and validates `--suite`). |
| `lake-cache` | `"true"` | Restore and save `formal/.lake`. `"false"` builds the proofs from scratch. |
| `config` | `""` | Pass `--config` with this path. |
| `suite` | `""` | Suite names, separated by commas or newlines. Each becomes one `--suite`. |
| `spec` | `""` | Pass `--spec` with this module-name filter. |
| `version` | `""` | Release to install, such as `0.1.0` or `v0.1.0`. Empty means the version in the Action checkout. |
| `binary` | `""` | Use this executable instead of installing one. Relative to `working-directory`, or absolute. |
| `working-directory` | `.` | Directory that contains `formal/`. |
| `format` | `"pr-comment"` | `human`, `json`, `markdown` or `pr-comment`. Applies to the job summary and the comment. |
| `report-file` | `""` | Also keep the report at this path, relative to `working-directory`, or absolute. Empty means a temporary file. |
| `fail-on-weakening` | `"false"` | On `pull_request` events, fail when the [spec diff](../guides/github-action.md#spec-diff) lists a possible weakening or could not be made. No effect on other events. |
| `comment` | `"on-failure"` | Case-insensitive: `"on-failure"` (or `""`) posts on failure or a possible weakening and updates an existing comment when fixed, `"always"` (or `"true"`) posts on every run, `"never"` (or `"false"`) skips PR comments. |
| `comment-marker` | `<!-- bluffproof-report -->` | First line of the comment, used to find it again. |
| `github-token` | `${{ github.token }}` | Token used for the comment. |

`require-suites`, `proof-only`, `lake-cache` and `fail-on-weakening` accept only `"true"`
or `"false"`. Anything else fails the step with exit 2.

`require-suites` is `"true"` in `@v1` so that a workflow whose test suites are missing or
misdetected fails instead of passing on proofs alone. Every suite that does run must call
the oracle regardless of this input.

## Outputs

| Output | Value |
|---|---|
| `status` | `passed` or `failed` |
| `exit-code` | [Exit code](cli.md#exit-codes) of `bluffproof verify` |
| `failed-stage` | `Config`, `Toolchain`, `Forbidden Scan`, `Spec Discovery`, `Lake Build`, `Kernel Check`, `Axiom Audit`, `Corpus`, `Oracle Parity`, `Output` or `Stamp`. Empty on success. |
| `decision` | `passed`, `failed`, `not_checked` or `error`. See [Decision](json-report.md#decision). Empty when `verify` could not start or an older release ran. |
| `comparisons` | Times a passing suite compared the implementation with the oracle |
| `specs` | Spec modules that passed |
| `theorems` | Public theorems audited |
| `axiom-free` | Spec modules whose public and private theorems use no axioms |
| `oracle-suites` | Suites that ran |
| `failed-suites` | Suites that failed |
| `spec-diff` | `clean`, `weakening` or `unavailable`. Empty when the event is not `pull_request` |
| `report-path` | Path of the rendered report |
| `specs-verified`, `theorems-verified`, `report` | Older names for `specs`, `theorems` and `report-path` |

Read them from a later step with `if: always()`, because the Bluffproof step fails when
verification does. Every output except `spec-diff` comes from the `bluffproof verify` run. When the Action fails
before it, on an invalid input or while installing the CLI or Lean, every output is empty, so
check the step's `outcome` before reading an empty `failed-stage` as success:

```yaml
      - uses: minikin/bluffproof@v1
        id: bluffproof
      - if: always()
        env:
          OUTCOME: ${{ steps.bluffproof.outcome }}
          STATUS: ${{ steps.bluffproof.outputs.status }}
          STAGE: ${{ steps.bluffproof.outputs.failed-stage }}
        run: |
          echo "step outcome: $OUTCOME"
          echo "verify status: ${STATUS:-none, verify did not run}"
          echo "failed stage: ${STAGE:-none}"
```
