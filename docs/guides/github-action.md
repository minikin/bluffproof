# GitHub Action

Two steps check the proofs and run the parity suites on every push and pull request:

```yaml
# .github/workflows/bluffproof.yml
name: Bluffproof

on:
  push:
    branches: [main]
  pull_request:

permissions:
  contents: read
  pull-requests: write

jobs:
  verify:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - uses: minikin/bluffproof@v1
```

`@v1` downloads the release build of the newest compatible `v0.x` or `v1.x` release.
`@v0.1.0` or a commit SHA of a release keeps one build.

To run an unreleased commit of `main`, pin the Action to that commit SHA and set its
`binary` input to a CLI built from the same commit in an earlier step:

```yaml
      - uses: actions/checkout@v4
      - run: cargo install --locked --git https://github.com/minikin/bluffproof --rev <commit-sha> --root .bluffproof-cli bluffproof
      - uses: minikin/bluffproof@<commit-sha>
        with:
          binary: .bluffproof-cli/bin/bluffproof
```

`pull-requests: write` lets the Action post a pull request comment on failure and update an
existing Bluffproof comment on later pushes. Without that permission, `verify` still writes
its report to the job summary.

## What it does

1. Reads `formal/lean-toolchain` in `working-directory` and fails if it is missing.
2. Restores `~/.elan` and `formal/.lake` from the Actions cache, installs elan and the
   pinned toolchain when they are not cached, and saves the caches. elan comes from a
   pinned release whose SHA-256 is checked. See [Caching](#caching).
3. Installs `bluffproof`. By default it downloads the release archive matching the version
   in the Action's own `crates/bluffproof/Cargo.toml` and checks it against the release's
   `SHA256SUMS`. When no archive exists for the runner, it builds that version from source
   with `cargo install`. `version` and `binary` change this.
4. Runs `bluffproof verify` with `--format`, `--output`, `--comment-marker` and
   `--github-output`, plus `--proof-only` or `--require-suites`, `--config`, `--spec` and
   one `--suite` per name, from the inputs below.
5. Appends the report to the job summary whenever `verify` produced one.
6. On `pull_request` events, posts or updates a sticky comment according to `comment`. By
   default (`on-failure`), a clean pass with no existing Bluffproof comment stays quiet, a
   failed run posts a comment with the report (or a fallback link to the CI run if setup
   failed before `verify`), and a later passing push updates that existing comment to
   passed. Set `comment: always` (`true`) to comment on every PR run, or `never` (`false`)
   to skip PR comments altogether. Values are case-insensitive, and an empty string defaults
   to `on-failure`. The comment is matched by its first line, `comment-marker`.

The Action step fails when `verify` exits non-zero. Steps 5 and 6 still run on both passing
and failing runs (skipping cancelled workflows), so a failure still leaves its report on the
pull request.

The Action installs Lean and the CLI, not your test runner. `ubuntu-latest` runners ship
`cargo`, so a Rust project needs only the two steps above. For other suites, add the setup
before the Bluffproof step:

```yaml
      - uses: actions/checkout@v4
      - uses: actions/setup-node@v4
        with:
          node-version: "22"
      - run: npm ci
      - uses: astral-sh/setup-uv@v5
      - run: |
          uv venv .venv
          uv pip install --python .venv/bin/python pytest hypothesis
      - uses: minikin/bluffproof@v1
```

`verify` puts `.venv/bin` from the project root on `PATH` itself. The
[TypeScript](typescript.md#continuous-integration) and
[Python](python.md#continuous-integration) guides show the setup steps for npm, uv and pip.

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
| `comment` | `"on-failure"` | Case-insensitive: `"on-failure"` (or `""`) posts on failure and updates an existing comment when fixed, `"always"` (or `"true"`) posts on every run, `"never"` (or `"false"`) skips PR comments. |
| `comment-marker` | `<!-- bluffproof-report -->` | First line of the comment, used to find it again. |
| `github-token` | `${{ github.token }}` | Token used for the comment. |

`require-suites`, `proof-only` and `lake-cache` accept only `"true"` or `"false"`.
Anything else fails the step with exit 2.

`require-suites` is `"true"` in `@v1` so that a workflow whose test suites are missing or
misdetected fails instead of passing on proofs alone. Every suite that does run must call
the oracle regardless of this input.

## Caching

The Action saves each cache as soon as it is built and before `bluffproof verify` runs, so
a failing run keeps it and the next push does not start cold.

| Cache | Contents | Saved | Key |
|---|---|---|---|
| Toolchain | `~/.elan`, or `BLUFFPROOF_ELAN_HOME` | After elan and Lean are installed | Runner, elan release, `lean-toolchain` |
| Proofs | `formal/.lake` in `working-directory` | After a `lake build` of its own, unless the run was cancelled | Runner, `working-directory`, `lean-toolchain`, hash of the Lean sources |

A proof cache from other sources can be restored as a starting point. That alone cannot
hide an error: Lake hashes each module's inputs, rebuilds what changed and replays the
warnings of what it keeps, so `lake build --wfail` still fails on them.

A tampered cache can hide one. Lake does not check that an output it keeps, including the
compiled oracle, was built from the inputs recorded beside it, and `leanchecker` trusts the
modules that a spec imports. So a cache is only as trustworthy as everything that can write
it. The Action saves before the parity suites run, so code under test cannot reach the
saved copy through them. Lean code run while the proofs build, earlier steps of the job and
other workflows that write caches for the same branch still can, and a later commit on
that branch restores what they wrote. GitHub does not let other branches read a pull
request's caches.

Where that matters, for example on the branch you release from or on pull requests from
people you do not trust, set `lake-cache: "false"`. This repository's release workflow
does. The toolchain cache has no switch, and the same applies to it.

## Outputs

| Output | Value |
|---|---|
| `status` | `passed` or `failed` |
| `exit-code` | Exit code of `bluffproof verify` |
| `failed-stage` | `Config`, `Toolchain`, `Forbidden Scan`, `Spec Discovery`, `Lake Build`, `Kernel Check`, `Axiom Audit`, `Corpus`, `Oracle Parity`, `Output` or `Stamp`. Empty on success. |
| `specs` | Spec modules that passed |
| `theorems` | Public theorems audited |
| `axiom-free` | Spec modules whose public and private theorems use no axioms |
| `oracle-suites` | Suites that ran |
| `failed-suites` | Suites that failed |
| `report-path` | Path of the rendered report |
| `specs-verified`, `theorems-verified`, `report` | Older names for `specs`, `theorems` and `report-path` |

Read them from a later step with `if: always()`, because the Bluffproof step fails when
verification does. Every output comes from the `bluffproof verify` run. When the Action fails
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

## Recipes

**Proofs only, while the harness is not written yet:**

```yaml
      - uses: minikin/bluffproof@v1
        with:
          proof-only: "true"
```

**A subdirectory project, with named suites from its config:**

```yaml
      - uses: minikin/bluffproof@v1
        with:
          working-directory: services/billing
          suite: core, web
```

**A CLI built earlier in the same job.** This repository's own
[CI workflow](../../.github/workflows/ci.yml) builds the CLI from the pull request and
hands it to the Action from the same checkout, so every pull request tests both together:

```yaml
      - run: cargo build --locked -p bluffproof --bin bluffproof
      - uses: ./
        with:
          binary: target/debug/bluffproof
          require-suites: "true"
```

## Pull requests from forks

A fork's `GITHUB_TOKEN` is read-only. The comment step logs a warning on HTTP 403 or 404
and does not fail, so the check result depends only on verification. The report is in the
job summary.
