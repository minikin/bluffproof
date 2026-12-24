# GitHub Action

Two steps, a checkout and the Action, check the proofs and run the parity suites on every push and pull request:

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

`@v1` points at the newest `v0.x` or `v1.x` release and downloads its build. It moves with each
release, also one that the changelog marks as breaking. `@v0.2.0` or a commit SHA of a release
keeps one build.

This page describes `main`, which can be ahead of the newest release. Release 0.1.0 has no spec
diff, no annotations, no `fail-on-weakening` or `lake-cache` input, and no `decision`,
`comparisons` or `spec-diff` output.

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

1. Reads `formal/lean-toolchain` in `working-directory` and fails if it is missing or does not
   name an official Lean release.
2. Restores `~/.elan` from the Actions cache, or installs elan and the pinned toolchain and
   saves them. elan comes from a pinned release whose SHA-256 is checked. See
   [Caching](#caching).
3. Installs `bluffproof`. By default it downloads the release archive matching the version
   in the Action's own `crates/bluffproof/Cargo.toml` and checks it against the release's
   `SHA256SUMS`. When no archive exists for the runner, it builds that version from source
   with `cargo install`. `version` and `binary` change this.
4. On `pull_request` events, runs `bluffproof diff` against the base commit. See
   [Spec diff](#spec-diff).
5. Restores `formal/.lake` from the Actions cache, or builds the proofs and saves it.
6. Runs `bluffproof verify` with `--format`, `--output`, `--comment-marker`,
   `--github-output` and `--github-annotations`, plus `--proof-only` or `--require-suites`, `--config`, `--spec` and
   one `--suite` per name, from its [inputs](../reference/github-action.md#inputs).
7. Appends the spec diff, and the report whenever `verify` produced one, to the job summary.
   A `human` or `json` report goes into a code block, there and in the comment.
8. On `pull_request` events, posts or updates a sticky comment according to `comment`. By
   default (`on-failure`), a clean pass with no existing Bluffproof comment stays quiet unless
   the spec diff lists a possible weakening, a
   failed run posts a comment with the report (or a fallback link to the CI run if setup
   failed before `verify`), and a later passing push updates that existing comment to
   passed. Set `comment: always` (`true`) to comment on every PR run, or `never` (`false`)
   to skip PR comments altogether. Values are case-insensitive, and an empty string defaults
   to `on-failure`. The comment is matched by its first line, `comment-marker`.

The Action step fails when `verify` exits non-zero, or when `fail-on-weakening` applies.
Steps 7 and 8 still run on both passing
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

## Annotations

A failed run marks the feature line and the Lean line of what failed, up to 10 lines, so they
show in the diff of the pull request. Each names a [code](../reference/json-report.md#codes)
and how to fix it. A CLI from before this option, chosen with `version`, adds none.

## Spec diff

`verify` checks the code against the specs in the pull request, so it passes when the pull
request deletes a rule and compiles the model again. On `pull_request` events the Action
also runs [`bluffproof diff`](../reference/cli.md#diff) on the commit under review, and
puts the result at the top of the job summary and the comment.
[Review spec changes](review-spec-changes.md) shows how to read it.

The spec diff compares text and flags changes for a human. It does not judge what they
mean, and it does not fail the run. To require a clean diff, set `fail-on-weakening`:

```yaml
      - uses: minikin/bluffproof@v1
        with:
          fail-on-weakening: "true"
```

Verification still runs first, so its report is not lost. With this input, a change to an
existing rule needs someone who can merge past a failed check.

The default checkout of `actions/checkout` is enough: the Action fetches the base commit by
its SHA. When that is not possible, for example with `persist-credentials: false` in a
private repository or a checkout of the pull request's head commit, the run shows a warning
in place of the diff, and `fail-on-weakening` fails it. Set `fetch-depth: 0` on
`actions/checkout` to fix that.

The diff cannot protect the workflow file, which a pull request can edit too.

## Caching

The Action saves each cache as soon as it is built and before the parity suites run, so a run
whose suites fail keeps it and the next push does not start cold. It saves no proofs that do not
build or that the source check refuses.

| Cache | Contents | Saved | Key |
|---|---|---|---|
| Toolchain | `~/.elan`, or `BLUFFPROOF_ELAN_HOME` | After elan and Lean are installed | Runner, elan release, `lean-toolchain` |
| Proofs | `formal/.lake` in `working-directory` | After a `verify --build-only` of its own that succeeded | Runner, `working-directory`, `lean-toolchain`, hash of the Lean sources |

A proof cache from other sources can be restored as a starting point. That alone cannot
hide an error: Lake hashes each module's inputs, rebuilds what changed and replays the
warnings of what it keeps, so `lake build --wfail` still fails on them.

A tampered cache can hide one. Lake does not check that an output it keeps, including the
compiled oracle, was built from the inputs recorded beside it. `leanchecker` rejects an invalid
proof in any module of the project, but it cannot tell that a valid proof belongs to other
sources, and it does not look at the oracle. So a cache is only as trustworthy as everything that can write
it. The Action saves before the parity suites run, so code under test cannot reach the
saved copy through them. It builds with `verify --build-only` and not with a plain `lake build`,
because a Lean file can run code while it is built, and even replace itself before `verify` reads
it. If you build in a step of your own before the Action, do the same. Earlier steps of the job and
other workflows that write caches for the same branch still can, and a later commit on
that branch restores what they wrote. GitHub does not let other branches read a pull
request's caches.

Where that matters, for example on the branch you release from or on pull requests from
people you do not trust, set `lake-cache: "false"`. This repository's release workflow
does. The toolchain cache has no switch, and the same applies to it.

The [proof cache](../reference/cli.md#proof-cache) of `verify` is off in the Action, because
GitHub sets `CI`.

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

[Inputs and outputs](../reference/github-action.md) lists every setting, and shows how a later step
reads the result.

## Pull requests from forks

A fork's `GITHUB_TOKEN` is read-only. The comment step logs a warning on HTTP 403 or 404
and does not fail, so the check result depends only on verification. The report is in the
job summary.
