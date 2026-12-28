# Contributing to Bluffproof

Bluffproof tells people their code matches a proven model, so a false pass is the worst bug
it can have. Every change has to keep three things true: the Lean stages reject what they
claim to reject, every suite actually reaches the oracle, and the docs describe the CLI
that ships. This page is what you need to get a pull request through.

## Which kind of change is yours

**A bug fix.** Open an issue, or send the pull request directly. Write the failing test
first, then the smallest change that makes it pass.

**A change to the CLI, the config file or the Action.** Open an issue first and describe
the problem, not only the flag you want. New per-project settings belong in
`.bluffproof.toml`. A new flag needs a reason to differ from run to run, the way `--suite`
or `--output` does. Update [docs/reference/cli.md](docs/reference/cli.md) or
[docs/reference/config.md](docs/reference/config.md) in the same pull request: a test
checks them against the binary.

**A new spec in the library.** Follow the checklist in
[specs/README.md](specs/README.md#adding-a-spec-to-the-library). A spec lands with its Lean
model, theorems, check module, three implementations and three generator modules together.

**Docs only.** Send the pull request. If a test fails because of it, the docs disagreed
with the code, and one of them needs fixing.

## Setup

Rust 1.88 or later, Node 22.12 or later on 22.x, Node 24, or Node 26 and later (the
range Vitest 5 supports), Python 3.11 or later, and `uv`. From the
repository root:

```bash
npm ci
uv venv .venv && uv pip install --python .venv/bin/python -e ".[dev]"
cargo run --locked -p bluffproof -- toolchain --local
cargo run --locked -p bluffproof -- doctor
```

`toolchain --local` installs elan and `leanprover/lean4:v4.36.0` into `.elan/`, which is
ignored by git. `doctor` should report every line as available and the Rust, TypeScript
and Python suites as found.

## Before you push

```bash
just check            # or: mise run check
just verify-examples  # or: mise run verify-examples
```

`check` runs, in order:

| Step | Command |
|---|---|
| `fmt` | `cargo fmt --check` |
| `lint` | `cargo clippy` over the workspace with warnings as errors, then `tsc` with no emit |
| `doc` | `cargo doc` over the workspace with `RUSTDOCFLAGS="-D warnings"` |
| `release-test` | The release preparation tests and ShellCheck when installed |
| `verify-specs` | [scripts/verify-specs.sh](scripts/verify-specs.sh), which runs `bluffproof verify` on this repository: the five stages over all 36 specs and the Rust, TypeScript and Python suites |

`verify-examples` builds the CLI and runs
[scripts/verify-examples.sh](scripts/verify-examples.sh), which runs
`bluffproof verify --require-suites` in all eleven projects under `examples/`, plus
`bluffproof compile --check` in `examples/bdd-access`, `examples/bdd-rate-limit`,
`examples/go-rate-limit`, `examples/python-lease` and the four `examples/openspec-*` projects,
`bluffproof agents --check` in `examples/bdd-rate-limit`,
`cargo fmt --check` and `cargo clippy` in the Rust examples, `gofmt` and `go vet` in the Go
examples, and `tsc --noEmit` in the
TypeScript example.

CI, in [.github/workflows/ci.yml](.github/workflows/ci.yml), runs `fmt`, `lint` and `doc`,
builds the CLI, runs the repository's own Action against it with `require-suites: "true"`,
and then runs `verify-examples`. The Rust tests run at the same time on five other machines, each
with one part of [scripts/test-part.sh](scripts/test-part.sh): `parity`, `proofs`, `score`, `rules` and `rest`. A new
test file belongs to `rest` until you list it in another part. In a pull request the parts also
record coverage, which the [CRAP check](#complex-code-needs-tests) then reads. On macOS, CI
verifies the Rust example and runs a part of the same tests: a pull request runs `system`, the tests that depend
on the operating system, on an Intel Mac, and `main` runs all of them on ARM. Start the CI workflow by hand on a branch to
run all of them there. When GitHub finds no macOS machine, the Retry workflow starts the job again,
up to three times. Another job runs `just deny`, which needs
[cargo-deny](https://github.com/EmbarkStudios/cargo-deny) and fails on a dependency with a known
vulnerability, a yanked version, or a license or source that [deny.toml](deny.toml) does not
allow. A `v*` tag triggers
[.github/workflows/release.yml](.github/workflows/release.yml), which first requires a
successful CI run on `main` for the tagged commit, then builds four Unix
release archives, uploads them, smoke-tests the uploaded Linux archive through the Action in a
separate job, attests their build provenance, publishes them with `SHA256SUMS`, publishes the crate to crates.io when `CARGO_REGISTRY_TOKEN` is configured,
and moves the floating `v1` tag on stable releases.

## Releasing

1. Run `just release-prep X.Y.Z` on an up-to-date `main`. It writes the version into
   `crates/bluffproof/Cargo.toml`, `Cargo.lock`, `README.md`, `docs/install.md`,
   `docs/guides/github-action.md` and the stamp example in `docs/reference/hooks.md`, and
   moves the `[Unreleased]` notes in [CHANGELOG.md](CHANGELOG.md) under a dated heading.
   The version must be newer than every release in the CHANGELOG. When an edit does not
   find exactly one match, or a file cannot be written, the script stops and leaves every
   file as it was.
2. Write a summary paragraph under the new heading.
3. Run `just check` and `just verify-examples`, then open a `chore(release): X.Y.Z` pull
   request.
4. After it merges, tag `vX.Y.Z` on `main` and push the tag. Check that the
   `CARGO_REGISTRY_TOKEN` secret is set, or the crate is not published. Keep it in the
   `crates-io` environment of the repository settings, with required reviewers and only `v*`
   tags allowed, and not among the repository secrets, which every workflow can read. The job
   that publishes then waits for an approval.

Third-party actions are pinned to a commit SHA with the version in a comment, and elan to
a release and SHA-256 in `crates/bluffproof/src/elan-install.sh`. A test rejects an
unpinned `uses:`.

Pull requests add their user-visible changes under `[Unreleased]` in the CHANGELOG.

## Complex code needs tests

A pull request fails when a function that it adds or edits has a CRAP score above 15. The score
combines the cyclomatic complexity of a function with the share of it that the tests run: a
fully tested function scores its complexity, and an untested one far more. An untested function
passes only up to complexity 3, and above complexity 15 no test helps, so split the function.
Code that you do not touch is not judged, and neither is code in `tests/`.

```bash
just crap               # or: mise run crap
just crap some-branch   # compare with another base than origin/main
```

This runs [scripts/crap.sh](scripts/crap.sh), which makes the same check as CI. It runs all Rust tests, so it needs
the same setup, and coverage only when it can change the result. The tools are not on crates.io
in the version that CI uses, or not part of Rust:

```bash
rustup component add llvm-tools-preview
cargo install --locked cargo-llvm-cov
cargo install --locked --git https://github.com/minikin/cargo-crap --tag v0.12.0 cargo-crap
```

CI measures on Linux. A function that is compiled only on macOS has no coverage there and counts
as untested, so keep such a function at complexity 3 or less and move its decisions into code
that every platform compiles. The threshold is in [.cargo-crap.toml](.cargo-crap.toml).

## Tests

- **CLI unit tests** sit in `#[cfg(test)]` modules next to the code in
  `crates/bluffproof/src/`. Parsers, the forbidden-token scanner, the axiom output parser,
  the evidence extractor and the report renderer each have their own.
- **Docs tests** in [crates/bluffproof/tests/docs.rs](crates/bluffproof/tests/docs.rs)
  check that every `--flag` in `docs/reference/cli.md` appears in `--help`, that every
  `toml` block in `docs/reference/config.md` parses as a config, that `README.md` states the
  spec library totals, that each row of the `specs/README.md` table matches its Lean module's
  theorem and example counts, that relative links in the docs
  resolve, and that each block marked `<!-- output: bluffproof verify --help -->` matches the
  command's real stdout.
- **Agent guide tests** in
  [crates/bluffproof/tests/agent_guide.rs](crates/bluffproof/tests/agent_guide.rs) check the
  commands, messages and addresses in
  [the guide](crates/bluffproof/src/agent_guide.md), and verify its worked example in Rust,
  TypeScript and Python.
- **Spec library suites** in `tests/` compare the Rust, TypeScript and Python implementations
  with the oracle: `lean_oracle_corpus.rs`, `lean_oracle_corpus.test.ts` and
  `test_lean_oracle_corpus.py` for specs 02 to 36, and the three `lean_oracle_token_bucket`
  harnesses for spec 01. Each runs 1,000 generated cases per spec and replays
  [tests/fixtures/shared_wire_rejections.json](tests/fixtures/shared_wire_rejections.json).
- **The PR comment script** in `actions/bluffproof/upsert-comment.mjs` is tested by
  [tests/upsert_comment.test.ts](tests/upsert_comment.test.ts).

When `proptest` finds a counterexample it writes a seed under `tests/proptest-regressions/`.
Commit that file: it replays the case on every later run.

Assert with the oracle on the expected side (`assert_eq!(oracle, implementation)` in Rust,
`expect(implementation).toStrictEqual(oracle)` in vitest), so a failure renders as a
counterexample. [Parity evidence](docs/reference/evidence.md#how-the-report-finds-a-counterexample) has the
rules the report follows.

`pytest` runs the Python tests on every core (`addopts = "-n auto"` in `pyproject.toml`),
with one oracle per worker. Pass `-n 0` to run them in one process, for example under a
debugger. If `pytest` rejects `-n`, the `.venv` predates this setting: install `.[dev]`
again.

## Timing

`scripts/bench.sh` prints the wall and CPU time of `lake build` and `bluffproof verify`
for a clean run and a run with no change, on the repository root and `examples/rust-semver`.
It works on temporary copies, so the checkout's build directories are left alone. By default
it times the proof stages only, which takes a few minutes, most of it the clean build of the
36 specs. `--suites` adds the parity suites and the time of each one, `--example <name>`
picks another example and `--example-only` skips the root.

It prints the load average, because other work on the machine changes the numbers a lot.
Compare two runs made under similar load. CI has no time limits.

## Lean code

Everything under `formal/` passes the five stages or the change does not merge:

- No `sorry`, `admit`, `axiom`, `partial` (outside the one loop in `Main.lean`), `unsafe`,
  `opaque`, `native_decide`, `set_option`, macros or the rest of the
  [forbidden list](docs/reference/stages.md#forbidden-scan).
- Every public theorem has a `#print axioms` line in its module's `*Check.lean`.
- Theorems use only `propext`, `Classical.choice` and `Quot.sound`.

When a suite disagrees with the oracle, read the spec's rules before changing either side.
If the model is wrong, fix the model and its theorems. Never weaken a theorem so that an
implementation passes.

## Finding your way around

| Path | What it is |
|---|---|
| `crates/bluffproof/` | CLI crate where `main.rs` parses arguments, `gherkin.rs` compiles features and OpenSpec capabilities, `agents.rs` manages agent files and hooks, `verify.rs` runs stages and `init`, `lean_audit.rs` audits Lean, `strength.rs` and `verify/strength.rs` compute the strength score with the Lean programs in `lean_audit/strength*.lean`, `report.rs` renders reports, `spec_diff.rs` compares specs with a base commit and `config.rs` reads `.bluffproof.toml` |
| `formal/` | Lean 4 workspace holding `Specs/OracleWire.lean`, 36 spec modules, 36 check modules and `Main.lean`, which Lake builds into `bluffproof-oracle` |
| `specs/` | One Markdown spec per spec library entry, indexed in [specs/README.md](specs/README.md) |
| `src/`, `ts/`, `py/bluffproof_specs/` | Rust, TypeScript and Python implementations of the spec library, and their wire decoders |
| `tests/` | Corpus differential suites, generators, oracle resolvers and shared fixtures |
| `examples/` | Eleven standalone projects that test open-source packages and features against their own specs |
| `action.yml`, `actions/bluffproof/`, `scripts/action/` | The GitHub Action, its comment script and its installer |
| `scripts/test-part.sh` | The parts of the Rust tests that CI runs at the same time |
| `scripts/crap.sh`, `.cargo-crap.toml`, `deny.toml` | The check of complex code without tests, and the rules for dependencies |
| `docs/` | User documentation, indexed in [docs/SUMMARY.md](docs/SUMMARY.md) |

## Pull requests

- One fix, feature or spec per pull request.
- Follow [Conventional Commits](https://www.conventionalcommits.org/en/v1.0.0/) for commit
  subjects and pull request titles. Use `type: description` or `type(scope): description`
  with an imperative description, such as `fix(verify): stop timed-out suites`.
- Use the pull request title as the squash commit subject.
- Say what changes for someone running `bluffproof`, and which stage or suite proves it.

Contributions are licensed under the [MIT license](LICENSE).
