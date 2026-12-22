# Changelog

All notable changes to this project are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added

- `examples/bdd-access` decides which API token a signed-in user may create.
  The input is one scope (`read`, `write`, or `admin`) and a confirmation flag,
  six requests in all. A passing run reports 10 suite-reported comparisons:
  those six plus 4 scenario rows.
- Build provenance attestations for release archives, checked with
  `gh attestation verify`.
- A `lake-cache` input on the GitHub Action. `"false"` builds the proofs from scratch.
- `SECURITY.md`: how to report a verification bypass privately.

### Security

- `bluffproof toolchain` and the GitHub Action no longer run `elan-init.sh` from elan's
  `master` branch. They download elan v4.5.0 and check its SHA-256 before running it.
- The Action and the workflows pin third-party actions to commit SHAs.

### Fixed

- `bluffproof toolchain --local` now downloads the pinned Lean toolchain and returns
  only after `lean --version` and `lake --version` succeed. `bluffproof doctor` ends
  with `Ready.` or one `Not ready:` reason.
- The GitHub Action keeps its caches when verification fails. The proof cache is saved
  before the parity suites run, and caches saved by earlier versions are not reused.

### Changed

- Compiled features whose inputs are only booleans, enums and objects of those, with at
  most 1,000 combinations, compare every combination in the generated Rust, TypeScript
  and Python parity tests. Larger and unbounded schemas still sample 1,000 inputs.
  Oracle Parity requires every cell of a small finite domain, so a repeated input cannot
  cover a missing one. Scenario rows are still required on top of those comparisons.
- Release builds use full LTO and strip symbols, which makes the binary about 28% smaller.

## [0.1.0] - 2026-12-08

First release. Bluffproof checks code against a reference compiled from a Lean 4
model whose rules are proved, by running property-based parity tests in the
project's own test runner.

### Added

- `bluffproof init` scaffolds a Gherkin feature in Cucumber Markdown
  (`specs/<slug>.feature.md`) with `--bdd`, imports one with `--from`, or starts a
  prose spec with a hand-written Lean module. It writes the Lean project, a
  parity test for Rust, TypeScript or Python, and the agent files.
- `bluffproof compile` turns Cucumber Markdown and classic Gherkin features into
  a Lean module with wire types, a strict JSON decoder, one `example` per
  scenario and one theorem stub per `Rule:`, plus the oracle's dispatch and a
  parity test that keeps your `evaluate` adapter. `--check` fails CI when a
  generated file is out of date.
- `bluffproof verify` runs the Forbidden Scan, Spec Discovery, `lake build`, the
  Kernel Check, the Axiom Audit, the scenario corpus and Oracle Parity. For a
  compiled feature, parity requires 1,000 recorded comparisons plus one per
  scenario row, and checks each against the oracle's reply. Reports come as text, JSON, Markdown
  or a pull request comment. A passing run writes a verification stamp.
- `bluffproof toolchain --local` installs the pinned Lean toolchain into
  `.elan/`, and `bluffproof doctor` checks the toolchain, config, oracle and
  suites.
- `bluffproof agents` and `bluffproof hook` install and run rules, a skill and
  lifecycle hooks for Claude Code, Codex and Antigravity. The hooks guard the
  features, generated Lean, oracle entry, hook files and stamp, and send an
  agent back until `verify` passes.
- A GitHub Action that installs the CLI and Lean, runs `verify` and writes the
  job summary. On a failure it posts a pull request comment, and updates that
  comment once a later push passes.
- A deadline for each parity suite. `timeout_seconds` overrides the 600-second
  default. On timeout, Bluffproof stops the runner and reports its captured output.
- An opt-in shared elan cache across worktrees and CI jobs through
  `BLUFFPROOF_ELAN_HOME`.
- Release archives for Linux and macOS on x86_64 and aarch64, with `SHA256SUMS`.

### Changed

- `init` warns before it updates managed sections in existing agent files.
- The workspace root builds the CLI with `cargo build --release --bin bluffproof`.

### Fixed

- The Lean theorem audit accepts satisfiable enum guards and requires a
  kernel-checked proof before it reports a contradiction.

[Unreleased]: https://github.com/minikin/bluffproof/compare/v0.1.0...HEAD
[0.1.0]: https://github.com/minikin/bluffproof/releases/tag/v0.1.0
