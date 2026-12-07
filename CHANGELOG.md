# Changelog

All notable changes to this project are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

- Accept satisfiable enum guards in the Lean theorem audit. Only a verified
  proof can establish a contradiction.
- Stop a parity suite that exceeds its configured deadline and report its output.
- Share the elan cache across worktrees and CI jobs with `BLUFFPROOF_ELAN_HOME`.
- Warn before `init` updates managed sections in existing agent files.
- Build the CLI from the workspace root with `cargo build --release --bin bluffproof`.

## [0.1.0] - 2026-12-04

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
- Release archives for Linux and macOS on x86_64 and aarch64, with `SHA256SUMS`.

[Unreleased]: https://github.com/minikin/bluffproof/compare/v0.1.0...HEAD
[0.1.0]: https://github.com/minikin/bluffproof/releases/tag/v0.1.0
