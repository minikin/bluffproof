# Bluffproof

Bluffproof fuzzes your code against an oracle compiled from a Lean 4 model with
kernel-checked theorems, to catch the bugs that AI-written unit tests miss.

<p align="center">
  <a href="https://github.com/minikin/bluffproof/actions/workflows/ci.yml"><img src="docs/assets/badges/ci.svg" alt="CI"></a>
  <a href="specs/README.md"><img src="docs/assets/badges/specs.svg" alt="verified specs"></a>
  <a href="specs/README.md"><img src="docs/assets/badges/theorems.svg" alt="proved theorems"></a>
  <a href="LICENSE"><img src="docs/assets/badges/license.svg" alt="license"></a>
</p>

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/hero-dark.webp">
    <img src="docs/assets/hero-light.webp" alt="Bluffproof on an agent-written semver caret matcher. One terminal shows the agent's own 10 unit tests passing and the next shows bluffproof verify failing Oracle Parity. Below them are the counterexample with its input, expected and actual values, and the Lean rule beside the Rust line that breaks it.">
  </picture>
</p>

A coding agent that writes an implementation and its unit tests from one prompt writes the
same assumptions into both. When the code has a boundary bug, the tests usually skip that
boundary too, and the suite passes. Bluffproof takes the expected value from somewhere
else. A person reviews a short Lean 4 model and its theorems, Lean's kernel checks the
proofs, Lake compiles the model into `bluffproof-oracle`, and your property tests in Rust,
TypeScript, Python or Go compare the implementation with that binary on generated inputs.
There is no runtime library to depend on: the oracle is a process that reads and writes
JSON lines.

## A caught bluff

[examples/rust-semver](examples/rust-semver) checks Cargo's caret matching (`^M.m.p`). Its
`bluff/lib.rs` is what a coding agent writes from "implement `^M.m.p` matching and test
it": the same API without the `semver` crate, and 10 unit tests of its own. In a scratch
copy of the example with that file as `src/lib.rs`, `cargo test --lib` ends with:

```text
test result: ok. 10 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s
```

The same copy under `verify`:

```text
$ bluffproof verify --require-suites
bluffproof verify FAILED: 1/1 specs, 4 theorems, 3 examples (leanprover/lean4:v4.36.0)
Failed stage: Oracle Parity
  Proofs: passed | Corpus: passed | Parity: failed
  [FAIL] Rust (855ms): cargo test --locked --workspace
  Duration: 2.4s

Counterexample (Rust suite)
  Input: CaretQuery { requirement: SemverTriple { major: 0, minor: 0, patch: 3 }, candidate: SemverTriple { major: 0, minor: 0, patch: 4 } }
  Expected: Object {"compatible": Bool(false), "ordering": String("lt")}
  Actual: Object {"compatible": Bool(true), "ordering": String("lt")}
```

`Expected` is the Lean oracle and `Actual` is the bluff. It handles `^0.0.z` like
`^0.y.z`, so `^0.0.3` accepts `0.0.4`, where rule 3 of the spec says `^0.0.z` accepts only
`0.0.z`. The agent's `caret_0_0_3_accepts_itself_and_rejects_a_minor_bump` test tries
`0.0.3`, `0.1.0` and `0.0.2`, and never a later patch. `proptest` shrinks the same bug to
`^0.0.0` against `0.0.1`, the case in the image above.
[A caught bluff](examples/rust-semver/README.md#a-caught-bluff) has the commands, and
[caught-bluff-output.txt](docs/assets/hero/caught-bluff-output.txt) is the whole capture.

## Install

```bash
cargo binstall bluffproof          # pre-built binary from the GitHub release
cargo install --locked bluffproof  # from crates.io, Rust 1.88 or newer
cargo install --locked --git https://github.com/minikin/bluffproof bluffproof
```

Each [release](https://github.com/minikin/bluffproof/releases) carries archives for Linux
and macOS with a `SHA256SUMS` file. On Windows, install and run inside WSL2.
[Install](docs/install.md) has the download commands and what each test runner needs. Lean
is installed per project by `bluffproof toolchain`, from the version that `init` pins in
`formal/lean-toolchain`.

## Quick start

From the directory that holds your `Cargo.toml`, `package.json`, `pyproject.toml` or
`go.mod`:

```bash
bluffproof init --name 01-rate-limit --lang rust   # scaffold formal/, the spec and a starter test
bluffproof toolchain --local                       # Lean from formal/lean-toolchain, into .elan/
bluffproof verify --proof-only                     # check the Lean side alone
```

The general form is `bluffproof init --name <slug> [--lang rust|ts|python|go]`, and
`--lang` defaults to `rust`. `init` never overwrites a file. Its starter model is an
identity function with one `example` and one theorem, so `--proof-only` is green before
any test exists and ends with `Lean proofs passed. Oracle parity skipped.` Replace the
model with your rules and keep that run green. Then point the starter test at your
implementation: start `BLUFFPROOF_ORACLE_BIN` once, send one JSON line per generated case,
and assert with the oracle's reply on the expected side.

```bash
bluffproof verify --require-suites
```

For a brand-new Rust crate with no `Cargo.lock` yet, run `cargo generate-lockfile` once
first because the default Rust command passes `--locked`. That command runs all five
stages. Without a config file, `verify` runs one suite for each manifest it finds in the
project root: `cargo test --locked --workspace`, `./node_modules/.bin/vitest run`,
`go test -v ./...` and `pytest`. Tests that live below the root, or need another command,
go in `.bluffproof.toml`:

```toml
require_suites = true

[suites.web]
command = ["./node_modules/.bin/vitest", "run", "tests/oracle"]
cwd = "web"
```

Any `[suites]` table replaces detection, and `bluffproof verify --suite web` runs only the
named one. [Getting started](docs/getting-started.md) walks through each step,
[Writing a spec](docs/guides/writing-a-spec.md) covers the Lean files and the property
test, and [Configuration file](docs/reference/config.md) lists every field.

## Reading the report

The first line counts spec modules, audited theorems and `example` declarations, and names
the toolchain. The `Proofs | Corpus | Parity` line groups the five stages.

| Field | Stages |
|---|---|
| `Proofs` | Forbidden Scan, Lake Build, Kernel Check, Axiom Audit |
| `Corpus` | Lake Build, where every `example` is checked |
| `Parity` | Oracle Parity, with each suite on its own `[ok]` or `[FAIL]` line |

`verify` stops at the first stage that fails and names it on a `Failed stage:` line. A
failing suite adds a `Counterexample` section with the input, the oracle's value as
`Expected` and your implementation's as `Actual`.

Every suite that runs must start `BLUFFPROOF_ORACLE_BIN` at least once. `verify` points
that variable at a shim that records the call, so a suite of ordinary unit tests that
exits 0 without reaching the oracle fails Oracle Parity. `--require-suites` covers the
other case: a run in which no suite is selected fails, where without the flag it passes on
the Lean stages alone.

| Exit code | Meaning |
|---|---|
| `0` | Success |
| `1` | A stage or suite failed, `--require-suites` found no suite, or a report file could not be written |
| `2` | Invalid arguments, an invalid or unreadable config file, or `lake` not found |

`--format` renders the report as `human`, `json`, `markdown` or `pr-comment`. `--output`
and `--json-output` also write it to files, and `--github-output "$GITHUB_OUTPUT"` appends
`status`, `failed-stage`, `specs`, `theorems` and the other step outputs.
[Command line](docs/reference/cli.md) documents every flag and the JSON fields.

## GitHub Action

Two steps, in a job that grants `pull-requests: write`:

```yaml
      - uses: actions/checkout@v4
      - uses: minikin/bluffproof@v1
```

The Action installs the CLI and the Lean toolchain pinned in `formal/lean-toolchain`,
caches `~/.elan` and `formal/.lake`, and runs `bluffproof verify`. The report goes to the
job summary and, on a pull request, into one comment that later pushes update.

`require-suites` defaults to `"true"` on `@v1`, so a workflow whose suites are missing or
misdetected fails without any `with:` block. The Action does not install your test runner.
`ubuntu-latest` ships `cargo`, so a Rust project needs only these two steps, and a
TypeScript or Python project adds its setup steps before the Bluffproof one.
[GitHub Action](docs/guides/github-action.md) has the whole workflow file, the inputs, the
outputs and recipes.

## What is proven, and what is tested

```text
specs/NN-name.md          formal/Specs/Name.lean          your code
(rules, wire contract) -> (model, theorems, examples)     (any language)
                                    |                           |
                          lake build --wfail                    |
                                    v                           v
                           bluffproof-oracle <--------------> tests/ (property tests)
                           (JSON lines on stdin and stdout)
```

The Lean stages establish that each model's theorems hold under Lean's kernel and the
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`,
`axiom`, `opaque`, `unsafe`, `@[implemented_by]` or `@[extern]` in the path. The paired
`formal/Specs/<Name>Check.lean` lists every theorem for the Axiom Audit.

Your implementation is tested, not proven: Oracle Parity covers the inputs your generators
produce. `formal/Main.lean` and `formal/Specs/OracleWire.lean` carry no theorems, so the
JSON decoding in them is trusted, along with Lean's compiler and runtime and the
`leanchecker` binary. So is the spec: a theorem proves what it states, and a person has to
read the statement to know it states the right thing.
[How it works](docs/explanation/how-it-works.md) describes each stage and what it rejects.

## Examples and the reference corpus

Each example is a standalone project that checks an open-source package against a spec.

| Example | Package under test | Harness |
|---|---|---|
| [examples/rust-semver](examples/rust-semver) | Rust `semver` (`VersionReq`) | `proptest`, 1,000 cases |
| [examples/typescript-lru-cache](examples/typescript-lru-cache) | npm `lru-cache` (`LRUCache`) | `fast-check`, 1,000 cases |
| [examples/python-cidr-acl](examples/python-cidr-acl) | Python `netaddr` (`IPNetwork`) | `hypothesis`, 1,000 cases |

The repository root is the reference corpus of
**36 specs, 316 theorems, and 139 examples**. It covers rate limiters, encoders, clocks,
consensus steps, CRDTs, caches and schedulers. Each spec has Rust, TypeScript and Python
implementations fuzzed against the compiled model, and
[specs/README.md](specs/README.md) indexes them.

## Documentation

- [Install](docs/install.md), [getting started](docs/getting-started.md) and
  [troubleshooting](docs/troubleshooting.md).
- Guides: [writing a spec](docs/guides/writing-a-spec.md),
  [the GitHub Action](docs/guides/github-action.md).
- Reference: [command line](docs/reference/cli.md),
  [configuration file](docs/reference/config.md),
  [wire protocol](docs/reference/wire-protocol.md), [spec corpus](specs/README.md).
- [How it works](docs/explanation/how-it-works.md): the stages and the trusted base.
- [Contributing](CONTRIBUTING.md), and the table of contents in
  [docs/SUMMARY.md](docs/SUMMARY.md).

## License

MIT. See the [LICENSE](LICENSE) file.
