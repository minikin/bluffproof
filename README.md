# Bluffproof

Bluffproof fuzzes your code against an oracle compiled from a Lean 4 model with
kernel-checked theorems, to catch the bugs that AI-written unit tests miss.

<p align="center">
  <a href="https://github.com/minikin/bluffproof/actions/workflows/ci.yml"><img src="docs/assets/badges/ci.svg" alt="CI"></a>
  <a href="https://crates.io/crates/bluffproof"><img src="docs/assets/badges/crates.svg" alt="crates.io"></a>
  <a href="#quick-start"><img src="docs/assets/badges/languages.svg" alt="languages"></a>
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
proofs, Lake compiles the model into `bluffproof-oracle`, and your property tests in
TypeScript, Python or Rust compare the implementation with that binary on generated inputs.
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
  [FAIL] Rust (901ms): cargo test --locked --workspace
  Duration: 7.3s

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

A TypeScript or Python project does not need Rust. Each
[release](https://github.com/minikin/bluffproof/releases) carries archives for Linux and
macOS with a `SHA256SUMS` file, and [Install](docs/install.md#the-cli) has the `curl`
commands that fetch, check and unpack one. On Windows, install and run inside WSL2. Lean is
installed per project by `bluffproof toolchain`, from the version that `init` pins in
`formal/lean-toolchain`.

## Quick start

A spec lives in your repository beside the code it checks. You write the rules in
`specs/01-clamp.md` and model them in `formal/Specs/Clamp.lean`. `bluffproof verify`
checks the Lean proofs, compiles the model into `bluffproof-oracle` and runs your usual
test command with `BLUFFPROOF_ORACLE_BIN` set. Your property test generates inputs, sends
each one to the oracle as a JSON line and asserts that your code returns the same reply.
The example below specifies `clamp(value, low, high)`.

From the directory that holds your `package.json`, `pyproject.toml` or `Cargo.toml`:

```bash
bluffproof init --name 01-clamp --lang ts   # or --lang python, or --lang rust
bluffproof toolchain --local                # Lean from formal/lean-toolchain, into .elan/
bluffproof verify --proof-only              # check the Lean side alone
```

`init` never overwrites a file. It creates the spec document, the Lean project and a
starter test for the language you picked:

```text
specs/01-clamp.md               rules and wire contract, for people to review
formal/Specs/Clamp.lean         the model, its examples and theorems
formal/Specs/ClampCheck.lean    one #print axioms line per theorem
formal/Main.lean                reads JSON lines and routes "01-clamp" to Clamp.evalWireJson
formal/lakefile.toml            plus lean-toolchain, Specs.lean and Specs/OracleWire.lean
tests/01_clamp.oracle.test.ts   with --lang ts
tests/test_01_clamp_oracle.py   with --lang python
tests/01_clamp_oracle.rs        with --lang rust
```

The starter model is an identity function, so the first `--proof-only` run passes. Turn
it into a clamp in `formal/Specs/Clamp.lean`: add `low` and `high` to `SpecInput`, and
replace `evaluate`, `evalWireJson`, the `example` and the theorem. `SpecOutput` stays as
scaffolded.

```lean
structure SpecInput where
  value : Nat
  low : Nat
  high : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def evaluate (input : SpecInput) : SpecOutput :=
  { result := min (max input.value input.low) input.high }

def evalWireJson (j : Json) : Except String Json := do
  OracleWire.checkExactKeys "payload" ["value", "low", "high"] j
  let input ← Lean.fromJson? (α := SpecInput) j
  OracleWire.checkSafeNat "payload.value" input.value
  OracleWire.checkSafeNat "payload.low" input.low
  OracleWire.checkSafeNat "payload.high" input.high
  pure (Lean.toJson (evaluate input))

example : evaluate { value := 15, low := 2, high := 10 } = { result := 10 } := by
  decide

theorem result_within_bounds (x : SpecInput) (h : x.low ≤ x.high) :
    x.low ≤ (evaluate x).result ∧ (evaluate x).result ≤ x.high := by
  simp only [evaluate]
  omega
```

`evalWireJson` is what the oracle runs for each `{"spec":"01-clamp","input":{...}}` line.
It rejects missing or extra keys and numbers above 2^53 - 1 before `evaluate` sees the
input. Point the last line of `formal/Specs/ClampCheck.lean` at the new theorem, so the
Axiom Audit checks it:

```lean
#print axioms Specs.Clamp.result_within_bounds
```

`bluffproof verify --proof-only` passes again with 1 theorem and 1 example. Now write the
implementation and the property test in your language.

### TypeScript

vitest runs the test and fast-check generates the inputs:

```bash
npm install -D vitest fast-check
```

The implementation, in `src/clamp.ts`:

```ts
export function clamp(value: number, low: number, high: number): number {
  return Math.min(Math.max(value, low), high);
}
```

Replace the starter `tests/01_clamp.oracle.test.ts`. Each fast-check run sends a batch of
up to 100 inputs to one oracle process through `spawnSync` and compares every reply:

```ts
import { spawnSync } from "node:child_process";
import fc from "fast-check";
import { expect, test } from "vitest";
import { clamp } from "../src/clamp";

type ClampInput = { value: number; low: number; high: number };

const uint = fc.oneof(fc.nat(20), fc.constant(Number.MAX_SAFE_INTEGER), fc.maxSafeNat());
const clampInput = fc.record({ value: uint, low: uint, high: uint });

function askOracle(bin: string, inputs: ClampInput[]): unknown[] {
  const requests = inputs.map((input) => JSON.stringify({ spec: "01-clamp", input }) + "\n");
  const oracle = spawnSync(bin, [], { input: requests.join(""), encoding: "utf8" });
  expect(oracle.status, oracle.error?.message ?? oracle.stderr).toBe(0);
  return oracle.stdout.trim().split("\n").map((line) => JSON.parse(line));
}

test.skipIf(!process.env.BLUFFPROOF_ORACLE_BIN)("clamp matches the Lean oracle", () => {
  const bin = process.env.BLUFFPROOF_ORACLE_BIN!;
  fc.assert(
    fc.property(fc.array(clampInput, { minLength: 1, maxLength: 100 }), (inputs) => {
      const replies = askOracle(bin, inputs);
      expect(replies).toHaveLength(inputs.length);
      inputs.forEach((input, i) => {
        const actual = { result: clamp(input.value, input.low, input.high) };
        // The trailing newline keeps vitest's "expected ... to deeply equal" text off the input.
        expect(actual, `counterexample input: ${JSON.stringify(input)}\n`).toEqual(replies[i]);
      });
    }),
    {
      numRuns: 100,
      // fast-check's own failure summary would add its seed and shrink count to the report
      // as extra Input lines, so rethrow the shrunk case's assertion instead.
      reporter: (run) => {
        if (run.failed) throw run.errorInstance ?? new Error(fc.defaultReportMessage(run));
      },
    },
  );
});
```

```bash
bluffproof verify --require-suites
```

```text
bluffproof verify PASSED: 1/1 specs, 1 theorems, 1 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: passed
  [ok] TypeScript (2.1s): ./node_modules/.bin/vitest run
  Duration: 3.3s
```

`verify` found `package.json` at the project root and ran `./node_modules/.bin/vitest run`.
The [TypeScript guide](docs/guides/typescript.md) keeps one oracle process open for 1,000
runs, covers pnpm and tests in a `web/` folder, and shows the CI steps.

### Python

pytest runs the test and Hypothesis generates the inputs. With uv, or with pip in a
virtual environment:

```bash
uv add --dev pytest hypothesis
# or: python3 -m venv .venv && .venv/bin/pip install pytest hypothesis
```

`verify` detects the suite from `pyproject.toml` at the project root, so a pip project
needs one too. Let pytest import from `src/` by adding this to it:

```toml
[tool.pytest.ini_options]
pythonpath = ["src"]
```

The implementation, in `src/clamp.py`:

```python
def clamp(value: int, low: int, high: int) -> int:
    return min(max(value, low), high)
```

Replace the starter `tests/test_01_clamp_oracle.py`. Each Hypothesis example is a list of
up to 100 inputs, sent to one oracle process through `subprocess.run`:

```python
import json
import os
import subprocess

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from clamp import clamp

MAX_SAFE = 9_007_199_254_740_991
ORACLE_BIN = os.environ.get("BLUFFPROOF_ORACLE_BIN")

uint = st.one_of(st.integers(0, 20), st.just(MAX_SAFE), st.integers(0, MAX_SAFE))
clamp_input = st.fixed_dictionaries({"value": uint, "low": uint, "high": uint})


def ask_oracle(inputs):
    requests = "".join(json.dumps({"spec": "01-clamp", "input": item}) + "\n" for item in inputs)
    oracle = subprocess.run([ORACLE_BIN], input=requests, capture_output=True, text=True, check=True)
    return [json.loads(line) for line in oracle.stdout.splitlines()]


def _mismatch(value, expected, actual):
    return f"counterexample input: {value}\nexpected: {expected}\nactual: {actual}"


@pytest.mark.skipif(not ORACLE_BIN, reason="run bluffproof verify to supply the Lean oracle")
@settings(max_examples=100, deadline=None)
@given(st.lists(clamp_input, min_size=1, max_size=100))
def test_clamp_matches_lean_oracle(inputs):
    replies = ask_oracle(inputs)
    assert len(replies) == len(inputs)
    for item, expected in zip(inputs, replies):
        actual = {"result": clamp(item["value"], item["low"], item["high"])}
        assert expected == actual, _mismatch(item, expected, actual)
        assert type(actual["result"]) is int, _mismatch(item, expected, actual)
```

`_mismatch` formats `counterexample input:`, `expected:` and `actual:` so pytest's failure output turns into a clean report block, and `type(...) is int` rejects `bool` and `float` values that Python's `==` would equate with integers.

```bash
bluffproof verify --require-suites
```

```text
bluffproof verify PASSED: 1/1 specs, 1 theorems, 1 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: passed
  [ok] Python (2.2s): pytest
  Duration: 3.4s
```

`verify` puts `.venv/bin` from the project root on `PATH`, so it finds the `pytest` that
uv or pip installed there without activating anything. The
[Python guide](docs/guides/python.md) keeps one oracle process open for a whole session,
covers `uv run pytest` and a virtual environment below the root, and shows the CI steps.

### Rust

proptest generates the inputs and `serde_json` encodes the requests:

```bash
cargo add --dev proptest serde_json
```

`cargo add` writes `Cargo.lock`. A crate that has no lockfile yet needs
`cargo generate-lockfile` once, because `verify` runs `cargo test --locked --workspace`.

The implementation, in `src/lib.rs` of a crate named `app`:

```rust
pub fn clamp(value: u64, low: u64, high: u64) -> u64 {
    value.max(low).min(high)
}
```

Replace the starter `tests/01_clamp_oracle.rs`. Each proptest case sends a batch of up to
99 inputs to one oracle process:

```rust
use std::ffi::OsStr;
use std::io::Write;
use std::process::{Command, Stdio};

use app::clamp;
use proptest::prelude::*;
use serde_json::{Value, json};

const MAX_SAFE: u64 = 9_007_199_254_740_991;

type ClampInput = (u64, u64, u64);

fn uint() -> impl Strategy<Value = u64> {
    prop_oneof![0..=20u64, Just(MAX_SAFE), 0..=MAX_SAFE]
}

fn wire(&(value, low, high): &ClampInput) -> Value {
    json!({"value": value, "low": low, "high": high})
}

fn ask_oracle(bin: &OsStr, inputs: &[ClampInput]) -> Vec<Value> {
    let mut oracle = Command::new(bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("start Lean oracle");
    let mut stdin = oracle.stdin.take().expect("oracle stdin");
    for input in inputs {
        let request = json!({"spec": "01-clamp", "input": wire(input)});
        writeln!(stdin, "{request}").expect("write oracle request");
    }
    drop(stdin);
    let output = oracle.wait_with_output().expect("read oracle replies");
    assert!(output.status.success());
    let stdout = String::from_utf8(output.stdout).expect("UTF-8 replies");
    stdout
        .lines()
        .map(|line| serde_json::from_str(line).expect("JSON reply"))
        .collect()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(100))]

    #[test]
    fn clamp_matches_lean_oracle(inputs in prop::collection::vec((uint(), uint(), uint()), 1..100)) {
        let Some(bin) = std::env::var_os("BLUFFPROOF_ORACLE_BIN") else {
            return Ok(());
        };
        let replies = ask_oracle(&bin, &inputs);
        prop_assert_eq!(replies.len(), inputs.len());
        for (input, expected) in inputs.iter().zip(&replies) {
            let (value, low, high) = *input;
            let actual = json!({"result": clamp(value, low, high)});
            // The trailing newline keeps proptest's " at file:line" suffix off the actual value.
            prop_assert!(
                expected == &actual,
                "counterexample input: {}\nexpected: {expected}\nactual: {actual}\n",
                wire(input)
            );
        }
    }
}
```

```bash
bluffproof verify --require-suites
```

```text
bluffproof verify PASSED: 1/1 specs, 1 theorems, 1 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: passed
  [ok] Rust (2.4s): cargo test --locked --workspace
  Duration: 3.7s
```

The [Rust guide](docs/guides/rust.md) keeps one oracle process open across 1,000 cases and
covers workspaces.

### When the implementation is wrong

`max(min(value, high), low)` reads like a clamp and agrees with the model whenever
`low <= high`. With that line in `src/clamp.py`, the Python suite fails on a case where
`low` is above `high`:

```text
bluffproof verify FAILED: 1/1 specs, 1 theorems, 1 examples (leanprover/lean4:v4.36.0)
Failed stage: Oracle Parity
  Proofs: passed | Corpus: passed | Parity: failed
  [FAIL] Python (1.3s): pytest
  Duration: 2.5s

Counterexample (Python suite)
  Input: {'value': 9007199254740991, 'low': 9007199254740991, 'high': 0}
  Expected: {'result': 0}
  Actual: {'result': 9007199254740991}
```

The report takes `Input` from the `counterexample input:` line of the failure message.
`Expected` and `Actual` come from the `expected:` and `actual:` lines in the Python and
Rust tests, and from vitest's own diff in the TypeScript one. A suite that exits 0
without receiving a non-error reply from `BLUFFPROOF_ORACLE_BIN` fails as well, which catches
ordinary unit tests, wire-rejection-only runs and tests that skipped themselves.

Without a config file, `verify` runs one suite for each manifest at the project root:
`./node_modules/.bin/vitest run`, `pytest` and `cargo test --locked --workspace`. Tests in
subfolders, or another command, need a `.bluffproof.toml`:

```toml
require_suites = true

[suites.web]
command = ["pnpm", "exec", "vitest", "run"]
cwd = "web"

[suites.api]
command = ["uv", "run", "pytest"]
cwd = "api"
```

[Getting started](docs/getting-started.md) walks through each step with its output,
[Writing a spec](docs/guides/writing-a-spec.md) covers the Lean files in depth, and
[Configuration file](docs/reference/config.md) lists every field.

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

Every suite that runs must receive at least one non-error reply from
`BLUFFPROOF_ORACLE_BIN`. `verify` points that variable at a shim that records calls and
replies, so ordinary unit tests or error-only runs that exit 0 fail Oracle Parity.
`--require-suites` covers the other case: a run in which no suite is selected fails,
where without the flag it passes on the Lean stages alone.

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

Two steps run verification on every push and pull request:

```yaml
      - uses: actions/checkout@v4
      - uses: minikin/bluffproof@v1
```

The Action installs the CLI and the Lean toolchain pinned in `formal/lean-toolchain`,
caches `~/.elan` and `formal/.lake`, and runs `bluffproof verify`. Every verification run
writes its report to the job summary. On pull requests, `comment` defaults to `on-failure`:
clean passes stay quiet, failures post a sticky comment (including setup failures before
`verify` produces a report), and a later passing push updates that existing comment to
passed. Grant `pull-requests: write` on pull request jobs so failure comments can be
posted.

`require-suites` defaults to `"true"` on `@v1`, so a workflow whose suites are missing or
misdetected fails without any `with:` block. The Action does not install your test runner.
`ubuntu-latest` ships `cargo`, so a Rust project needs only these two steps, and a
TypeScript or Python project adds its setup steps before the Bluffproof one.
[GitHub Action](docs/guides/github-action.md) has the whole workflow file, the inputs, the
outputs and recipes.

## What is proven, and what is tested

<p align="center"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/architecture-dark.webp"><img src="docs/assets/architecture-light.webp" alt="Architecture of Bluffproof: human-reviewed Markdown specs and Lean 4 models pass four kernel-checked proof gates to compile bluffproof-oracle, which communicates via newline-delimited JSON and the BLUFFPROOF_ORACLE_BIN shim with differential property tests in Rust, TypeScript and Python, leaving the trust boundary explicit."></picture></p>

The Lean stages establish that each model's theorems hold under Lean's kernel and the
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`,
`axiom`, `opaque`, `unsafe`, `@[implemented_by]` or `@[extern]` in the path. The paired
`formal/Specs/<Name>Check.lean` lists every theorem for the Axiom Audit.

Your implementation is tested, not proven: Oracle Parity covers the inputs your generators
produce, checked by the assertions in your test suite. `formal/Main.lean` and
`formal/Specs/OracleWire.lean` carry no theorems, so the JSON decoding in them is trusted,
along with Lean's compiler and runtime and the `leanchecker` binary. So is the spec: a
theorem proves what it states, and a person has to read the statement to know it states
the right thing.
[How it works](docs/explanation/how-it-works.md) describes each stage and what it rejects.

## Examples and the reference corpus

Each example is a standalone project that checks a published open-source package against
its own spec. Start a real spec from the one in your language. Each keeps one oracle
process open, shapes its generators around the spec's edge cases, and checks that the
oracle and the implementation both reject invalid input.

| Example | Package under test | Spec | Harness |
|---|---|---|---|
| [examples/typescript-lru-cache](examples/typescript-lru-cache) | npm `lru-cache` (`LRUCache`) | Bounded LRU eviction over `set`, `get`, `peek` and `delete` | `fast-check` and vitest, 1,000 cases |
| [examples/python-cidr-acl](examples/python-cidr-acl) | Python `netaddr` (`IPNetwork`) | IPv4 CIDR allow and deny rules | `hypothesis` and pytest, 1,000 cases |
| [examples/rust-semver](examples/rust-semver) | Rust `semver` (`VersionReq`) | Cargo caret matching, `^M.m.p` | `proptest`, 1,000 cases |

The repository root is Bluffproof's own test corpus and a library of specs to copy. It
holds **36 specs, 316 theorems and 139 examples** (`example` declarations) for rate
limiters, encoders, clocks, consensus steps, CRDTs, caches and schedulers, and every spec
has Rust, TypeScript and Python implementations fuzzed against its compiled model. CI runs
all of it on every change. None of these specs ship inside the `bluffproof` binary:
`verify` checks only the specs under your project's own `formal/`.
[specs/README.md](specs/README.md) indexes them.

## Documentation

- [Install](docs/install.md), [getting started](docs/getting-started.md) and
  [troubleshooting](docs/troubleshooting.md).
- Language guides: [TypeScript](docs/guides/typescript.md),
  [Python](docs/guides/python.md) and [Rust](docs/guides/rust.md).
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
