# Getting started

This page adds one spec, `01-clamp`, to an existing TypeScript, Python or Rust project and
checks `clamp(value, low, high)` against it. It assumes `bluffproof` is installed. See
[Install](install.md). TypeScript and Python projects do not need a Rust toolchain.

Each part of a spec has its own author and its own check.

| Part | Written by | Checked by |
|---|---|---|
| `specs/01-clamp.md` | You, in prose | A reviewer |
| `formal/Specs/Clamp.lean` | You, in Lean | Lean's kernel, in the first four stages of `verify` |
| `bluffproof-oracle` | Lake, from the Lean model | Trusted, like Lean's compiler and `formal/Main.lean` |
| `tests/` property test | You, in your language | Oracle Parity, the fifth stage |

## 1. Scaffold

From the directory that holds your `package.json`, `pyproject.toml` or `Cargo.toml`:

```bash
bluffproof init --name 01-clamp --lang ts
```

In a TypeScript project at `/home/dev/app`, it prints:

```text
Created for 01-clamp: /home/dev/app/formal/lean-toolchain, /home/dev/app/formal/lakefile.toml, /home/dev/app/formal/Specs/OracleWire.lean, /home/dev/app/formal/Specs.lean, /home/dev/app/formal/Main.lean, /home/dev/app/specs/01-clamp.md, /home/dev/app/formal/Specs/Clamp.lean, /home/dev/app/formal/Specs/ClampCheck.lean, /home/dev/app/tests/01_clamp.oracle.test.ts
Next steps:
  1. Run `bluffproof verify --proof-only` to check the Lean proofs first.
  2. Call your implementation from tests/01_clamp.oracle.test.ts and run `bluffproof verify --require-suites`.
```

`--lang` picks the starter test and defaults to `rust`:

| `--lang` | Starter test | Runner |
|---|---|---|
| `ts` | `tests/01_clamp.oracle.test.ts` | vitest |
| `python` | `tests/test_01_clamp_oracle.py` | pytest |
| `rust` | `tests/01_clamp_oracle.rs` | `cargo test` |

`init` never overwrites a file. When `formal/Specs.lean` or `formal/Main.lean` already
exists, it prints the lines to add under `Next steps`.

## 2. Install Lean

```bash
bluffproof toolchain --local
```

This installs elan and the version pinned in `formal/lean-toolchain` into `.elan/`, where
`verify` finds it without a `PATH` change. Add `.elan/` and `formal/.lake/` to
`.gitignore`.

## 3. Check the scaffold

```bash
bluffproof verify --proof-only
```

```text
bluffproof verify PASSED: 1/1 specs, 1 theorems, 1 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: skipped
  Duration: 2.0s
Lean proofs passed. Oracle parity skipped.
```

The starter model is an identity function with one `example` and one theorem. The next two
steps turn it into a clamp.

## 4. Write the rules

`specs/01-clamp.md` is the part a reviewer reads. Replace its wire contract and rules:

```markdown
## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys.

- `SpecInput`: `{"value": uint, "low": uint, "high": uint}`
- `SpecOutput`: `{"result": uint}`

## Rules

- **Rule 1 (Clamp):** `result` is `min(max(value, low), high)`.
- **Rule 2 (Bounds):** When `low <= high`, `low <= result <= high`.
```

Rule 1 also fixes the answer when `low` is above `high`: `high`. An implementation that
checks the lower bound last disagrees there, and step 8 shows the oracle catching it.

## 5. Model the rules in Lean

In `formal/Specs/Clamp.lean`, add `low` and `high` to `SpecInput`, and replace `evaluate`,
`evalWireJson`, the `example` and the theorem. Keep the imports, the namespace and
`SpecOutput`.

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

| Declaration | Role |
|---|---|
| `SpecInput`, `SpecOutput` | The wire types. `FromJson` and `ToJson` give their JSON form, `DecidableEq` lets `decide` compare them. |
| `evaluate` | Rule 1. Your implementation is compared with this function. |
| `evalWireJson` | The oracle's entry point for this spec. It rejects missing or extra keys and numbers above 2^53 - 1 before `evaluate` runs. |
| `example` | One concrete case, checked when Lake builds. |
| `result_within_bounds` | Rule 2 for every input, proved by `omega`. |

Point `formal/Specs/ClampCheck.lean` at the new theorem, so the Axiom Audit covers it:

```lean
import Specs.Clamp

#print axioms Specs.Clamp.result_within_bounds
```

Run `bluffproof verify --proof-only` again:

```text
bluffproof verify PASSED: 1/1 specs, 1 theorems, 1 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: skipped
  Duration: 1.6s
Lean proofs passed. Oracle parity skipped.
```

A wrong `example` fails Lake Build, and a theorem without its `#print axioms` line fails
spec discovery. [Writing a spec](guides/writing-a-spec.md) covers larger models.

## 6. Write the property test

The starter test still sends `{"value": ...}` alone, which the new model rejects, so
replace it. Every test below does the same four things:

1. Generates inputs, weighted toward 0, small numbers and 9007199254740991.
2. Writes one `{"spec":"01-clamp","input":{...}}` line per input to the process that
   `BLUFFPROOF_ORACLE_BIN` names, and reads one reply line per input.
3. Compares each reply with what your implementation returns for the same input.
4. On a mismatch, fails with lines starting `counterexample input:`, `expected:` and
   `actual:`, or with the runner's own expected and received diff, so the report can show
   the case.

These tests start one oracle process per batch of inputs. The
[TypeScript](guides/typescript.md), [Python](guides/python.md) and [Rust](guides/rust.md)
guides replace that with one process for the whole run.

### TypeScript

```bash
npm install -D vitest fast-check
```

`src/clamp.ts`:

```ts
export function clamp(value: number, low: number, high: number): number {
  return Math.min(Math.max(value, low), high);
}
```

`tests/01_clamp.oracle.test.ts`:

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

`expect(actual).toEqual(reply)` puts the oracle's value on vitest's expected side.

### Python

```bash
uv add --dev pytest hypothesis
# or: python3 -m venv .venv && .venv/bin/pip install pytest hypothesis
```

`verify` detects the suite from `pyproject.toml` at the project root. Add this to it so
pytest can import from `src/`:

```toml
[tool.pytest.ini_options]
pythonpath = ["src"]
```

`src/clamp.py`:

```python
def clamp(value: int, low: int, high: int) -> int:
    return min(max(value, low), high)
```

`tests/test_01_clamp_oracle.py`:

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

`_mismatch` is the same helper the starter test uses.

### Rust

```bash
cargo add --dev proptest serde_json
```

`cargo add` writes `Cargo.lock`. Without one, run `cargo generate-lockfile` once, because
the default suite command passes `--locked`.

`src/lib.rs`, in a crate named `app`:

```rust
pub fn clamp(value: u64, low: u64, high: u64) -> u64 {
    value.max(low).min(high)
}
```

`tests/01_clamp_oracle.rs`:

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

## 7. Run everything

```bash
bluffproof verify --require-suites
```

In the TypeScript project:

```text
bluffproof verify PASSED: 1/1 specs, 1 theorems, 1 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: passed
  [ok] TypeScript (2.1s): ./node_modules/.bin/vitest run
  Duration: 3.3s
```

The suite line names the command `verify` ran: `./node_modules/.bin/vitest run` for
`package.json`, `pytest` for `pyproject.toml` and `cargo test --locked --workspace` for
`Cargo.toml`, each in the project root. Tests elsewhere need a
[`.bluffproof.toml`](reference/config.md). `--require-suites` fails the run when no suite
is found.

## 8. Break it on purpose

Swap the order of the two bounds checks in your implementation:

| Language | Wrong line |
|---|---|
| TypeScript | `return Math.max(Math.min(value, high), low);` |
| Python | `return max(min(value, high), low)` |
| Rust | `value.min(high).max(low)` |

It agrees with the model whenever `low <= high`, so a unit test written with ordinary
bounds passes. The property test generates `low` above `high` within a few runs. In the
Rust project:

```text
bluffproof verify FAILED: 1/1 specs, 1 theorems, 1 examples (leanprover/lean4:v4.36.0)
Failed stage: Oracle Parity
  Proofs: passed | Corpus: passed | Parity: failed
  [FAIL] Rust (3.1s): cargo test --locked --workspace
  Duration: 11.0s

Counterexample (Rust suite)
  Input: {"high":0,"low":8,"value":0}
  Expected: {"result":0}
  Actual: {"result":8}
```

`Expected` is the oracle's reply and `Actual` is your implementation's. The suite log
follows the counterexample in the full output. Each language guide shows its own failure
output.

## 9. Ask the oracle directly

A full `verify` run builds the oracle. It is an ordinary executable that reads JSON lines,
which helps when a generated input is rejected and you want to see why:

```bash
printf '%s\n' \
  '{"spec":"clamp","input":{"value":15,"low":2,"high":10}}' \
  '{"spec":"01-clamp","input":{"value":1,"low":2,"high":10}}' \
  '{"spec":"clamp","input":{"value":1,"low":2}}' \
  '{"spec":"clamp","input":{"value":1.5,"low":2,"high":10}}' \
  | ./formal/.lake/build/bin/bluffproof-oracle
```

```text
{"result":10}
{"result":2}
{"error":"payload: missing required field 'high'"}
{"error":"non-canonical integer number token containing '.'"}
```

`formal/Main.lean` accepts both `clamp` and `01-clamp` as the slug.
[Wire protocol](reference/wire-protocol.md) lists every rejection.

## Reading the report

The first line counts spec modules, audited theorems and `example` declarations, and names
the toolchain. The second line groups the five stages.

| Field | Stages |
|---|---|
| `Proofs` | Forbidden Scan, Lake Build, Kernel Check, Axiom Audit |
| `Corpus` | Lake Build, where every `example` is checked |
| `Parity` | Oracle Parity runs each suite, with its duration and command on its own `[ok]` or `[FAIL]` line |

A failing run adds a `Failed stage:` line and, for a suite failure, a `Counterexample`
section with the input, the oracle's value and your implementation's value. The exit code
is 0 on success, 1 when a stage fails, and 2 for a usage, config or toolchain problem.

## Run an example

Each directory under [examples/](../examples) is a standalone project that checks an
open-source package against its own Lean spec, with a persistent oracle client and
generators shaped around the spec's edge cases:

| Example | Package under test | Harness |
|---|---|---|
| [typescript-lru-cache](../examples/typescript-lru-cache) | npm `lru-cache` (`LRUCache`) | `fast-check`, 1,000 cases |
| [python-cidr-acl](../examples/python-cidr-acl) | Python `netaddr` (`IPNetwork`) | `hypothesis`, 1,000 cases |
| [rust-semver](../examples/rust-semver) | Rust `semver` (`VersionReq`) | `proptest`, 1,000 cases |

From a checkout of this repository, after `bluffproof toolchain --local` at its root:

```bash
cd examples/rust-semver
bluffproof verify --require-suites
```

`verify` finds the checkout's `.elan/` from inside the example, so the toolchain is not
installed twice. The TypeScript and Python examples need `npm ci` or a `.venv/` in their
own directories first.

`examples/rust-semver/bluff/lib.rs` is a plausible agent-written replacement for the
example's implementation. Its own 10 unit tests pass, and the oracle catches its `^0.0.z`
bug. [A caught bluff](../examples/rust-semver/README.md#a-caught-bluff) shows how to run
both against it.

## Next

- The [TypeScript](guides/typescript.md), [Python](guides/python.md) and
  [Rust](guides/rust.md) guides keep one oracle process open for 1,000 cases and cover
  monorepos and CI.
- [Writing a spec](guides/writing-a-spec.md) covers larger Lean models.
- [GitHub Action](guides/github-action.md) runs the same check on every pull request.
- [How it works](explanation/how-it-works.md) explains what each stage proves and what it
  does not.
