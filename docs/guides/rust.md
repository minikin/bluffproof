# Test Rust code against a hand-written spec

For a Gherkin feature, `bluffproof compile` generates the test and you need none of this: see
[Write a spec](writing-a-spec.md#4-connect-your-code).

This guide checks a Rust function against a Lean spec with `cargo test` and `proptest`. It
uses the `01-clamp` spec from
[Hand-written specs](handwritten-specs.md): `clamp(value, low,
high)` modelled in `formal/Specs/Clamp.lean`, implemented in a library crate named `app`.

## Set up

From the directory that holds `Cargo.toml`:

```bash
bluffproof init --name 01-clamp --lang rust
bluffproof toolchain --local
cargo add --dev proptest serde_json
```

`verify` runs `cargo test --locked --workspace`, and `--locked` refuses to create a missing
`Cargo.lock`. `cargo add` writes one. A crate that has never resolved its dependencies needs
`cargo generate-lockfile` once. When your own suite command starts `cargo` without `--locked`, `verify`
writes a missing `Cargo.lock` before it starts.

`init` writes `tests/01_clamp_oracle.rs`, a starter test that pipes 100 fixed values, 0 to
98 and `9007199254740991`, through one oracle process. A file name that starts with a digit is a valid test target.
Add `.elan/` and `formal/.lake/` to `.gitignore`.

| Path | Holds |
|---|---|
| `src/lib.rs` | `pub fn clamp(value: u64, low: u64, high: u64) -> u64` |
| `specs/01-clamp.md` | The rules and the wire contract |
| `formal/Specs/Clamp.lean` | The Lean model, its `example` checks and theorems |
| `tests/01_clamp_oracle.rs` | The oracle client and the property test |

The implementation, in `src/lib.rs`:

```rust
pub fn clamp(value: u64, low: u64, high: u64) -> u64 {
    value.max(low).min(high)
}
```

## How the test talks to the oracle

`bluffproof verify` sets `BLUFFPROOF_ORACLE_BIN` before it runs `cargo test`. The variable
points at a shim that records each request and reply and runs
`formal/.lake/build/bin/bluffproof-oracle`. The oracle reads one request per line on stdin
and writes one reply per line on stdout:

```text
{"spec":"01-clamp","input":{"value":15,"low":2,"high":10}}   ->   {"result":10}
{"spec":"01-clamp","input":{"value":1,"low":2}}              ->   {"error":"payload: missing required field 'high'"}
```

Numbers must be unsigned integers up to 9007199254740991, so a `u64` field needs a
generator capped at that value. The [wire protocol](../reference/wire-protocol.md) has
every rule.

`verify` also sets `BLUFFPROOF_PARITY_REPORT`. The test appends one line per comparison to that
file, with the output of your implementation as `actual`:

```json
{"spec":"01-clamp","input":{"value":15,"low":2,"high":10},"actual":{"result":10}}
```

After the suite ends, `verify` asks the oracle for each reported input again and compares the
answers itself. It needs at least 100 distinct inputs for each hand-written spec.

## A persistent oracle client

Starting the oracle costs more than answering a request, so a test that runs 1,000 cases
should keep one process open. Cargo runs the tests in one binary on parallel threads, so the
client sits behind a `Mutex` that keeps each request next to its reply.

Replace `tests/01_clamp_oracle.rs`:

```rust
use std::fs::OpenOptions;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::{Mutex, MutexGuard, OnceLock, PoisonError};

use app::clamp;
use proptest::prelude::*;
use serde_json::{Value, json};

const MAX_SAFE: u64 = 9_007_199_254_740_991;

struct Oracle {
    _child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl Oracle {
    fn start() -> Self {
        let bin = std::env::var_os("BLUFFPROOF_ORACLE_BIN").unwrap_or_else(|| {
            concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/formal/.lake/build/bin/bluffproof-oracle"
            )
            .into()
        });
        let mut child = Command::new(bin)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("start Lean oracle");
        let stdin = child.stdin.take().expect("oracle stdin");
        let stdout = BufReader::new(child.stdout.take().expect("oracle stdout"));
        Self {
            _child: child,
            stdin,
            stdout,
        }
    }

    fn ask(&mut self, spec: &str, input: &Value) -> Value {
        writeln!(self.stdin, "{}", json!({"spec": spec, "input": input})).expect("write request");
        let mut line = String::new();
        self.stdout.read_line(&mut line).expect("read reply");
        assert!(!line.is_empty(), "oracle closed its stdout");
        serde_json::from_str(&line).expect("JSON reply")
    }
}

fn oracle() -> MutexGuard<'static, Oracle> {
    static ORACLE: OnceLock<Mutex<Oracle>> = OnceLock::new();
    ORACLE
        .get_or_init(|| Mutex::new(Oracle::start()))
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
}

fn record(spec: &str, input: &Value, actual: &Value) {
    let Some(path) = std::env::var_os("BLUFFPROOF_PARITY_REPORT") else {
        return;
    };
    let row = format!("{}\n", json!({"spec": spec, "input": input, "actual": actual}));
    OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .and_then(|mut report| report.write_all(row.as_bytes()))
        .expect("write parity report");
}

fn uint() -> impl Strategy<Value = u64> {
    prop_oneof![0..=20u64, Just(MAX_SAFE), 0..=MAX_SAFE]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1000))]

    #[test]
    fn clamp_matches_lean_oracle(value in uint(), low in uint(), high in uint()) {
        let input = json!({"value": value, "low": low, "high": high});
        let expected = oracle().ask("01-clamp", &input);
        let actual = json!({"result": clamp(value, low, high)});
        record("01-clamp", &input, &actual);
        prop_assert!(
            expected == actual,
            "counterexample input: {input}\nexpected: {expected}\nactual: {actual}\n"
        );
    }
}

#[test]
fn oracle_rejects_input_outside_the_wire_contract() {
    let missing = oracle().ask("01-clamp", &json!({"value": 1, "low": 2}));
    assert_eq!(missing["error"], "payload: missing required field 'high'");
    let negative = oracle().ask("01-clamp", &json!({"value": -1, "low": 0, "high": 5}));
    assert_eq!(
        negative["error"],
        "negative or '-0' integer token is not allowed"
    );
}
```

`ChildStdin` is unbuffered, so each `writeln!` reaches the oracle without a flush. `record`
writes each line in one call, so lines from parallel tests do not mix. Without
`BLUFFPROOF_ORACLE_BIN`, the client falls back to the Lake build output beside
`Cargo.toml`, so `cargo test` works on its own once a `bluffproof verify` run has built the
oracle. `bluffproof verify --proof-only` builds it too, without running the suites.

Three choices in this test decide what the report can show:

- The `prop_assert!` message is three lines starting with `counterexample input:`,
  `expected:` and `actual:`. The report shows them as `Input`, `Expected` and `Actual`.
  The trailing `\n` keeps proptest's ` at tests/01_clamp_oracle.rs:<line>` suffix on a line
  of its own, out of the `actual` value.
- `prop_assert!` returns an error instead of panicking, so proptest shrinks quietly and the
  log holds one failure message, for the shrunk case. An `assert_eq!(expected, actual)`
  with the oracle on the left also works, as in
  [oracle_parity.rs](../../examples/rust-semver/tests/oracle_parity.rs), but every
  shrinking step prints a panic, and the report shows the first one rather than the
  smallest.
- `uint` mixes small numbers, `MAX_SAFE` and the full safe range, so equal bounds, zero and
  the largest wire value come up often, where uniform draws over 2^53 values would almost
  never produce them.

When a spec's input has structure, derive `serde::Serialize` on your input type and build
it with `prop_compose!` or `prop_oneof!`, as `query_strategy` in `oracle_parity.rs` does
for version pairs near each other.

## Run it

```bash
bluffproof verify --require-suites
```

The output, shortened:

```text
bluffproof verify PASSED: 1/1 specs, 1 theorems, 1 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: passed
  [ok] Rust (1.1s, 1000 suite-reported comparisons matched oracle): cargo test --locked --workspace
  Duration: 2.5s
```

With `clamp` written as `value.min(high).max(low)`, which differs from the model only when
`low` is above `high`, the same command fails with the shrunk case:

```text
bluffproof verify FAILED: 1/1 specs, 1 theorems, 1 examples (leanprover/lean4:v4.36.0)
Failed stage: Oracle Parity
  Proofs: passed | Corpus: passed | Parity: failed
  [FAIL] Rust (627ms): cargo test --locked --workspace
  Duration: 1.9s

Counterexample (Rust suite)
  Input: {"high":0,"low":9007199254740991,"value":0}
  Expected: {"result":0}
  Actual: {"result":9007199254740991}
```

proptest writes the failing seed to `tests/01_clamp_oracle.proptest-regressions` and
replays it first on every later run. Commit that file.

## Workspaces and other commands

`verify` runs `cargo test --locked --workspace` in the project root when `Cargo.toml` is
there, so a workspace whose root holds `formal/` needs no config. A member crate at
`crates/app` reaches the fallback oracle with
`concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/.lake/build/bin/bluffproof-oracle")`.

To run only the parity test, or to test a crate below the project root, add a
`.bluffproof.toml` beside `formal/`:

```toml
require_suites = true

[suites.core]
command = ["cargo", "test", "--locked", "-p", "app", "--test", "01_clamp_oracle"]
```

Each `[suites.<name>]` table runs one command, and any `[suites]` table turns detection off.
See [Configuration file](../reference/config.md).

## Continuous integration

`ubuntu-latest` runners ship `cargo`, so two steps are enough:

```yaml
      - uses: actions/checkout@v4
      - uses: minikin/bluffproof@v1
```

[GitHub Action](github-action.md) lists the inputs.

## When it goes wrong

- `cannot create the lock file ... because --locked was passed`. Run
  `cargo generate-lockfile` and commit `Cargo.lock`.
- `test runner exited 0 without invoking BLUFFPROOF_ORACLE_BIN`. The property test was
  filtered out, or the suite command does not build `tests/01_clamp_oracle.rs`.
- `needs at least 100 distinct inputs compared with the oracle, found 0`. The test does not
  call `record`.
- `start Lean oracle: Os { code: 2, kind: NotFound, ... }` under plain `cargo test`. Run
  `bluffproof verify` once to build the oracle.
- An `{"error":...}` reply in the `expected` line. The strategy produced a value the wire
  contract forbids, such as a number above `MAX_SAFE`.

[Troubleshooting](../troubleshooting.md) covers the Lean stages.
