# Test Python code against a hand-written spec

For a Gherkin feature, `bluffproof compile` generates the test and you need none of this: see
[Write a spec](writing-a-spec.md#4-connect-your-code).

This guide checks a Python function against a Lean spec with pytest and Hypothesis. It uses
the `01-clamp` spec from [Hand-written specs](handwritten-specs.md): `clamp(value, low, high)`
modelled in `formal/Specs/Clamp.lean`. You need Python, uv or pip, and `bluffproof` on
`PATH`. Rust is not involved.

## Set up

From the directory that holds `pyproject.toml`:

```bash
bluffproof init --name 01-clamp --lang python
bluffproof toolchain --local
uv add --dev pytest hypothesis
```

With pip instead of uv, create the virtual environment at the project root:

```bash
python3 -m venv .venv
.venv/bin/pip install pytest hypothesis
```

`verify` detects a Python suite only when `pyproject.toml` is at the project root, so a
project that has only `requirements.txt` needs a minimal one. This one also lets pytest
import the code under `src/`:

```toml
[project]
name = "app"
version = "0.1.0"

[tool.pytest.ini_options]
pythonpath = ["src"]
```

`init` writes `tests/test_01_clamp_oracle.py`, a starter test that sends 100 fixed values,
0 to 98 and `9007199254740991`, to the oracle in one `subprocess.run` call. Add `.elan/` and `formal/.lake/` to
`.gitignore`.

| Path | Holds |
|---|---|
| `src/clamp.py` | Your implementation |
| `specs/01-clamp.md` | The rules and the wire contract |
| `formal/Specs/Clamp.lean` | The Lean model, its `example` checks and theorems |
| `tests/conftest.py` | The oracle fixture below |
| `tests/test_01_clamp_oracle.py` | The property test |

The implementation, in `src/clamp.py`:

```python
def clamp(value: int, low: int, high: int) -> int:
    return min(max(value, low), high)
```

## How the test talks to the oracle

`bluffproof verify` sets `BLUFFPROOF_ORACLE_BIN` before it runs pytest. The variable points
at a shim that records each request and reply and runs `formal/.lake/build/bin/bluffproof-oracle`. The
oracle reads one request per line on stdin and writes one reply per line on stdout:

```text
{"spec":"01-clamp","input":{"value":15,"low":2,"high":10}}   ->   {"result":10}
{"spec":"01-clamp","input":{"value":1,"low":2}}              ->   {"error":"payload: missing required field 'high'"}
```

Numbers must be unsigned integers up to 9007199254740991. Python treats `True` as an
integer, but `json.dumps` writes it as `true`, and the oracle replies
`Natural number expected` for that field. The [wire protocol](../reference/wire-protocol.md) has every rule.

`verify` also sets `BLUFFPROOF_PARITY_REPORT`. The test appends one line per comparison to that
file, with the output of your implementation as `actual`:

```json
{"spec":"01-clamp","input":{"value":15,"low":2,"high":10},"actual":{"result":10}}
```

After the suite ends, `verify` asks the oracle for each reported input again and compares the
answers itself. It needs at least 100 distinct inputs for each hand-written spec.

## A persistent oracle fixture

Starting the oracle costs more than answering a request, so a test that runs
1,000 examples should keep one process open for the whole session. Put the fixture in
`tests/conftest.py`:

```python
import json
import os
import subprocess
import threading
from pathlib import Path

import pytest

DEFAULT_ORACLE_BIN = Path(__file__).parent.parent / "formal/.lake/build/bin/bluffproof-oracle"
REPLY_TIMEOUT_SECONDS = 30


class OracleClient:
    def __init__(self, binary):
        self._binary = binary
        self._proc = None

    def _start(self):
        if self._proc is None:
            self._proc = subprocess.Popen(
                [self._binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1
            )
        return self._proc

    def ask(self, spec, payload):
        proc = self._start()
        proc.stdin.write(json.dumps({"spec": spec, "input": payload}) + "\n")
        proc.stdin.flush()
        timer = threading.Timer(REPLY_TIMEOUT_SECONDS, proc.kill)
        timer.start()
        line = proc.stdout.readline()
        timer.cancel()
        if not line:
            raise RuntimeError(f"no oracle reply for {payload}: exit code {proc.wait()}")
        reply = json.loads(line)
        if "error" in reply:
            raise ValueError(f"oracle rejected {payload}: {reply['error']}")
        return reply

    def record(self, spec, payload, actual):
        path = os.environ.get("BLUFFPROOF_PARITY_REPORT")
        if path:
            row = json.dumps({"spec": spec, "input": payload, "actual": actual})
            with open(path, "a", encoding="utf-8") as report:
                report.write(row + "\n")

    def close(self):
        if self._proc is not None:
            self._proc.stdin.close()
            self._proc.wait(timeout=5)


@pytest.fixture(scope="session")
def oracle():
    client = OracleClient(os.environ.get("BLUFFPROOF_ORACLE_BIN") or DEFAULT_ORACLE_BIN)
    yield client
    client.close()
```

The oracle flushes one reply per request, so a blocking `readline` after each write is
enough. The timer stops an oracle that does not answer, and the error names the input. The
fixture is session-scoped because Hypothesis fails a `@given` test that uses a
function-scoped fixture. Without `BLUFFPROOF_ORACLE_BIN`, the fixture falls back to the
Lake build output, so `pytest` works on its own once a `bluffproof verify` run has built
the oracle. `bluffproof verify --proof-only` builds it too, without running the suites.

## The property test

Replace `tests/test_01_clamp_oracle.py`:

```python
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from clamp import clamp

MAX_SAFE = 9_007_199_254_740_991

uint = st.one_of(st.integers(0, 20), st.just(MAX_SAFE), st.integers(0, MAX_SAFE))
clamp_input = st.fixed_dictionaries({"value": uint, "low": uint, "high": uint})


def _mismatch(value, expected, actual):
    return f"counterexample input: {value}\nexpected: {expected}\nactual: {actual}"


@settings(max_examples=1000, deadline=None)
@given(item=clamp_input)
def test_clamp_matches_lean_oracle(oracle, item):
    expected = oracle.ask("01-clamp", item)
    actual = {"result": clamp(item["value"], item["low"], item["high"])}
    oracle.record("01-clamp", item, actual)
    assert expected == actual, _mismatch(item, expected, actual)
    assert type(actual["result"]) is int, _mismatch(item, expected, actual)


def test_oracle_rejects_input_outside_the_wire_contract(oracle):
    with pytest.raises(ValueError, match="missing required field 'high'"):
        oracle.ask("01-clamp", {"value": 1, "low": 2})
    with pytest.raises(ValueError, match="negative or '-0' integer token"):
        oracle.ask("01-clamp", {"value": -1, "low": 0, "high": 5})
```

The suite, 1,000 examples included, takes under a second under `verify`.

Three choices in this test decide what the report can show:

- `_mismatch` writes the failure message as three lines starting with
  `counterexample input:`, `expected:` and `actual:`. pytest prints them with an `E`
  prefix, and the report shows them as `Input`, `Expected` and `Actual`. A plain
  `assert expected == actual` still fails the suite, but the report then prints no
  `Counterexample` section, only the pytest log.
- `deadline=None` turns off Hypothesis's 200 ms per-example limit, which a slow first
  reply or a loaded CI runner can exceed.
- `uint` mixes small numbers, 9007199254740991 and the full safe range, so equal bounds,
  zero and the largest wire value come up often, where uniform draws over 2^53 values
  would almost never produce them.

When a spec's input has structure, build it with `st.fixed_dictionaries`, `st.lists`,
`st.sampled_from` or `@st.composite`, as
[test_cidr_acl_oracle.py](../../examples/python-cidr-acl/tests/test_cidr_acl_oracle.py)
does for CIDR rules aimed at network and broadcast addresses.

Python compares `True == 1`, `False == 0` and `1.0 == 1` as equal, so the assertion also
checks `type(actual["result"]) is int`. When a spec returns several fields or nested
values, check types across the whole reply, as `assert_exact_json_equal` in
[test_cidr_acl_oracle.py](../../examples/python-cidr-acl/tests/test_cidr_acl_oracle.py)
does.

## Run it

```bash
bluffproof verify --require-suites
```

The output, shortened:

```text
bluffproof verify PASSED: 1/1 specs, 1 theorems, 1 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: passed
  [ok] Python (774ms, 1000 suite-reported comparisons matched oracle): pytest
  Duration: 2.1s
```

With `clamp` written as `max(min(value, high), low)`, which differs from the model only
when `low` is above `high`, the same command fails with the case Hypothesis shrank to:

```text
bluffproof verify FAILED: 1/1 specs, 1 theorems, 1 examples (leanprover/lean4:v4.36.0)
Failed stage: Oracle Parity
  Proofs: passed | Corpus: passed | Parity: failed
  [FAIL] Python (264ms): pytest
  Duration: 1.6s

Counterexample (Python suite)
  Input: {'value': 9007199254740991, 'low': 9007199254740991, 'high': 0}
  Expected: {'result': 0}
  Actual: {'result': 9007199254740991}
```

Hypothesis stores the failing example in `.hypothesis/` and tries it first on the next
run, so the failure reproduces until the code is fixed.

## Where the suite runs

Without a config file, `verify` runs `pytest` in the project root when `pyproject.toml` is
there. It puts `.venv/bin` from the project root in front of `PATH`, so the `pytest` that
uv or pip installed there is found without activating the environment.

A virtual environment somewhere else, `uv run`, or tests in a subfolder need a
`.bluffproof.toml` beside `formal/`. Pick one of the two tables:

```toml
require_suites = true

[suites.api]
command = ["uv", "run", "pytest"]
cwd = "api"
```

```toml
[suites.api]
command = [".venv/bin/pytest"]
cwd = "api"
```

A command with a `/` in its first element, such as `.venv/bin/pytest`, is resolved against
`cwd`. A bare name such as `uv` is looked up on `PATH`. Each `[suites.<name>]` table runs
one command, and any `[suites]` table turns detection off. See
[Configuration file](../reference/config.md).

`bluffproof doctor` checks that each configured command exists before a run.

## Continuous integration

The Action installs Lean and the CLI, not Python packages. With uv, `uv sync` creates
`.venv/` at the root with the dev group installed:

```yaml
      - uses: actions/checkout@v4
      - uses: astral-sh/setup-uv@v5
      - run: uv sync
      - uses: minikin/bluffproof@v1
```

With pip:

```yaml
      - uses: actions/checkout@v4
      - uses: actions/setup-python@v5
        with:
          python-version: "3.12"
      - run: |
          python -m venv .venv
          .venv/bin/pip install pytest hypothesis
      - uses: minikin/bluffproof@v1
```

[GitHub Action](github-action.md) lists the inputs.

## When it goes wrong

- `program pytest is missing; install pytest in PATH or .venv/bin`. Install pytest into
  `.venv/` at the project root, or configure the command.
- `test runner exited 0 without invoking BLUFFPROOF_ORACLE_BIN`. The test skipped, was
  deselected, or pytest collected a different directory. Check `cwd` and `testpaths`.
- `ModuleNotFoundError: No module named 'clamp'`. pytest cannot import `src/`. Add
  `pythonpath = ["src"]` under `[tool.pytest.ini_options]`, or install the package.
- `needs at least 100 distinct inputs compared with the oracle, found 0`. The test does not
  call `oracle.record`.
- `oracle rejected {...}`. The strategy produced a value the wire contract forbids, such
  as a float, a negative number or a boolean.

[Troubleshooting](../troubleshooting.md) covers the Lean stages.
