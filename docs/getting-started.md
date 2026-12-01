# Getting started

The commands below assume `bluffproof` is installed. See [Install](install.md).

## Add a spec to your project

From the directory that holds your `Cargo.toml`, `package.json`, `pyproject.toml` or
`go.mod`:

```bash
# 1. Scaffold formal/, a spec document, the Lean model and a starter parity test.
bluffproof init --name 01-rate-limit --lang rust

# 2. Install the Lean toolchain pinned in formal/lean-toolchain into .elan/.
bluffproof toolchain --local

# 3. Check the Lean side alone.
bluffproof verify --proof-only

# 4. Point tests/01_rate_limit_oracle.rs at your implementation (and run cargo generate-lockfile on a brand-new crate), then run everything.
bluffproof verify --require-suites
```

For a brand-new Rust crate that does not have a `Cargo.lock` yet, run
`cargo generate-lockfile` once before step 4 because the default Rust suite command passes
`--locked`.

Step 1 in an empty Rust crate at `/home/dev/app` prints:

```text
Created for 01-rate-limit: /home/dev/app/formal/lean-toolchain, /home/dev/app/formal/lakefile.toml, /home/dev/app/formal/Specs/OracleWire.lean, /home/dev/app/formal/Specs.lean, /home/dev/app/formal/Main.lean, /home/dev/app/specs/01-rate-limit.md, /home/dev/app/formal/Specs/RateLimit.lean, /home/dev/app/formal/Specs/RateLimitCheck.lean, /home/dev/app/tests/01_rate_limit_oracle.rs
Next steps:
  1. Run `bluffproof verify --proof-only` to check the Lean proofs first.
  2. Call your implementation from tests/01_rate_limit_oracle.rs and run `bluffproof verify --require-suites`.
```

Step 3 on the untouched scaffold:

```text
bluffproof verify PASSED: 1/1 specs, 1 theorems, 1 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: skipped
  Duration: 8.5s
Lean proofs passed. Oracle parity skipped.
```

The starter model is an identity function with one `example` and one theorem. Replace it
with your rules, keeping step 3 green, before you write the property test.
[Writing a spec](guides/writing-a-spec.md) covers each file.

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
open-source package against its own Lean spec:

| Example | Package under test | Harness |
|---|---|---|
| [rust-semver](../examples/rust-semver) | Rust `semver` (`VersionReq`) | `proptest`, 1,000 cases |
| [typescript-lru-cache](../examples/typescript-lru-cache) | npm `lru-cache` (`LRUCache`) | `fast-check`, 1,000 cases |
| [python-cidr-acl](../examples/python-cidr-acl) | Python `netaddr` (`IPNetwork`) | `hypothesis`, 1,000 cases |

From a checkout of this repository, after `bluffproof toolchain --local` at its root:

```bash
cd examples/rust-semver
bluffproof verify --require-suites
```

`verify` finds the checkout's `.elan/` from inside the example, so the toolchain is not
installed twice.

`examples/rust-semver/bluff/lib.rs` is a plausible agent-written replacement for the
example's implementation. Its own 10 unit tests pass, and the oracle catches its `^0.0.z`
bug. [A caught bluff](../examples/rust-semver/README.md#a-caught-bluff) shows how to run
both against it. The TypeScript and Python examples need `npm ci` or a `.venv/` in their own
directories first.

## Talk to the oracle directly

After a build, the oracle is an ordinary executable that reads JSON lines:

```bash
printf '%s\n' '{"spec":"interval-merge","input":{"intervals":[{"start":5,"stop":9},{"start":1,"stop":3},{"start":2,"stop":6},{"start":7,"stop":7}]}}' \
  | ./formal/.lake/build/bin/bluffproof-oracle
```

```json
{"droppedCount":1,"inputCount":4,"keptCount":3,"merged":[{"start":1,"stop":9}],"mergedCount":1,"totalCovered":8}
```

That request runs against this repository's corpus. [Wire protocol](reference/wire-protocol.md)
describes the format, and [specs/README.md](../specs/README.md) lists all 36 slugs.

## Next

- [GitHub Action](guides/github-action.md) runs the same check on every pull request.
- [Configuration](reference/config.md) declares suites whose tests are not at the
  project root.
- [How it works](explanation/how-it-works.md) explains what each stage proves and what it
  does not.
