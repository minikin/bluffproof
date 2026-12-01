# How it works

A coding agent that writes an implementation and its unit tests from one prompt writes the
same assumptions into both. A boundary bug in the code is usually a boundary bug in the
tests too, and the suite passes.

Bluffproof moves the reference out of the code under test. A person reviews a short Lean 4
model and the theorems that pin its behaviour. Lean's kernel checks the theorems. Lake
compiles the same model into `bluffproof-oracle`, and your property tests compare the
implementation against that binary on generated inputs. A test that agrees with itself no
longer counts: the expected value comes from a definition with proofs attached.

<p align="center"><picture><source media="(prefers-color-scheme: dark)" srcset="../assets/architecture-dark.webp"><img src="../assets/architecture-light.webp" alt="Architecture of Bluffproof: human-reviewed Markdown specs and Lean 4 models pass four kernel-checked proof gates to compile bluffproof-oracle, which communicates via newline-delimited JSON and the BLUFFPROOF_ORACLE_BIN shim with differential property tests in Rust, TypeScript and Python, leaving the trust boundary explicit."></picture></p>

## The five stages

`bluffproof verify` runs five stages in order and stops at the first one that fails.

| Stage | Runs | Fails on |
|---|---|---|
| Forbidden Scan | A scanner over every `.lean` file under `formal/` | A forbidden keyword in code |
| Lake Build | `lake build --wfail` in `formal/` | A type error, a failing `example`, any warning |
| Kernel Check | `lake env leanchecker <Module>` for each spec module | The standalone kernel rejecting a compiled proof |
| Axiom Audit | One generated Lean script through `lake env lean --stdin` | A disallowed axiom or a forbidden elaborated declaration |
| Oracle Parity | Your test suites, with `BLUFFPROOF_ORACLE_BIN` set | A failing suite, or a suite that never called the oracle |

`--proof-only` runs the first four stages and skips suite discovery and execution. Its Lake
Build covers only the `Specs` library, so `Main.lean` and the oracle executable are not
compiled. A passing run then reports `Lean proofs passed. Oracle parity skipped.` Use it while the Lean
model is still changing and no harness exists yet.

### Forbidden Scan

The scanner in `crates/bluffproof/src/lean_audit.rs` first blanks out comments, string
literals, raw strings and character literals, so a keyword inside a docstring does not
count. It then splits each line into identifier tokens and rejects:

- `sorry`, `admit`, `axiom`, `partial`, `unsafe`, `implemented_by`, `extern`, `opaque`
- `native_decide`, `bv_decide`, `set_option`
- `run_cmd`, `run_elab`, `run_meta`, `elab`, `elab_rules`, `macro`, `macro_rules`,
  `syntax`, `initialize`
- the substrings `+native` and `#eval`

`partial` has one exception. `formal/Main.lean` may declare exactly one
`partial def loop` (optionally `private`), the stdin read loop, which cannot be proven to
terminate. A spec module may not use `partial` at all.

Every violation is reported as `<path>:<line>: forbidden '<keyword>'`.

### Spec discovery

Before Lake runs, `verify` lists the spec modules. Every `formal/Specs/<Name>.lean` other
than `OracleWire.lean` is a spec module and needs a paired `formal/Specs/<Name>Check.lean`
holding one `#print axioms` line per public theorem. A theorem marked `private`, `local` or
`scoped` is exempt. Discovery counts the theorems and `example` declarations it finds, which
are the numbers in the report header.

### Lake Build

`lake build --wfail` compiles the `Specs` library and the `bluffproof-oracle` executable,
which are the two default targets in `formal/lakefile.toml`. Every `example` is elaborated
here, so a worked case such as
`example : evaluate { value := 3 } = { result := 3 } := by decide` that does not hold
fails the build. `--wfail` turns every warning into a failure.

### Kernel Check

`leanchecker` replays each compiled module's `.olean` through Lean's kernel, outside the
elaborator that produced it. It runs once per spec module, with up to eight modules in
parallel. A proof that the elaborator accepted but the kernel rejects fails this stage.

### Axiom Audit

`verify` builds one Lean script that imports every spec module, runs `#print axioms` for
every theorem it discovered, and inspects each declaration in the compiled environment. The
stage fails when:

- a theorem depends on an axiom other than `propext`, `Classical.choice` or `Quot.sound`.
  A `sorry` shows up here as `sorryAx`.
- a theorem is missing from the `#print axioms` output.
- the compiled module holds a public theorem that discovery did not find in the source.
- a declaration carries `@[implemented_by]` or `@[extern]`, or is an `axiom`, an `opaque`
  constant or `unsafe`. This catches declarations that a macro produced and the token scan
  could not see.

### Oracle Parity

`verify` resolves the oracle binary from `BLUFFPROOF_ORACLE_BIN`, then `LEAN_ORACLE_BIN`,
then `formal/.lake/build/bin/bluffproof-oracle`. It then runs each test suite with
`BLUFFPROOF_ORACLE_BIN` and `LEAN_ORACLE_BIN` pointing at a small shell shim in a temporary
directory. The shim records each invocation and tees stdout so `verify` sees whether the
real oracle returned at least one non-error JSON reply.

A suite passes only when it exits 0, invoked the shim and received at least one non-error
JSON reply. Ordinary unit tests that never start the oracle fail with:

```text
test runner exited 0 without invoking BLUFFPROOF_ORACLE_BIN; ordinary unit tests do not establish Oracle Parity
```

Runs that launch the oracle without receiving a non-error JSON reply (for example, an
idle child or wire-rejection tests on their own) fail with:

```text
test runner exited 0 without any non-error reply from BLUFFPROOF_ORACLE_BIN; wire-rejection checks or idle oracle processes do not establish Oracle Parity
```

Every suite that runs is held to this rule. `--require-suites` controls a different case:
whether finding no suite at all fails the run. Without it, a run with no suite passes the
Lean stages and leaves Oracle Parity unchecked.

Suites come from `[suites]` in `.bluffproof.toml` or, without that table, from the
manifests at the repository root. [Configuration](../reference/config.md) lists both.

## One oracle process per suite

On an Apple Silicon laptop, starting `bluffproof-oracle` for a single `interval-merge`
request takes about 18 ms, while 1,000 requests to one running process take about 30 ms in
total. Every harness in this repository starts the oracle once, keeps its stdin and stdout
open, and sends one request line per generated case. The
[wire protocol](../reference/wire-protocol.md) guarantees one reply line per request line,
so a harness needs no framing beyond newlines.

## Failure evidence

When a suite fails, `crates/bluffproof/src/report.rs` pulls evidence out of the suite's
output. The `human` format prints it under `Counterexample (<name> suite)` as `Input`,
`Expected` and `Actual` lines. The `markdown` and `pr-comment` formats render it as a
**Counterexample** block holding a `diff` code block. Lines are classified as follows.

| Diff prefix | Source line |
|---|---|
| `-` (expected, the oracle) | Starts with `expected`, `left:`, `want:` or `oracle:`. After a `- Expected` legend or an `@@` hunk header, any line starting with `- `. |
| `+` (actual, the implementation) | Starts with `actual`, `received`, `right:`, `got:` or `implementation:`. After the same legend, any line starting with `+ `. |
| `!` (witness) | Contains `counterexample`, `minimal failing input`, `falsifying example`, `failed after`, `shrunk`, `seed:` or `reproduce_failure`, plus up to six indented lines after it. |

The report treats the left or expected side as the oracle. Write assertions so that the
oracle value lands there:

| Framework | Assertion | What the report shows |
|---|---|---|
| Rust | `assert_eq!(oracle, implementation)` | `left:` becomes `-`, `right:` becomes `+` |
| vitest | `expect(implementation).toStrictEqual(oracle)` | vitest prints the oracle under `- Expected` and the implementation under `+ Received` |
| Any | A failure message whose lines start with `counterexample input:`, `expected:` and `actual:` | The first line becomes the witness, the other two become `-` and `+` |
| Any | Print a one-line JSON object with `expected` and `actual` keys | Each key becomes one diff line |

The [Python](../guides/python.md) and [Rust](../guides/rust.md) guides use the
`counterexample input:` form. The [TypeScript](../guides/typescript.md) guide uses the vitest
form and starts the assertion message with `counterexample input:`.

A JSON line is the most portable form. The report reads the first key it finds from
`expected`, `oracle`, `want` for the expected side and from `actual`, `received`, `got`,
`implementation` for the actual side, and adds `spec`, `seed`, `input`, `request` and
`case` as witness lines. This line:

```json
{"spec":"TokenBucket","input":{"capacity":5},"expected":{"allowed":true},"actual":{"allowed":false}}
```

renders as:

```diff
! spec: "TokenBucket"
! input: {"capacity":5}
- expected: {"allowed":true}
+ actual: {"allowed":false}
```

The block keeps at most 16 evidence lines of up to 240 bytes each. The raw log excerpt
follows it in a collapsed section.

## What is proven and what is tested

The Lean stages establish that each spec module's theorems hold for its model under Lean's
kernel and the three standard axioms, with no `sorry`, `axiom`, `opaque`, `unsafe`,
`@[implemented_by]` or `@[extern]` in the path.

Your implementation is tested, not proven. Oracle Parity checks it against the model on the
inputs your generators produce and the fixtures you replay. Coverage depends on those
generators.

`formal/Main.lean` and `formal/Specs/OracleWire.lean` carry no theorems. The JSON decoding
and dispatch in them, Lean's compiler and runtime, the `leanchecker` binary, and the test
assertions calling your code and comparing replies are part of the trusted base. So is
the spec itself: a theorem proves what it states, and a person has to read the statement
to know it states the right thing.
