# Troubleshooting

Each entry starts with the text `bluffproof` prints. In `human` output it follows a
`Failed stage:` line, under a heading such as `Lake Build details:` or
`TypeScript suite details:`.

## Toolchain

**``'lake' not found. Install Lean 4 (leanprover/lean4:v4.36.0) with `bluffproof toolchain --local`.``**
`verify` looks for `lake` in `.elan/bin` at the repository root, then `$ELAN_HOME/bin`,
then `.elan/bin` in a parent directory up to the enclosing git checkout, then
`~/.elan/bin`, then `PATH`. Run `bluffproof toolchain --local` to install into `.elan/`,
or `bluffproof toolchain` to install into `$ELAN_HOME` or `~/.elan`. The run exits with 2.

**`doctor` prints `Toolchain: not installed via elan`.** elan is present but the version
in `formal/lean-toolchain` is not. `bluffproof toolchain` installs it and does nothing when
it is already there.

**A Lean build is slow the first time in CI.** Lake compiles every module once. The GitHub
Action caches `~/.elan` and `formal/.lake`, so later runs rebuild only changed modules.

## Lean stages

**`Forbidden Lean construct scan failed:` followed by `formal/Specs/Foo.lean:42: forbidden 'native_decide'`.**
Replace the construct. `decide`, `rfl`, `simp` and `omega` cover what `native_decide`
was doing in every corpus spec. For `partial`, give the function a structural or
`termination_by` measure. The full list is in
[How it works](explanation/how-it-works.md#forbidden-scan). Keywords inside comments and
string literals are ignored, so a match means the token is in code.

**`unterminated Lean block comment` or `unterminated Lean string literal`.** The scanner
could not find the end of a `/-` comment or a string in the file named before the message.

**`Lean spec directory not found: <repo>/formal/Specs`.** `verify` runs from the nearest
directory above the current one that holds `formal/lakefile.toml` or `.git`. Run it from
inside the project, or scaffold `formal/` with `bluffproof init`.

**`Spec discovery failed:` followed by `missing paired check module formal/Specs/FooCheck.lean`.**
Every `.lean` file under `formal/Specs/` other than `OracleWire.lean` is treated as a spec
module, subdirectories included, and needs a `<Name>Check.lean` beside it. For a helper
module with no public theorems, a check module that only imports it is enough. Otherwise,
move the helpers into the spec module that uses them.

**``missing `#print axioms Specs.Foo.bar` ``.** Add that line to `formal/Specs/FooCheck.lean`.
If `bar` is a helper rather than a contract theorem, mark it `private`.

**`no matching spec modules discovered under formal/Specs`.** `formal/Specs/` holds no spec
modules, or `--spec` matched none. `--spec` is a case-insensitive substring of the module
name (`Specs.TokenBucket`) or the file stem (`TokenBucket`), not of the slug
(`token-bucket`).

**`lake build --wfail failed:`.** Lake's own output follows. Fix the first error. Warnings
fail the build too: an unused variable or a deprecated name is enough. A failing `example`
shows the unsolved goal at its line.

**`lake env leanchecker failed:`.** The output names the module. The pinned toolchain must
ship `leanchecker`, as `v4.36.0` does. If it does, the kernel rejected a proof that the
elaborator accepted, which is worth reporting to the Lean project with that module.

**`theorem 'Specs.Foo.bar' uses disallowed axiom 'Lean.ofReduceBool'`.** Only `propext`,
`Classical.choice` and `Quot.sound` are allowed. `Lean.ofReduceBool` is the axiom behind
`native_decide`. The scan forbids `native_decide` under `formal/` but skips
`formal/.lake/`, so the axiom arrived through a Lake dependency.

**`sorryAx detected in Lean axiom audit output`.** A proof depends on `sorry`, possibly
through a definition in another module.

**`forbidden @[implemented_by] or @[extern] attribute on 'Specs.Foo.fast'`.** The compiled
module carries an attribute that replaces a definition's code at run time, so the oracle
would not run the model the theorems are about. Remove it.

## Oracle Parity

**`test runner exited 0 without invoking BLUFFPROOF_ORACLE_BIN; ordinary unit tests do not establish Oracle Parity`.**
The suite passed without starting the oracle. Common causes:

- The harness runs a hard-coded path. Read `BLUFFPROOF_ORACLE_BIN` first and fall back to
  `formal/.lake/build/bin/bluffproof-oracle` only when it is unset.
- The parity test was skipped or filtered out. The starter tests from `bluffproof init`
  skip when `BLUFFPROOF_ORACLE_BIN` is unset, which never happens under `verify`, but a
  name filter in the suite's `command` can still exclude them.
- The suite runs in the wrong directory. Check `cwd` in
  [`.bluffproof.toml`](reference/config.md).

**`test runner exited 0 without any non-error reply from BLUFFPROOF_ORACLE_BIN; wire-rejection checks or idle oracle processes do not establish Oracle Parity`.**
The suite started the oracle process, or received only `{"error":...}` replies, without
evaluating a valid input against the model. Run at least one property or deterministic
parity test against the spec before exiting.

**`compiled Lean oracle binary not found at <repo>/formal/.lake/build/bin/bluffproof-oracle`.**
`formal/lakefile.toml` must declare a `[[lean_exe]]` named `bluffproof-oracle` and list it
in `defaultTargets`. `bluffproof doctor` reports `Oracle: no bluffproof-oracle or
spec-oracle executable in formal/lakefile.toml` in that case.

**`BLUFFPROOF_ORACLE_BIN does not exist: <path>`.** The variable is set in your
environment and points at a missing file. Unset it, and `verify` uses the Lake build
output.

**Missing JavaScript or Python test runner.** When `vitest` or `pytest` is missing,
`verify` exits with one of these messages.

```text
program ./node_modules/.bin/vitest is missing; run `npm ci`
program pytest is missing; install pytest in PATH or .venv/bin
```

Install dependencies with `npm ci` or install `pytest`. `verify` adds `.venv/bin` at
the repository root to `PATH`, so a virtual environment there is found without
activation.

**`no differential test suites were selected (--require-suites or require_suites)`.** No
`[suites]` table, and none of `Cargo.toml`, `package.json` or `pyproject.toml` at the
repository root. Add a `[suites.<name>]` table, or run with `--proof-only` while
there is no harness yet.

**The oracle replies `{"error":"unknown spec 'rate-limit'"}`.** `formal/Main.lean` has no
dispatch arm for the slug. `bluffproof init` prints the arm to add when `Main.lean`
already existed.

**Every generated case comes back as `{"error":"<message>"}`.** The generator produces values the
[wire protocol](reference/wire-protocol.md) rejects: floats, negative numbers, integers
above `9007199254740991`, or keys the spec does not list. The error text names the field.

**The test hangs on the first oracle call.** The harness wrote a request without a
trailing newline, did not flush stdin, or serialized JSON with a raw newline inside it.
The oracle reads a whole line before it replies.

**The failure shows no counterexample.** The report found no expected and actual lines in
the suite output. Put the oracle value on the expected side of the assertion, or print a
one-line JSON object with `expected` and `actual` keys. See
[Failure evidence](explanation/how-it-works.md#failure-evidence).

## Configuration and flags

**`--proof-only conflicts with --require-suites`.** Pick one. `require_suites = true` in
`.bluffproof.toml` does not conflict: `--proof-only` skips suites and ignores it.

**`--suite requires at least one configured suite`.** `--suite` selects from
`[suites.<name>]` tables and does not apply to automatic detection.

**`unknown suite "rust"; configured suites: python, typescript`.** Suite names are the
table keys in `.bluffproof.toml` and are case-sensitive.

**`invalid config <path>: TOML parse error at line 1, column 1`**, followed by
``unknown field `requires_suites`, expected `require_suites` or `suites` ``. Unknown keys
are rejected so that a typo does not silently disable a setting. [Configuration](reference/config.md) lists every key.
The top-level key is `require_suites`, with an underscore. The Action input is
`require-suites`, with a hyphen.

## GitHub Action

**No PR comment on a passing pull request.** The default `comment: on-failure` stays silent on
clean passes when no prior Bluffproof comment exists on the pull request. Every run where
`verify` finishes still writes the full report to the GitHub Job Summary. Set `comment: always`
if you want a sticky comment on every pull request run.

**No PR comment on a failed pull request from a fork.** The `GITHUB_TOKEN` of a fork pull request
is read-only. The Action logs a warning on HTTP 403 or 404 and keeps the step's result, so
the check still passes or fails on the verification alone. The report is in the job
summary either way.

**`Bluffproof requires formal/lean-toolchain in the working directory to verify Lean proofs.`**
Set `working-directory` to the directory that contains `formal/`.
