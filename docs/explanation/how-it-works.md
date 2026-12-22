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
| Forbidden Scan | A scanner and Lean's own parser over every `.lean` file under `formal/` and in its path dependencies | A forbidden keyword, or a command that can change what later text means |
| Lake Build | `lake build --wfail` in `formal/` | A type error, a failing `example`, any warning |
| Kernel Check | `leanchecker <Module>` for every module the project builds | The standalone kernel rejecting a compiled proof |
| Axiom Audit | Lean programs that read the compiled modules as data and elaborate the statements again | A disallowed axiom, a forbidden elaborated declaration, a spec that proves nothing, or text that means something else than it says |
| Oracle Parity | Your test suites, with `BLUFFPROOF_ORACLE_BIN` set | A failing suite, a reported output that differs from the oracle's answer, or a suite below its minimum of oracle replies and reported comparisons |

A project with Gherkin features in `specs/`, Cucumber Markdown `*.feature.md` files or
classic `*.feature` files, gets one more check between the Axiom Audit and
Oracle Parity, the [scenario replay](#scenario-replay), which the report counts under
`Corpus`.

`--proof-only` runs the first four stages and skips suite discovery and execution. Its Lake
Build covers the package's default targets and every declared library and executable, so
`Main.lean` and the oracle executable are compiled too. With compiled features, it also runs
the scenario replay. A passing run then reports
`Lean proofs passed. Oracle parity skipped.` Use it while the Lean model is still changing
and no harness exists yet.

### Forbidden Scan

The scanner in `crates/bluffproof/src/lean_audit.rs` first blanks out comments, string
literals, raw strings and character literals, so a keyword inside a docstring does not
count. It then splits each line into identifier tokens and rejects:

- `sorry`, `admit`, `axiom`, `partial`, `unsafe`, `implemented_by`, `extern`, `opaque`
- `native_decide`, `bv_decide`, `set_option`
- `run_cmd`, `run_elab`, `run_meta`, `elab`, `elab_rules`, `macro`, `macro_rules`,
  `syntax`, `initialize`, `builtin_initialize`
- the other ways to run code in the elaborator, such as `command_elab`, `term_elab`,
  `by_elab`, `run_tac`, `simproc`, `declare_syntax_cat` and `register_option`, and the
  option name `skipKernelTC`
- the names `_unsafe_rec` and `_redArg`, which the compiler uses in place of the definition
  they extend
- the substrings `+native` and `#eval`
- the attributes `init`, `builtin_init`, `export` and `csimp` inside `@[...]` or an
  `attribute [...]` command, reported as `forbidden 'csimp' attribute`. An identifier or
  constructor named `init` elsewhere is allowed. Attributes that register code with Lean,
  such as `tactic`, `delab` and `term_parser`, are rejected the same way.

`partial` has one exception. `formal/Main.lean` may declare exactly one
`partial def loop` (optionally `private`), the stdin read loop, which cannot be proven to
terminate. A spec module may not use `partial` at all.

Every violation is reported as `<path>:<line>: forbidden '<keyword>'`. A keyword inside `«»`,
such as a field `«admit»`, is an ordinary name and is allowed outside an attribute list.

Then Lean's own parser reads every file, before the build and with only the toolchain's modules
loaded. This source check allows a short list of commands and refuses every other one, with the
file, the line and what to write instead. A file may hold:

- `import`, `namespace`, `section`, `end`, `universe`, `open` without `renaming`, `mutual`,
  `... in`, `#print`, `#print axioms` and `#check`
- `def`, `abbrev`, `theorem`, `example`, `instance`, `structure`, `class` and `inductive`, with
  `private`, `protected`, `noncomputable`, `deriving`, `termination_by` and `decreasing_by`
- the attributes `inline`, `always_inline`, `noinline`, `specialize`, `nospecialize`,
  `reducible`, `irreducible`, `simp`, `ext`, `grind`, `lia`, `refl`, `symm`, `congr`,
  `norm_cast`, `push_cast`, `pp_nodot`, `expose` and `no_expose`

So `notation`, `infix`, `macro`, `variable`, `include`, `omit`, `export`, `#guard_msgs`,
`local`, `scoped`, `attribute [-simp]` and `include_str` are all refused. They can make the text of a
theorem mean something else than a reader sees, hide an error, or read a file that Lake does
not watch. None of the allowed commands can add syntax, so the build reads each file the same way
as this check did. Characters that a reader cannot see and letters of another alphabet that look
like ASCII letters are refused too. The Axiom Audit fails when a module was built from a file
that this check did not read.

### Spec discovery

Before Lake runs, `verify` lists the spec modules. Every `formal/Specs/<Name>.lean` other
than `OracleWire.lean` is a spec module and needs a paired `formal/Specs/<Name>Check.lean`
holding one `#print axioms` line per public theorem. A theorem marked `private`, `local` or
`scoped` needs no line there, but the Axiom Audit still checks it. Discovery counts the
public theorems and the `example` declarations it finds, which are the numbers in the
report header.

For each compiled `.feature.md` or `.feature` file, discovery also checks that the
generated Lean and parity test
blocks match the feature, that `formal/lakefile.toml`, `formal/Specs.lean` and
`formal/Main.lean` keep their generated form without extra definitions or routes, that
every `Rule:` has its own public theorem, that no two features resolve to the same Lean
module or oracle route, and that no public
theorem's conclusion is textually trivial, such as `evaluate input = evaluate input`.
[Writing a spec](../guides/writing-a-spec.md#how-verify-checks-the-theorems) lists the
messages.

### Lake Build

`lake build --wfail` compiles the `Specs` library and the `bluffproof-oracle` executable,
which are the two default targets in `formal/lakefile.toml`. Every `example` is elaborated
here, so a worked case such as
`example : evaluate { value := 3 } = { result := 3 } := by decide` that does not hold
fails the build. `--wfail` turns every warning into a failure.

### Kernel Check

`leanchecker` replays each compiled module's `.olean` through Lean's kernel, outside the
elaborator that produced it. It checks every module the specs, their Check files and the
oracle import, except those of the Lean toolchain: helper modules, `Specs.OracleWire`,
`Main` and dependencies included. With `--spec`, it checks what the selected specs and
their Check files import. One process checks one module, with as many at a time as the
machine has processors. A proof that the elaborator accepted but the kernel rejects fails
this stage.

`verify` runs `leanchecker` and the audit below straight from the pinned toolchain, not
through `lake env`, and looks modules up in the toolchain first, so a file in the project
cannot stand in for either.

### Axiom Audit

`verify` runs a Lean program that imports only the toolchain and loads the compiled modules
as data. No code of the project runs in it. The program reports every theorem with the
axioms it depends on and every declaration that breaks a rule, and ends with a record that
counts the others, so output that was cut short fails. It takes each theorem from the
module that declares it, so a private `Shared.sound` in `Specs.Basic` and a public
`Shared.sound` in `Specs.Other` are audited separately. The axioms of private theorems
appear in the module's `axioms` in the JSON report. The stage fails when:

- a theorem depends on an axiom other than `propext`, `Classical.choice` or `Quot.sound`.
  A `sorry` shows up here as `sorryAx`, also in a private helper. The rule covers every
  declaration of every module the project builds, not only theorems.
- a spec has no theorem, or a public theorem holds by its form alone, such as `True`,
  `x = x`, or a conclusion that repeats a hypothesis. A private helper may be trivial, but
  it does not count as the spec's theorem.
- a theorem is missing from the audit output, reported as
  `missing audit records for theorem(s): <theorem> (<module>)`.
- a module declares two theorems that share one source name, reported as
  `ambiguous axiom audit: theorem <name> resolves to 2 declarations in <module>`.
- a line of the program's output does not parse, reported as `malformed audit line: <line>`.
- the compiled module holds a public theorem that discovery did not find in the source, or a
  private theorem it did not find, such as `open Nat in private theorem ...` on one line.
- a declaration carries `@[implemented_by]`, `@[extern]`, `@[export]` or `@[csimp]`, is a
  regular or builtin initializer, or is an `axiom`, an `opaque` constant or `unsafe`. This
  catches declarations that a macro produced and the token scan could not see. The audit
  recognizes toolchain modules by the directory their files are in, not by their names.
- a module holds a macro, a notation or a scoped instance, uses Lean's elaborator, or adds an
  entry to a Lean environment extension that is not on the audit's list of harmless data.
- the oracle's `main` reaches a declaration of the project outside its own module,
  `Specs.OracleWire` and the `evalWireJson` of each spec.
- a definition has a name the compiler reserves, such as `evaluate._unsafe_rec`, which the
  compiled oracle would run in place of `evaluate`.
- a public theorem of a compiled feature's module is vacuous. With
  `Specs.<Module>.evaluate` and `evalWireJson` opaque, the audit reports
  `VACUOUS_THM:<theorem>:<reason>` when no hypothesis and not the conclusion applies
  `evaluate` itself, so a decoy definition does not count (`missing model reference`),
  when no call takes a term built from a universally bound non-`Prop` parameter
  (`missing universal input parameter`), when the hypotheses turn into `False` under
  tactics (`contradictory hypothesis`), or when the statement still holds with every model
  call replaced by a fresh variable and the module's non-recursive helpers unfolded
  (`tautological conclusion`).
- a compiled feature's decoder is not the generated one. The generated
  `Specs.<Module>.evalWireJson` calls `_root_.Specs.<Module>.evaluate` by its full name. The
  audit walks the constants it uses and reports `INVALID_WIRE:<module>:<reason>` when it
  does not reference `Specs.<Module>.evaluate`, when it reaches a declaration of the module
  outside the `GENERATED TYPES` block, such as a handwritten `FromJson` or `ToJson`
  instance, or when it uses a declaration from a module
  other than Lean, `Std` or `Specs.OracleWire`.

The last two checks and the ones below elaborate and run tactics, which need the simp lemmas and
instances of the project. They run in a second process, only after everything above has passed,
and can only add failures.

### Meaning check

This part of the Axiom Audit compares what the text of a spec says with what Lean compiled. It
works outside the project and sees only what the compiled modules export. Its failures have the
code `BP207`, except for those about the decoder. It fails when:

- the statement of a theorem, elaborated again from its text, differs from the compiled theorem
  (`STATEMENT:`). This finds a hypothesis or an instance that the text does not show.
- `evaluate` of a compiled feature has another type than `SpecInput → SpecOutput`, such as one
  with an instance argument (`INVALID_MODEL:`).
- the generated `evalWireJson` or a generated example gives something else when it is elaborated
  again, or is not declared in its generated block (`INVALID_WIRE:`, `EXAMPLE:`). Every scenario
  must have an example that Lean checked here.
- an instance names no type of the project, such as `instance : OfNat Nat 100` or
  `instance : LE Int` (`INSTANCE:`). It would change what `100` or `≤` means in every theorem.
  Definitions that Lean unfolds do not count as a type of the project, so an instance for
  `abbrev Cents := Nat` is refused as well.
- a handwritten instance for a type of the project differs from one that Lean already finds, such
  as a second `BEq` beside `deriving DecidableEq` (`INSTANCE:`). A second `Decidable` is fine,
  because it carries a proof.
- a declaration hides a name of Lean or of an outer namespace where that name could stand, such as
  `Specs.Clamp.min` for `min` or `Specs.Clamp.true` for `true` (`NAME:`). A name with other
  arguments is fine, as in `def insert (state : State) (key : String)`.

A spec without a feature file has no fixed form, so less can be compared. The checks of
statements, instances and names apply to it. When it declares `evaluate`, that function may have
no instance argument, and an `evalWireJson` beside it must use it. Whether the decoder passes the
right input to the model, and returns its result unchanged, is for a person to read.

### Lake configuration

A Lake setting can replace proven code at link time, turn the kernel off, or run a program
during the build. So `verify` accepts only `formal/lakefile.toml`, checks it before the build
and rejects every setting that is not on this list:

| Table | Settings |
|---|---|
| Package | `name`, `version`, `versionTags`, `description`, `keywords`, `homepage`, `license`, `licenseFiles`, `readmeFile`, `reservoir`, `defaultTargets`, `srcDir`, `buildDir`, `leanLibDir`, `nativeLibDir`, `binDir`, `irDir`, `testDriver`, `testDriverArgs`, `lintDriver`, `lintDriverArgs`, `fixedToolchain`, `leanOptions` |
| `[[lean_lib]]` | `name`, `srcDir`, `roots`, `globs`, `libName`, `leanOptions` |
| `[[lean_exe]]` | `name`, `srcDir`, `root`, `exeName`, `supportInterpreter`, `leanOptions` |
| `[[require]]` | `name`, `path` |

`leanOptions` may set `autoImplicit`, `relaxedAutoImplicit`, `maxHeartbeats`, `maxRecDepth`,
`maxSynthPendingDepth`, `synthInstance.maxHeartbeats`, `synthInstance.maxSize`, `pp.*` and
`linter.*`. Library and executable roots cannot use a name of the toolchain, such as `Std`.

`verify` does not support `lakefile.lean`, because Lake runs it as a program. Convert it with
`cd formal && lake translate-config toml`, then delete it.

A dependency must be a `path` dependency inside the project, outside `specs/`, the build directory
and directories the verification stamp skips such as `target` and `docs`. Its Lake configuration and Lean sources
follow the same rules as yours. `verify` does not support Git and registry dependencies. Copy
the package into the project, for example as a Git submodule. That does not help for a package
that defines tactics or macros, such as Mathlib, because the scan rejects them.

`formal/lean-toolchain` must name an official Lean release, such as
`leanprover/lean4:v4.36.0`, `leanprover/lean4:stable` or a nightly.

A Lean toolchain in the project, as `bluffproof toolchain --local` installs it, is used and
trusted like the project's other files. Whoever can change the project can replace it with one
that accepts any proof, so the report names the path of the toolchain and warns when it is in the
repository. `verify --fresh` uses only a toolchain outside the repository.

### Time limits

`lake build` may run for 30 minutes and every other Lean process for 10 minutes. At the limit
`verify` stops the process with all its children and fails. `BLUFFPROOF_LEAN_TIMEOUT` sets one
limit in seconds for all of them.

### Proof cache

Checking the same proofs again gives the same answer, so a later `verify` can skip the Lake Build,
the Kernel Check and the Axiom Audit. An entry is found by a key, a hash of the content of the
specs, every file in `formal/` and in its path dependencies, the `[openspec]` settings and the
versions. Of `specs/corpus/`, only the saved inputs in `<slug>.jsonl` are left out. File times do not count. It is used only when all of this holds:

- The same `bluffproof` program made it, and `lean --version` prints the same version and platform.
- The entry covers every spec in the project, with the same number of theorems and examples.
- A local entry names the hash of every compiled module and of the oracle. Those in `formal/.lake`
  must still have these hashes, so a replaced file does not pass, and the entry is worth as much as
  checking that build output again. It also names the installed toolchain.
- A saved entry, from `--save-proofs`, brings its own modules and oracle. They are unpacked into a
  private directory and hashed there. Nothing in `formal/.lake` is used.

The oracle is hashed before the scenario replay and the suites use it. `--proof-only` without
compiled features does not run the oracle and does not hash it.

An entry is written after the four stages and the replay passed for all specs, and only if the files
stayed the same meanwhile. Suites do not matter for it, because they say nothing about the proofs.
There is no key when a proof input is a symlink, when a Lean file uses `include_str`, or when a
variable such as `LEAN_CC` replaces a part of the toolchain.

The cache is a convenience, not evidence for others. It is outside the project, private to your user
account, and entries that others own or can write to are ignored. But every program that runs as you
can write a false entry, and a coding agent that is not confined to the project is such a program.
Therefore `verify` ignores it in CI and with `--fresh`. Use `--no-cache` where you doubt it. A
directory for `--proof-cache` is trusted because you name it: fill it from a job that runs no
untrusted code, and mount it read-only.

### Scenario replay

For each compiled feature, `verify` runs the built `bluffproof-oracle` once per scenario
and route, with the input in a file and a 5 second limit. It sends every scenario under the
full slug, such as `01-clamp`, and under the alias without its numeric prefix, `clamp`, and
expects exactly the feature's output as one JSON line. It then sends
`{"__bluffproof_probe__": null}` on each route and expects `{"error":"<message>"}`. The Lake
Build `example` checks prove that `evaluate` returns each output. The replay checks that the
compiled oracle, its generated dispatch in `formal/Main.lean` included, returns the same
JSON values on the wire, within the time limit. A failure stops the run under `Corpus`, before any suite starts.

### Oracle Parity

`verify` and `doctor` read `formal/lakefile.toml` under the rules in
[Lake configuration](#lake-configuration). An unreadable file fails with an error that starts
with `cannot read the effective Lake configuration in formal/`. From it
`verify` resolves the oracle executable: `bluffproof-oracle`, or the older `spec-oracle`,
with its entry file from the package `srcDir`, the executable's `srcDir` and its `root`.
Escaped names and roots such as `«bluffproof-oracle»` and `«Oracle.Main»`, and other
executables with names such as `+Worker`, resolve too. Two executables that share an
`exeName` fail with
``the `<a>` and `<b>` executables share the executable name `<exe>`, so parity cannot tell which one Lake wrote to `<exe>`. Give each a distinct `exeName`.``
Lake Build builds every declared library and executable, so the oracle binary at
`<buildDir>/<binDir>/<exeName>` is always the one built from the current sources. Any part
of the target that `verify` cannot resolve fails Oracle Parity.

The spec modules live under `Specs` in one source directory, which can be the package
`srcDir`, such as `src`, or the `srcDir` of another library that holds `Specs`. A `Specs`
split across Lake libraries with different source directories fails with
`` `Specs` is split across several Lake libraries with different source directories (<a> and <b>). Parity supports one `Specs` source directory. ``
A relocated `srcDir` works for hand-written specs only. `bluffproof compile` always writes
`formal/Main.lean` and `formal/Specs`, so with compiled features such a configuration fails
with `Compiled features need the generated layout: ...`.

`BLUFFPROOF_ORACLE_BIN` or `LEAN_ORACLE_BIN`, when set, replaces the built binary.
Bluffproof did not build an override and cannot tell which source did, so `verify` prints
`warning: Oracle Parity used BLUFFPROOF_ORACLE_BIN=<path>, source not checked: ...` on
stderr, adds the note to the report as `Parity oracle override:` and to the JSON report as
`oracleOverride`. When the override's bytes differ from the oracle the run built, the note
says so, and the run's verification stamp has `"complete": false`. With `--require-suites`
or `require_suites = true`, such an override fails the run before any suite starts, because
parity with an unknown binary says nothing about the proven model.

Replies count for a classic spec only on routes that lead to its `evalWireJson`. `verify` reads the
single route table reachable from `main` in the entry file and credits a route to a module
only when all of these hold:

- the dispatcher call passes exactly the bindings that read the envelope's `spec` and
  `input` fields, unchanged. `dispatchSpec slug inputJson` counts, with or without
  parentheses around either argument. `dispatchSpec inputJson slug`,
  `dispatchSpec slug Json.null` and `dispatchSpec slug inputJson |>.map id` fail with
  ``cannot prove that <entry> passes the request's `spec` string to <name> unchanged``, or
  the same message about the `input` value.
- the arm is the generated call `Specs.<Module>.evalWireJson inputJson`. Custom helper
  dispatch is not credited.
- `Specs.<Module>.evalWireJson` is declared in `Specs.<Module>` itself, not in another spec
  module that uses its name, and the entry file reaches that module through imports inside
  `Specs`. An import chain through another module, such as `Oracle.Bridge`, fails with a
  message that names it.
- in a Lean `module` file, the evaluator is public. A private one reached through
  `import all` fails with a message that names the import.

A suite that targets an unproven route fails with
`suite "<name>" targets spec "<spec>", but no oracle route can be credited to a spec: <reason>`
instead of counting replies another spec produced. A suite without a `spec` key counts only replies
on proven routes. It needs its own evidence for each selected classic module, and every
selected classic module needs a suite.

`verify` then runs each test suite with
`BLUFFPROOF_ORACLE_BIN` and `LEAN_ORACLE_BIN` pointing at a small shell shim in a temporary
directory. The shim records every request and reply, so `verify` can count the non-error
JSON replies per spec. It exits with the oracle's exit code, and when a signal ends the oracle,
the shim ends with the same signal, so a suite sees a crash as a crash. It also sets
`BLUFFPROOF_PARITY_REPORT` to a file where parity tests append one JSON line per comparison,
`{"spec":"<slug>","harness":"<language>","input":<input>,"actual":<actual>}`. `harness` is `rust`,
`typescript` or `python`, and only the generated tests set it. The generated tests and the
starter tests from `init` write these lines already.

A generated test also writes a line before its first comparison and one as its last step, with
the number of comparisons and the value of `BLUFFPROOF_PARITY_RUN`, which is new for each
suite in each run. A test that started and did not finish fails its suite with `did not
finish, although the suite exited 0`. Code under test that calls `exit(0)` partway therefore
cannot pass, and the message names the input it stopped at.

`verify` checks those lines itself rather than trusting the test's assertions, its exit
status or the shim's logs. After the suite ends, it starts the oracle it built, without the
shim, and asks for every distinct input that the suite reported. Each `actual` must equal
that answer. A line whose `actual` differs fails the suite with `counterexample input:`,
`expected:` (the oracle) and `actual:` lines, even when the test exited 0. A logged reply
that differs from the answer fails too, and so does an oracle binary that changed while the
suites ran. Integers are compared digit by digit, so a value that lost precision in a
64-bit float does not pass. For a compiled feature, each line must also match a non-error
reply that the shim recorded for the same spec and input, using each recorded reply once. A
line without one fails with `BLUFFPROOF_PARITY_REPORT has no matching oracle reply`.

For an input that your code rejects, a hand-written suite reports
`"actual":{"error":"<message>"}`. It agrees when the oracle rejects the input as well. The
messages are not compared, and the line does not count toward the minimum. A request that is
not valid JSON cannot be written to the report, so assert that rejection in the test only.

A suite passes only when it exits 0, invoked the shim and reached its minimum:

- for each compiled feature it covers, one non-error reply to a request naming the full
  slug, and one suite-reported comparison that matches the oracle, for every scenario row,
  every guided or saved input and every generated input. Each kind counts on its own, so many
  guided inputs do not make up for generated ones that are missing. A domain of only booleans, enums and objects of those, with
  at most 1,000 combinations, generates every combination. Every other domain generates
  1,000 inputs or more. The comparisons must include every scenario row. A small finite domain
  must also include every combination, plus one more comparison for each scenario row,
  so repeating one input cannot hide a missing cell or another scenario. Any other schema
  needs every [guided input](#which-inputs-are-compared) and at least 200 distinct inputs.
  A schema with fewer than 400 possible inputs needs half of them, or all of them when
  there are 64 or fewer.
- for each hand-written spec it covers, at least 100 non-error replies and at least 100
  distinct reported inputs that the oracle accepts and answers with the same output. A test
  that stops early, or sends one input 100 times, does not reach it.

These checks have limits. The `evaluate` adapter in your test is part of the trusted test
harness: `verify` can check that the reported value matches the oracle, not that it came from
your production code. A test that reports the oracle's own reply as `actual` passes, and so
does code under test that asks the oracle and writes the report itself, because it runs in the
same process as the test. The
minimums count inputs and do not judge whether they reach the interesting cases. Read the
adapter and the generators in review, as you read the spec.

With compiled features, a generated parity test whose adapter still names `SCENARIOS`
stops Oracle Parity before any suite runs, with
`<path> uses the scaffolded SCENARIOS lookup. Replace it in evaluate with a call to the production implementation.`

Ordinary unit tests that never start the oracle fail with:

```text
test runner exited 0 without invoking BLUFFPROOF_ORACLE_BIN; ordinary unit tests do not establish Oracle Parity
```

Runs that launch the oracle without receiving a non-error JSON reply (for example, an
idle child or wire-rejection tests on their own) fail with:

```text
test runner exited 0 without any non-error reply from BLUFFPROOF_ORACLE_BIN; wire-rejection checks or idle oracle processes do not establish Oracle Parity
```

A suite under its minimum fails with a message such as
`spec "Clamp" needs at least 100 distinct inputs compared with the oracle, found 3` or
`spec "01-clamp" needs at least 3113 suite-reported comparisons matching the oracle in BLUFFPROOF_PARITY_REPORT, found 0`.

A generated parity test that no suite ran also fails the run, because the code it covers
would go unchecked: a `[suites]` table that names only a Python suite fails while
`tests/01_clamp_oracle.rs` exists. Add a suite that runs the test, or delete the test if the
project has no implementation in that language. A run limited with `--suite` skips this
check.

Every suite that runs is held to these rules. `--require-suites` controls two other cases:
whether an oracle override that matches no source, or finding no suite at all, fails the run. Without it, a run with no suite passes the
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

A run with several counterexamples shows the one with the shortest input, or the input a
generated parity test shrank to.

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

### Which inputs are compared

A random sample rarely lands on the one value where `>` and `≥` differ. For each compiled
feature that is sampled, `verify` therefore reads constants from four places:

- the compiled model: `evaluate` and every definition of the project that it uses, in any
  module. A closed sum or product such as `10 * 60` counts as 600, and as 10 and 60.
- the statements of the theorems in the module and in the project modules it imports. Proofs
  do not count.
- the numbers and strings in the scenario rows
- the numbers in the rule titles

Constants in Lean itself do not count.

From these constants and the scenario rows `verify` builds the guided inputs. They are the
same in every run, and a suite fails if it leaves one out:

- Each number `c` gives `c - 1`, `c` and `c + 1` in each number field, and so does `c / v`
  for every other constant `v`, so `input.minutes * 60 ≥ 3600` is compared at 59, 60 and 61
  minutes. When 100 is a constant, every whole number up to 100 is tried as well.
- A number field is set equal to another field, to the sum and the difference of two others,
  to the sum of all others, and to the values next to those.
- Pairs of number fields are set so that their product, their sum or their difference is a
  constant, or so that one is a percentage of the other, also with the largest numbers JSON
  carries exactly, where floating-point code rounds the wrong way.
- Strings are the constants, also in the other case, with a space or a letter added at
  either end and without their first or last character; and text that programs often change:
  surrounding white space, CRLF, NUL, a byte order mark, and letters that Unicode
  normalization replaces.
- Each number up to 10,000 gives strings of `c - 1`, `c` and `c + 1` characters, made of `a`,
  of `é`, of an emoji and of `e` with a combining accent, so that code counting bytes or
  UTF-16 units differs. Each number up to 5,000 gives arrays of those lengths.
- In arrays, one element is changed so that the sum of a field lands on each constant and next
  to it, or so that it equals its neighbour or is one off. The order is reversed and an
  element repeated.
- Each value of an enum, a boolean or a null is combined with the values above in every other
  field, and so are two number or string fields at a time.

Every kind has its own limit. A feature with a few fields gets between a hundred and 6,000
guided inputs, and none gets more than 20,000. When a kind has more, the first scenario row and the simplest changes come first,
and pairs of fields are spread evenly over all of them. Inputs above 1,000 bytes stop at 8 MB
per feature. With more than 16 constants, combinations use those of the model and the rules.
Sums, products and other relations between fields use the first eight number fields by name.

`verify` writes them to a JSON file that `BLUFFPROOF_PARITY_INPUTS` names for the suite:

```json
{"01-clamp":{"inputs":[{"high":10,"low":0,"value":9}],"nats":[9,10,11],"strings":[]}}
```

`inputs` are the inputs to compare first, and `nats` and `strings` are values for the test's
own generator to favour. The file has one line per feature. If the constants cannot be read,
Oracle Parity fails. A generated test that runs outside `verify`, or whose feature `--spec`
left out, uses the constants of the feature file instead.

After the guided inputs, the generated test draws 1,000 more, with proptest, fast-check or
Hypothesis when the project depends on it. Numbers are drawn by size first, so small,
medium and large ones are equally likely, or taken from the constants and from other fields
of the same input. Half of the draws use a fixed seed and half a seed that is new in each run.
A failure prints that seed, and `BLUFFPROOF_PARITY_SEED=<seed>` repeats the run.

### Failing inputs are kept

When an input fails, the test shrinks the input itself, field by field, until no simpler one
fails, so a bug that starts at 5,000 is reported at exactly 5,000 in every language. An
`evaluate` that panics or throws counts as a failure too. In TypeScript and Python each call
gets its own copy of the input, and the message says so when a failing `evaluate` changed it.

The test does not write to `specs/`. It appends the shrunk input to the file that
`BLUFFPROOF_PARITY_FAILURES` names, and `verify` adds it to `specs/corpus/<slug>.jsonl` once
the suite has ended: one input per line, no duplicates. Only a failed run adds a line, so
saving never changes the inputs of a run that passes. Later runs compare the lines
before anything else, in every language.

Commit the file. `verify` never removes a line, and the agent hook asks before an agent edits
or deletes the file. A line that does not match the feature's inputs, for example after a field
was renamed, fails `verify` with the file and the line number, and so does a corpus file whose
feature is gone.
A feature whose combinations are all compared in every run has no corpus.

Cargo does not run a test file that `autotests = false` turns off, or whose name a `[[test]]` entry
gives to another file. `verify` fails when `Cargo.toml` does that to a generated parity test. The
report lines that a suite writes do not show which file wrote them. In a project that others can
change, compare the test and build configuration with
[`check-approved`](../reference/cli.md#check-approved) first.

## What is proven and what is tested

The Lean stages establish that each spec module's theorems hold for its model under Lean's
kernel and the three standard axioms, with no `sorry`, `axiom`, `opaque`, `unsafe`,
`@[implemented_by]` or `@[extern]` in the path.

Your implementation is tested, not proven. Oracle Parity checks it against the model on the
inputs your generators produce and the fixtures you replay. For a compiled feature those
include the values at every constant of the model.

### Mistakes parity can miss

A passing run means that no compared input showed a difference. We measure what that is worth
by planting mistakes in correct implementations and running `verify`. The set has 43 mistakes
in Rust, TypeScript or Python code for four features and 17 in TypeScript code for eleven
others:

| Planted mistake | Found |
|---|---|
| `>` for `≥`, off by one, wrong or missing sign, at constants of the model | always |
| Lengths up to the caps above, also counted in bytes or UTF-16 units | always |
| Sums of a list, order, duplicates and neighbours in a list | always |
| Case, white space, CRLF, NUL and Unicode normalization | always |
| A boundary that is wrong for one enum value, or for two or three fields at constants at once | always |
| Products, percentages computed with floating point, 32-bit overflow | always |
| One value that no rule mentions, such as `amount == 777` | only by chance |
| Large numbers with a rare remainder, such as `used % 512 == 77` above a million | only by chance |

These kinds can still pass, so look for them in review:

- a special case for a value or a text that is in neither the model, the theorems nor the
  feature
- a rare pattern in large numbers or long text, such as one remainder in many
- a mistake that needs four or more fields at certain values at once, or three when the model
  has many constants
- strings above 10,000 characters and arrays above 5,000 items, unless a sum or a neighbour
  shows the mistake earlier
- constants that `verify` cannot read as a number, for example one computed from an input
- anything outside the result of `evaluate`: time, files, network, other threads, state kept
  between calls, and how much time or memory the code takes
- code that is written to deceive the test. It runs in the test's process, so it can ask the
  oracle itself and copy the answers. The record that a test finished stops accidents and
  simple tricks, not that.

`formal/Main.lean` and `formal/Specs/OracleWire.lean` carry no theorems. The JSON decoding
and dispatch in them, Lean's compiler and runtime, the `leanchecker` binary, and the test
assertions calling your code and comparing replies are part of the trusted base. `verify`
compares each `actual` value in `BLUFFPROOF_PARITY_REPORT` with the oracle's own answer, but
the suite's `evaluate` adapter produces that value, so the adapter stays in the trusted test
harness. So is
the spec itself: a theorem proves what it states, and a person has to read the statement
to know it states the right thing. `verify` makes sure that common words such as `100`, `≤`,
`min` and `true` keep Lean's meaning in it. Functions, types, instances and coercions the project
declares for its own types mean what their definitions say, so read those too.
