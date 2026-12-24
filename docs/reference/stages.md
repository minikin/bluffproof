# Verification stages

`bluffproof verify` runs these checks in order and stops at the first one that fails.
[How it works](../explanation/how-it-works.md) explains why each exists. This page has the
exact rules.

| Check | `Failed stage:` name | Fails on |
|---|---|---|
| [Lake configuration](#lake-configuration) | `Forbidden Scan` | A setting or dependency that is not on the allowed list |
| [Forbidden Scan](#forbidden-scan) | `Forbidden Scan` | A forbidden word in a `.lean` file |
| [Spec Discovery](#spec-discovery) | `Spec Discovery` | A rule without a theorem, or generated files that do not match the feature |
| [Lake Build](#lake-build) | `Lake Build` | A type error, a scenario that the model gets wrong, or any warning |
| [Kernel Check](#kernel-check) | `Kernel Check` | A compiled proof that Lean's kernel rejects |
| [Axiom Audit](#axiom-audit) | `Axiom Audit` | A disallowed axiom, code that replaces the model, or a theorem that says nothing |
| [Scenario replay](#scenario-replay) | `Corpus` | The built oracle answers a scenario wrongly. Only for Gherkin features and OpenSpec capabilities. |
| [Oracle Parity](#oracle-parity) | `Oracle Parity` | A suite that fails, or that did not compare enough |
| [Strength](#strength) | `Strength` | A score below `[strength] min_percent`, or none at all. Without that setting it never fails. |

`--proof-only` stops before Oracle Parity. Its build covers every declared library and
executable, so `Main.lean` and the oracle are compiled too. A passing run prints
`Lean proofs passed. Oracle parity skipped.`

`lake build` may run for 30 minutes and every other Lean process for 10 minutes. At the limit
`verify` stops the process with all its children and fails. `BLUFFPROOF_LEAN_TIMEOUT` sets one
limit in seconds for all of them.

## Forbidden Scan

The scan covers every `.lean` file under `formal/` and in its path dependencies. It first blanks out comments, string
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
not watch. An `import` names a module: one that is a path, such as `import «/data/Order»`, is refused
too, because Lean would read a compiled file that nothing checks. None of the allowed commands can add syntax, so the build reads each file the same way
as this check did. Characters that a reader cannot see and letters of another alphabet that look
like ASCII letters are refused too. A quoted name such as `«größe»` with a letter outside
ASCII, with a space at an end, or with other spaces between the words of another name must be a field or an enum value of a feature. The Axiom Audit fails when a module was built from a file
that this check did not read.

## Spec Discovery

Before Lake runs, `verify` lists the spec modules. Every `formal/Specs/<Name>.lean` other
than `OracleWire.lean` is a spec module and needs a paired `formal/Specs/<Name>Check.lean`
holding one `#print axioms` line per public theorem. A theorem marked `private`, `local` or
`scoped` needs no line there, but the Axiom Audit still checks it. Discovery counts the
public theorems and the `example` declarations it finds, which are the numbers in the
report header.

For each Gherkin feature or OpenSpec capability, discovery also checks that the
generated Lean and parity test
blocks match the feature, that `formal/lakefile.toml`, `formal/Specs.lean` and
`formal/Main.lean` keep their generated form without extra definitions or routes, that
every `Rule:` has its own public theorem, that no two features resolve to the same Lean
module or oracle route, and that no public
theorem's conclusion is textually trivial, such as `evaluate input = evaluate input`.
[Rules for theorems](#rules-for-theorems) lists the messages.

## Lake Build

`lake build --wfail` compiles the `Specs` library and the `bluffproof-oracle` executable,
which are the two default targets in `formal/lakefile.toml`. Every `example` is elaborated
here, so a worked case such as
`example : evaluate { value := 3 } = { result := 3 } := by decide` that does not hold
fails the build. `--wfail` turns every warning into a failure.

When a generated example fails, `verify` runs the model on that scenario. `BP211` shows the result
beside the expected one. `BP202` says that the result is right and that Lean could not compute it in
a proof.

Before the build, `verify` compares each file that Lake built before with the hash in Lake's record of it. Lake
itself compares only the inputs. A file that differs is removed with a warning, and built again. The
oracle is always linked again, and must then be the file that Lake recorded.
[Build caches](../explanation/trust-boundary.md#build-caches) says what this does not find.

## Kernel Check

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

## Axiom Audit

`verify` runs a Lean program that imports only the toolchain and loads the compiled modules
as data. No code of the project runs in it. The program reports every theorem with the
axioms it depends on and every declaration that breaks a rule, and ends with a record that
counts the others, so output that was cut short fails. It refuses compiled files that do not
belong to their module, before the Kernel Check reads them. It takes each theorem from the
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
- Lean's parser or the compiled module has a public theorem that discovery did not find, or a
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
- a public theorem of a feature's module is [vacuous](#rules-for-theorems). Its name plays no part:
  every theorem written in the source is checked, also `eq_1` or `SpecInput.valid`.
- a feature's decoder is not the generated one. The generated
  `Specs.<Module>.evalWireJson` calls `_root_.Specs.<Module>.evaluate` by its full name. The
  audit walks the constants it uses and reports `INVALID_WIRE:<module>:<reason>` when it
  does not reference `Specs.<Module>.evaluate`, when it reaches a declaration of the module
  outside the `GENERATED TYPES` block, such as a handwritten `FromJson` or `ToJson`
  instance, or when it uses a declaration from a module
  other than Lean, `Std` or `Specs.OracleWire`.

The last two checks and the ones below elaborate and run tactics, which need the simp lemmas and
instances of the project. They run in a second process, only after everything above has passed,
and can only add failures.

### Rules for theorems

Spec Discovery checks the first rule before Lean builds anything. The audit checks the second
on the compiled theorems of a Gherkin feature or an OpenSpec capability.

1. **One theorem per rule.** Every `Rule:` has its own public theorem in the module's
   namespace. It is named `rule_<k>_<title in snake_case>`, or the line right above it is the
   comment `-- Rule <k>: <Title>`. Two rules cannot share a theorem. A missing one fails with
   `missing a distinct public theorem for Rule 2: <title> (expected rule_2_<title> or an immediately preceding rule annotation)`.
   A conclusion that is `True`, or that has the same text on both sides, fails with
   `public theorem <name> has a tautological conclusion`.
2. **No vacuous statement.** The audit puts an arbitrary function in the place of `evaluate`. A
   theorem that still holds then says nothing about the model. The audit reports
   `VACUOUS_THM:<theorem>:<reason>`, followed by the part that is empty and what to state instead:

   | Reason | The statement |
   |---|---|
   | `missing model reference` | Never applies `evaluate` itself, or only in an assumption that says nothing. A copy of `evaluate` under another name, or a definition that applies it, does not count. |
   | `missing universal input parameter` | Applies `evaluate` only to inputs that are written out, as in `(evaluate { cost := 2, limit := 10, used := 8 }).allowed = true` or under `(h : input = { cost := 2, limit := 10, used := 8 })`. Scenarios belong in the feature. A claim that some input exists, such as `∃ input, (evaluate input).allowed = true`, is an example too: name the input, as in `evaluate { input with cost := 0 }`. |
   | `contradictory hypothesis` | Has assumptions that no input meets, such as `input.cost < 0` for a `Nat`, two fields of a structure that exclude each other, or an enum that is none of its values |
   | `tautological conclusion` | Holds for any function in the place of `evaluate`. Examples: `(evaluate input).remaining ≤ (evaluate input).remaining + input.cost`, a conclusion that lists every value of an enum, `a = b → evaluate a = evaluate b`, or a theorem that assumes its own rule for all inputs |
   | `same statement as <theorem>` | Is the statement of another rule of the feature, apart from the names of its variables |

   The audit looks for a proof with the arbitrary function in two ways. It gives the project's own
   proof to Lean's kernel again. Then it runs `omega`, `simp_all`, `decide` and `grind` itself, after
   it has unfolded the non-recursive definitions of the project, taken structures apart and split up
   to 48 combinations of enums, booleans and optional values. For a recursive function it also uses
   the function's equations and up to 12 theorems of the project about it. Each try, and all tries for
   one theorem together, have a fixed limit of work that does not depend on the speed of the computer.
   A search that reaches the limit finds nothing, so it never refuses a theorem.

   A conclusion with several parts, joined by `∧` or the fields of a structure, passes when one part
   says something about the model.

A theorem marked `private` is a helper lemma. It is exempt from both rules and does not count
for a rule. Its axioms are still audited.

These checks reject statements that say nothing, as far as they can find it. They cannot tell whether
a statement says everything that the rule means. [Empty theorems a reviewer must
find](../explanation/trust-boundary.md#empty-theorems-a-reviewer-must-find) lists what gets through.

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
- a declaration has a name that a reader could take for another one (`NAME:`). The whole name
  counts, whatever the arguments are, so `Specs.Clamp.true`, `Specs.Clamp.not`, `Specs.Clamp.insert` and
  `Specs.Clamp.Nat.add` are all refused. So is one that hides a declaration of an outer namespace.
  Local functions in `where` and `let rec` follow the same rule. A `structure` or `inductive`
  without parameters may be called `Task`, `Stream`, `Vector`, `Id` or `Option`, because Lean's type
  of that name needs an argument and cannot stand in its place. Its constructor and fields must
  still differ from Lean's, so `structure Vector`, which declares `Vector.mk`, is refused.
- the text writes a member of a type of the project without its type, and Lean or an outer namespace
  has something of the same name (`NAME:`). Lean reads the text of `theorem Money.rule_1` and
  `def Money.half` as if it stood in the namespace `Money`, so a plain `min` there means `Money.min`
  when that exists. This counts for theorems whose names a statement uses, too. `Money.min`, `price.min other` and `.none` show which one is meant, so such
  members are fine. After `open Money`, a plain `min` is not. A member that hides one of the type behind an
  abbreviation or of a parent structure is refused as well.
- a variable has the name of a type, a constructor or, when it is a function, of any function
  (`NAME:`). A variable such as `(min : Nat)` is fine.
- a statement or a definition takes an instance such as `[Add Nat]`, or a statement uses `letI` or
  `haveI` (`INSTANCE:`).

These need a reader, because nothing in Lean says that they are wrong: what a definition such as
`IsSorted` says, and what `==`, `≤`, `+`, a number or a coercion means for a type that the project
declares. A `Decidable` instance needs none, because it carries a proof.

A spec without a feature file has no fixed form, so less can be compared. The checks of
statements, instances and names apply to it. When it declares `evaluate`, that function may have
no instance argument, and an `evalWireJson` beside it must use it. Whether the decoder passes the
right input to the model, and returns its result unchanged, is for a person to read.

## Lake configuration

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

A dependency must be a `path` dependency inside the project, outside `specs/`, the build directory and
directories the verification stamp skips such as `target` and `docs`. Its Lake configuration and Lean sources
follow the same rules as yours. `verify` does not support Git and registry dependencies. Copy
the package into the project, for example as a Git submodule. That does not help for a package
that defines tactics or macros, such as Mathlib, because the scan rejects them.

A Lean toolchain in the project, as `bluffproof toolchain --local` installs it, is used and
trusted like the project's other files. Whoever can change the project can replace it with one
that accepts any proof, so the report names the path of the toolchain and warns when it is in the
repository. `verify --fresh` uses only a toolchain outside the repository.

`formal/lean-toolchain` must name an official Lean release, such as
`leanprover/lean4:v4.36.0`, `leanprover/lean4:stable` or a nightly.

## Scenario replay

For each feature, `verify` sends every scenario to the built `bluffproof-oracle` under the
full slug, such as `01-clamp`, and under the alias without its numeric prefix, `clamp`, and
expects exactly the feature's output as one JSON line. Each request list ends with
`{"__bluffproof_probe__": null}`, which must get `{"error":"<message>"}`. One oracle process
answers each route. It has 30 seconds, plus a little for each request. The Lake
Build `example` checks prove that `evaluate` returns each output. The replay checks that the
compiled oracle, its generated dispatch in `formal/Main.lean` included, returns the same
JSON values on the wire, within the time limit. A failure stops the run under `Corpus`, before any suite starts.

## Oracle Parity

`verify` runs each selected suite against the built oracle and checks what the suite compared.
[Parity evidence](evidence.md) has the minimums, the inputs and how counterexamples are found.
[Configuration](config.md) says which suites run.

### The oracle binary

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
`formal/Main.lean` and `formal/Specs`, so with Gherkin features such a configuration fails
with `Compiled features need the generated layout: ...`.

`BLUFFPROOF_ORACLE_BIN` or `LEAN_ORACLE_BIN`, when set, replaces the built binary.
Bluffproof did not build an override and cannot tell which source did, so `verify` prints
`warning: Oracle Parity used BLUFFPROOF_ORACLE_BIN=<path>, source not checked: ...` on
stderr, adds the note to the report as `Parity oracle override:` and to the JSON report as
`oracleOverride`. When the override's bytes differ from the oracle the run built, the note
says so, and the run's verification stamp has `"complete": false`. With `--require-suites` or
`require_suites = true`, such an override fails the run before any suite starts.

### Oracle routes

For a hand-written spec, replies count only on routes proven to evaluate it. `verify` reads the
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
instead of counting replies another spec produced.

## Strength

After every other check has passed, `verify` puts small faults into copies of the model and counts
how many of them the compared inputs would notice. [Strength score](evidence.md#strength-score)
says which faults it tries and how to read the result. It also warns when
[no rule or scenario excludes a fault](evidence.md#answers-that-the-rules-leave-open). That warning
never fails a run.

The score cannot turn a failure into a pass. It starts only when nothing has failed, runs in a
process of its own, and changes neither the evidence nor the proof cache. When it cannot be
computed, the result of the run stays as it was and the report says why there is no score. The one
way it can fail a run is `[strength] min_percent`: the stage is then `Strength`, the exit code 13, and
no verification stamp is written. The code is `BP305` for a score that is too low and `BP306` for a
spec without one, with a part of the model that no compared fault changes, or with a limit that no
input reaches. [Threshold](evidence.md#threshold) has the details.
