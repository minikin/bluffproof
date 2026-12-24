# Troubleshooting

Each entry starts with the text `bluffproof` prints. In `human` output it follows a
`Failed stage:` line, under a heading such as `Lake Build details:` or
`TypeScript suite details:`. Search this page for the message, or start from the stage:

| `Failed stage:` | Go to |
|---|---|
| `Toolchain` | [Toolchain](#toolchain) |
| `Forbidden Scan`, `Spec Discovery`, `Lake Build`, `Kernel Check`, `Axiom Audit` | [Lean stages](#lean-stages), then [Gherkin features](#gherkin-features) |
| `Corpus` | [Gherkin features](#gherkin-features) |
| `Oracle Parity` | [Oracle Parity](#oracle-parity). For a `Counterexample`, see [Work with failing inputs](guides/failing-inputs.md). |
| `Config`, `Output`, `Stamp` | [Configuration and flags](#configuration-and-flags) |
| None: an agent was refused, asked or sent back | [Agent hooks](#agent-hooks) |

## Toolchain

**`no Bluffproof project here: <dir> has no formal/ directory.`** (`BP017`, exit 2) `verify`
and `doctor` ran outside a project. Change to the project, run `bluffproof compile` when
the project already has features or OpenSpec capabilities, or start one with `bluffproof init <slug> --bdd`. In such a
directory `compile` writes nothing and says that there is no feature.

**``'lake' not found. Install Lean 4 (leanprover/lean4:v4.36.0) with `bluffproof toolchain --local`.``**
`verify` checks `$BLUFFPROOF_ELAN_HOME/bin` when set. Otherwise it looks in `.elan/bin`
at the repository root, then `$ELAN_HOME/bin`,
then `.elan/bin` in a parent directory up to the enclosing git checkout, then
`~/.elan/bin`, then `PATH`. Run `bluffproof toolchain --local` to install into `.elan/`,
or `bluffproof toolchain` to install into `$ELAN_HOME` or `~/.elan`. The run exits with 2.

**`doctor` prints `Not ready:`.** The rest of that line is the first problem. `lean is missing`
or `lake is missing` means `bluffproof toolchain --local` has not finished: elan may be
present while the pinned toolchain is not downloaded yet. `pinned toolchain <name> is not
installed` means elan is present but `formal/lean-toolchain` is not in `elan toolchain list`.
`toolchain --local` downloads that toolchain and does not return until `lean --version` and
`lake --version` both succeed for the pinned toolchain. Those checks use `elan run`, so a
default toolchain that does not match the pin is not enough. A global `bluffproof toolchain`
installs into `$ELAN_HOME` or `~/.elan` and checks the same commands there. When `lean` or
`lake` is on `PATH` but `--version` fails, `doctor` still ends with `Not ready:`. A missing
`--config` file does too. When the last line is `Ready.`, Lean, Lake, the oracle and
the selected suites are all available.

**`Git tracks .elan/bin/elan, so the Lean toolchain at <path> comes with the repository`.** Someone
committed the toolchain. Whoever did could have changed it to accept any proof, so `verify` and
`doctor` do not run it. Take it out of Git with the command in the message, add `.elan/` to
`.gitignore`, delete the directory, and run `bluffproof toolchain --local`.

**`<project>/.elan is a symbolic link`** or **`<project>/.elan already exists, and without a Git
repository nothing shows whether it came with the project`**, from `toolchain --local`. Remove the
link or the directory and run the command again, or set `BLUFFPROOF_ELAN_HOME` to a directory
outside the project.

**`lean: in the project, not run`** in `doctor`. The toolchain is inside the repository, as after
`toolchain --local`. `doctor` never runs a program from there and checks only that the files of the
pinned version exist. `verify` does run it.

**A Lean build is slow the first time in CI.** Lake compiles every module once. The GitHub
Action caches `~/.elan` and `formal/.lake`, so later runs rebuild only changed modules.

## Lean stages

**`Forbidden Lean construct scan failed:` followed by `formal/Specs/Foo.lean:42: forbidden 'native_decide'`.**
Replace the construct. `decide`, `rfl`, `simp` and `omega` cover what `native_decide`
was doing in every spec of the spec library. For `partial`, give the function a structural or
`termination_by` measure. The full list is in
[Forbidden Scan](reference/stages.md#forbidden-scan). Keywords inside comments and
string literals are ignored, so a match means the token is in code.

**`unterminated Lean block comment` or `unterminated Lean string literal`.** The scanner
could not find the end of a `/-` comment or a string in the file named before the message.

**`Lean spec directory not found: <repo>/formal/Specs`.** `verify` runs from the nearest
directory above the current one that holds `formal/lakefile.toml`, a regular `specs/`
directory with at least one regular `.feature` or `.feature.md` file, or `.git`. Run it
from inside the project, or scaffold `formal/` with `bluffproof init`.

**`Spec discovery failed:` followed by `missing paired check module formal/Specs/FooCheck.lean`.**
Every `.lean` file under `formal/Specs/` other than `OracleWire.lean` is treated as a spec
module, subdirectories included, and needs a `<Name>Check.lean` beside it. For a helper
module with no public theorems, a check module that only imports it is enough. Otherwise,
move the helpers into the spec module that uses them.

**``missing `#print axioms Specs.Foo.bar` ``.** Add that line to `formal/Specs/FooCheck.lean`.
When the message also says which name the check module still holds, a theorem was probably
renamed: restore its name. If `bar` is a helper rather than a contract theorem, mark it `private`. The Axiom Audit
still checks the axioms of a private theorem.

**`no matching spec modules discovered under formal/Specs`.** `formal/Specs/` holds no spec
modules, or `--spec` matched none. `--spec` is a case-insensitive substring of the module
name (`Specs.TokenBucket`) or the file stem (`TokenBucket`), not of the slug
(`token-bucket`).

**`lake build --wfail failed:`.** Lake's own output follows. Fix the first error. Warnings
fail the build too: an unused variable or a deprecated name is enough. A failing `example`
shows the unsolved goal at its line.

**`rule "<title>" is proved, but Lean warns about its theorem: ...`.** The proof is accepted
and the warning is not. For a variable that is not referenced, remove that hypothesis from the
theorem, or use it.

**`leanchecker failed:`.** The output names the module and carries the checker's stderr. Read
that first: the same heading covers a checker that fails to start, runs out of time, or exits
nonzero for another reason.
Only when the checker reports a rejected declaration did the kernel reject a proof that the
elaborator accepted, which is worth reporting to the Lean project with that module.

**`... does not belong to the compiled module Specs.Foo, ...`** (`BP209`, exit 11) A file such as
`Foo.olean.private` is beside a compiled module that is no `module`, or the parts of a `module`
do not fit together. `leanchecker` would read another proof there than Lean does. Lean and Lake do
not write such files, so find out what did. Then run `lake clean` in `formal/`, or
`bluffproof verify --fresh`.

**`the compiled module Specs.Foo holds a declaration that the kernel check would not read: ...`** (`BP209`,
exit 11)
Something other than Lean changed the compiled module. Find out what did, then run `lake clean` in
`formal/`, or `bluffproof verify --fresh`.

**`Git tracks formal/.lake/<file>, which is in a build directory of Lake`** (`BP208`, exit 11)
Someone committed compiled files. Lake uses them again without a look at your sources, so whoever
wrote the commit could have put another proof there. Run `git rm -r --cached formal/.lake`, or name
the `buildDir` in the message instead, delete the directory, and add it to `.gitignore`.

**`theorem 'Specs.Foo.bar' uses disallowed axiom 'Lean.ofReduceBool'`.** Only `propext`,
`Classical.choice` and `Quot.sound` are allowed. `Lean.ofReduceBool` is the axiom behind
`native_decide`. The scan forbids `native_decide`, so this appears only when something else
produced the declaration. `declaration` in place of `theorem` means a definition uses the axiom.

**`theorem 'Specs.Foo.bar' uses disallowed axiom 'sorryAx'`.** A proof depends on `sorry`,
possibly through a definition in another module. The audit follows the declarations
each theorem uses, so a theorem whose name merely contains `sorryAx` passes. A `sorry` in a
`private` helper theorem fails the same way.

**`missing audit records for theorem(s): Specs.Foo.bar (Specs.Foo)`.** The audit found no
compiled theorem for each one named, shown with the module that declares it. It looks a theorem
up only among its own module's declarations, so a name that the source scan read but Lean
declared differently ends here. Check that the declaration in the source carries the name
the theorem has after elaboration.

**`ambiguous axiom audit: theorem Shared.sound resolves to 2 declarations in Specs.Basic`.**
The module declares a public and a private theorem with one name, so the audit cannot tell
which one the source means. Rename one of them.

**`malformed audit line: <line>`**, **`the audit did not finish: its completion record is missing`**
or **`the audit's records do not match its completion record`.** The audit program printed
something `verify` does not expect, so it stops rather than guess. Check that
`formal/lean-toolchain` names a release Bluffproof supports, and report the output if it does.

**`Specs.Foo proves nothing: it needs at least one theorem about its model`.** The spec has no
theorem, or only trivial private ones. State a property of the model and prove it.

**`theorem 'Specs.Foo.bar' in Specs.Foo states nothing about the model: ...`.** The conclusion
holds by its form alone, such as `True`, `x = x`, or a repeated hypothesis. State a property
of the model, or write `private theorem` if it is only a helper lemma.

**`formal/Specs/Foo.lean:12: <construct> is not allowed in a project's Lean file. ...`.** The
construct can change what later text means, hide an error, or read a file that Lake does not
watch. The message says what to write instead. The most common ones:

| Construct | Write instead |
|---|---|
| `notation`, `infixl`, `macro` | A `def` or `abbrev` that you call by name |
| `variable`, `include`, `omit` | The binders in each declaration |
| `local instance`, `scoped instance`, `attribute [instance]` | An `instance` for a type you declare |
| `open ... renaming`, `export` | `open` and the declared name |
| `#guard_msgs`, `#eval` | An `example` that states the result |
| `include_str` | The text itself |
| `«…»` with a letter outside ASCII, a space at an end, or the words of another name with other spaces | A name of the feature, or an ASCII name |

[Forbidden Scan](reference/stages.md#forbidden-scan) lists what is allowed.

**`INSTANCE:Specs.Foo.instOfNatNat:it is for ..., which names no type of the project, ...`** or
**`` INSTANCE:Specs.Foo.instBEqOut:`BEq Out` already has the instance ..., so this one changes what the same text means. ... ``**
An instance decides what a number, `=`, `≤` or `+` means. Declare one only for a `structure` or
`inductive` type of your own, and only one of each kind. To give a number another meaning, wrap
it, as in `structure Cents where value : Nat`. To keep a handwritten `BEq`, remove `BEq` and
`DecidableEq` from the `deriving` clause.

**`` NAME:Specs.Foo.min:the text `min` means this declaration and hides `Min.min` of Lean. ... ``**
A reader takes `min` for Lean's function, but the text means yours. Rename your declaration, or
make it a member of a type of yours, as in `def Money.min`, and write `Money.min` wherever you use
it. Rename a type, for example to `ResultState`. Names that models often use and Lean has
too: `insert`, `get`, `set`, `max`, `min`, `not`, `id`, `compare`, `modify` and `default`.

**`` NAME:Specs.Foo.Color.none:line 12 of Specs.Foo writes `none`, which means this declaration and not `Option.none` of Lean. ... ``**
An enum value or a member was written without its type. Write `Color.none`, or `.none` where the
type is known. In `theorem Color.rule_1` and `def Color.next` Lean looks in `Color` first, so a plain
`none` means `Color.none` there as well. The same error appears for a function that calls itself by a
short name that Lean also has: inside `def Tree.insert`, write `Tree.insert`.

**`` NAME:Specs.Foo.rule_1_...:its variable `not` hides `Bool.not` of Lean. ... ``** Rename the
variable in the theorem or definition.

**`STATEMENT:Specs.Foo.rule_1_...`**, **`INVALID_MODEL:Specs.Foo.evaluate:...`** or
**`EXAMPLE:Specs.Foo:...`.** The compiled theorem, model or example differs from what its text says
on its own. State every hypothesis in the theorem, and give `evaluate` exactly the type
`SpecInput → SpecOutput`.

**``the oracle's `main` uses 'Foo.reply' from Foo. ...``** The oracle may use only its own module,
`Specs.OracleWire`, Lean and the `evalWireJson` of each spec, so that every reply comes from a
model with proofs. Move the code into the oracle's module or into the spec.

**`declaration 'evaluate._redArg' in Specs.Foo uses a name the Lean compiler reserves, ...`.**
The compiler runs a definition with such a name in place of the one it extends. Rename it.

**`Specs.Foo registers an entry with the Lean extension '<name>', which is not known to be harmless data. ...`**,
**`declaration '<name>' in Specs.Foo uses Lean's elaborator, ...`** or
**`forbidden macro in Specs.Foo: ...`.** Models and proofs cannot contain code that runs while
Lean checks them. Remove the attribute, command or declaration. The first message can also
follow a move to a Lean release newer than Bluffproof knows. Pin `leanprover/lean4:v4.36.0` or
update Bluffproof.

**``formal/lakefile.toml: `moreLinkArgs` is not an allowed Lake setting. ...``** or
**`` `leanOptions` sets `debug.skipKernelTC`, which is not an allowed option. ...``** Remove the
setting. [Lake configuration](reference/stages.md#lake-configuration) lists the allowed ones.

**`formal/lakefile.lean is not supported. ...`.** Lake runs that file as a program. Convert it
with `cd formal && lake translate-config toml` and delete it.

**``formal/lakefile.toml: dependency `<name>` is not a path dependency. ...``** `verify` checks
the source of every package it builds. Copy the package into the project and require it with
`path`. A package that defines tactics or macros, such as Mathlib, fails the Forbidden Scan
even then.

**``module root `<name>` is built in both <a> and <b>, so Lean cannot tell them apart. ...``**
Two packages build modules under one top-level name. Rename one, and run `lake clean` in
`formal/` when the clash is with old build output.

**``formal/lean-toolchain names `<toolchain>`, which is not an official Lean release. ...``** Use a
release such as `leanprover/lean4:v4.36.0`.

**`` `lake build --wfail` timed out (1800s limit)``**, **`the Lean audit timed out (600s limit)`** or
**`leanchecker timed out (600s limit)`.** Look for a proof or definition that does not finish.
If the project needs more time, set `BLUFFPROOF_LEAN_TIMEOUT` to a number of seconds.

**`The process ended with signal: 9 (SIGKILL). The system may have stopped it because memory ran out.`**
The operating system stopped Lean, so `verify` exits 1 and says nothing about the proofs. Close other programs, avoid running several `verify` commands at
the same time, or use a machine with more memory. Then run the command again.

**`the build output changed during the run, so nothing is proved. ...`** (`BP003`, exit 1) Something wrote to
`formal/.lake/build` while the checks read it, for example an editor that builds the project after
you save a file. Run `verify` again when it is done.

**`Lean could not read the compiled modules, so nothing is proved. ...`** A file in
`formal/.lake/build` is damaged. Run `lake clean` in `formal/`, or `bluffproof verify --fresh`.

**`warning: 1 build outputs in formal/ differ from Lake's record of them. ...`** Something other than Lake
changed files in `formal/.lake/build`, such as a restored cache or a copied directory. `verify`
built them again. When you did not expect it, find out what writes there.

**`Lean cannot compute scenario "..." in a proof, although the model returns the expected ...`.** The
model is right. Lean stops at a function whose recursion ends by a measure, or at text functions of its library.
Above the examples, write `attribute [simp] f` for each recursive function `f` that `evaluate`
uses, or prove the step it stops at as a `@[simp] private theorem`. Functions that recurse on a
smaller part of their argument need neither.

**A Lean message that advises `set_option`.** That command is not allowed in a spec. Set the option
under `[leanOptions]` in `formal/lakefile.toml`, as in `maxRecDepth = 2000`.

**`elaborated private theorem 'Shared.sound' in Specs.Basic is missing from the axiom audit`**
or **`elaborated public theorem 'Specs.Foo.bar' in Specs.Foo is missing from audited Check coverage`.**
The compiled module declares a theorem that the source scan did not find, such as
`open Nat in private theorem Shared.sound ...` on one line, or one a macro produced. Start
the declaration on its own line with `theorem` or `private theorem`.

**`forbidden runtime initializer, export, @[implemented_by], or @[extern] attribute on 'Specs.Foo.fast'`.**
The compiled module carries `@[implemented_by]`, `@[extern]`, `@[export]`, `@[csimp]`,
`@[init]` or `@[builtin_init]`, or a `builtin_initialize` declaration. Each one replaces or
adds code that runs in the oracle, so it would not run the model the theorems are about.
Remove it. The Forbidden Scan usually catches these first in the source, as
`formal/Specs/Foo.lean:12: forbidden 'csimp' attribute` or `forbidden 'builtin_initialize'`.
An ordinary identifier named `init` outside an attribute is fine.

## Gherkin features

**``formal/Specs/Clamp.lean is out of sync. Run `bluffproof compile`.``** `compile --check`
and the Spec Discovery stage of `verify` print this when a generated block no longer
matches `specs/01-clamp.feature.md`. Either the feature changed after the last compile, or
someone edited a generated block by hand. Run `bluffproof compile`. To change a generated
type, decoder or example, change the feature: `compile` overwrites the block on every run.
The same message can name `formal/Specs/OracleWire.lean` or a parity test such as
`tests/01_clamp.oracle.test.ts`. It also names a formal entrypoint that left its generated
form: `formal/lakefile.toml` when it differs from the shipped lakefile, `formal/Specs.lean`
when it holds anything besides `import Specs.<Module>` lines, and `formal/Main.lean` when it
gains a definition, a statement or a route that `compile` did not write. `compile` rewrites
all three. When it cannot parse a `Main.lean` dispatch arm, it prints the same message for
`formal/Main.lean` itself, and you remove the arm by hand. For a parity
test it also appears after you add vitest, `fast-check`, `proptest` or `hypothesis`,
because the generated imports change, and when the test for a manifest at the project root
does not exist yet, such as `tests/test_01_clamp_oracle.py` after you add a
`pyproject.toml`. `compile` writes the missing test, rewrites the generated blocks and
keeps your `evaluate` adapter. A `[suites]` table in `.bluffproof.toml` turns off the
per-manifest tests.

**``reading <repo>/formal/Specs/Clamp.lean: No such file or directory (os error 2). Run `bluffproof compile`.``**
A feature exists without its Lean module. `compile` creates it.

**`specs/01-clamp.feature.md: line 12: <message>`.** The feature does not parse, or its
bindings do not form one schema. A classic `specs/01-clamp.feature` reports the same
messages.

| Message | Fix |
|---|---|
| `expected Feature:`, or `expected # Feature:` in a `.feature.md` file | Only comments and `@slug`, `@enum`, `@int`, `@optional` or `@range` tags may come before `Feature:` or `# Feature:` |
| `has the value` followed by text and `If you mean that exact text, quote it` | The text has no quotes and could be misread. Write the value the message suggests, or put it in double quotes. [Text without quotes](reference/gherkin.md#text-without-quotes) has the rules. |
| `no step uses the Examples column "ok"` or `appears only in text that is not checked` | Use `<ok>` in a `Given` or `Then` value, put it in the scenario title if it is a note, or delete the column |
| `reads as a value, but When text is not checked` | Move the value to a `Given` step. If it is not a value, reword it: `When the checkout is submitted` is fine. In OpenSpec the message says `WHEN`. |
| `reads as a value, but this step takes its values from the table or JSON under it` | Move the value into the table or the JSON, or reword the text above it |
| `a table under a step has two columns and starts with` | Add the header `\| field \| value \|`. A list of things goes in a JSON block, as the message shows. |
| `reads as the value of the field "limit"` | Write the value itself. A scenario cannot refer to another field. |
| `a Given or When after a Then starts a second action` | Split the scenario in two, or move the step above the first `Then` |
| `which a reader cannot see or takes for a space` | Delete the invisible character. If it belongs in the text, write its `\u` escape in quotes. |
| `tags on a rule, scenario or table have no effect` | Delete the tag. Only `@slug`, `@enum`, `@int`, `@optional` and `@range` above the feature heading are read. |
| `Examples require a Scenario Outline` | Change the `Scenario:` above the table to `Scenario Outline:` |
| `When steps do not take DataTable or JSON attachments` | Move the table or JSON block onto a `Given` or `Then` step |
| `step has no preceding Given, When, or Then` | Start each scenario and background with `Given`, `When` or `Then`, not `And`, `But` or `*` |
| `scenario requires at least one Then binding` | Give the scenario an output, such as `Then result is 5` |
| `unknown Examples column <name>` | Add the column to `Examples:`, or fix the placeholder's spelling. For a literal `<`, write `\u003c` in quoted text. |
| `invalid or reserved Lean field name "match"` | Rename the field, for example to `matchValue`. Names are `camelCase` and cannot be common Lean keywords, such as `end`, `from`, `at`, `in`, `open` and `class`, or names that Lean declares for every type. |
| `is a name that Lean declares itself for every type` | Rename the `@enum` variant, such as `rec` or `casesOn` |
| `is negative; declare the field with` | Add the `@int(<field>)` tag the message names above the feature heading |
| `declare it with` followed by an `@optional` tag | The field is `null` in a scenario. Add the tag the message names above the feature heading. |
| `is not a supported number` | Use whole numbers up to 9007199254740991. Write decimals in minor units, such as cents. |
| `cannot infer the type of an optional value that is null in every scenario` | Add a scenario that gives the field a value |
| `has no binding` | A tag names a field that no scenario binds. Fix its spelling. `<field>[]` names the elements of an array. |
| `mismatched field keys` or `inconsistent value types` | Bind the same keys with the same types in every scenario. The message shows both values and where the other one is. |
| `the same input has contradictory scenario outputs` | Two scenarios give one input two outputs. Fix the one that is wrong. |
| `must be one of` | The value of an `@enum` field is not one of its variants |
| `Background must precede scenarios and occur once per scope` | Move the `Background:` above the first scenario of the feature or of its `Rule:` |
| `unterminated HTML comment` | Close `<!--` with `-->` on the same line when inline, or before the end of the file |
| `a Gherkin section heading must be a top-level Markdown heading with ASCII spaces, not inside a paragraph, list item, or blockquote` | A `## Rule:`, `### Scenario:` or other keyword heading sits in a list item, a blockquote or an indented paragraph continuation, or uses a no-break space after its `#` run. Move it to the start of its own line, after a blank line, with an ASCII space after the `#` run. |
| `a Gherkin section heading must use ASCII spaces around its keyword` | A no-break space or another Unicode space stands next to the keyword, as in `### Scenario Outline:` typed with a no-break space. Retype the spaces. |
| `a Gherkin keyword must not contain invisible characters` | A soft hyphen, zero-width space, word joiner, byte order mark or another invisible character sits inside or at the edge of a keyword, as in `Ru<U+00AD>le:`, so the line would read as prose. Retype the keyword. |

In a `.feature.md` file, a `Rule:`, `Scenario:` or other keyword line without its Markdown
heading, or a `Given`, `When`, `Then`, `And` or `But` step without a `-`, `*` or `+` list
bullet, is an error rather than a description. Write `## Rule: <title>`, `### Scenario: <title>` and
`- Given ...`. An `Examples:` table needs a `| --- |` separator row after its header row.

[Gherkin reference](reference/gherkin.md) has the full grammar and the Markdown form.

**`public theorem Specs.Clamp.rule_1_result_within_bounds has a tautological conclusion`.**
Spec Discovery rejects a public theorem in the module of a Gherkin feature whose conclusion is `True` or
an equation with the same text on both sides, such as the generated stub
`evaluate input = evaluate input`. State the rule as a property of the model, as in
[Write a spec](guides/writing-a-spec.md#3-write-the-model-and-prove-the-rules).

**`missing a distinct public theorem for Rule 2: High wins when the bounds cross (expected rule_2_high_wins_when_the_bounds_cross or an immediately preceding rule annotation)`.**
Every `Rule:` needs its own public theorem, named `rule_<n>_<title>` or placed directly
under a `-- Rule <n>: <title>` comment. A theorem was deleted, renamed without its comment,
made `private`, or shared between two rules. `bluffproof compile` appends a stub for every
rule whose theorem is gone.

**`INVALID_WIRE:Specs.Clamp:<reason>` in the Axiom Audit.** The compiled `evalWireJson`
no longer matches the decoder that `compile` generated, even though its block text does.

| Reason | Meaning |
|---|---|
| `missing evalWireJson definition` | The module has no `evalWireJson` definition |
| `evalWireJson does not reference Specs.Clamp.evaluate` | The decoder never calls the model |
| `evalWireJson uses handwritten declaration <name>` | The decoder reaches a declaration of `Specs.Clamp` from outside the `GENERATED TYPES` block, such as an `instance : FromJson SpecInput` or `ToJson SpecOutput` you wrote |
| `evalWireJson uses external declaration <name>` | The decoder reaches a declaration from a module other than Lean, `Std` or `Specs.OracleWire` |
| `<name> is not declared in its generated block` | `evalWireJson`, `SpecInput` or `SpecOutput` was written by hand instead |
| `the compiled evalWireJson differs from its generated text` | The text of the wire block means something else in this module than in the generated form |
| `evalWireJson does not use Specs.Clamp.evaluate, ...` | In a spec without a feature file, the decoder does not call the model that the theorems are about |

A handwritten `instance (priority := high) : FromJson SpecInput` placed above the wire
block, for example, fails as an `INSTANCE:` that differs from the derived one. Delete the instance. The derived instances in the types block are the ones the
wire format expects.

**`VACUOUS_THM:Specs.Clamp.rule_1_result_within_bounds:<reason>` in the Axiom Audit.**
The audit inspects every public theorem of a Gherkin feature after Lean elaborates it. The message
names the part that says nothing and what to state instead.

| Reason | Meaning |
|---|---|
| `missing model reference` | The theorem does not apply `Specs.Clamp.evaluate` itself, or only in an assumption that says nothing, such as `(h : evaluate input = out)` for an `out` that is not used. A theorem about a decoy definition with the same body does not count, and neither does one that applies `evaluate` only inside another definition. The message names that definition. |
| `missing universal input parameter` | Every input of `evaluate` is written out, as in `(evaluate { value := 5, low := 2, high := 10 }).result = 5` or under `(h : input = { value := 5, low := 2, high := 10 })`. The theorem says nothing about other inputs. State conditions on the fields instead. A claim that some input exists has the same problem. Name the input, as in `evaluate { input with low := 0 }`. |
| `contradictory hypothesis` | No input meets the assumptions, such as `input.high < 0` for a `Nat`, `input.low < input.high` next to `input.high < input.low`, or a structure with two such fields. The message names the assumption, or the ones that exclude each other. |
| `tautological conclusion` | The statement holds for any function in the place of `evaluate`, as `(evaluate input).result ≤ (evaluate input).result + input.low` does. It also holds when it lists every value of an enum, compares the results of equal inputs, or follows from an assumption about `evaluate` for every input. |
| `same statement as <theorem>` | Two rules of the feature have one statement. One of the rules is not stated. |

State which result `evaluate` gives, and for which inputs. "The same input gives the same result"
holds for every function, so it needs no rule. Do not assume a fact about `evaluate`: prove it in a
`private theorem` and use that in the proof.

Do not unfold `evaluate` in the proof to get a vacuous statement through. The audit searches for a proof
that does not need it, also through definitions and structures of your own. It can miss one, and [a
reviewer must find those](explanation/trust-boundary.md#empty-theorems-a-reviewer-must-find). Mark a helper lemma `private` to keep it out of this check. Its
axioms are still audited.

**``formal/Specs/ClampCheck.lean: missing `#print axioms Specs.Clamp.result_within_bounds` ``.**
You added or renamed a public theorem in the module of a Gherkin feature after the last compile. `bluffproof compile` regenerates
`formal/Specs/ClampCheck.lean` from the theorems in the module. If the message says that the
check module still names another theorem and you did not mean to rename it, restore that name.

**``formal/Specs/Clamp.lean is out of sync. Run `bluffproof compile`.`` from `compile` itself.**
`compile` needs the six marker lines in their original order: `-- BEGIN GENERATED TYPES`
and its `END`, then `-- BEGIN GENERATED WIRE` and its `END`, then
`-- BEGIN GENERATED EXAMPLES` and its `END`. A deleted or reordered marker leaves it nothing
to rewrite. Restore the markers from version control, or move your model and proofs aside,
delete the module and compile again. A module from an earlier release, with one
`TYPES AND WIRE` block and a `mutual` block, is converted without this error.

**`the generated files are written, but code outside them no longer fits the feature`.** The
feature changed, and a model or theorem you wrote still refers to the old version. Each line
below the message names a file, a line and the change to make. The generated files are already
up to date, so fix the code and run `bluffproof compile` again. See
[Placeholders and edited code](reference/cli.md#placeholders-and-edited-code).

**`formal/Main.lean already uses a route for "01-clamp"`.** An arm for the same spec module
serves a route the new arm needs, plus a route `compile` cannot account for, such as a
hand-added `"99-clamp"`. `compile` drops an old generated arm only when its extra routes belong
to a harness this compile retires, as in a renumber. Add the new slug to the arm or remove it.

**`formal/Main.lean imports Specs.Clamp, whose source is outside formal/Specs`.** The module
lives under another Lake source directory. `compile` keeps the import and its route, but
Bluffproof reads spec modules only from `formal/Specs`.

**`formal/Specs/Clamp.lean has generated regions inside a Lean comment, literal, or unexpected scope`.**
A generated block sits in a comment, or inside a `namespace`, `section` or `mutual` block
nested in `namespace Specs.Clamp`. Move the blocks back to the top level of
`namespace Specs.Clamp`, with `evaluate` between the types and wire blocks.

**`Built-oracle scenario audit failed:` under `Corpus details:`.** After Lake Build,
`verify` sends every scenario to `formal/.lake/build/bin/bluffproof-oracle`, under both
the full slug and the alias without its numeric prefix, and compares each reply with the
feature:

```text
spec "01-clamp", route "01-clamp", scenario "A value inside the bounds is unchanged": expected {"result":5}, got {"result":7}
```

The `example` proofs already check `evaluate`, and Spec Discovery rejects a hand-edited
`formal/Main.lean`, so a mismatch here points at the compiled binary itself. An oracle that
does not finish within 30 seconds, plus a little for each request, a crash, or a wrong number of
reply lines fails the same way, as
in a model too slow to run compiled. The same stage sends `{"__bluffproof_probe__": null}`
on each route and fails with `invalid-wire probe: expected a string error` when the reply
is not `{"error":"<message>"}`. Check that the compiled `evaluate` answers each scenario
well within the limit, and that `bluffproof compile --check` passes.

**`multiple feature files share output path <repo>/formal/Specs/RateLimit.lean`**,
**`multiple features share oracle route "rate-limit"`** or **`invalid feature slug "oracle-wire"`.**
Two features map to the same module, parity test or slug, for example `01-rate-limit` and
`02-rate-limit`, or `specs/01-rate-limit.feature.md` next to `specs/01-rate-limit.feature`.
Give one a different `@slug`, or delete the copy in the format you do not use. `@slug(oracle-wire)`
and `@slug(01-oracle-wire)` fail with `invalid feature slug`, while **`reserved Lean module name <Module>`**
means a slug such as `oraclewire` or `01-example-check` maps to `OracleWire` or ends in `Check`.

**`<repo>/formal/lakefile.lean overrides the generated <repo>/formal/lakefile.toml: Lake reads it first, so the oracle would not be the one Bluffproof generated. Remove it.`**
With Gherkin features, the oracle must be the generated `bluffproof-oracle` built from
`formal/Main.lean`. Delete `formal/lakefile.lean`. `verify` rejects that file in every project.

**`<repo>/formal/Main.lean calls Specs.Custom.evalWireJson, but no import chain through formal/Specs reaches Specs.Custom.`**
`compile` keeps every custom route, even one it cannot trace, and `--check` then stops here.
The scan follows imports between `formal/Specs` modules only, so a bridge module outside
`Specs/` hides the target. Import the spec module directly in `formal/Main.lean`.

**`<path> has an access control list, which regenerating it could drop. Remove the ACL, run the command again, then restore it.`**
`compile` replaces a changed file through a staged copy that keeps its mode and extended
attributes, but an ACL might not survive. Remove the ACL, run `compile`,
then put it back.

**`cannot tell whether <path> has an access control list (<error>), so it is left unchanged. Make it readable, then run the command again.`**
`compile` could not read the file's ACL, so it does not replace the file. Fix the permissions
that block the read.

**`<path>: extended attribute <name> cannot be copied to the regenerated file (<error>). Remove the attribute, run the command again, then restore it.`**
On Linux and macOS, `compile` copies every extended attribute to the staged file and refuses the write
when one cannot be set, rather than drop it. `cannot list its extended attributes` and
`cannot read extended attribute <name>` refuse the write the same way.

**`<path> is encoded as UTF-16LE, which hides its parity markers. Convert it to UTF-8, then run the command again.`**
A file under `tests/` named like a parity test, such as `tests/01_clamp.oracle.test.ts`, starts
with a UTF-16 or UTF-32 byte order mark and carries generated parity markers. The message names
the encoding. `compile` rewrites parity blocks in UTF-8 only, so save the file as UTF-8. A file
in those encodings without markers is left alone.

**`the file size limit (ulimit -f) is below the <n> bytes this command writes; raise it and retry`.**
Before it writes anything, `compile` checks that the shell's file size limit allows its
largest file, counting a harness it moves to a new name. Raise `ulimit -f`.

**`<path> has other hard links and its directory is not writable, so it cannot be replaced without changing them.`**
In a read-only directory, `compile` can only rewrite a file in place, which would also change
every other link to it. Make the directory writable or remove the extra links.

**`backing up <path>: a hard link to <path> failed and the file system has no rename that refuses to replace an existing name (<cause>), so the file is left unchanged. Move the project to a file system with hard links, then run the command again.`**
`compile` backs up a file it replaces with a hard link, or else with a rename that never
replaces another file. The file system supports neither, so `compile` stops before it
changes anything. The same message starts with `removing <path>:` for a file it deletes.

**`staged file <path> was replaced while it was being written, so the write stops. Check for another process writing in <dir>, then run the command again.`**
Another process swapped the staged file for a different file or a link while `compile` filled
it. Nothing is replaced. Find what writes in that directory and run `compile` again.

**`changes committed, but these staged backups could not be removed:`** followed by paths.
The new files are in place. The listed backups are copies of the old files that `compile`
could not delete, so it exits 1. Delete them once you have checked the outputs.

**`tests is a symbolic link, and Bluffproof does not write through one because it can lead outside the project.`**
A directory between the project root and a file that `init`, `compile`, `agents` or a hook writes is
a link, also when it leads to another place in the same repository. Nothing was written. Replace the link
with a real directory. For `.claude`, `.codex` or `.agents`, as in a monorepo whose packages share
agent files, run `compile` or `init` with `--no-agents`, and run `bluffproof agents` where the real directory
is. `compile --check` and `verify` read through such links, so files that are up to date keep
passing.

**`refusing symlinked specs directory <repo>/specs`** or **`refusing symlinked feature <repo>/specs/01-clamp.feature.md`.**
Keep `specs/` and every feature file inside it as a regular directory and regular file in the
repository, rather than a symbolic link. Both `compile` and `verify` require regular paths there.

**``formal/Specs/Clamp.lean has no feature, and specs/02-limit.feature.md has its rules or scenarios but no module, so the feature looks renamed. ...``**
The file name or `@slug` of a feature changed, so its module has a new name. Do not delete the
old files, because they hold your model, proofs and parity adapter. Either keep the old name with
the `@slug` tag the message shows, or run the commands it lists to move the files, then run
`bluffproof compile`. The agent hooks do not let an agent move a generated module, so an agent
uses the tag or asks you to run the commands.

**``formal/Specs/Clamp.lean has generated Bluffproof markers without a matching feature in specs/. Delete formal/Specs/Clamp.lean, formal/Specs/ClampCheck.lean, and any generated parity test for Clamp under tests/, then run `bluffproof compile`.``**
A Gherkin feature under `specs/` was deleted or given a new `@slug`, leaving its old
generated module behind. Remove the retired `formal/Specs/<Module>.lean`,
`formal/Specs/<Module>Check.lean`, and generated parity test under `tests/`, then run
`bluffproof compile` to prune `formal/Specs.lean` and `formal/Main.lean`. If no Gherkin
features remain, `bluffproof compile` keeps a fallback `formal/Main.lean` so `lake build`
continues to succeed.

**`no selected parity suite covers feature "02-other"`.** In a run without `--suite`, or
with both `--spec` and `--suite` set, when `[suites]` is configured in `.bluffproof.toml`,
every selected Gherkin feature needs a suite without `spec` or a suite whose `spec` matches
that feature's slug.

**`refusing to overwrite existing feature <repo>/specs/01-clamp.feature.md.`** `init --from`
found a different feature at the target path. Compare the two and keep one. When the
conflicting copy uses the other feature format under `specs/`, `init --from` fails with
**`two feature paths for the same slug: <first> and <second>`** because `specs/` keeps a
single feature format per `<slug>` filename.

**``tests/01_clamp.oracle.test.ts is missing valid Bluffproof parity markers. Run `bluffproof compile --force-tests`.``**
The file at the generated path lacks one of its four live marker lines,
`BEGIN GENERATED PARITY HARNESS`, `END GENERATED PARITY HARNESS`,
`BEGIN GENERATED PARITY TESTS` and `END GENERATED PARITY TESTS`, in that order. A marker
that was deleted, reordered or commented out, or a hand-written test saved under the
generated name, causes it, and `compile` and `compile --check` both stop. Restore the
markers, or run `bluffproof compile --force-tests`, which replaces the file with a marked
copy, after which you connect `evaluate` to your code again. Keep a hand-written harness
under another file name.

## Agent hooks

These messages come from `bluffproof hook`, which the installed hooks run.
[Agent hooks](reference/hooks.md) describes each event.

**The agent asks ``Update the feature with human approval, then run `bluffproof compile`.``**
The agent tried to change an existing `specs/*.feature.md` or `specs/*.feature` file.
Claude Code asks you,
Antigravity forces a prompt even for an action you allowed before, and Codex is denied.
Approve it only when you agree with the change. An agent that runs without a terminal, such as
`claude -p`, cannot show the question, so the edit is refused: make it yourself. To let an agent edit features for a whole
session, `export BLUFFPROOF_ALLOW_SPEC_EDIT=1` in the shell before you start the agent. The
hook ignores the variable when the agent sets it inside its own command. Editing the
feature yourself never involves the hook.

**`Protected files changed without an approval that Bluffproof saw`.** A feature,
`.bluffproof.toml` or a hook registration differs from the last state you approved in this
session, usually because a script or build tool wrote it. If you made the change, or Git did
when you switched branches or pulled, tell the agent to carry on. Otherwise look at
`git diff` and have the agent restore the file. Each change is raised once.

**`Bluffproof has no record of the protected files for this session`.** Something deleted or
damaged `formal/.lake/bluffproof-guard/`, or the hooks were installed during the session.
Review `git diff` for `specs/`, `.bluffproof.toml` and the hook settings. The hook has started
a new record.

**``Edit the feature and run `bluffproof compile` to update generated Lean. Edit the model and proofs outside the generated regions.``**
The edit would change a `-- BEGIN GENERATED` block, rewrite the module without its markers,
or write to the module from a shell command. For a Codex `apply_patch` call it also means a
hunk did not apply to the current file, or the patch added, moved or twice updated a module with
markers, or deleted one that still has a matching feature in `specs/`. Change the feature for generated content. For `evaluate` and the
theorems, use the agent's file edit tool or a single `apply_patch` update, which the hook
checks block by block.

**`Keep generated formal entrypoints intact; run 'bluffproof compile' instead.`** While
`specs/` holds a feature, the agent tried to edit, create, delete or patch
`formal/Main.lean`, `formal/Specs.lean` or `formal/lakefile.toml`. `compile` writes those
files, and `compile --check` rejects any other content, so add the change to the feature
and run `bluffproof compile`. The `PostToolUse` hook repeats the message after such an
edit if one got through. A project without features keeps these files editable.

**`Keep the shared OracleWire module intact.`, `Keep the Bluffproof lifecycle hook installed.`
or `Keep the Bluffproof lifecycle hook installed and enabled.`** The agent tried to create
or edit `formal/Specs/OracleWire.lean` or one of the hook and stamp files (including nested
subdirectory copies of the five hook files):

- `.agents/hooks/bluffproof-hook.sh`, `.agents/hooks.json`, `.claude/settings.json`,
  `.claude/settings.local.json` or `.codex/hooks.json`
- `target/debug/bluffproof` or `target/release/bluffproof`
- `formal/.lake/bluffproof-verified.json`, `formal/.lake/bluffproof-sessions.json`,
  `formal/.lake/bluffproof-sessions.lock` or `formal/.lake/bluffproof-session.json`
- anything in `formal/.lake/bluffproof-guard/`

The third message means a git hook bypass: `git commit --no-verify` or `-n`,
`git -c core.hooksPath=<path>`, or `git config core.hooksPath`. Those stay off limits to
agents. Change the hook settings yourself, then run `bluffproof agents` to put the
Bluffproof entries back.

**``Run `bluffproof verify --require-suites` before stopping.``** The agent edited
verified files after the last complete, passing `verify`, or never ran it. Committing the
edits does not hide them: the session's baseline in
`formal/.lake/bluffproof-sessions.json` still differs. With the hooks installed, a session
that has no baseline, because its `SessionStart` hook never ran or ran before the hooks
were installed, gets this message until a complete, passing `verify` stamps the current
files. Start a new session to record a fresh baseline. The Stop hook sends the agent back
once with this command. A run narrowed by `--spec`, `--suite` or `--config` does not
count by itself. It only leaves in place a complete stamp that already matches the files.
Neither does `--proof-only` while the project has parity suites. A permission change
counts as an edit too, because the fingerprint includes each file's execute bits. The agent's
next stop goes through even if `verify` still fails, so read its final message, and run
`bluffproof verify --require-suites` yourself before you merge.

**``verification inputs changed during verification. Run `bluffproof verify` again.``**
A fingerprinted file changed while `verify` ran, often an editor or a second agent saving.
The `Changed:` list after the message names up to five of those files. A file in a custom Lake
`buildDir` that verification does not know Lake writes, such as a `.pdb` file, is marked as one.
The fingerprint covers every file under the project root apart from build output,
dependency folders, `docs/`, files such as `README.md` and the agent files. It hashes each
file's execute bits, a symbolic link's target and the content it resolves to, and it walks a suite's `cwd` and a
path-like `command[0]` from `.bluffproof.toml` when they lie outside the root. Run it again
once the files are quiet.
[The verification stamp](reference/hooks.md#the-verification-stamp) lists the exclusions.

**``Run `bluffproof verify` before stopping. Then tell the user that this hook cannot check whether the files are verified: ...``**
The project is larger than what the hook reads in one go, or a file could not be read. The end of
the message names the limit or the file. Move generated data to a directory that
[the stamp skips](reference/hooks.md#the-verification-stamp), such as `target/`.

**`warning: <link> leads to a place outside the project that is too large to track.`** `verify`
passes, and the hook does not see a later change behind that link. Run `verify` again after one.

**A Codex `apply_patch` edit was denied with exit code 2.** Codex hooks match
`^(Bash|apply_patch)$`, so native patches go through `PreToolUse` like shell commands. The
hook replays each hunk on `formal/Specs/*.lean` and allows edits to `evaluate` and the
proofs. It denies a patch that changes a generated block, touches `OracleWire.lean` or a
hook or stamp file, or edits an existing `specs/*.feature.md` or `specs/*.feature` without
`BLUFFPROOF_ALLOW_SPEC_EDIT=1` in the shell that started Codex. The reason is on stderr.

**The hooks never fire.** The wrapper allows every action when no `bluffproof` binary
answers `hook --help`. In your project it tries only `$BLUFFPROOF_BIN` and `bluffproof` on
`PATH`, never a build in your `target/`, so put the CLI on the agent's `PATH` or set
`BLUFFPROOF_BIN`. A release older than the hook subcommand is skipped as if it were
missing. Codex runs the hooks in `.codex/hooks.json` only after you review and trust them.
It asks when you first open the project and again whenever a hook definition changes, such
as after `bluffproof agents` rewrites the file. `bluffproof agents --check`
reports `.agents/hooks/bluffproof-hook.sh is not executable` when the wrapper lost its mode
bit, and `bluffproof agents` restores it.

**`<file> is missing or out of date` from `bluffproof agents --check`.** A managed file
differs from what this version of Bluffproof writes. `bluffproof agents` rewrites only the
managed part of each file.

**`AGENTS.md: expected a single ordered pair of Bluffproof markers`.** The file has a
missing, repeated or reversed `<!-- BEGIN BLUFFPROOF -->` or `<!-- END BLUFFPROOF -->`
line. Fix the markers by hand, or delete both with the text between them, and run
`bluffproof agents`.

**`.claude/settings.json: hooks must be an object`**, or `hooks.Stop must be an array`,
or `hook group requires a hooks array`. The existing settings file has a shape that
Bluffproof cannot merge into. Fix the named key and run `bluffproof agents` again.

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
The suite started the oracle process, or received only `{"error":"<message>"}` replies, without
evaluating a valid input against the model. Run a property test against the spec before
exiting.

**`spec "Clamp" needs at least 100 distinct inputs compared with the oracle, found 3`.** A
suite for a hand-written spec must report at least 100 different inputs with the output of
your implementation. For each input, append one line to the file that
`BLUFFPROOF_PARITY_REPORT` names:

```json
{"spec":"01-clamp","input":{"value":15,"low":2,"high":10},"actual":{"result":10}}
```

- A count of 0 means that the test compares replies but does not report them. The starter
  tests from `bluffproof init` and the [language guides](guides/typescript.md) show the few
  lines to add.
- A low count means that the test repeats inputs or stopped early. Inputs that the oracle
  rejects do not count. Use a property test of 100 cases or more.
- A suite without a `spec` key must reach the minimum for every selected spec. Give each spec
  its own `[suites.<name>]` table with a `spec` key to split them.
- A spec with fewer than 100 possible inputs cannot reach the minimum. Write it as a
  [feature](guides/writing-a-spec.md), which `verify` compares on every combination.

**`spec "Clamp" needs at least 100 non-error oracle replies, found 3`.** The same suite must
also get at least 100 non-error replies through `BLUFFPROOF_ORACLE_BIN`.

**`spec "01-clamp" needs at least 3113 non-error oracle replies, found 3103`.** With a
compiled feature, each suite that covers it needs one non-error reply per scenario row,
[guided or saved input](reference/evidence.md#which-inputs-are-compared) and generated input, counted
only for requests whose `spec` is the full slug. `01-clamp` has number fields, so it generates 1,000
inputs and the minimum is 1,000 plus 5 scenario rows and 2,108 guided inputs. A feature of only
booleans, enums and objects of those, with at most 1,000
combinations, generates each combination once: 128 combinations and 5 scenarios need 133
replies. Requests to the
`clamp` alias, wire rejections and generated inputs that the oracle rejects do not count.
A generated parity test meets the minimum unless its loop was shortened or its generator
was changed to produce invalid input. A hand-written suite in a project with Gherkin
features is held to the same minimum for every feature, or only for the one that its
`spec` key in `.bluffproof.toml` names.

**`the typescript parity test of spec "01-clamp" did not finish, although the suite exited 0`.**
The generated test wrote its first line and never its last one, so inputs were left out.
Usually the code under test ended the process, for example with `process.exit(0)`, at the
input that the message names. The same happens when the suite's command hides a failure, such
as `npm test || true`, or stops the test early.

**`no adapter connected for spec "01-clamp"`.** The suite ran, and the generated Go test did not. Check
that the command in `.bluffproof.toml` includes `./tests/...`, has `-count=1` and no `-run` that leaves
out `TestParity`. A suite in a container cannot connect.

**`the go adapter of spec "01-clamp" was refused: it was made for other fields than the feature has now`.**
Run `bluffproof compile`. An adapter that you wrote yourself has to send the schema in the message,
after you have checked that it handles the new fields.

**`the Go suite failed: tests/01_clamp_oracle/adapter_test.go:3:8: ...`** (`BP302`) Go could not compile
the test, so nothing was compared. Correct the code at that line. For an import, the hint says what
to change: your own package starts with the module name in `go.mod`, as in `example.com/shop/cart`.

**`tests/01_clamp_oracle/adapter_test.go still calls notConnected`.** Import your package in that file
and let `evaluate` return what your code computes. The [Go guide](guides/go.md#connect-your-code) has
an example.

**`the rust parity test of spec "01-clamp" wrote no start record for its final record or its comparisons`.**
The generated test is older than this version of Bluffproof, so run `bluffproof compile`. In a
hand-written test, leave `harness` out of the lines.

**`spec "01-clamp" needs at least 3113 suite-reported comparisons matching the oracle in BLUFFPROOF_PARITY_REPORT, found 0`.**
The oracle answered, but no test reported its comparisons. The generated parity test
appends one line per comparison, `{"spec":"01-clamp","input":<input>,"actual":<actual>}`,
to the file in `BLUFFPROOF_PARITY_REPORT`, and `verify` counts a line only when the oracle
answered the same input during the suite and gives the same output again. A hand-written suite for a Gherkin feature has to
write the same lines. A count of 0 also appears when the `BEGIN GENERATED PARITY TESTS`
block was replaced by a test that never records a comparison.

Related failures from the same check:

| Message | Cause |
|---|---|
| `BLUFFPROOF_PARITY_REPORT has no matching oracle reply for spec "01-clamp", input <input>` | A line names an input that the oracle never answered, or more lines than replies name it |
| `spec "01-clamp" disagrees with the compiled oracle` | A line's `actual` differs from the oracle's answer. The test's own assertions or exit status do not matter. The `counterexample input:`, `expected:` and `actual:` lines follow. |
| `spec "01-clamp" is missing the implementation comparison for scenario "<title>"` | No matching line covers that scenario row's input |
| `spec "01-clamp" needs at least 200 distinct parity inputs, found 1` | The comparisons repeat too few inputs. Sampled schemas need 200, or fewer when the schema allows fewer than 400. A boolean and enum schema of at most 1,000 combinations needs every combination, plus one more comparison for each scenario, so repeating one input cannot hide a missing cell. |
| `invalid BLUFFPROOF_PARITY_REPORT line 3: <error>` | A line is not a JSON object with `spec`, `input` and `actual`, and optionally `harness`. Tests that run in parallel must write each line in one call. |
| `spec "01-clamp" has no comparison for the guided input <input>` | The parity test is older than this version of Bluffproof, so run `bluffproof compile`. A hand-written suite must compare every input in the file `BLUFFPROOF_PARITY_INPUTS` names. |
| `tests/01_clamp_oracle.rs is a generated parity test, but no suite ran it` | `[suites]` has no suite for that language, or its command skips the test. Add one, or delete the test if the project has no implementation in that language. |
| `specs/corpus/01-clamp.jsonl line 3 is not an input of this feature` | The feature's fields changed after the input was saved, or the line was edited. Correct or remove that line. |
| `oracle reply log <name>, line 3: <error>` | The program behind `BLUFFPROOF_ORACLE_BIN` printed a line that is not JSON |
| `the logged oracle reply for spec "01-clamp" is not what the oracle answers` | The recorded reply differs from the answer `verify` got itself. The suite wrote to the recording, or the oracle does not always give the same answer. |
| `the oracle <path> changed while the suites ran, so its answers cannot be trusted` | A suite rebuilt or replaced the oracle. Keep suites from running `lake build` or writing to `formal/.lake`. |
| `asking the oracle again for the inputs the suite reported: <error>` | The oracle crashed or ran out of time on a reported input. The message names the first request without a reply. |

**``tests/01_clamp.oracle.test.ts uses the scaffolded SCENARIOS lookup. Replace it in evaluate with a call to the production implementation.``**
The code outside the two generated blocks of the parity test still names `SCENARIOS`,
usually because the scaffolded `evaluate` adapter was never connected to your code.
`verify` checks this before it builds the proofs, and again before it starts any suite, whenever
it runs suites for a Gherkin feature. `compile --check` and `verify --proof-only` do not. Replace the adapter with a
call to your implementation, as in
the [tutorial](getting-started.md#5-connect-your-code).

**``suite "Rust" runs `cargo test` with --locked, and there is no Cargo.lock in <dir> or above it.``**
Run `cargo generate-lockfile` there and commit `Cargo.lock`. `verify` checks this before it
builds the proofs. Where an option, a variable or a Cargo configuration can put the lock file
elsewhere, Cargo decides when the suite runs.

**``the Python suite compared input {...}, for which the model's own result "result" has a magnitude above 9007199254740991 ...``**
(`BP307`) JSON carries whole numbers exactly up to that limit, so the oracle cannot send the
result and the code is not to blame. Say in the feature what happens for large inputs, such as
a cap, with a rule and a scenario, and follow it in `evaluate` and in your code.

**``the Python suite: the output for {...} has other keys than the model's: missing ["fee"], not in the model ["free"]``.**
The adapter in the parity test returns other names than the feature's output fields.

**``the TypeScript suite failed: Error [ERR_MODULE_NOT_FOUND]: Cannot find module '<path>' ...``.**
Under `node --test`, an import of a file needs its full name, as in `'../src/name.ts'`. The hint
names the files beside `<path>` that the import can mean, or says that there is no such file.

**``tests/01_clamp.oracle.test.ts uses the oracle outside the generated blocks, so evaluate could return the model's own answer. …``**
Your part of the file names `Oracle` or `ORACLE_BIN`. Call only the production implementation
there, and move other tests that ask the oracle to a file of their own.

**The actual value ends in `(evaluate must return plain objects and arrays, without undefined fields or -0)`.**
In TypeScript, `evaluate` returned a value that prints like the expected JSON but is not equal
to it: a class instance, a field set to `undefined`, or `-0`. Build a plain object in the
adapter.

**``the Lake configuration declares no `bluffproof-oracle` or `spec-oracle` executable``.**
`formal/lakefile.toml` needs a `[[lean_exe]]` named `bluffproof-oracle`, or the
older `spec-oracle`. `bluffproof doctor` prints the same message after `Oracle:`.

**``the root module `Runner.Start` of the `bluffproof-oracle` executable has no source file at formal/Runner/Start.lean``**,
or **``cannot resolve the `bluffproof-oracle` executable: `../src` leaves the Lake package directory``.** `verify` resolves the oracle's
entry file from the package `srcDir`, the executable's `srcDir` and its `root`, and reads the
oracle's routes from that file. Point `root` at the module Lake compiles, or keep `srcDir`
inside `formal/`.

**`` `lake build bluffproof-oracle` succeeded but its artifact <path> does not exist``.**
`verify` runs the binary Lake wrote for the oracle target in this run, at
`<buildDir>/<binDir>/<exeName>`. Check those settings in `formal/lakefile.toml`.

**`suite "sample" targets spec "Alpha", but no oracle route can be credited to a spec:`**
followed by a reason. For a hand-written spec, a reply counts only when the route that
produced it leads to the `evalWireJson` of that spec. The reasons are:

- ``no route table is reachable from `main` in formal/Main.lean``: no declaration that
  `main` calls holds a `match` on string routes.
- ``several declarations reachable from `main` in formal/Main.lean hold route tables``:
  keep one dispatcher.
- ``cannot prove that processPayload passes the request's `spec` string to dispatchSpec unchanged``:
  the caller must bind the slug exactly as the generated `Main.lean` does,
  `let specJson ← getObjField "envelope" "spec" j` and then `let slug ← specJson.getStr?`, and
  pass `slug` straight to the dispatcher. A transformation such as `slug.toLower` is rejected,
  because the route that matches is then not the route the suite sent. Parentheses around the
  argument are fine.
- ``cannot prove that processPayload passes the request's `input` value to dispatchSpec unchanged``:
  the second argument must be the binding from `getObjField "envelope" "input" j`, unchanged.
  `Json.null`, another binding, a rebound `inputJson`, or a call such as `|>.map id` on the
  dispatcher's result is rejected.
- ``formal/Main.lean routes to Specs.Alpha.evalWireJson, but no import chain through formal/Specs reaches its declaration in Specs.Alpha itself.``:
  another module declares `Specs.Alpha.evalWireJson`, or `Main.lean` reaches `Specs.Alpha`
  only through a module outside `Specs`, which the message then names. Declare the evaluator
  in `Specs.Alpha` and import `Specs.Alpha` directly in `Main.lean`.
- ``formal/Main.lean reaches the private Specs.Alpha.evalWireJson only through `import all Specs.Alpha` in Lean `module` mode. Parity credits only a public `Specs.<Module>.evalWireJson`, never a private helper, so mark it `public` and use a plain import``:
  the evaluator is private in a Lean `module` file.
- ``the route table dispatchSpec is declared inside a namespace``: keep the dispatcher at the
  root of the file, as the generated one is.
- ``dispatchSpec does not take exactly a slug and an input``: the dispatcher takes the slug
  and the input JSON and nothing else.
- ``the body of dispatchSpec is not its route `match` alone, so parity cannot prove that it returns the evaluator's result unchanged``:
  the dispatcher wraps, maps or rebinds the result of its `match`. Its body must be the
  `match` on the slug and nothing else.
- ``processPayload does not return the result of dispatchSpec as its own, so parity cannot prove that each reply is the evaluator's result unchanged``:
  a caller of the dispatcher changes or replaces its result before replying. Return the
  dispatcher's result directly, as the generated `Main.lean` does.
- ``processLine does not reply with the compressed result of processPayload, so parity cannot prove that each reply is the evaluator's result unchanged``
  or ``loop does not print the result of processLine to standard output, so parity cannot prove that each reply is the evaluator's result unchanged``:
  `processLine` must answer `.ok out => out.compress` and the read loop must print its result with
  `stdout.putStrLn`, as the generated `Main.lean` does. A wrapped or replaced result, an early
  `return`, a shadowing `let`, or a print to stderr is rejected.
  ``no declaration reachable from `main` replies with the result of processPayload`` and
  ``no declaration reachable from `main` prints the result of processLine`` mean that part
  is missing.
- ``loop does not print the result of processLine for every request line, so parity cannot prove that each reply is the evaluator's result unchanged``
  or ``main does not hand every request line to loop, so parity cannot prove that each reply is the evaluator's result unchanged``:
  the read loop and `main` must match the generated `Main.lean` statement for statement. A
  print behind `if`, `when`, `unless` or a `match`, an early `return` or `continue`, an extra
  branch, or a `main` that does anything besides running the loop is rejected. Names and
  indentation may differ.
- ``loop is not the read loop `bluffproof compile` generates, so parity cannot prove that each reply is the evaluator's result unchanged``
  or ``main is not the entry point `bluffproof compile` generates, so parity cannot prove that each reply is the evaluator's result unchanged``:
  the `do` block matches the generated one, but the signature or a command after the block
  does not. Restore the signature from the generated `Main.lean`.
- ``formal/Main.lean declares `initialize`, which runs before `main` and can print replies ahead of the evaluator's, so parity cannot prove that each reply is the evaluator's result unchanged``:
  remove the `initialize`, `builtin_initialize` or `@[init]` declaration from the oracle entry
  and the modules it imports. Code that runs before `main` is outside what parity can check.
- ``dispatchSpec has a branch that is not a route to a spec evaluator or the unknown-route error, so parity cannot prove that each reply comes from the evaluator in formal/Main.lean``:
  every branch of the route `match` must be a generated arm,
  `"slug" => Specs.<Module>.evalWireJson inputJson`, or the generated fallback that returns
  `Except.error` with a string. A branch that returns a constant, calls a helper, or tests the
  slug with `if` leaves every route unproven.
- ``dispatchSpec matches "alpha" in more than one branch, so parity cannot prove which branch replies in formal/Main.lean``:
  keep one branch per route.
- ``formal/Main.lean declares Specs.Alpha.evalWireJson under a Specs namespace``: the oracle
  entry must not declare names under `Specs`, because such a name can stand in for a spec
  module's entry point.

**`suite "sample" targets spec "01-alpha", whose route in formal/Main.lean is not proven to evaluate exactly one spec module`.**
The arm must be the generated call `Specs.<Module>.evalWireJson inputJson`, on the
dispatcher's own input parameter. Custom helper dispatch is not credited: an arm that calls a
helper, even one that only forwards to `Specs.<Module>.evalWireJson`, a local `let`, or a
`match` in the arm leaves every route unproven, through the branch error above. Call the spec's `evalWireJson` directly from the
arm. Without `--spec`, a suite with no `spec` key counts only replies on proven routes.

**`suite "sample" targets spec "Alpha" (Alpha), which has no oracle route proven to evaluate it in formal/Main.lean`.**
No route is proven to reach that module. A suite without a `spec` key needs evidence on proven
routes for each selected hand-written spec, and fails the same way when one has none.

**`BLUFFPROOF_ORACLE_BIN does not exist: <path>`.** The variable is set in your
environment and points at a missing file. Unset it, and `verify` uses the Lake build
output.

**`warning: Oracle Parity used BLUFFPROOF_ORACLE_BIN=<path>, source not checked: Bluffproof did not build this binary and cannot tell which source built it`.**
`BLUFFPROOF_ORACLE_BIN` or `LEAN_ORACLE_BIN` is set, so the suites ran that binary instead of
the oracle Lake built. The report repeats the note as `Parity oracle override:` and in the
JSON field `oracleOverride`. When the note adds
`Its bytes differ from the oracle this run built, so the run is not recorded as complete verification`,
the stamp has `"complete": false` and the Stop hook does not accept it. Unset the variable
for a complete run.

**`BLUFFPROOF_ORACLE_BIN=<path> does not match the oracle this run built, <path>, so parity with it says nothing about the proven model`.**
Under `--require-suites` or `require_suites = true`, `verify` accepts only the oracle it built.
Unset the variable the message names. The usual cause is a value left over from running a test
by hand.

**`cannot read the effective Lake configuration in formal/: reading formal/lakefile.toml: <error>`**
or **`invalid formal/lakefile.toml: <error>`.** Create the file or fix the TOML at the position
the error names.

**``the `bluffproof-oracle` and `worker` executables share the executable name `bluffproof-oracle`, so parity cannot tell which one Lake wrote to `bluffproof-oracle`. Give each a distinct `exeName`.``**
Two `[[lean_exe]]` targets build to the same file. Give the other one its own `exeName`.

**`` `Specs` is split across several Lake libraries with different source directories (<a> and <b>). Parity supports one `Specs` source directory. ``**
Two Lake libraries contribute `Specs.*` modules from different `srcDir`s. Keep every spec
module in one source directory.

**``Compiled features need the generated layout: `bluffproof compile` writes formal/Main.lean and formal/Specs, but this Lake configuration sets `srcDir` so Lake builds the oracle or Specs from another directory. Relocated sources are supported only for hand-written specs.``**
`specs/` holds a feature, and the Lake configuration builds the oracle or `Specs` from
another directory. Remove the `srcDir` settings, or keep that layout for hand-written specs
only.

**``the package buildDir `<dir>` holds Lake sources, so verification cannot tell build outputs from source edits. Point buildDir at a directory without sources.``**
`verify` leaves the files Lake writes in a custom `buildDir` out of its before and after
snapshots, so it refuses a `buildDir` that holds `.lean` files or a source directory. Move
`buildDir` to its own directory. A file Lake does not account for, such as a data file a suite
reads, is still checked, even when it is named like a Lake output.

**Missing test runner.** When `vitest`, `pytest` or `go` is missing,
`verify` exits with one of these messages (`BP304`).

```text
program ./node_modules/.bin/vitest is missing; run `npm ci`
program pytest is missing; install pytest in PATH or .venv/bin
program go is missing; install Go 1.21 or later from https://go.dev/dl/ and put its bin directory in PATH
```

Install dependencies with `npm ci` or install `pytest`. `verify` adds `.venv/bin` at
the repository root to `PATH`, so a virtual environment there is found without
activation.

**`no differential test suites were selected (--require-suites or require_suites)`.** No
`[suites]` table, and none of `Cargo.toml`, `package.json`, `pyproject.toml` or `go.mod` with a
generated test at the repository root. The message names a manifest in a subfolder. Add a `[suites.<name>]` table, or run with `--proof-only` while
there is no harness yet.

**The oracle replies `{"error":"unknown spec 'rate-limit'"}`.** `formal/Main.lean` has no
dispatch arm for the slug. `bluffproof init` prints the arm to add when `Main.lean`
already existed.

**Every generated case comes back as `{"error":"<message>"}`.** The generator produces values the
[wire protocol](reference/wire-protocol.md) rejects: floats, negative numbers in a field without `@int`, integers
above `9007199254740991`, or keys the spec does not list. The error text names the field.

**The test hangs on the first oracle call.** The harness wrote a request without a
trailing newline, did not flush stdin, or serialized JSON with a raw newline inside it.
The oracle reads a whole line before it replies.

**The failure shows no counterexample.** The report found no expected and actual lines in
the suite output. Put the oracle value on the expected side of the assertion, or print a
one-line JSON object with `expected` and `actual` keys. See
[Parity evidence](reference/evidence.md#how-the-report-finds-a-counterexample).

**The report shows only part of the log.** A failed `verify` prints less than 16 KB. The line
`Full log:`, or `logPath` in the JSON report, names the file with everything the failed stage
printed, `formal/.lake/bluffproof/last-failure.log`.

## Configuration and flags

**`Proof cache: <reason>` in a passing report.** A cache entry was ignored, or the result was not
stored, and the proofs were checked as usual. `another build of bluffproof made it` is normal after
an update. `other users can write to <path>` needs `chmod go-w`. `the oracle in the build directory
is not the one that was built with the cached proofs` means that something other than this project's
last passing run wrote `formal/.lake`: if you do not know what, run `verify --fresh`.

**`note: Bluffproof's checks could not be compiled, so Lean interprets them. ...`** The result is the
same, but each run takes some seconds longer. The end of the line has the reason. On macOS, install
the command line tools with `xcode-select --install`. When programs cannot start from the temporary
directory, set `TMPDIR` to another one. `BLUFFPROOF_COMPILE_CHECKS=0` skips the attempt.

**`--save-proofs saved nothing: <reason>`.** The directory is inside the project or cannot be
written, the proofs have no key, or a file changed during the run. Commit
`formal/lake-manifest.json` if Lake wrote it.

**`refusing to write report output to verification input <path>`.** `--output`,
`--json-output` or `--github-output` names a file that `verify` fingerprints or protects,
so writing the report there would change the inputs it checks or overwrite source, agent or
tool files. `verify` exits with 2 before any stage runs and writes nothing. Write the
report outside the project, under `docs/` or `target/`, or to a new file such as
`report.json` in the project root.

Always refused are the source and spec folders (`formal/`, `specs/`, `src/`, `tests/`,
`crates/`), the agent and tool folders (`.agents/`, `.claude/`, `.codex/`, `.git/`,
`.jj/`, `.elan/`, `.venv/`, `node_modules/`), and the root `AGENTS.md`, `CLAUDE.md`,
`GEMINI.md`, `README.md`, `CONTRIBUTING.md` and `LICENSE`. `formal/.lake/` counts as part
of `formal/`: it holds the Lake build outputs, such as
`formal/.lake/build/bin/bluffproof-oracle`, and the stamp and session files
`formal/.lake/bluffproof-*`. Inside or outside the project, `verify` also refuses the
oracle binary (from `BLUFFPROOF_ORACLE_BIN`, `LEAN_ORACLE_BIN`, or
`formal/.lake/build/bin/bluffproof-oracle` or `spec-oracle`), the `bluffproof` executable
itself, and any existing file with an execute bit. So are the config file, a suite's
program, a directory, a symbolic link, a path through a symbolic link other than macOS's
`/tmp`, `/var` or `/etc`, a file with several hard links, a file that is a protected or
fingerprinted file under another name, and two report options that name the same file.

A fingerprinted destination, such as a file in the project root, may be overwritten only
when it already holds an earlier Bluffproof report of the same kind. For JSON that means a
full report with `oracleParity`, not an `{"error": ...}` object. The fingerprint skips
`docs/` and `target/`, so a report there needs no earlier Bluffproof report.
[Command line](reference/cli.md#output) lists the rules.

**`Failed stage: Stamp`** with `verification stamp destination is a directory: <path>`,
another error writing `formal/.lake/bluffproof-verified.json`, or
`verification inputs changed during verification` from the final check. Every stage passed, but
`verify` could not stage the verification stamp, so it reports a failure instead of
`PASSED`, with `Proofs: passed | Corpus: passed | Parity: passed` on the line below. It
also rewrites any `--output` or `--json-output` report and the `--github-output` lines it
had already written, so they show the failure too. Remove whatever sits at that path, or
make `formal/.lake/` writable, and run `verify` again.

**`it is a symbolic link. Replace it with a regular file`** for `.bluffproof.toml` or a `--config` file.
An error in the file quotes the line it is about, which must not be a line of a file somewhere else
on the machine. Copy the file, or pass the path of the real one to `--config`.

**`--proof-only conflicts with --require-suites`.** Pick one. `require_suites = true` in
`.bluffproof.toml` does not conflict: `--proof-only` skips suites and ignores it.

**`--suite requires at least one configured suite`.** `--suite` selects from
`[suites.<name>]` tables and does not apply to automatic detection.

**`unknown suite "rust"; configured suites: python, typescript`.** Suite names are the
table keys in `.bluffproof.toml` and are case-sensitive.

**`invalid config <path>: TOML parse error at line 1, column 1`**, followed by
``unknown field `requires_suites`, expected one of `require_suites`, `max_parallel_suites`, `inputs`, `suites`, `hook`, `openspec`, `protect` ``. Unknown keys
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
