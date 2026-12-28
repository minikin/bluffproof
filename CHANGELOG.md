# Changelog

All notable changes to this project are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [0.2.4] - 2026-12-28

Faster local `verify` runs with passing-only parity caching and incremental strength scoring,
broader `List` fault mutations and weak-rules coverage, expanded `bluffproof prove` tactics and
counterexample shrinking, and Node 24 pins in the GitHub Action.

### Changed

- Strength and weak-rules Lean audits now mutate `List` operations (`drop`, `take`, `filter`,
  `foldr`, `foldl`, `map`, `reverse`, `append`, `length`, `tail`, `dropLast`, `erase`, `set`),
  raise the per-spec fault cap to 300, expand input pools, and cut unknown and untried fault
  counts.
- `bluffproof prove` adds automatic `List`, arithmetic, and `@stateful` (`Reachable`) tactics,
  bounded deduplicated search, and broader counterexample shrinking.
- Local `verify` runs reuse unchanged passing parity suites from `$XDG_CACHE_HOME/bluffproof/results`
  (disabled on failure, `--fresh`, `--no-cache`, `--proof-cache`, `--save-proofs`, `CI`, or
  overrides/unhashed symlinks, while still enforcing all target, adapter, generated-test, and oracle
  checks).
- Strength scoring scales up to 8 work-stealing workers budgeted against physical memory, caches
  results incrementally per spec (by transitive `.olean`/`.ilean`/`.lean` dependencies) with live
  oracle confirmation on hits, and runs up to 4 native check compilations in parallel on 16 GiB+
  hosts.
- Parity report parsing deserializes comparison and lifecycle rows directly without intermediate
  `Value` round-trips, and `TrustedOracle` shards queries above 2,000 items across up to 4 workers.
- The GitHub Action (`action.yml`) updates its pinned third-party actions to Node 24 releases.

## [0.2.3] - 2026-12-27

Stricter verification for `--fresh`, Lean source audits and OpenSpec fences, faster `verify` runs
with per-spec strength caching and cross-suite oracle caching, three new OpenSpec examples and a
tighter README.

### Added

- Three examples for OpenSpec projects: shop refunds with a proposed change (TypeScript), subscription
  billing as a sequence of commands (Python) and document permissions (Go).

### Changed

- The README shows the status badges under the title, shortens the introduction to three steps, and
  removes a repeated sentence before the example walkthrough.
- `verify` compiles the strength helper while `lake build` runs, caches strength results per spec,
  caches oracle answers across parity suites, and runs the kernel and meaning checks together.
- Parity helpers reuse open report file descriptors and oracle processes across tests, and SHA-256
  hashing and JSON key ordering avoid extra allocations.
- The reference docs, agent guide and `mise.toml` list Go prerequisites, `go.mod`, and the
  `Proof Cache` and `Strength` stage names.

### Fixed

- `verify --fresh` now checks generated parity test files, forwards `--config`, and copies Lake
  packages whose `buildDir` is `.` or overlaps `srcDir`.
- Lean source and audit checks match each module's exact Lake source path instead of a path suffix,
  so an unbuilt `.lean` file cannot collide with a spec module or hide missing generated examples.
- `verify` starts background compilation for native Lean checks even when the binary cache directory
  is unavailable, and allows `buildDir = "."` in Lake layouts.
- OpenSpec Markdown parsing no longer treats an indented code line starting with backticks or tildes
  as an unclosed fence that hides later `@range`, `@int`, `@optional` or `@enum` tags.
- `bluffproof-hook.sh` checks `$HOME/.cargo/bin/bluffproof` when `PATH` omits Cargo's `bin`
  directory.
- The GitHub Action's `lean-toolchain.sh` trims surrounding whitespace, and `scripts/bench.sh`
  resets the copy and `XDG_CACHE_HOME` before each clean stage.

## [0.2.2] - 2026-12-26

A clearer README. The tool works as in 0.2.1.

### Changed

- The README starts with the problem that Bluffproof solves, and says what is proved and what is
  tested.
- The first section of the README says that Bluffproof reads rules from Gherkin or from an OpenSpec
  project, and links to both.
- The workflow snippets in the README and the guides have no extra indentation.

## [0.2.1] - 2026-12-25

A new description and new keywords on crates.io, and a new description for the GitHub Action.
The tool works as in 0.2.0.

### Changed

- The description of the crate and of the GitHub Action says in plain words what Bluffproof does.
- The crate has new keywords on crates.io: `ai-agents`, `lean`, `formal-verification`, `testing` and
  `bdd`.
- The README separates installing, starting in your own project and trying an example. Only the
  example needs a clone.

## [0.2.0] - 2026-12-24

Bluffproof now checks its own evidence. After a pass, `verify` breaks the model on purpose and says
which small mistakes your inputs and your rules would miss. This release also adds Go, features that
describe a sequence of commands, OpenSpec projects, number ranges and `bluffproof prove`, which helps
with the proofs. Repeated runs are much faster, and errors say what to do next.

Many checks are stricter, so a project that passed with 0.1.0 can fail. Start with the breaking
changes.

### Breaking changes

After an update, run `bluffproof compile` and `bluffproof agents`, then
`bluffproof verify --require-suites`, and follow each message.

Exit codes and output:

- **Breaking:** exit codes say what failed. 1 is now an unexpected error only. 2 also covers a
  feature that does not parse and every `doctor` problem. 10 means generated files or agent files
  are out of date, 11 a proof failed, 12 a scenario failed, 13 parity failed, 14
  `diff --fail-on-weakening` found something and 15 `check-approved` found a difference. Update
  scripts that test for 1.
- **Breaking:** a failed `verify` prints less than 16 KB in the default and JSON formats.
  `failureExcerpt` and the `detail` of a suite hold the start and end of the log, and `specs`
  lists only some passing modules, with the rest counted in `omitted`. Read the whole log in the
  file that `logPath` names.

Features and OpenSpec capabilities:

- **Breaking:** text without quotes in a scenario must be one plain word. `not true`, `True`,
  `yes`, `none`, `>= 5`, `1 # one`, `5 kg`, `1_000`, `[1, 2]`, `**1**` and `over the limit` used
  to become strings without a word. Write the value the error suggests, or quote the text.
  Variants of an `@enum` need no quotes. Invisible characters are refused in quoted text too.
- **Breaking:** a table under a step needs the header `| field | value |`, as in OpenSpec. A list
  written as a table was read as fields and values. Put a list in a JSON block.
- **Breaking:** values in `When` text and in the text above a table or JSON block are errors, as
  they were in OpenSpec. So are a bare word that names another field, a `Given` or `When` after a
  `Then`, other text or tags inside a scenario, keywords in another case, `# language:` other than
  `en`, and an `Examples:` column that no step uses. None of them was checked before. Move the
  value into a `Given` or `Then` step, or delete it.
- **Breaking:** in a quoted table cell only `\|` is an escape of the table. The others are those of
  the quoted text, so `"C:\\new"` is `C:\new` and no longer holds a line break.
- **Breaking:** a struck-through `Feature:`, `Rule:`, `Scenario:` or `Requirement:` title in
  Markdown is an error. It was compiled as if it were not struck through. Delete it or remove the
  `~` marks.
- **Breaking:** `compile` and `compile --check` exit 10 when code outside the generated blocks no
  longer fits the feature: a leftover scenario lookup, a model that reads a removed input field, or
  a proved theorem for a rule that was renamed or removed. Change the line the message names.

Lean code and Lake settings:

- **Breaking:** a project's Lean files may hold only a short list of commands: imports,
  `namespace`, `section`, `open`, definitions, types, instances, theorems, examples and
  `#print axioms`. `notation`, `variable`, `include`, `local`, `scoped`, `export`, `#guard_msgs`,
  `include_str` and all others could change what a theorem means or hide an error. The Forbidden
  Scan names the line and what to write instead.
- **Breaking:** a declaration cannot have a name that Lean already uses, whatever its arguments
  are. Rename `insert` or `get`, or make it a member of a type of yours, as in `def Cart.insert`.
  The same holds for local functions and for variables that are functions. A project type without
  parameters may be called `Task`, `Stream`, `Vector`, `Id` or `Option` when its members do not
  collide with those of Lean's type.
- **Breaking:** `verify` reads names the way Lean does in `theorem Money.rule_1` and
  `def Money.half`: a plain `min` there means `Money.min` when that exists, and is refused when
  Lean or an outer namespace has a `min` too. Write `Money.min`. The same holds for functions in
  `where` and `let rec` and for variables that hide something of the project, and for a function
  that calls itself by a short name that Lean also has.
  An instance argument such as `[Add Nat]` and `letI` in a statement are refused.
- **Breaking:** an instance must be for a type the project declares, so `100`, `=` and `≤` keep
  their meaning. A handwritten instance that differs from one Lean already finds is refused, and
  so is a declaration that hides a name such as `min` or `true`. Wrap the type in a `structure`
  of your own. New code: `BP207`.
- **Breaking:** `verify` elaborates each theorem statement, generated example and decoder again,
  outside the project, and compares it with the compiled one. `evaluate` of a compiled feature
  must have exactly the type `SpecInput → SpecOutput`.
- **Breaking:** every spec, hand-written ones included, needs a theorem that says something about
  its model. A spec without one, or a public theorem such as `True` or `x = x`, fails the Axiom
  Audit. Every theorem written in a spec is checked, also one named like a theorem that Lean
  generates, such as `eq_1`.
- **Breaking:** `verify` finds many more theorems that say nothing about the model. It puts an
  arbitrary function in the place of `evaluate` and refuses a theorem that still holds, such as one
  whose conclusion lists every value of an enum, whose assumptions exclude each other, or that
  assumes the rule itself. It also refuses an input that an assumption writes out, and two rules of
  a feature with the same statement. The message names the empty part and what to state instead.
  The trust boundary lists
  [what a reviewer must still find](docs/explanation/trust-boundary.md#empty-theorems-a-reviewer-must-find).
- **Breaking:** a quoted Lean name with a letter outside ASCII, an invisible character, a space at
  an end, or the words of another name with other spaces must be a name of a feature.
- **Breaking:** the oracle's `main` may use only its own module, `Specs.OracleWire` and the
  `evalWireJson` of each spec. In a spec without a feature file, `evalWireJson` must use
  `evaluate` when the module declares it.
- **Breaking:** `verify` rejects Lake settings that can change the proofs or the oracle binary,
  such as `moreLinkArgs`, `moreLeanArgs`, `plugins`, `extern_lib`, `precompileModules` and
  `leanOptions` outside a short list. Remove them: see the
  [allowed settings](docs/reference/stages.md#lake-configuration).
- **Breaking:** `verify` and `doctor` no longer support `formal/lakefile.lean`, which Lake runs as
  a program. Convert it with `cd formal && lake translate-config toml`.
- **Breaking:** Lake dependencies must be `path` dependencies inside the project, and their
  configuration and sources follow the same rules as `formal/`. Copy Git and registry
  dependencies into the project.
- **Breaking:** `verify` refuses a Lake package under `specs/` or in the Lake build directory.
  Move it elsewhere.
- **Breaking:** `formal/lean-toolchain` must name an official Lean release.

Parity:

- **Breaking:** a project with a `go.mod` at its root and Gherkin features needs a Go parity test, and
  `verify` runs `go test` for it. Run `bluffproof compile` and connect the test. If the project tests
  the feature in another language only, name its commands in `[suites]`.
- **Breaking:** run `bluffproof compile` once to update the generated parity tests. A sampled
  feature needs one comparison for each scenario, each guided or saved input and each of the 1,000
  generated inputs, and at least 200 distinct inputs instead of 16.
- **Breaking:** a hand-written suite for a compiled feature must also compare every input in the
  file that `BLUFFPROOF_PARITY_INPUTS` names. Leave `harness` out of its report lines.
- **Breaking:** a suite must report at least 100 distinct inputs for each hand-written spec it
  covers, with the output of your implementation. Replies alone no longer count. Append one line
  `{"spec":"<slug>","input":<input>,"actual":<output>}` to the file named by
  `BLUFFPROOF_PARITY_REPORT` for each input: the language guides show how. A spec with fewer than
  100 possible inputs has to become a feature.
- **Breaking:** a suite without a `spec` key must reach the minimum for every selected
  hand-written spec. To split them, give each spec its own `[suites.<name>]` table with a `spec`
  key. A helper module that another spec imports and that has no `evalWireJson` needs none.
- **Breaking:** a generated parity test that no suite runs fails `verify`. Add a suite for it in
  `[suites]`, or delete the test.
- **Breaking:** a generated parity test may not use `Oracle`, `ORACLE_BIN` or the scenario lookup
  outside its generated blocks. Move other tests that ask the oracle to a file of their own.
- **Breaking:** with `--require-suites` or `require_suites = true`, `BLUFFPROOF_ORACLE_BIN` and
  `LEAN_ORACLE_BIN` may only name the oracle that the run built. Unset them.

Files and toolchain:

- **Breaking:** `verify` refuses a Lean toolchain in the project that Git tracks. Take it out of
  Git. One that Git ignores still works, with a warning.
- **Breaking:** `toolchain --local` refuses a `.elan` that Git tracks, that is a link, or that
  already exists outside a Git repository. Remove it, or set `BLUFFPROOF_ELAN_HOME`.
- **Breaking:** `init`, `compile`, `agents` and the hooks write, replace and delete nothing through
  a symbolic link between the project root and the file. Replace the link with a real directory,
  or use `--no-agents` for linked agent directories.
- **Breaking:** `.bluffproof.toml` and the `--config` file must be regular files of at most 1 MiB.

### Added

- `bluffproof prove` helps with the proofs. For each rule it says whether it is proved, and
  otherwise writes a simple proof in place of the `sorry` or shows an input on which the rule is
  false. It also names the scenarios that the model gets wrong, the rules that `verify` refuses
  because they say nothing about the model, and what else `verify` needs. When no proof is
  missing, it runs the proof stages of `verify` and exits 0 only when they pass. `--check` writes
  no proof. It is not a verification. See [prove](docs/reference/cli.md#prove).
- `verify` checks Go code. `bluffproof init <slug> --bdd --lang go` and `compile --lang go` write a
  test that uses only the standard library, with Go types for the inputs and outputs of the feature.
  The [Go guide](docs/guides/go.md) and [examples/go-rate-limit](examples/go-rate-limit) show it.
- The [adapter protocol](docs/reference/adapter-protocol.md) connects a test in any language. The test
  answers inputs that `verify` sends over a local socket. `verify` picks the inputs, compares the
  outputs and finds the simplest failing input. Each suite gets a token that the test has to
  repeat. After a failure, the next run on the same computer sends the same inputs again. In JSON
  reports these suites have the `comparisonMode` `runner`.
- When no suite is selected, `verify` names a manifest in a subfolder and the `[suites]` table that
  it needs.
- `@stateful` features describe a sequence of commands, such as acquiring and releasing a lock. Lean
  proves each rule for every state that commands can lead to, and `verify` compares 1,000 or more
  sequences with Rust, TypeScript, Python and Go code. A failure shows the shortest sequence it
  found, step by step. See [the guide](docs/guides/stateful.md) and
  [examples/python-lease](examples/python-lease).
- `@range(minutes, 0..525600)` in a feature or an OpenSpec capability gives the numbers that a field
  can hold, both ends included, also in the setup and the commands of a `@stateful` feature. Parity
  tests stay inside and always try both ends, the oracle refuses other numbers, and theorems still
  hold for every number. Nothing outside is compared, so `verify` lists each range in its reports (`ranges` in JSON), and `diff` lists a new or narrower
  one as a possible weakening. See [Number ranges](docs/reference/gherkin.md#number-ranges).
- `verify` reads the numbers and short strings in the Rust, TypeScript, JavaScript and Python code
  behind each parity adapter and compares the implementation at each of them, so a branch such as
  `if minutes == 777` is found. The report says how many there were, and how many could not be tried
  or not in every field (`codeConstants` in JSON). See
  [Constants from the code](docs/reference/evidence.md#constants-from-the-code).
- After a pass, `verify` makes small faults in copies of the model and reports how many of them the
  compared inputs would notice, such as `Strength: 11 of 12 faults noticed`. For each missed fault it
  names the change and an input that catches it. The JSON report has them in `strength`. The score is
  on by default, adds about 2 seconds on the examples, and fails no run. `[strength]
  min_percent = 90` makes it a requirement for features, with exit code 13: `BP305` for a lower score
  and `BP306` for a spec without one. It is refused for hand-written specs, whose inputs can change
  from run to run. A fault that could not be tested is listed and counts as not noticed for the
  threshold. The report also names up to five undecided faults, and says how many there are when a
  run reaches the threshold. An expression that a type repeats, as in `Fin (size n)`, is changed in all
  places together. If a part of the model has a fault that does not fit and none that was compared, a
  run with a threshold fails with `BP306`, names the part and says what to do about it. The same goes
  for a limit that no input reaches, such as a refusal after 300 calls when no tested sequence is that
  long. The report names such a limit without a threshold, too. For information it also names calls of
  Lean's functions that no fault says anything about, and other places that no input reached. The
  JSON report has a count for every fault of the model. `[strength] enabled = false` turns the score
  off.
- After a pass, `verify` also warns when the theorems and scenarios say less than a rule: it names a
  small fault in the model that none of them excludes, an input with both answers, and the rules that
  allow both. It warns only when it is certain that all public theorems together allow both. One line
  counts the faults for which it cannot tell. The JSON report has the details in `strength[].rules`.
  The warning fails no run and does not count for `min_percent`.
- The strength score names each spec in which fewer than three faults change an answer, because even a
  full score then says little.
- `.bluffproof.toml` can state the version of its format with `version = 1`. Another version is
  refused.
- `bluffproof guide` prints one guide with everything a coding agent needs. The README has a
  prompt to paste, and `llms.txt` lists the documents.
- `bluffproof diff --base <ref>` lists rules, scenarios, theorem statements, hand-written specs,
  suites, settings, corpus lines and Lean build files that were removed, changed or added since
  the merge base. `--fail-on-weakening` exits 14 when something was removed, changed or loosened.
  It compares text for a human reviewer and does not judge meaning.
- On pull requests the GitHub Action shows that comparison at the top of the job summary and the
  comment. The new input `fail-on-weakening` (default `false`) makes it block, and the new output
  `spec-diff` holds the result.
- `bluffproof check-approved --commit <hash>` compares specs, proofs, settings, oracle tests and
  build configuration with a commit a human approved, byte for byte. `[protect] paths` adds files.
- `bluffproof plan --base <ref>` says which packages of a repository a change needs a proof or a
  comparison for, without starting Lean. `inputs` in `.bluffproof.toml` lists the code a package
  compiles from other directories.
- `bluffproof verify --fresh` builds the proofs and the oracle in a new directory, so prepared
  files in `formal/.lake` and a toolchain in the project's `.elan/` are not used.
- `verify` skips the Lake Build, the Kernel Check and the Axiom Audit when they passed before for
  the same files and tools. The cache is in your user cache directory and is ignored in CI, with
  `--fresh` and with `--no-cache`. `verify --fresh --save-proofs <dir>` saves proofs, and
  `--proof-cache <dir>` or `BLUFFPROOF_PROOF_CACHE` accepts them from a trusted directory, also in
  CI. See [Proof cache](docs/explanation/how-it-works.md#proof-cache).
- `verify` compiles its own Lean checks once for each toolchain and keeps them next to the proof
  cache, instead of having Lean interpret them in every run. In CI, with `--fresh` and with
  `--no-cache` Lean still interprets them. Where compiling does not work, `verify` says so once and Lean
  interprets them, with the same result. `BLUFFPROOF_COMPILE_CHECKS=0` turns it off. See
  [Compiled checks](docs/explanation/how-it-works.md#compiled-checks).
- After a change, `verify` checks only the modules again with the kernel that changed or import
  something that did, and a repeated `verify --spec` uses its own earlier result. `modulesReused` in
  the JSON report counts the others. The Axiom Audit still reads all modules. See
  [After a change](docs/explanation/how-it-works.md#after-a-change).
- `verify` names the Lean installation it used (`toolchainPath` in JSON) and warns when it is
  inside the repository (`toolchainInProject`).
- OpenSpec projects can compile and verify their capabilities in place. List them under
  `[openspec]` in `.bluffproof.toml`: each requirement needs its own theorem and each scenario is
  a checked example. `changes` applies the deltas of active changes with the rules of
  `openspec archive`. See [OpenSpec projects](docs/guides/openspec.md) and
  `examples/openspec-shipping`.
- Signed integers and optional values in features and capabilities. `@int(delta)` makes a field a
  Lean `Int`, and `@optional(note)` makes it an `Option` whose absent value is `null`.
  `@optional(tags[])` makes array elements optional.
- The JSON report of `verify` starts with `schemaVersion`, `decision`, `failedStage`,
  `diagnostics`, `nextAction` and `logPath`. `decision` is `passed`, `failed`, `not_checked` or
  `error`, and never `passed` without comparisons, so a run with `--proof-only` or without a suite
  is `not_checked` and still exits 0. `comparisons` counts them, and `notRun` lists what `--spec`
  or `--suite` left out. Each diagnostic has a stable code and names the rule or scenario and its
  lines. `compile`, `doctor` and `agents` take `--format json` too. The GitHub Action has the
  outputs `decision` and `comparisons`. See [JSON reports](docs/reference/json-report.md).
- A failed `verify` writes its complete log to `formal/.lake/bluffproof/last-failure.log`.
- `verify --github-annotations` marks the failing feature and Lean lines in a pull request. The
  Action uses it.
- Parity compares inputs that it builds from the constants of the model, the theorems and the
  feature, so `>` in place of `≥` fails without a scenario at the boundary. See
  [which inputs are compared](docs/reference/evidence.md#which-inputs-are-compared) and
  [the mistakes that can still pass](docs/reference/evidence.md#mistakes-parity-can-miss).
- A failing input is shrunk field by field in Rust, TypeScript and Python and saved to
  `specs/corpus/<slug>.jsonl`. Later runs compare the saved inputs first.
- Half of the sampled inputs use a new seed in each run. A failure prints it, and
  `BLUFFPROOF_PARITY_SEED` repeats the run.
- Test suites run at the same time. `max_parallel_suites` in `.bluffproof.toml` sets how many, and
  the default is half the CPU cores. Set it to `1` when suites share a port, a database or files.
- The agent hooks ask before a saved failing input or a verified OpenSpec spec changes. They also
  report protected files that a script, build tool or patch changed without an approval prompt.
  Run `bluffproof agents` to register `PostToolUse` for Claude Code shell commands.
- `init`, `compile` and `agents` print what they wrote. `compile` prints the type of every field
  in one line per feature, and `init` and `compile` print the next step.
- `bluffproof help <command>` works for every command, `--help` describes each option, and a
  mistyped command or option gets a suggestion.
- A guide for [coding agents in a pipeline](docs/guides/agent-pipelines.md) without network.
- `examples/bdd-access` decides which API token a signed-in user may create.
- Build provenance attestations for release archives, checked with `gh attestation verify`.
- A `lake-cache` input on the GitHub Action. `"false"` builds the proofs from scratch.
- `SECURITY.md`: how to report a verification bypass privately, and which commands are safe on
  code you have not reviewed.

### Changed

- Errors about names give the file and the line, and suggest a new name for a type. With several
  errors, the headline, the file and `--spec` in the next step belong to the same one.
- A feature field named like a Lean keyword gets a message that says to rename it, and a spec file
  with a `module` header gets the reason and the fix instead of `out of sync`.
- `verify` warns when a parity adapter catches every error, in the text and as `warnings` in the
  JSON report. The run does not fail for it.
- Compiled features whose inputs are only booleans, enums and objects of those, with at most 1,000
  combinations, compare every combination. Each needs one more comparison for each scenario.
- Generated parity tests wait up to 30 seconds for one oracle answer instead of 5. `verify` waits
  as long when it checks the scenarios against the oracle. Run `bluffproof compile`.
- Generated examples can be proved for models with recursion that ends by a measure, and for
  functions such as `String.toLower`. Run `bluffproof compile`. When an example fails, `verify`
  shows what the model returned, or says that Lean could not compute it.
- `comparisonMode` in the JSON report is `suite_reported` for every passing suite.
- The Axiom Audit runs once over all modules, which makes `verify` on many specs much faster. It
  lists every vacuous theorem at once and names the fix.
- The scenario replay starts one oracle process for each route instead of one for each scenario.
- `lake build` stops after 30 minutes and other Lean processes after 10. Set
  `BLUFFPROOF_LEAN_TIMEOUT` to change the limit.
- When a feature file or its `@slug` was renamed, `compile` says how to keep the old name or move
  the files, instead of telling you to delete your model and proofs.
- `doctor` no longer sends you to `npm ci` for Vitest when `package.json` does not name it.
- The rules and the skill for coding agents are shorter and name `bluffproof guide` first. Run
  `bluffproof agents`.
- The documentation has a new structure, with a tutorial and reference pages.
  [`docs/SUMMARY.md`](docs/SUMMARY.md) lists them.
- Release builds use full LTO and strip symbols.

### Security

- `doctor` runs no program from the repository, and no command takes `elan`, `lean` or `lake` from
  a virtual environment.
- `verify` runs `lean` and `leanchecker` from the pinned toolchain by path.
- The `SessionStart` hook deletes only its own records. The `Stop` hook compares the files with the
  commit itself instead of running `git status`, which starts programs that a repository
  configures. The hooks and `verify` walk each directory once however many links lead to it.
- Code under test that ends the process with status 0 partway no longer passes. Each generated
  parity test records that it finished, and `verify` requires that record.
- A private `evaluate` in another module no longer counts as the model in a theorem.
- The Axiom Audit reads the compiled modules as data, so code in a spec cannot change its output.
  It also rejects axioms in any declaration and code that runs in Lean's elaborator. Kernel Check
  covers every module the project builds.
- The Forbidden Scan rejects more ways to run code in the elaborator, reads `.lake` directories
  inside the source tree, and reads a `'` at the end of a Lean name as part of the name.
- `verify` links the oracle again in every run that builds, compares every other file in the build
  directory with Lake's record of it, and takes nothing from Lake's shared artifact cache. It
  fails when it cannot read a directory of Lean sources, and when `Cargo.toml` keeps Cargo from
  running a generated parity test.
- `verify` refuses compiled parts that do not belong to a module, such as an empty
  `Order.olean.private` that something put beside `Order.olean`. `leanchecker` read the proofs from
  that part, so a wrong proof in `Order.olean` passed, also with `--no-cache` and in CI when
  `formal/.lake` came from a cache.
- `verify` fails when a compiled module changes, appears or goes away while the checks run. It
  passes no variable that starts with `LD_` or `DYLD_` to Lean's tools, so a library in `LD_PRELOAD`
  cannot make `leanchecker` accept a proof.
- `verify` refuses compiled declarations that `leanchecker` accepts without looking at them, such as
  a constructor that is stored under another name. Lean does not write them, but someone who can
  write to `formal/.lake` could prove anything with one. The code for such a file is `BP209`.
- `verify` refuses an `import` that is a path, such as `import «/data/Order»` or
  `import Init.«../Order»`. Lean reads any compiled file through one, and `verify` could take it for
  a module of Lean that needs no check. So a project with a compiled file could pass with a wrong
  proof, also with `--fresh`, and the file could run code before the first check.
- `verify` refuses build output that Git tracks, in `.lake` or in the `buildDir` of
  `formal/lakefile.toml`. Lake uses a compiled file again when the record beside it fits, and a
  commit could bring both. Then a wrong proof passed, or the file ran code during the build. If you
  commit such a directory, remove it with `git rm -r --cached` and add it to `.gitignore`. The
  code is `BP208`.
- The GitHub Action no longer builds files that nobody checked. With `lake-cache`, which is on by
  default, it ran `lake build` before `verify`. A Lean file could run code there and replace itself
  with an honest one, so that `verify` passed. If your own workflow runs `lake build` before
  `bluffproof verify`, use the new `bluffproof verify --build-only` instead.
  The Action also saves only proofs that this command built. It kept build output that `verify` had
  refused, and the next commit could use it from the cache. Old caches are not used again.
- `verify` deletes the compiled file of a module that Lake no longer builds, because its source is
  gone or no target holds it any more. Lean still found that file, so a proof could pass with what
  an older source said.
- `verify` refuses an imported module that no library holds, or that more than one does. Lake does
  not build an import from the root of an executable, so Lean could take an older compiled file. If
  the message names a module of yours, add it to a `[[lean_lib]]`.
- A shortened failure report always names the input that failed. It could leave out that line and
  keep the seed.
- The Stop hook ignores a verification stamp that Git tracks. A commit could bring one for sources
  that were never verified.
- `verify` refuses a module of the project that shares its first name with one of Lean, such as
  `Lake.Version`, before the build instead of after it, also when only the letter case differs.
- No command passes escape sequences from the project to the terminal.
- The GitHub Action puts `human` and `json` reports into a code block, so text printed by a test
  cannot render as Markdown there. It refuses a toolchain that is not an official Lean release, and
  checks the attestation of a release it downloads when the GitHub CLI can.
- `bluffproof toolchain` and the GitHub Action download elan v4.5.0 and check its SHA-256 instead
  of running a script from elan's `master` branch.
- Actions and workflows are pinned to commit SHAs, and release archives are uploaded before
  anything runs them.
- `serde_json` 1.0.157, which no longer overflows the stack on deeply nested JSON.

### Fixed

- The first `verify` of a Rust project without a `Cargo.lock` no longer fails with BP003 when its suite
  runs `cargo test` without `--locked`. `verify` lets Cargo write the file before it records the inputs.
- A type with ten constructors or more can derive `DecidableEq`, `BEq` and `Ord` in a model. The
  Axiom Audit refused the function that Lean adds for them.
- Ctrl-C and SIGTERM remove the temporary directories of `verify`.
- Error messages name the cause and the next step. Outside a project, `verify` and `doctor` say
  that there is none (new code `BP017`, exit 2) instead of failing to read `formal/`, and
  `compile` installs nothing there.
- A renamed theorem is reported as `BP102` or `BP103` (exit 10) with the old name, not as a
  faulty feature. A proved theorem with a warning, such as an unused hypothesis, is still
  refused, as `BP202` instead of "not proved".
- An unconnected adapter and a missing `Cargo.lock` are reported before Lean builds. Where
  Cargo can keep the lock file elsewhere, Cargo still decides.
- A `--spec` name that matches no spec is `BP011` (exit 2) and lists the names there are, not
  a faulty feature. A long list of names for `--suite` is cut.
- A hand-written Lean spec without its `Check.lean` module is `BP103` (exit 10), as the other
  missing checks are; it was `BP101` (exit 2).
- A hand-written model that computes its result, such as `{ result := 2 * input.value :
  SpecOutput }`, is no longer taken for a placeholder that `compile` wrote.
- A model result with a magnitude above 9007199254740991 has its own code, `BP307`, and no
  longer blames the implementation. A wrong output key is named, a module that Node cannot
  find is the headline of the failure, and a number a feature cannot hold is reported at the
  line of its step.
- A suite whose program or working directory is missing is `BP304`, not a failed test (`BP302`).
  Where Go cannot compile the test or find an import, the report names the line and what to do.
- A theorem without parameters whose conclusion starts with `∀`, or has several parts that do, is
  accepted, as are statements about `inputs.map evaluate`.
- Generated TypeScript tests work with fast-check 3, 4 and 5. Version 5 has neither the default
  export nor `check`, which they used.
- The message for a list or an object written in a step shows all of it.
- `verify` no longer takes the recorded oracle replies or the test's exit status as proof. It asks
  the oracle for every reported input again and compares the answers itself.
- Integers in reported comparisons keep all their digits, so 2^64 and 2^64 + 1 differ.
- The report no longer says that parity passed when a suite's command hid the failure of its test.
- A malformed line in the oracle logs or in the parity report fails its suite with the file and
  line number.
- `OracleWire.lean` rejects a request that is not valid UTF-8 and a number of more than 64 digits.
  Run `bluffproof compile`. The wire protocol page covers projects with only hand-written specs.
- An `evaluate` that panics, throws or changes its input is reported with that input.
- A scenario with U+FFFD no longer fails the Rust and TypeScript tests.
- The generated Vitest test has a limit of 10 minutes instead of 5 seconds.
- The TypeScript test shows how `actual` differs when it prints like `expected`.
- The starter model of `init` rejects an output above 9007199254740991, and the starter tests stop
  an oracle that does not answer.
- Field and variant names such as `admit`, `repeat`, `extern` and `using` work, and so do output
  fields named `given`, `requires`, `ensures` or `throws`.
- `compile` refreshes the stub `evaluate` and rule stubs while nobody has edited them.
- A decimal or an exponent in a JSON block gets a clear message.
- `compile --check` and `verify` read the features and shared Lean files once.
- A proof by `grind` no longer fails the Axiom Audit because of a theorem that Lean adds itself.
- Generated Rust adapters allow `clippy::expect_used`, `clippy::panic` and `clippy::unwrap_used`,
  and `rustfmt` leaves them unchanged.
- `toolchain --local` returns only after `lean` and `lake` run, and `doctor` ends with `Ready.` or
  one `Not ready:` reason.
- The GitHub Action keeps its caches when verification fails.
- A closed stdout, as in `bluffproof verify | head -1`, gives exit code 2 instead of a panic. So
  does an argument that is not valid UTF-8.
- A temporary directory that a killed run left behind no longer makes a later run fail, and a
  process that the system stops says so.

## [0.1.0] - 2026-12-08

First release. Bluffproof checks code against a reference compiled from a Lean 4
model whose rules are proved, by running property-based parity tests in the
project's own test runner.

### Added

- `bluffproof init` scaffolds a Gherkin feature in Cucumber Markdown
  (`specs/<slug>.feature.md`) with `--bdd`, imports one with `--from`, or starts a
  prose spec with a hand-written Lean module. It writes the Lean project, a
  parity test for Rust, TypeScript or Python, and the agent files.
- `bluffproof compile` turns Cucumber Markdown and classic Gherkin features into
  a Lean module with wire types, a strict JSON decoder, one `example` per
  scenario and one theorem stub per `Rule:`, plus the oracle's dispatch and a
  parity test that keeps your `evaluate` adapter. `--check` fails CI when a
  generated file is out of date.
- `bluffproof verify` runs the Forbidden Scan, Spec Discovery, `lake build`, the
  Kernel Check, the Axiom Audit, the scenario corpus and Oracle Parity. For a
  compiled feature, parity requires 1,000 recorded comparisons plus one per
  scenario row, and checks each against the oracle's reply. Reports come as text, JSON, Markdown
  or a pull request comment. A passing run writes a verification stamp.
- `bluffproof toolchain --local` installs the pinned Lean toolchain into
  `.elan/`, and `bluffproof doctor` checks the toolchain, config, oracle and
  suites.
- `bluffproof agents` and `bluffproof hook` install and run rules, a skill and
  lifecycle hooks for Claude Code, Codex and Antigravity. The hooks guard the
  features, generated Lean, oracle entry, hook files and stamp, and send an
  agent back until `verify` passes.
- A GitHub Action that installs the CLI and Lean, runs `verify` and writes the
  job summary. On a failure it posts a pull request comment, and updates that
  comment once a later push passes.
- A deadline for each parity suite. `timeout_seconds` overrides the 600-second
  default. On timeout, Bluffproof stops the runner and reports its captured output.
- An opt-in shared elan cache across worktrees and CI jobs through
  `BLUFFPROOF_ELAN_HOME`.
- Release archives for Linux and macOS on x86_64 and aarch64, with `SHA256SUMS`.

### Changed

- `init` warns before it updates managed sections in existing agent files.
- The workspace root builds the CLI with `cargo build --release --bin bluffproof`.

### Fixed

- The Lean theorem audit accepts satisfiable enum guards and requires a
  kernel-checked proof before it reports a contradiction.

[Unreleased]: https://github.com/minikin/bluffproof/compare/v0.2.4...HEAD
[0.2.4]: https://github.com/minikin/bluffproof/compare/v0.2.3...v0.2.4
[0.2.3]: https://github.com/minikin/bluffproof/compare/082dce8eb812f48719a66e6cbd0092a07d992d15...v0.2.3
[0.2.2]: https://github.com/minikin/bluffproof/compare/v0.2.1...082dce8eb812f48719a66e6cbd0092a07d992d15
[0.2.1]: https://github.com/minikin/bluffproof/compare/v0.2.0...v0.2.1
[0.2.0]: https://github.com/minikin/bluffproof/compare/v0.1.0...v0.2.0
[0.1.0]: https://github.com/minikin/bluffproof/releases/tag/v0.1.0
