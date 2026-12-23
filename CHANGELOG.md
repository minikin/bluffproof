# Changelog

All notable changes to this project are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Changed

- **Breaking:** `verify` reads names the way Lean does in `theorem Money.rule_1` and
  `def Money.half`: a plain `min` there means `Money.min` when that exists, and is refused when Lean
  or an outer namespace has a `min` too. Write `Money.min`. The same counts for functions in `where`
  and `let rec` that hide a function of the project, for variables that hide a value of the
  project, and for a function that calls itself by a short name that Lean also has.
- A project type without parameters may be called `Task`, `Stream`, `Vector`, `Id` or `Option` when
  its members do not collide with those of Lean's type.
- `NAME` errors give the file and the line, suggest a new name for a type, and no longer report the
  constructor of a type that is refused itself. With several errors, the headline, the file and
  `--spec` in the next step belong to the same one.
- A feature field named like a Lean keyword gets a message that says to rename it, and a spec file
  with a `module` header gets the reason and the fix instead of `out of sync`.
- `verify` warns when a parity adapter catches every error, in the text and as `warnings` in the JSON
  report. The run does not fail for it.
- Generated examples can be proved for models with recursion that ends by a measure, and for
  functions such as `String.toLower`. Run `bluffproof compile` to update them.
- When an example fails, `verify` shows what the model returned, or says that the result is right
  and Lean could not compute it.
- Instances that only hold a proof, such as `Std.Commutative join`, `deriving Nonempty` and classes that
  extend one of Lean are accepted.
- The messages about theorems that say nothing name the fix for each reason. A crash on a damaged
  compiled module says to run `lake clean`.
- Generated parity tests wait up to 30 seconds for one oracle answer instead of 5, which a busy
  build machine could exceed. Run `bluffproof compile` to update them. `verify` waits as long when
  it checks the scenarios against the compiled oracle, and so does the template it suggests for
  a Rust suite.
- `doctor` no longer sends you to `npm ci` for Vitest when `package.json` does not name it. It says
  that a generated parity test runs without it.
- `compile` prints the type of every field in one line per feature, and lists them under
  `features` in its JSON report, so that a misread value shows at once.
- When a feature file or its `@slug` was renamed, `compile` says how to keep the old name or move
  the module and the parity test, instead of telling you to delete your model and proofs.
- `compile` prints a note when a listed OpenSpec change removes a requirement that the main spec
  does not have.
- Parity finds more mistakes. The guided inputs now also cover strings in the other case, with
  extra spaces, in another Unicode form, with CRLF and NUL; lengths up to 10,000 characters and
  5,000 items, in one-byte, multi-byte and surrogate-pair characters; arrays whose sum lands on
  a constant; pairs of fields; each enum value with every boundary; products, quotients and
  percentages, also near 2^53. See
  [which inputs are compared](docs/reference/evidence.md#which-inputs-are-compared) and
  [the mistakes that can still pass](docs/reference/evidence.md#mistakes-parity-can-miss).
- A run narrowed by `--spec` or `--suite` lists the specs and suites it left out, and the JSON
  report has them in `notRun`.
- The JSON report of `verify` has a `decision`: `passed`, `failed`, `not_checked` or `error`.
  It is never `passed` without comparisons, so a run with `--proof-only` or without a suite is
  `not_checked` and still exits 0. `comparisons` counts how often the suites compared the
  implementation with the oracle, in total and per spec. The GitHub Action has outputs with the
  same names.
- The documentation has a new structure. The README is a short introduction with a five-minute
  start, and the tutorial goes from an empty directory to a caught bug. New pages: trust
  boundary, hand-written specs, review of spec changes, failing inputs, verification stages,
  parity evidence, agent hooks, Gherkin reference and glossary. `docs/SUMMARY.md` lists them all.
- The rules and the skill for coding agents are shorter, name `bluffproof guide` first and say
  that no rule, theorem or adapter may be weakened. Run `bluffproof agents` to update them.
- `init`, the audit of a missing `#print axioms` line and the question about a feature edit say
  more exactly what to do next.

### Added

- `bluffproof guide` prints one guide with everything a coding agent needs, from installation to
  the report for the human. The README has a prompt to paste, and `llms.txt` lists the documents.
- `bluffproof check-approved --commit <hash>` compares specs, proofs, settings and oracle tests
  with a commit a human approved, byte for byte. Changed, deleted, new and ignored files,
  symlinks and changed modes all fail, and neither Git settings nor a changed object database
  can hide them. The commit decides what is protected, and `[protect] paths` adds to it. Build and
  test configuration such as `Cargo.toml`, `package.json`, `conftest.py` and lockfiles is protected
  as well, in the package and above it, because it decides which tests run. Such changes have the
  class `buildConfig`, all others `rules`.
- `bluffproof plan --base <ref>` says in well under a second which packages of a repository a
  change needs a proof or a comparison for, without starting Lean. It compares the files with that
  commit itself, computes the hash of every object it reads from Git again, and answers
  `needs_proof` when the proofs have no key or an input cannot be compared. `inputs` in
  `.bluffproof.toml` lists the code a package compiles from other directories.
- `bluffproof verify --fresh` builds the proofs and the oracle in a new directory, so prepared
  files in `formal/.lake` and a toolchain in the project's `.elan/` are not used.
- `verify` names the Lean installation it used, `toolchainPath` in JSON. When it is inside the
  repository, as after `bluffproof toolchain --local`, the run still passes and every format warns
  that whoever can change the project can change what it accepts (`toolchainInProject`).
- `verify` fails when `Cargo.toml` keeps Cargo from running a generated parity test, with
  `autotests = false` or a `[[test]]` entry that gives its name to another file.
- `verify` skips the Lake Build, the Kernel Check and the Axiom Audit when they passed before for
  the same specs, Lean files, build output and tools. Without a change, `--proof-only` on this
  repository takes under a second instead of 25. The oracle is checked against the entry before it
  is used, and the scan, the scenario replay and the suites always run. The report says when proofs
  came from the cache. It is in your user cache directory, and is ignored in CI, with `--fresh` and
  with `--no-cache`. See [Proof cache](docs/explanation/how-it-works.md#proof-cache).
- `verify --fresh --save-proofs <dir>` saves proofs with their oracle, and `--proof-cache <dir>` or
  `BLUFFPROOF_PROOF_CACHE` accepts them from a trusted directory, also in CI. `plan` reports
  `proofCached`.
- A guide for [coding agents in a pipeline](docs/guides/agent-pipelines.md) without network.
- OpenSpec projects can compile and verify their capabilities in place. List them under
  `[openspec]` in `.bluffproof.toml`: each requirement needs its own theorem and each
  scenario is a checked example. `changes` applies the deltas of active changes with the
  rules of `openspec archive`. `compile`, `verify` and `doctor` name every capability that is
  not verified, the JSON report has an `openspec` object, and the agent hook asks before a
  verified spec changes. `bluffproof diff` compares the listed capabilities by requirement
  and scenario. See `docs/guides/openspec.md` and `examples/openspec-shipping`.
- The agent hooks notice features, `.bluffproof.toml` and hook registrations that a script,
  build tool or patch changed without an approval prompt. `PostToolUse` reports the change
  and `Stop` asks about it once. Run `bluffproof agents` to register `PostToolUse` for
  Claude Code shell commands.
- `init`, `compile` and `agents` print what they wrote, and `init` and `compile` print the
  next step. `--check` still prints nothing when it passes.
- `--help` describes the options of every command, `bluffproof help <command>` works for all
  of them, and a mistyped command or option gets a suggestion.
- `bluffproof diff --base <ref>` lists rules, scenarios, theorem statements, hand-written
  specs, suites, settings, corpus lines and Lean build files that were removed, changed or
  added since the merge base. `--fail-on-weakening` exits 14 when something was removed,
  changed or loosened. It compares text for a human reviewer and does not judge meaning. Lean
  packages outside `formal/` and files that Git ignores are compared too. Changes that only the
  base has are listed apart as something this version lacks (`behind`), and never as weakenings.
- On pull requests the GitHub Action shows that comparison at the top of the job summary
  and the comment. The new input `fail-on-weakening` (default `false`) makes it block, and
  the new output `spec-diff` holds the result. With `comment: on-failure`, a possible
  weakening now also posts a comment on a passing run.
- Test suites run at the same time when a project has more than one. `max_parallel_suites` in
  `.bluffproof.toml` sets how many, and the default is half the CPU cores. The report keeps the
  order of the suite names. Set it to `1` when suites share a port, a database or files.
- `examples/bdd-access` decides which API token a signed-in user may create.
  The input is one scope (`read`, `write`, or `admin`) and a confirmation flag,
  six requests in all. A passing run reports 10 suite-reported comparisons:
  those six plus 4 scenario rows.
- Build provenance attestations for release archives, checked with
  `gh attestation verify`.
- A `lake-cache` input on the GitHub Action. `"false"` builds the proofs from scratch.
- `SECURITY.md`: how to report a verification bypass privately.
- Oracle Parity compares inputs at the constants of the Lean model. `verify` reads the Nat
  and String literals of `evaluate`, its helpers and the theorem statements, and every
  generated parity test compares `c - 1`, `c` and `c + 1` in each number field, so `>` in
  place of `≥` fails without a scenario at the boundary. Fields are also set equal to each
  other and to sums and differences of each other.
- A failing input is shrunk field by field in Rust, TypeScript and Python, with and without
  proptest, fast-check or Hypothesis, and saved to `specs/corpus/<slug>.jsonl`. Later runs
  compare the saved inputs first, and the agent hook asks before one is changed.
- Half of the sampled inputs use a new seed in each run. A failure prints it, and
  `BLUFFPROOF_PARITY_SEED` repeats the run.
- The JSON report of `verify` starts with `schemaVersion`, `failedStage`, `diagnostics`,
  `nextAction` and `logPath`. A diagnostic has a stable code and names the scenario or rule,
  its line in the feature or OpenSpec file, the Lean line and the counterexample. An error of
  `lake build` is traced back to the scenario or rule it belongs to. `compile`, `doctor` and
  `agents` take `--format json` too. See `docs/reference/json-report.md` and
  `docs/reference/report.schema.json`.
- A failed `verify` writes its complete log to `formal/.lake/bluffproof/last-failure.log` and
  names that file.
- `verify --github-annotations` marks the failing feature and Lean lines in a pull request. The
  Action uses it.
- Signed integers and optional values in Gherkin features and OpenSpec capabilities.
  `@int(delta)` makes a field a Lean `Int`, and `@optional(note)` makes it an `Option` whose
  absent value is `null`. `@optional(tags[])` makes array elements optional. The parity tests
  sample, shrink and enumerate both, and try both signs of each constant in the model.
  Features without the tags compile to the same files as before.
- `bluffproof diff` lists an `@int` or `@optional` tag that was added to or removed from an
  existing feature as a possible weakening, under the kind `type`.
- The Gherkin reference shows where Lean arithmetic differs from Rust, JavaScript and Python:
  `Nat` subtraction, division by zero and the rounding of `Int` division.

### Security

- `doctor` runs no program from the repository. It ran `.elan/bin/elan` and tools in `.venv/bin`
  of a clone nobody had reviewed. It now reports them as `in the project, not run` and checks an
  elan home in the project by its files. No command takes `elan`, `lean` or `lake` from a virtual
  environment.
- **Breaking:** `toolchain --local` refuses a `.elan` that Git tracks, that is a link, or that already
  exists outside a Git repository. Such a directory took the place of the download that is
  checked against its SHA-256.
- **Breaking:** `verify` refuses a Lean toolchain in the project that Git tracks. One that Git
  ignores still works, with a warning.
- **Breaking:** `init`, `compile`, `agents` and the hooks write, replace and delete nothing through
  a symbolic link between the project root and the file, also when the link stays in the
  repository. A committed link could change files in your home directory. Replace the link with a real
  directory, or use `--no-agents` for linked agent directories.
- The `SessionStart` hook deletes only its own records. With a link in place of its directory it
  deleted old files elsewhere.
- The `Stop` hook compares the files with the commit itself. It ran `git status`, which starts the
  file monitor and filters that a repository configures.
- The hooks and `verify` walk each directory once however many links lead to it. What a link says is
  always part of the fingerprint. A very large place outside the project is not read,
  `verify` names it, and the hooks have a limit on files and bytes.
- **Breaking:** `.bluffproof.toml` and the `--config` file must be regular files of at most 1 MiB.
  Through a link, the error message showed a line of the file it led to.
- [Which commands are safe on code you have not reviewed](SECURITY.md#commands-on-code-you-have-not-reviewed)
  is documented.
- Code under test that ends the process with status 0 partway, such as `process::exit(0)`,
  `process.exit(0)` or `os._exit(0)`, no longer passes. Each generated parity test records that
  it finished, bound to the run through `BLUFFPROOF_PARITY_RUN`, and `verify` requires that
  record. The guided inputs no longer count toward the 1,000 generated ones.
- A scenario lookup below the generated blocks of a parity test, which replaces the adapter in
  TypeScript and Python, stops `verify`. So does code outside those blocks that uses the oracle.
- **Breaking:** a declaration in a spec cannot have a name that Lean already uses, whatever its
  arguments are, so `insert`, `get`, `Task` or `Id` must be renamed or become a member of a type of
  yours, as in `def Cart.insert`. Before, a function with other or optional arguments could
  redefine `true` or `not`. The same holds for local functions and for variables that are
  functions. An instance argument such as `[Add Nat]` and `letI` in a statement are refused.
- **Breaking:** every theorem written in a spec is checked for saying something, whatever its name
  is. A theorem named like one that Lean generates, such as `SpecInput.valid` or `eq_1`, was
  not checked before and could stand for a rule that it did not prove.
- **Breaking:** a quoted Lean name with a letter outside ASCII, an invisible character, a space at
  an end, or the words of another name with other spaces must be a name of a feature.
- `verify` links the oracle again in every run that builds, so a replaced one is never run. It compares every other
  file in the build directory with Lake's record of it, builds those that differ again and prints a warning.
  `plan` asks for a proof when `formal/.lake/package-overrides.json` exists, which `verify` refuses.
- **Breaking:** a project's Lean files may hold only a short list of commands: imports,
  `namespace`, `section`, `open`, definitions, types, instances, theorems, examples and
  `#print axioms`. `notation`, `variable`, `include`, `local`, `scoped`, `export`, `#guard_msgs`,
  `include_str` and all others fail the Forbidden Scan with the line and what to write instead.
  They could make a theorem mean something else than its text, hide an error, or leave an old
  build in place. Lean's own parser reads the files before the build, dependencies included.
- **Breaking:** `verify` elaborates each theorem statement, generated example and decoder again,
  outside the project, and compares it with the compiled one. `evaluate` of a compiled feature
  must have exactly the type `SpecInput → SpecOutput`.
- **Breaking:** an instance must be for a type the project declares, so `100`, `=` and `≤` keep
  their meaning. A handwritten instance that differs from one Lean already finds is refused, and
  so is a declaration that hides a name such as `min` or `true`. New code: `BP207`.
- **Breaking:** the oracle's `main` may use only its own module, `Specs.OracleWire` and the
  `evalWireJson` of each spec. In a spec without a feature file, `evalWireJson` must use
  `evaluate` when the module declares it.
- A private `evaluate` in another module no longer counts as the model in a theorem.
- The GitHub Action puts `human` and `json` reports into a code block in the job summary and the
  comment, so text printed by a test cannot render as Markdown or HTML there.
- `verify` no longer lets Lake take build files from its shared artifact cache.
- `diff` ignores grafts and the commit graph, and never starts a transport to fetch objects.
- **Breaking:** `verify` rejects Lake settings that can change the proofs or the oracle
  binary, such as `moreLinkArgs`, `moreLeanArgs`, `plugins`, `extern_lib`,
  `precompileModules` and `leanOptions` outside a short list. The
  [allowed settings](docs/reference/stages.md#lake-configuration) are documented.
- **Breaking:** `verify` and `doctor` no longer support `formal/lakefile.lean`, which Lake
  runs as a program. Convert it with `cd formal && lake translate-config toml`.
- **Breaking:** Lake dependencies must be `path` dependencies inside the project. Their
  configuration and sources follow the same rules as `formal/`. Git and registry
  dependencies fail.
- **Breaking:** `formal/lean-toolchain` must name an official Lean release.
- **Breaking:** every spec, hand-written ones included, needs a theorem that says something
  about its model. A spec without one, or a public theorem such as `True` or `x = x`, fails
  the Axiom Audit.
- The Axiom Audit reads the compiled modules as data, so code in a spec can no longer change
  its output. It also rejects axioms in any declaration, code that runs in Lean's elaborator,
  and names such as `evaluate._unsafe_rec` that the compiler runs in place of `evaluate`. It
  recognizes toolchain modules by location instead of by name.
- Kernel Check covers every module the project builds, including Check files, helper modules,
  `Main` and dependencies, not only specs.
- The Forbidden Scan rejects more ways to run code in the elaborator, such as
  `command_elab`, `simproc` and `run_tac`, and reads `.lake` directories inside the source
  tree.
- `verify` runs `lean` and `leanchecker` from the pinned toolchain by path, so an executable
  in the project or its virtual environment cannot replace them.
- `bluffproof toolchain` and the GitHub Action no longer run `elan-init.sh` from elan's
  `master` branch. They download elan v4.5.0 and check its SHA-256 before running it.
- The Action and the workflows pin third-party actions to commit SHAs.
- No command passes escape sequences from the project to the terminal, for example from a suite
  name, a command, a toolchain name or a configuration error. They are shown as `\u001b`, which
  in a JSON report is the same character as before.
- `bluffproof diff` quotes the names of directories in its notes, so a name in a pull request
  can no longer put links, images or HTML into the comment and the job summary.
- `bluffproof diff` lists a Lean toolchain in `.elan/`. Adding or changing one in a commit is a
  weakening, because `verify` runs it.
- A commit whose directories repeat each other without end, which takes 2 KB, no longer hangs
  `diff`, `plan` and `check-approved`. They read at most 1,000,000 files and directories and
  256 MiB of content, and exit 2 past that.
- The scan for forbidden words reads a `'` at the end of a Lean name as part of the name. After
  `a'"`, it took code for a comment and the other way round.
- `bluffproof verify --fresh` no longer copies build output from a directory such as `.LAKE`, which
  is `.lake` on a file system that ignores case. It refuses such a spelling.
- `bluffproof verify` fails when it cannot read a directory of Lean sources. It used to skip the
  directory.
- The Action stops before it installs Lean when `formal/lean-toolchain` does not name an official
  Lean release. elan would download and run a toolchain from any URL in that file.
- The Action checks the build provenance attestation of the release it downloads when the GitHub
  CLI can, and does not install an archive without a valid one.
- Release archives are uploaded before anything runs them, so a test cannot change what is
  attested and published.
- `serde_json` 1.0.157, which no longer overflows the stack on deeply nested JSON.

### Fixed

- The agent hooks report saved failing inputs in `specs/corpus/` that a script deleted or
  shortened. Before, only a command that named the file was noticed.
- `compile --check` and `verify` read the features and shared Lean files once instead of once for
  each feature.
- A decimal or an exponent in a JSON block gets the message that a step value gets, and no longer
  one about a field name `$serde_json::private::Number`.
- `@int(field[])` says to write `@int(field)`, which already covers the elements of an array.
- **Breaking:** a struck-through `Feature:`, `Rule:`, `Scenario:` or `Requirement:` title in
  Markdown is an error. Before, it was compiled as if it were not struck through.
- A passing `compile`, `doctor` or `agents` report is no longer cut to 40 entries per list. A failed one
  says in `omitted` how many entries of each list it left out.
- An `Examples:` column that no step uses is an error. Before, rows that expected `false` could
  compile as `true`. A placeholder can have any column name, such as `<max.a>` or `<größe>`,
  instead of staying in the text, and an unknown one is an error.
- A cell with `,` or ` and ` no longer adds a second value to its step. In `"<name>"` the cell is
  plain text, and in JSON a placeholder outside quotes needs a JSON value.
- `inconsistent value types`, `mismatched field keys` and
  `the same input has contradictory scenario outputs` name the line of the other scenario, and the
  first shows both values.
- A Rust project passes when one feature uses `@int` or `@optional` and another does not. Each
  Rust test read the inputs of every feature and stopped at types it did not know.
- A scenario with U+FFFD, the replacement character, no longer fails the Rust and TypeScript tests.
- `evaluate` gets its own copy of the input in TypeScript and Python. Code that changed its
  input gave a wrong message and no counterexample. The message now names the change.
- The generated Vitest test has a limit of 10 minutes instead of the default 5 seconds, which a
  slow machine could exceed.
- An `evaluate` that throws on a scenario gives a counterexample in TypeScript and Python too.
- The TypeScript test shows how `actual` differs when it prints like `expected`: a class
  instance, a field that is `undefined`, or `-0`.
- The report no longer says that parity passed when a suite's command hid the failure of its test.
- Field and variant names such as `admit`, `repeat`, `extern` and `using` work. `compile` writes
  them as `«admit»`, and refuses names that Lean declares for every type, such as `rec`.
- `verify` no longer takes the recorded oracle replies or the test's exit status as proof.
  After each suite it asks the oracle it built for every reported input again, in one process,
  and compares the answers with the reported outputs. A test that swallows a mismatch, sends
  one input 100 times or writes its own log now fails.
- Integers in reported comparisons keep all their digits. Before, values that a 64-bit float
  cannot tell apart, such as 2^64 and 2^64 + 1, compared as equal.
- `OracleWire.lean` rejects a request that is not valid UTF-8 with a clear error, and rejects a
  number of more than 64 digits at once. To send a real U+FFFD character, write `\ufffd`. Run
  `bluffproof compile` to update a project with features. The wire protocol page describes the
  update for projects that have only hand-written specs.
- A malformed line in the oracle logs or in `BLUFFPROOF_PARITY_REPORT` fails its suite with the
  file and line number.
- The starter model from `bluffproof init` rejects an output above 9007199254740991, which
  JavaScript would round. The starter tests stop an oracle that does not answer and name the
  input.
- **Breaking:** a generated parity test that no suite runs fails `verify`. Before, a `[suites]`
  table could leave out a language whose code was broken. Add a suite for the test, or delete
  the test. `compile` no longer writes a deleted test again when `[suites]` is set and another
  language still has one.
- A proof by `grind` no longer fails the axiom audit because of a theorem that Lean adds by
  itself, such as `Decidable.decide.hcongr_2`. Its axioms are still checked.
- An `evaluate` that panics or throws is reported with its input, like any other mismatch.
- `compile` refreshes the stub `evaluate` and rule stubs when the feature changes, as long as
  nobody has edited them. Before, it left the old ones behind and exited 0.
- An argument that is not valid UTF-8 exits 2 with a message instead of a panic.
- Generated Rust parity adapters allow `clippy::expect_used`, `clippy::panic`, and
  `clippy::unwrap_used` on the generated items, and `rustfmt` leaves those items
  unchanged. A workspace that denies those lints, or formats with its own `rustfmt`
  options, can keep `tests/*_oracle.rs` generated by `bluffproof compile`.
- `bluffproof toolchain --local` now downloads the pinned Lean toolchain and returns
  only after `lean --version` and `lake --version` succeed for that toolchain.
  A global install uses `~/.elan` when `ELAN_HOME` is unset. `bluffproof doctor`
  ends with `Ready.` or one `Not ready:` reason, including a missing config file
  or a toolchain whose version commands fail.
- Oracle Parity for a small finite domain requires every enumerated input, and one
  extra comparison for each scenario row. An input outside the domain cannot stand
  in for a missing cell, and repeating one scenario cannot cover the others.
- The GitHub Action keeps its caches when verification fails. The proof cache is saved
  before the parity suites run, and caches saved by earlier versions are not reused.
- A closed stdout, as in `bluffproof verify | head -1`, ends every command except `guide` with an
  error message and exit code 2. `verify`, `doctor` and `help` panicked with exit code 101.
- `bluffproof diff` compares strings after a `'\"'` in a Lean file. It could report a changed one
  as no change. It also lists every file whose bytes differ, one with only another comment too.
- `bluffproof diff` no longer takes minutes for a file with thousands of nested namespaces or of
  theorems with the same name. Nested namespaces whose names have more than 2,000 bytes together
  are an error.

### Changed

- **Breaking:** `verify` refuses a Lake package under `specs/` or in the Lake build directory. The
  proof cache and `plan` left `specs/corpus/` out, so changed Lean code there went unnoticed. Only the
  saved inputs in `specs/corpus/<slug>.jsonl` are left out now. Move such a package elsewhere.
- **Breaking:** text without quotes in a feature or OpenSpec scenario must be one plain word.
  `not true`, `True`, `yes`, `none`, `>= 5`, `1 # one`, `5 kg`, `1_000`, `[1, 2]`, `**1**` and
  `over the limit` used to become strings without a word. The error names the likely intention,
  and quotes keep the exact text. Variants of an `@enum` need no quotes. Invisible characters
  are refused in quoted text too.
- **Breaking:** a table under a step needs the header `| field | value |` in `.feature` and
  `.feature.md` files, as in OpenSpec. A list written as a table was read as fields and values.
- **Breaking:** values in `When` text and in the text above a table or JSON block are errors in
  features, as they were in OpenSpec. A bare word that names another field, a `Given` or `When`
  after a `Then`, other text or tags inside a scenario, keywords in another case and
  `# language:` other than `en` are errors too. None of them was checked before.
- **Breaking:** in a quoted table cell only `\|` is an escape of the table. The others are those
  of the quoted text, so `"C:\\new"` is `C:\new` and no longer holds a line break.
- **Breaking:** run `bluffproof compile` once to update the generated parity tests. A sampled
  feature needs one comparison for each scenario, each guided or saved input and each of the
  1,000 generated inputs. Before, guided inputs counted toward the 1,000. In a hand-written
  suite, leave `harness` out of the report lines.
- **Breaking:** a generated parity test may not use `Oracle` or `ORACLE_BIN` outside its
  generated blocks. Move other tests that ask the oracle to a file of their own.
- **Breaking:** exit codes say what failed. 1 is now an unexpected error only. 2 also covers a
  feature that does not parse and every `doctor` problem. 10 means generated files or
  agent files are out of date, 11 a proof failed, 12 a scenario failed, 13 parity failed, 14
  `diff --fail-on-weakening` found something and 15 `check-approved` found a difference.
- **Breaking:** a failed `verify` prints less than 16 KB in the default and JSON formats.
  `failureExcerpt` and the `detail` of a suite hold the start and end of the log, and `specs`
  lists only some of the passing modules, with the rest counted in `omitted`.
- **Breaking:** a suite must report at least 100 distinct inputs for each hand-written spec it
  covers, with the output of your implementation. Replies alone no longer count. For each
  input, append one line `{"spec":"<slug>","input":<input>,"actual":<output>}` to the file named
  by `BLUFFPROOF_PARITY_REPORT`. The language guides show the few lines to add. A spec with
  fewer than 100 possible inputs has to become a feature, which `verify` compares in full.
- **Breaking:** a suite without a `spec` key must reach the minimum for every selected
  hand-written spec. Before, the specs shared one count. A helper module that another spec
  imports and that has no `evalWireJson` needs none. To split them, give each spec its own
  `[suites.<name>]` table with a `spec` key.
- **Breaking:** with `--require-suites` or `require_suites = true`, `BLUFFPROOF_ORACLE_BIN` and
  `LEAN_ORACLE_BIN` may only name the oracle that the run built. Any other binary exits 13.
- `comparisonMode` in the JSON report is `suite_reported` for every passing suite, and
  `suiteReportedComparisons` is always present.
- The scenario replay starts one oracle process for each route instead of one for each scenario.
- The errors for a negative number, a decimal and `null` in a feature name the fix: an `@int`
  tag, minor units such as cents, or an `@optional` tag.
- The vacuity audit splits up to three `Option` values into cases, so a theorem whose
  hypotheses exclude both `none` and every `some` fails as a contradictory hypothesis.
  It lists every vacuous theorem at once instead of the first.
- **Breaking:** a sampled feature needs at least 200 distinct inputs instead of 16, and a
  hand-written suite for a compiled feature must also compare every input in the file that
  `BLUFFPROOF_PARITY_INPUTS` names.
- **Breaking:** `compile` and `compile --check` exit 10 when code outside the generated blocks
  no longer fits the feature: a leftover scenario lookup, a model that reads a removed input
  field, or a proved theorem for a rule that was renamed or removed. The message names the
  line and the fix.
- The agent rules, the skill and the help recommend
  `bluffproof verify --proof-only --spec <Name>` between edits. A full
  `bluffproof verify --require-suites` is still required.
- The Axiom Audit runs once over all modules instead of once per theorem, which makes
  `verify` on many specs much faster.
- `lake build` stops after 30 minutes and other Lean processes after 10. Set
  `BLUFFPROOF_LEAN_TIMEOUT` to change the limit.
- A temporary directory that a killed run left behind no longer makes a later run fail.
- When the system stops Lean, for example because memory ran out, the failure says so instead of
  being empty.
- Compiled features whose inputs are only booleans, enums and objects of those, with at
  most 1,000 combinations, compare every combination in the generated Rust, TypeScript
  and Python parity tests. Larger and unbounded schemas still sample 1,000 inputs.
  Oracle Parity requires every enumerated input, plus one more comparison for each
  scenario row. A verification stamp from an earlier rules epoch does not satisfy the
  stop hook.
- Release builds use full LTO and strip symbols, which makes the binary about 28% smaller.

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

[Unreleased]: https://github.com/minikin/bluffproof/compare/v0.1.0...HEAD
[0.1.0]: https://github.com/minikin/bluffproof/releases/tag/v0.1.0
