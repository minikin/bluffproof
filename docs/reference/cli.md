# Command line

| Command | Purpose |
|---|---|
| `bluffproof guide` | Print the guide for coding agents, for this version |
| `bluffproof prove` | Find proofs for the rules, or an input on which a rule is false |
| `bluffproof verify` | Run the Lean stages and the oracle parity suites |
| `bluffproof init` | Create a spec with its Lean modules and a parity test: a Gherkin feature with `--bdd` or `--from`, otherwise a hand-written spec |
| `bluffproof compile` | Generate Lean types, examples, rule stubs and parity tests from `specs/*.feature.md`, `specs/*.feature` and the listed [OpenSpec capabilities](../guides/openspec.md) |
| `bluffproof diff` | List what changed in specs, theorem statements and verification settings since a base commit |
| `bluffproof check-approved` | Check that specs, proofs, oracle tests and build settings are those of an approved commit |
| `bluffproof plan` | Say which packages a change needs a proof or a comparison for, without starting Lean |
| `bluffproof agents` | Install or check the rules, skills and hooks for Claude Code, Codex and Antigravity |
| `bluffproof hook` | Answer one lifecycle event from a coding agent |
| `bluffproof toolchain` | Install the Lean toolchain pinned in `formal/lean-toolchain` |
| `bluffproof doctor` | Report on the toolchain, `.bluffproof.toml`, the oracle and each suite |

`bluffproof help <command>` prints the same text as the `--help` option of that command. A
mistyped command or option exits 2 and names the closest match, as in
`unknown subcommand 'verfiy'. Did you mean 'verify'?` Options take their value as the next
argument, `--lang ts`. An argument that is not valid UTF-8 exits 2 as well.
`bluffproof --version` prints the version.

On this page, what applies to a Gherkin feature applies to a listed OpenSpec capability too. The
[glossary](glossary.md) explains the other terms.

Settings resolve in one order everywhere: a command-line flag overrides
[`.bluffproof.toml`](config.md), which overrides the built-in default.

## guide

<!-- output: bluffproof guide --help -->
```text
Print the guide for coding agents: when to use Bluffproof, each step with a worked example,
proofs that work, common failures, and what a human has to approve.

USAGE
  bluffproof guide

OPTIONS
  -h, --help  Print help

The guide is part of this binary, so it fits this version and needs no network.
```

It prints [agent_guide.md](../../crates/bluffproof/src/agent_guide.md) as Markdown.

## Project root

`verify`, `prove`, `toolchain`, `doctor` and `diff` work on the nearest directory, starting from the current
one and walking up, that contains `formal/lakefile.toml`, a regular `specs/` directory
with at least one regular `.feature` or `.feature.md` file, a `.bluffproof.toml` with an
`[openspec]` table, or `.git`.
`.bluffproof.toml`, `formal/`, `.elan/` and `.venv/` are all looked up there.

`init`, `compile` and `agents` use the current directory when it holds
`formal/lakefile.toml`, `Cargo.toml`, `package.json`, `pyproject.toml` or `.git`, and
otherwise fall back to the same walk. `hook` starts the walk from the directory in the
agent's payload.

`check-approved` takes the closest package at or above the current directory from the approved
commit, not from the disk. `plan` looks at every package of the repository.

## verify

<!-- output: bluffproof verify --help -->
```text
Check the Lean proofs and run the oracle parity suites.

USAGE
  bluffproof verify [options]

OPTIONS
  --config <path>          Load a config file (default: .bluffproof.toml at repo root)
  --suite <name>           Run a configured suite by name (repeatable)
  --spec <filter>          Match Lean module names by substring
  --require-suites         Fail if no oracle parity suites are selected
  --proof-only             Verify Lean proofs and skip oracle parity
  --build-only             Check the sources and build the proofs, but verify nothing
  --fresh                  Build in a new directory and trust no existing formal/.lake
  --no-cache               Check the proofs even when they passed before for the same files
  --proof-cache <dir>      Accept saved proofs from this trusted directory, also in CI
  --save-proofs <dir>      Save the proofs of a passing --fresh run for --proof-cache
  --format <format>        Render human, json, markdown, or pr-comment (default: human)
  --pr-comment             Alias for --format pr-comment
  --comment-marker <text>  Set the sticky PR comment marker
  --output <path>          Write the rendered report to a file
  --json-output <path>     Also write the JSON report to a file
  --github-output <path>   Append verification outputs for GitHub Actions
  --github-annotations     Also mark the failing lines in a GitHub Actions run
  -h, --help               Print help

FAST CHECKS
  While you edit one spec, --proof-only --spec <Name> skips the suites and audits
  that spec alone. It does not replace a full run: finish with --require-suites.

EXAMPLES
  bluffproof verify --proof-only --spec RateLimit
  bluffproof verify --require-suites
  bluffproof verify --suite rust --suite python --require-suites
  bluffproof verify --format markdown --output verification.md

EXIT CODES
  0   Success
  1   Unexpected error, such as a file that cannot be written
  2   Invalid arguments, config or feature, or missing Lean tools
  10  Generated files are out of date, or edited code no longer fits the feature
  11  A Lean file does not build, or a rule is not proved
  12  The model disagrees with a scenario
  13  Parity failed: the implementation differs, or a suite did not check it
  14  diff --fail-on-weakening found something removed, changed or loosened
  15  check-approved found a protected file that differs
```

### Choosing what runs

| Flag | Default | Effect |
|---|---|---|
| `--proof-only` | off | Run Forbidden Scan, Lake Build of every library and executable the Lake configuration declares, Kernel Check and Axiom Audit. With Gherkin features in `specs/`, the scenario replay also runs. Skip suite discovery and execution while still reading `.bluffproof.toml` and validating any `--suite` names. A passing run prints `Lean proofs passed. Oracle parity skipped.` |
| `--build-only` | off | Run the Forbidden Scan and the Lake Build, then stop. Nothing is verified, and no report or stamp is written. The Action fills its build cache this way. It implies `--proof-only`. |
| `--require-suites` | off, or `require_suites` from the config | Fail with exit 13 when no suite is selected, or when `BLUFFPROOF_ORACLE_BIN` or `LEAN_ORACLE_BIN` names a binary other than the oracle this run built. |
| `--suite <name>` | every configured suite | Run only the named `[suites.<name>]` table. Repeatable. |
| `--config <path>` | `.bluffproof.toml` in the project root | Read this config file instead. A missing default file is fine. A missing `--config` file is an error, and so is one that is a symbolic link or larger than 1 MiB. |
| `--spec <filter>` | every spec module | Report and count theorems only for modules whose name (`Specs.TokenBucket`) or file stem (`TokenBucket`) contains `<filter>`, case-insensitively. Kernel Check covers those modules and what they import. The Forbidden Scan still covers every file, Lake still builds every module, and the Axiom Audit still rejects forbidden declarations in every module the oracle imports. |

While you edit one spec, `bluffproof verify --proof-only --spec <Name>` is the fastest check:
it skips the suites and audits that spec alone. A full `bluffproof verify --require-suites` is
still required before you finish, because the narrow run says nothing about your
implementation or the other specs.

`--proof-only` and `--require-suites` together are rejected with exit 2:
`--proof-only conflicts with --require-suites`. `require_suites = true` in the config is
ignored under `--proof-only`.

Every suite that runs must exit 0, call the oracle and show enough comparisons, or it fails Oracle
Parity even when its tests pass. [Parity evidence](evidence.md#what-a-suite-must-show) has the
minimums. A parity test whose adapter is still the generated placeholder stops the run before any
suite starts, with
``<path> uses the scaffolded SCENARIOS lookup. Replace it in evaluate with a call to the production implementation.``
`compile --check` and `--proof-only` skip that check.

`--require-suites` does not change these minimums. Without it, a run with no suite passes on
the Lean stages alone, and a run may use an oracle override that matches no source.

`--suite` needs a `[suites]` table. With automatic detection there is nothing to select,
and `verify` stops with `--suite requires at least one configured suite`. An unknown name
stops it with `unknown suite "<name>"; configured suites: <list>`. Both exit with 2.

`--spec` filters Lean modules, while the `spec` key of a suite table sets `BLUFFPROOF_SPEC`
and scopes that suite to one feature. When `--suite` selects a suite whose `spec` names
a Gherkin feature excluded by `--spec`, `verify` fails before running any suites. Without
`--suite`, suites whose `spec` names an excluded feature are skipped.

### Building from clean

Lake keeps a build file when the trace next to it fits, and does not notice when the file itself
was replaced. Whoever can write to `formal/.lake` can therefore plant a compiled module or an
oracle. `--fresh` copies the Lean sources and specs to a new temporary directory and builds
there. It neither reads nor deletes `formal/.lake`, a custom `buildDir`, or the `.lake` of a
package that `formal/` requires, and it does not use Lake's artifact cache or a toolchain in the
project's `.elan/`. The suites still run in the project, with the new oracle. A symlink among the
copied files is an error. Expect the time of a first build. Only
the record of a passed run for the agent hooks, `bluffproof-verified.json`, is written to
`formal/.lake`.

`--fresh` does not cover what your test runner built before: see
[Coding agents in a pipeline](../guides/agent-pipelines.md#build-directories).

### Proof cache

When the specs, the Lean files and the tools are the same as in a run that passed, `verify` skips
the Lake Build, the Kernel Check and the Axiom Audit. The Forbidden Scan, the scenario replay and
the parity target, adapter and oracle checks always run. On your computer, a passing parity suite
whose workspace files (including `docs/`, `README.md`, `CONTRIBUTING.md`, lockfiles, external path
dependencies and symlinked file targets), parity inputs, oracle binary, suite command and suite
environment variables are unchanged is also reused from `$XDG_CACHE_HOME/bluffproof/results`.
Failing suites are never cached, and `--fresh`, `--no-cache`, `--proof-cache`, `CI`, and oracle
or loader overrides always run fresh differential sampling. The report says so in a `Proof cache:`
line and in the `proofCache` object, and it also gives the reason when an entry was ignored.
[How the cache works](../explanation/how-it-works.md#proof-cache) says what it is worth.

| Run | Cache |
|---|---|
| On your computer | Reads and writes `$XDG_CACHE_HOME/bluffproof/proofs`, by default `~/.cache/bluffproof/proofs` |
| `CI` is set, and neither empty, `0` nor `false` | None |
| `--fresh` | None |
| `--proof-cache <dir>`, or `BLUFFPROOF_PROOF_CACHE=<dir>` | Reads only `<dir>`, also in CI and with `--fresh` |
| `--no-cache` | None, whatever the environment says |
| `--fresh --save-proofs <dir>` | Checks everything and then writes to `<dir>` |

`--save-proofs` keeps the oracle and the compiled modules with the result, about 125 MB for a small
project, so that `--proof-cache` works where nothing was built. It fails when it cannot save. A run
with `--spec` can use the result for all specs. What it stores itself counts only for the same specs
again. No cache directory may be inside the project's repository.

After a change on your computer, the Kernel Check skips each module that passed before when neither it
nor anything it imports changed, and the strength score skips unchanged specs after confirming any
cached witness against the oracle. These results are in `$XDG_CACHE_HOME/bluffproof/results`, 4096 at
most, and the runs without a cache in the table do not use them.
[After a change](../explanation/how-it-works.md#after-a-change) says why this is enough.

A directory keeps the 256 keys used last and at most 4 GB. You can delete it at any time.

`$XDG_CACHE_HOME/bluffproof/programs` keeps the last 24 of Bluffproof's own
[compiled checks](../explanation/how-it-works.md#compiled-checks), the one for the
[strength score](evidence.md#strength-score) included, less than 1 MB each. The runs that use no proof
cache do not use it either. `BLUFFPROOF_COMPILE_CHECKS=0` lets Lean interpret the checks.

### Output

| Flag | Default | Effect |
|---|---|---|
| `--format <format>` | `human` | `human`, `json`, `markdown` or `pr-comment`. `markdown` and `pr-comment` produce the same text. |
| `--pr-comment` | off | Same as `--format pr-comment`. |
| `--comment-marker <text>` | `<!-- bluffproof-report -->` | First line of `markdown` and `pr-comment` output, used to find the sticky PR comment. Must be one non-empty HTML comment on one line. |
| `--output <path>` | none | Also write the rendered report to `<path>`, creating parent directories. |
| `--json-output <path>` | none | Also write the JSON report to `<path>`, whatever `--format` is. |
| `--github-output <path>` | none | Append `name=value` lines for GitHub Actions to `<path>`, usually `"$GITHUB_OUTPUT"`. |
| `--github-annotations` | off | Also print GitHub workflow commands on stderr, which mark the failing feature and Lean lines in a pull request. At most 10. |

The rendered report always goes to stdout as well.

`verify` checks the three report paths before any stage runs, and again before it writes
them. It refuses a path that is a verification input, with
`refusing to write report output to verification input <path>` and exit code 2, and writes
nothing. Refused paths include:

- anything in the project under `formal/`, `specs/`, `src/`, `tests/`, `crates/`,
  `.agents/`, `.claude/`, `.codex/`, `.git/`, `.jj/`, `.elan/`, `.venv/` or
  `node_modules/`. `formal/.lake/` is included: it holds the Lake build outputs, such as
  `formal/.lake/build/bin/bluffproof-oracle`, next to the stamp and session files
  `formal/.lake/bluffproof-*`.
- `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `README.md`, `CONTRIBUTING.md` and `LICENSE` at
  the project root
- the oracle binary, under the path in `BLUFFPROOF_ORACLE_BIN` or `LEAN_ORACLE_BIN` or as
  `formal/.lake/build/bin/bluffproof-oracle` or `spec-oracle`, and the running `bluffproof`
  executable, inside or outside the project
- any existing file with an execute bit (`mode & 0o111 != 0`), inside or outside the
  project
- the config file, a suite's program, a directory, a symbolic link, a path that passes
  through a symbolic link other than macOS's `/tmp`, `/var` or `/etc`, a file with more
  than one hard link, or two report options that name the same file
- a file that is a protected or fingerprinted file under another name, because it is the
  target of a symbolic link in the project or shares its device and inode
- any other fingerprinted file, unless it is new or an earlier Bluffproof report of the
  same kind, with a `.json`, `.md`, `.markdown`, `.txt`, `.log` or `.out` name that is not
  a manifest or lockfile, and without an execute bit. An existing JSON file counts only
  when it parses as a full Bluffproof report with `oracleParity`, not an `{"error": ...}`
  object.

Paths outside the project, such as `"$GITHUB_OUTPUT"`, pass unless the third, fourth,
fifth or sixth rule applies. So do `docs/` and `target/`, which the fingerprint skips, and
there the last rule does not apply either, so a report under them may replace a file that
holds no earlier Bluffproof report. `--json-output report.json` can overwrite the `report.json`
that the previous run wrote, while `--output notes.md` is refused when `notes.md` holds
your own text.

`--output` and `--json-output` are written to a temporary file that is renamed into place,
so a reader never sees half a report. Overwriting an existing report keeps that file's
permissions. `--github-output` is appended to. A report file that
cannot be written fails the run with `Failed stage: Output`. When a passing run's final
fingerprint check or stamp write then fails, `verify` replaces the reports it already wrote
with the failed result, and cuts the GitHub output file back to its earlier length, or
deletes it when the run created it, before it appends the failed values.

A passing run writes the verification stamp `formal/.lake/bluffproof-verified.json` unless
it was `--proof-only` in a project with parity suites. `verify` stages the stamp file
before it renders the result, so a stamp that cannot be written turns the run into a
failure with `Failed stage: Stamp`, instead of a `PASSED` report without a stamp. The
`Proofs`, `Corpus` and `Parity` fields still show `passed` for the stages that passed. A run
narrowed by `--spec`, `--suite` or `--config` keeps an existing complete stamp that still
matches the files, and otherwise writes one with `"complete": false`. [The verification stamp](hooks.md#the-verification-stamp) lists what it covers and when it goes
stale.

`human` output on this repository with `--proof-only`, shortened:

```text
bluffproof verify PASSED: 36/36 specs, 334 theorems, 139 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: skipped
  Duration: 17.5s
Lean proofs passed. Oracle parity skipped.
```

The first line counts spec modules, public theorems and `example` declarations. The next one groups
the [checks](stages.md):

| Field | Covers |
|---|---|
| `Proofs` | Forbidden Scan, Spec Discovery, Lake Build, Kernel Check and Axiom Audit |
| `Corpus` | The scenario replay on the built oracle. Without a Gherkin feature, it repeats the result of Lake Build, which checks every `example`. |
| `Parity` | Oracle Parity, with an `[ok]` or `[FAIL]` line per suite. A passing line counts the `suite-reported comparisons` that matched the oracle. |

A failed run adds a `Failed stage:` line, a `Counterexample` section when the suite output contains
one, and the stage or suite log. [Parity evidence](evidence.md#how-the-report-finds-a-counterexample)
says how the counterexample is found.

`--github-output` writes these keys.

| Key | Value |
|---|---|
| `status` | `passed` when the exit code is 0, else `failed` |
| `exit-code` | The process exit code |
| `failed-stage` | `Config`, `Toolchain`, `Forbidden Scan`, `Spec Discovery`, `Lake Build`, `Kernel Check`, `Axiom Audit`, `Corpus` (the scenario replay), `Oracle Parity`, `Strength`, `Output` or `Stamp`. Empty on success. |
| `specs` | Spec modules that passed the Lean stages |
| `theorems` | Public theorems audited |
| `axiom-free` | Spec modules whose public and private theorems use no axiom at all |
| `oracle-suites` | Suites that ran |
| `failed-suites` | Suites that failed |
| `decision` | `passed`, `failed`, `not_checked` or `error`. See [Decision](json-report.md#decision). |
| `comparisons` | Times a passing suite compared the implementation with the oracle |
| `report-path` | The `--output` path, or empty |

### JSON report

`--format json` and `--json-output` write one object with `camelCase` keys. It starts with
`schemaVersion`, `decision`, `passed`, `failedStage`, `diagnostics`, `nextAction` and `logPath`, which
[JSON reports](json-report.md) describes. The other fields are:

| Field | Type | Meaning |
|---|---|---|
| `toolchain` | string | Contents of `formal/lean-toolchain` |
| `toolchainPath` | string | The directory of the Lean installation that checked the proofs, or the path of `lake` when the run ended before that. Omitted when there was none. |
| `toolchainInProject` | bool | `true` when that installation is in the Git repository, and omitted otherwise. Whoever can change the project can then make it accept any proof. `--fresh` refuses it. |
| `specsTotal`, `specsPassed` | number | Spec modules discovered and passed |
| `theoremsVerified`, `examplesVerified` | number | Audited public theorems and `example` declarations |
| `comparisons` | number | How often a passing suite compared the implementation with the oracle, over all suites. |
| `forbiddenScan`, `lakeBuild`, `kernelCheck`, `axiomAudit`, `oracleParity` | string | `pending`, `passed` or `failed` |
| `bddScenarios` | string | The replay of every scenario through the built oracle. Present only once the replay has run, so it is missing without Gherkin features or after an earlier stage failed. |
| `oracleOverride` | string | Present only when Oracle Parity ran a binary named by `BLUFFPROOF_ORACLE_BIN` or `LEAN_ORACLE_BIN`. The note `verify` also prints as a warning, such as `BLUFFPROOF_ORACLE_BIN=<path>, source not checked: Bluffproof did not build this binary and cannot tell which source built it`. |
| `warnings` | array | What to look at although the run does not fail for it, one text each, such as `<path>:<line>: this code catches every error, ...` for a parity adapter. Omitted when there is none. |
| `openspec` | object | Present when the project has OpenSpec capabilities. `capabilities` and `unverifiedCapabilities` split them by whether this run covered them, `changes` lists the changes applied and `pendingChanges` the active ones that were not. |
| `ranges` | array | Each `@range` of the checked features: `spec`, `field`, `min`, `max`, and `input` and `output`, which say where the feature has the field. Nothing outside is compared. Omitted when there is none. |
| `codeConstants` | array | For each sampled spec the [constants from the code](evidence.md#constants-from-the-code): `spec`, `numbers` and `texts` that are in an input, `leftOut`, which a limit kept from every input, `partlyTried`, which it kept from some fields or scenarios, `nearPartlyTried`, for which it did so to a number next to them, `fitNoField`, which no field can hold, `longTexts`, strings of more than 64 characters, `files` read, `skippedFiles`, and the `inputs` they added. Omitted when no suite ran. |
| `proofCache` | object | Present when the run looked for its proofs in a [cache](#proof-cache). With `used` `true`, `lakeBuild`, `kernelCheck`, `axiomAudit` and `axioms` are the results of an earlier run. `stored` says whether this run recorded its own. `source` is `local` or `trusted`, `key` names the proofs, `modulesReused` counts the modules the kernel did not check again, and `note` says why the cache was not used or not written. |
| `strength` | array | The [strength score](json-report.md#strength-score) of each spec that a suite compared. Omitted when it is off or the run failed before it. |
| `notRun` | object | Present when `--spec` or `--suite` left something out. `specs` and `suites` list the names. |
| `failureExcerpt` | string or null | The start and end of the log of the first failure |
| `specs` | array | `moduleName`, `relPath`, `theoremCount`, `exampleCount`, `axioms`, `passed`, `comparisons` per module. `theoremCount` counts public theorems. `axioms` lists the axioms that any theorem of the module uses, private ones included. |
| `omitted` | object | How many entries a failed run left out of `specs`, `diagnostics`, `suites`, `warnings`, `ranges`, `codeConstants` or `strength` to stay short, such as `{"specs": 30}`. Omitted when none. |
| `suites` | array | `language` (the suite name), `command`, `passed`, `durationMs`, `detail` per suite. A passing suite also has `oracleReplies`, its non-error oracle replies, `suiteReportedComparisons`, the report lines that agreed with the oracle, and `comparisonMode`. It is `runner` when `verify` sent every input to an [adapter](adapter-protocol.md) itself, and `suite_reported` otherwise. Reports from earlier versions can hold `suite_assertions`. |
| `totalDurationMs` | number | Wall time. Omitted when unknown. |
| `commitSha`, `runUrl` | string | Footer links. Omitted when unknown. |

`commitSha` comes from `BLUFFPROOF_COMMIT_SHA`, then `LEAN_SPEC_COMMIT_SHA`, then
`GITHUB_SHA`. `runUrl` comes from `BLUFFPROOF_RUN_URL`, then `LEAN_SPEC_RUN_URL`, then
`GITHUB_SERVER_URL`, `GITHUB_REPOSITORY` and `GITHUB_RUN_ID` combined.

### Environment of a suite

`verify` starts each suite in its working directory with:

| Variable | Value |
|---|---|
| `BLUFFPROOF_ORACLE_BIN` | A shim that records calls and replies while running the real oracle |
| `LEAN_ORACLE_BIN` | The same shim, for harnesses written against the old name |
| `BLUFFPROOF_SPEC` | The suite's `spec` key, when set |
| `BLUFFPROOF_PARITY_REPORT` | A file where parity tests append one `{"spec":"<slug>","harness":"<language>","input":<input>,"actual":<actual>}` JSON line per comparison, for `verify` to check against the oracle. Only generated tests set `harness`; a line that has it needs the start and end lines those tests write. |
| `BLUFFPROOF_PARITY_RUN` | A value that is new for each suite in each run. A generated parity test repeats it in its first and last line in the report, so `verify` knows that the test finished. |
| `BLUFFPROOF_PARITY_INPUTS` | A JSON file with, for each sampled feature, the `inputs` the suite must compare and the `nats` and `strings` its generator should favour. See [Which inputs are compared](evidence.md#which-inputs-are-compared). |
| `BLUFFPROOF_PARITY_FAILURES` | A file where a parity test appends one `{"spec":"<slug>","input":<input>}` JSON line for a shrunk input that failed, for `verify` to save in `specs/corpus/<slug>.jsonl` |
| `PATH` | The suite's `env.PATH` when set. Otherwise the Lean `bin` directory and `.venv/bin` from the project root, then the inherited `PATH`. |
| `ELAN_HOME` | The elan directory `verify` found, unless the suite's `env` sets it |

Values from the suite's `env` table are applied first, then `spec` sets `BLUFFPROOF_SPEC` over any `env.BLUFFPROOF_SPEC`. `BLUFFPROOF_ORACLE_BIN`, `LEAN_ORACLE_BIN`, `BLUFFPROOF_PARITY_REPORT`, `BLUFFPROOF_PARITY_INPUTS`, `BLUFFPROOF_PARITY_FAILURES`, `BLUFFPROOF_PARITY_RUN`, `__BLUFFPROOF_REAL_ORACLE` and `__BLUFFPROOF_ORACLE_REPLIES` cannot be overridden.

A generated parity test also reads `BLUFFPROOF_PARITY_SEED`, a whole number below 2^32 that
`verify` passes on when it is set. A failing test prints the seed that repeats its run.

## prove

<!-- output: bluffproof prove --help -->
```text
Help with the proofs: say which rules hold, look for an input on which a rule is false, and
write simple proofs in place of `sorry`.

USAGE
  bluffproof prove [options]

OPTIONS
  --spec <filter>    Match Lean module names by substring (default: every spec)
  --check            Write nothing, and only report
  --config <path>    Load a config file (default: .bluffproof.toml at repo root)
  --format <format>  Render human or json (default: human)
  -h, --help         Print help

Only a `sorry` that is the whole proof of a theorem is replaced, and only by a proof that Lean
accepts. Statements, models, features and other proofs stay as they are. This is not a
verification: finish with `bluffproof verify --require-suites`.

EXIT CODES
  0   Every theorem is proved, the model matches every scenario, and the proof stages of
      `verify` pass
  1   Unexpected error, such as a file that changed meanwhile or cannot be written
  2   Invalid arguments, config or feature, or missing Lean tools
  10  Generated files are out of date
  11  A theorem is false, not proved or says nothing, `verify` lacks something else, or a Lean
      file does not build
  12  The model disagrees with a scenario
```

`prove` is the step between a `sorry` and a proof. It looks at every theorem of the selected specs,
also while others still hold a `sorry`, in compiled features and in hand-written specs:

| It prints | Meaning |
|---|---|
| `scenarios` | Whether the model gives the expected output of each scenario, and what it gives instead |
| `proved` | The file holds a proof |
| `provable` | `prove` found the proof that it shows. The end of the report says which files got their proofs |
| `FALSE` | An input on which the rule is false, what the model gives for it, and which part of the statement fails. Fix the model, or ask the person who owns the rule. |
| `unproved` | Neither a proof nor an input was found, and why |
| `empty` | The theorem holds, but `verify` refuses it because it says nothing about the model: its conditions can never hold, or it would hold for any model. It gets no proof. |
| `unstated` | The theorem is still the stub from `compile`, or says nothing |
| `skipped` | Lean stopped before it came to the theorem |
| `missing` | What `verify` asks for besides the proofs, such as a `#print axioms` line for a public helper |

```text
Specs.Parking (formal/Specs/Parking.lean)
  scenarios  the model matches all 3
  provable   rule_1_the_first_ten_minutes_are_free (line 53) by `grind [evaluate]`
  FALSE      rule_2_a_fee_is_never_above_20 (line 58)
    Input:  {"minutes":501}
    Model:  {"fee":21}
    Rule:   (evaluate input).fee ≤ 20
            left side: 21, right side: 20
```

**What it writes.** Only a `sorry` that is the whole proof of a theorem is replaced, and only when
Lean accepts the proof without a warning in the complete file. One that Lean refuses there is left
out, and the others are kept. The proof is one line of standard
tactics: `simp`, `grind`, `simp_all`, a case split, or an induction. `prove` never changes a
statement, a model, a feature, a generated block or a proof that is there. For a proof that fails it
only shows a line that would work. It replaces a file as `compile` does: complete or not at all, not
through a link, and not when the file changed meanwhile.

**How it searches.** It evaluates the statement for the scenarios, the
[saved failing inputs](../guides/failing-inputs.md), inputs at the constants of the model, and
inputs mixed from those at random, the same ones in each run. It makes the input it finds smaller,
and then has the Lean kernel confirm that the statement is false for it. JSON has `evaluation` in
place of `kernel` in `confirmedBy` when the kernel could not. When no input is found, that is not
evidence that the rule holds. Every input stays inside each
[`@range`](gherkin.md#number-ranges). A proof still has to hold for every number, so a rule that is
false only outside stays `unproved` until its theorem has the range as a condition. For a
[`@stateful`](../guides/stateful.md) feature it tries sequences of commands: those of the scenarios,
sequences that repeat a command, also with every number at an end of its range, and those that
`verify` makes from the constants of the model. A variable `state` gets only states that some of these
commands lead to, and the report shows the commands in place of the state. In a
hand-written spec, the search needs variables that Lean can read
from JSON and values to try, which it has for numbers, booleans and strings. Otherwise the report
says why it did not search.

A proof does not show that a rule matters. For a proved rule with conditions, `prove` therefore
looks for an input that meets them. When none of the inputs tried does, it says so below the rule,
and the next step asks you to check the conditions. `verify` accepts such a rule. A rule that ends in
`False` says itself that nothing meets its conditions, so it gets no such note.

**Limits.** A tactic gets 10 seconds, a theorem 30, a search 3, and one evaluation of the model 5.
On Linux, Lean also stops at 3 GB of memory. When a rule does not finish, `prove` starts
again and gives that rule smaller inputs. `BLUFFPROOF_LEAN_TIMEOUT` limits each Lean process as in
`verify`. At that limit, `prove` keeps the proofs found so far and lists the other theorems as
`skipped`.

A spec may import one that still holds a `sorry`. A theorem that uses the open one counts as not
proved. In a terminal, a line on stderr shows what `prove` does now. A pipe or a file does not get
it.

**What stands in the way of `verify`.** When every theorem of the selected specs has a proof in its
file, `prove` runs the proof stages of `verify` on the whole project, as
`verify --proof-only` does. It exits 0 only when they pass. Otherwise it shows what they found and
the next step, which can be about another spec. `prove` neither reads nor writes the
[proof cache](#proof-cache), so the next `verify` checks the proofs itself. With `--check`, proofs
that no file holds yet are not looked at in this way.

**It is not a verification.** It writes no stamp and runs no test suite, and `verify` checks a proof
that `prove` wrote like any other. Because `prove` runs the project's Lean code, it first checks the
toolchain and scans the sources as `verify` does, and builds nothing through a symbolic link. A
proof shows only what the theorem says, so read
each statement against its rule. The JSON report is described in
[JSON reports](json-report.md#prove).

## init

<!-- output: bluffproof init --help -->
```text
Scaffold a spec, its Lean module, and a parity test.

USAGE
  bluffproof init <slug> [options]
  bluffproof init --from <feature> [options]

OPTIONS
  --name <slug>     Name the spec, like the <slug> argument
  --bdd             Start from a Gherkin feature in specs/<slug>.feature.md
  --from <feature>  Copy an existing Gherkin feature into specs/ and compile it
  --lang <lang>     Write the parity test in rust, ts, python, or go (default: rust).
                    go needs --bdd or --from
  --no-agents       Skip the agent rules, skills, and hooks
  -h, --help        Print help

EXAMPLES
  bluffproof init 01-rate-limit --bdd --lang ts
  bluffproof init --from docs/rate-limit.feature
```

| Flag | Effect |
|---|---|
| `--bdd` | Start from a Gherkin feature: write a one-scenario Cucumber Markdown `specs/<slug>.feature.md` and run `compile` on it |
| `--from <feature>` | Copy an existing feature to `specs/<slug>.feature.md` or `specs/<slug>.feature`, by its extension, and run `compile` on it. See [Slug of a copied feature](#slug-of-a-copied-feature). |
| `--lang <lang>` | `rust`, `ts`, `python` or `go`. Picks the parity test, and the manifest to create when the project root has none. `go` needs `--bdd` or `--from`, and creates `go.mod` even next to another manifest. |
| `--no-agents` | Skip the agent files that `init` otherwise installs, as `bluffproof agents` would |

### Gherkin scaffold

With `--bdd` or `--from`, `init` writes the feature with the same never-overwrite rule as
a hand-written spec. `bluffproof init 01-clamp --bdd` writes this starter as
`specs/01-clamp.feature.md`:

```markdown
`@slug(01-clamp)`
# Feature: Clamp

## Rule: The result equals the input value

### Scenario: Identity round trip

- Given value is 3
- When the input is evaluated
- Then result is 3
```

It keeps a `specs/<slug>.feature.md` that already exists and compiles it, so you can write
the feature first. When only a classic `specs/<slug>.feature` exists, `--bdd` keeps and
compiles that file instead and writes no `.feature.md`.

`--from` copies a source ending in `.feature.md`, `.md` or `.markdown` to
`specs/<slug>.feature.md`, and one ending in `.feature` to `specs/<slug>.feature`. It
refuses to replace an existing target that differs from the file it copies, and refuses to
create one format while `specs/` already holds `<slug>` in the other, because `specs/`
keeps a single feature format per `<slug>` filename.

When the project root has no `Cargo.toml`, `package.json` or
`pyproject.toml`, it writes a minimal one for `--lang`, with `Cargo.lock` and an empty
`src/lib.rs` for Rust. Then it runs [compile](#compile) on the feature, which also
installs the agent files. On success it prints the files it created or updated and the next
step.
[Write a spec](../guides/writing-a-spec.md) continues from there.

### Slug of a copied feature

`bluffproof init [<slug>] --from <feature>` picks the slug in this order:

| `@slug(<slug>)` in the feature | `<slug>` argument | Slug |
|---|---|---|
| Present | Omitted | The `@slug` value |
| Present | The same value | The `@slug` value |
| Present | A different value | None. `init` exits 2 with `the requested slug differs from @slug(<slug>)`. |
| Absent | Given | The argument, which overrides the source file name |
| Absent | Omitted | The source file name without `.feature.md`, `.feature.markdown`, `.feature`, `.md` or `.markdown` |

The feature lands in `specs/<slug>.feature.md` for Markdown inputs or
`specs/<slug>.feature` for classic `.feature` inputs.

### Hand-written scaffold

Without `--bdd` or `--from`, `init` writes a [hand-written spec](../guides/handwritten-specs.md):
`specs/<slug>.md` and a starter Lean module that `compile` never touches. `--lang` defaults to `rust`. `ts` writes the starter test for vitest, `python` for pytest
and `rust` for `cargo test`. Each starter test sends the 100 values 0 to 98 and
`9007199254740991` to the oracle in one process, compares the replies with a starter
`evaluate` that returns its input, and reports each comparison in `BLUFFPROOF_PARITY_REPORT`,
which meets the 100-input minimum of Oracle Parity. It fails when the oracle does not answer
in time, and names the input. The starter model rejects an output above `9007199254740991`.
`init` writes the spec document, the Lean model and check
modules, and a starter parity test, and creates `formal/` with its toolchain pin, lakefile,
`OracleWire.lean`, `Specs.lean` and `Main.lean` when they are missing. It never overwrites
a file. When `Specs.lean` or `Main.lean` already exists, it prints the lines to add under
`Next steps`. [Writing a spec](../guides/writing-a-spec.md) lists every file.

The slug must match `[0-9a-z][0-9a-z_-]*`, be at most 80 characters, not be `oracle-wire` or `oracle_wire`,
and yield a Lean module name that does not start with a digit once a numeric prefix such
as `01-` is removed.

Start with `bluffproof verify --proof-only` before writing tests against the model.

After a successful Markdown scaffold, `init` installs the agent files unless `--no-agents`
is given.

## compile

<!-- output: bluffproof compile --help -->
```text
Generate Lean types, examples, rule stubs, and parity tests from Gherkin features and the
OpenSpec capabilities listed in .bluffproof.toml.

USAGE
  bluffproof compile [<feature>...] [options]

ARGUMENTS
  <feature>...  Compile only these features (default: every feature in specs/ and listed capability)

OPTIONS
  --check            Write nothing and exit 10 when a generated file is out of date
  --lang <lang>      Also write a parity test in rust, ts, python, or go
  --force-tests      Replace whole parity tests, including the evaluate you connected
  --no-agents        Skip the agent rules, skills, and hooks
  --format <format>  Render human or json (default: human)
  -h, --help         Print help

Models and proofs you wrote are kept. When one no longer fits the feature, compile
exits 10 and names the lines to change.
```

`compile` discovers every `specs/*.feature.md` and `specs/*.feature` file in the project
root and every capability listed under [`[openspec]`](config.md#keys), or parses only the Gherkin feature files you name (treating `.feature.md`, `.md` and
`.markdown` as Cucumber Markdown, and `.feature` as classic Gherkin), and for each one:

- rewrites the `-- BEGIN GENERATED TYPES`, `-- BEGIN GENERATED WIRE` and
  `-- BEGIN GENERATED EXAMPLES` blocks of `formal/Specs/<Module>.lean`, or creates the
  module with a stub `evaluate` between the types and wire blocks. Each `example` is proved
  by `first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)`.
  A module from an earlier release, with one `TYPES AND WIRE` block and `evaluate` in a `mutual` block, moves to this layout.
- appends a `rule_<n>_<title>` theorem stub, proved by `sorry`, for each `Rule:` without a
  matching theorem, one named `rule_<n>_<title>` or placed right under a
  `-- Rule <n>: <title>` comment
- refreshes the stub `evaluate` and removes the stubs of rules that are gone, while they are
  still exactly what `compile` wrote. It keeps every other line outside the blocks. See
  [Placeholders and edited code](#placeholders-and-edited-code).
- rewrites `formal/Specs/<Module>Check.lean` with a `#print axioms` line per theorem
- adds the module's imports to `formal/Specs.lean` and its dispatch arm to
  `formal/Main.lean`, then rewrites both in their generated form, without other lines.
  `formal/lakefile.toml` and `formal/Specs/OracleWire.lean` are reset to the shipped copies
  when they differ, and the toolchain pin and `lake-manifest.json` are created when missing.
- writes a parity test for every manifest at the project root and for `--lang`, or
  refreshes the two generated blocks of one that exists. An existing test without its four
  live markers stops the run, unless `--force-tests` is given.

After the last feature it installs the agent files, as `bluffproof agents` would.
Without a feature and without `formal/` it writes nothing and says so.

| Flag | Default | Effect |
|---|---|---|
| `<feature>` | every `specs/*.feature.md` and `specs/*.feature`, and the listed OpenSpec capabilities | Generate Lean, check and parity test files only for these features, while checking `specs/` siblings for slug and module collisions. Repeatable. |
| `--check` | off | Write nothing. Exit 10 when one of the files listed under [Checks](#checks) is out of date. Agent files are not checked: run `bluffproof agents --check` for those. |
| `--lang <lang>` | one test per root manifest, `rust` without one | Add a parity test in this language |
| `--force-tests` | off | Replace whole parity tests from the template, including the `evaluate` you connected |
| `--no-agents` | off | Skip the agent files |
| `--format <format>` | `human` | `human` or `json`. See [JSON reports](json-report.md). |

### Placeholders and edited code

The stub `evaluate` looks up the scenarios of the feature. While nobody has edited it,
`compile` rewrites it with the feature. One changed byte, a comment included, makes it yours,
and `compile` never changes it again. To get a fresh stub, delete the definition and run
`compile`.

When the feature changes under a model you wrote, `compile` prints a `note:` on stderr with
the new and removed fields and the new or changed scenarios, and exits 0. It cannot tell
whether the model still computes the right result. `verify` does.

When code outside the generated blocks provably no longer fits the feature, `compile` writes
the generated files, names each place on stderr and exits 10:

- `evaluate` is still a scenario lookup but contradicts a scenario of the feature
- the model reads `input.<field>`, and the feature has no such input field
- a `rule_<n>_<title>` theorem you proved sits under a `-- Rule <n>: <title>` comment for a
  rule the feature no longer has. If it proves a renamed or renumbered rule, change the
  comment to the rule's current number and title and delete the new stub. Otherwise delete
  the theorem.

`compile --check` fails with the same messages.

A successful run prints the files it created, updated or removed, the number of agent files it
wrote, the type of every field in one line per feature and the next step on stdout. Check the
types once after you change a feature: they show at a glance when a value was read as something
else. `compile --check` prints nothing when it passes.

### Parity test blocks

A generated parity test has two marked blocks, with your `evaluate` adapter between them.
Rust and TypeScript mark them with `//` comments and Python with `#`:

```text
// BEGIN GENERATED PARITY HARNESS
  imports, SLUG, SCHEMA, GUIDE, SCENARIOS, INVALID_INPUTS, the sampler and the oracle client
// END GENERATED PARITY HARNESS

fn evaluate(input: &Json) -> Json             yours, kept by compile

// BEGIN GENERATED PARITY TESTS
  scenario replay, generated inputs and wire-rejection checks
// END GENERATED PARITY TESTS
```

`compile` rewrites both blocks from the feature, so new scenarios, renamed fields and new
invalid-wire inputs reach the test without touching `evaluate`. It also switches the
imports when `proptest`, `fast-check`, `hypothesis` or vitest becomes a dependency.

A test at the generated path must carry the four markers in this order, as live code. When
one is missing or commented out, `compile` and `compile --check` stop with
``tests/01_clamp_oracle.rs is missing valid Bluffproof parity markers. Run `bluffproof compile --force-tests`.``
`--force-tests` replaces the whole file, `evaluate` included, with a fresh copy from the
template. A hand-written harness under another name is never read or changed.

A Go test has two files instead of two blocks, in a directory for each feature.
`tests/01_clamp_oracle/bluffproof_test.go` is generated as a whole, and `compile --check` fails
when anything in it differs. `adapter_test.go` next to it holds `evaluate`. `compile` writes it once
and moves it when the feature gets a new slug. `--force-tests` replaces both.

`compile` writes one test per manifest at the project root, Rust for `Cargo.toml`,
TypeScript for `package.json`, Python for `pyproject.toml` and Go for `go.mod`, and one for
`--lang`. A
`[suites]` table in `.bluffproof.toml` turns off the per-manifest tests. `compile` then writes the
test for `--lang`, or else for the languages that already have a parity test, or else for the first
of those manifests.

| Language | Parity test | Inputs come from |
|---|---|---|
| Rust | `tests/01_clamp_oracle.rs` | `proptest` when it is a dependency, else a built-in sampler |
| TypeScript | `tests/01_clamp.oracle.test.ts`, for vitest when it is declared and `node:test` otherwise | `fast-check` when it is a dependency, else a built-in sampler |
| Python | `tests/test_01_clamp_oracle.py`, a `unittest` case that pytest also runs | Hypothesis when the project depends on it, else a built-in sampler |
| Go | `tests/01_clamp_oracle/bluffproof_test.go` and `adapter_test.go` | `verify`, over the [adapter protocol](adapter-protocol.md) |

### Checks

`--check` and the Spec Discovery stage of `verify` fail when:

- a generated Lean block differs from the feature, is missing, sits inside a comment or
  string, or is not directly in `namespace Specs.<Module>`, or the module has fewer
  `example` declarations than the feature has scenarios
- `formal/Specs/OracleWire.lean` or `formal/lakefile.toml` differs from the shipped file
- `formal/Specs.lean` lacks the module's imports or holds anything other than
  `import Specs.<Module>` lines
- `formal/Main.lean` lacks the module's dispatch arm, or differs from the generated layout
  by an extra definition, statement or route
- a generated block of a parity test, or a generated Go file, differs from the
  feature, or the test for a root manifest is missing while `.bluffproof.toml` has no
  `[suites]` table
- a `Rule:` has no distinct public theorem, as described in
  [Rules for theorems](stages.md#rules-for-theorems)

`--check` alone also fails for the stale code listed under
[Placeholders and edited code](#placeholders-and-edited-code).

Two features that resolve to the same Lean module or oracle route, such as
`specs/01-clamp.feature.md` and `specs/01-clamp.feature`, stop `compile`, `compile --check`
and `verify`.

A feature with a syntax or schema error stops the run with its path and line, as in
`error: specs/01-rate-limit.feature: line 18: Examples require a Scenario Outline`. In a
`.feature.md` file, a `Rule:` or `Scenario:` line without its heading and a step line such
as `Given` or `And` without a list bullet are errors too. A
module whose six generated marker lines were removed or reordered makes `compile` itself
print ``formal/Specs/<Module>.lean is out of sync. Run `bluffproof compile`.``, and a block
nested in another scope makes it print
`formal/Specs/<Module>.lean has generated regions inside a Lean comment, literal, or unexpected scope`.
A stale file makes `--check` print ``<path> is out of sync. Run `bluffproof compile`.``,
and a rule without a theorem makes it print
`missing a distinct public theorem for Rule 2: <title> (expected rule_2_<title> or an immediately preceding rule annotation)`.
`verify` reports the same messages in Spec Discovery.

## diff

<!-- output: bluffproof diff --help -->
```text
List how specs, theorems and settings changed since the merge base of a branch.

USAGE
  bluffproof diff --base <ref> [options]

Changed text is flagged for a human to review. Its meaning is not judged. Changes that only
<ref> has are listed apart, because this version lacks them.

OPTIONS
  --base <ref>         Branch, tag or commit the change will merge into
  --head <ref>         Compare this commit instead of the working tree
  --config <path>      Also compare this config file, next to .bluffproof.toml
  --format <format>    Render human, json, or github (default: human)
  --fail-on-weakening  Exit 14 when something was removed, changed or loosened
  -h, --help           Print help

EXIT CODES
  0   The comparison was made
  2   Invalid arguments, or the comparison could not be made
  14  A possible weakening was found, with --fail-on-weakening
```

`verify` checks a project against its current specs, so it passes after a rule is deleted
and the model compiled again. `diff` shows that deletion. It compares the working tree,
including files that Git ignores, with the merge base of `HEAD` and `--base`. Only build output
is left out.

What only the base branch has since the merge base is not a change of yours, so it never counts
as a weakening. It is listed on its own as something this version lacks. A merge brings it in.
An older checkout that is used as it is drops it, and `--fail-on-weakening` does not exit 14 for
that: read `behind`, or use [`check-approved`](#check-approved) to require the exact files.

The hash of every commit, tree and file that the comparison depends on is computed again. A graft,
a replacement object or a changed object database cannot move the merge base.

`diff` compares text and flags changes for a human to review. It does not judge what a
change means. A renamed rule, scenario, theorem or file is listed as removed and added.

| Kind | What is compared |
|---|---|
| `rule`, `scenario`, `enum`, `type`, `range` | In each feature under `specs/`: rule titles with their description, the input and output values of every scenario row, `@enum` variants, the `@int` and `@optional` tags of each field, and its `@range`, matched by name |
| `feature` | The whole feature file when it is added or removed, or when one version does not parse. Also other text in it, such as the feature description |
| `theorem` | The text of every public theorem statement in `formal/` and in each Lake package it requires by `path`, without comments and proof |
| `lean` | Whole Lean files: definitions, proofs and private theorems. A change of comments or spacing alone is listed as such |
| `spec` | Hand-written Markdown specs under `specs/`, by file |
| `corpus` | Lines of `specs/corpus/*.jsonl` |
| `suite`, `setting` | The `[suites.<name>]` tables and every other key of `.bluffproof.toml` and of the `--config` file |
| `toolchain`, `lakefile`, `manifest` | `formal/lean-toolchain`, and `lakefile.toml`, `lakefile.lean` and `lake-manifest.json` in `formal/` and in each required package. `toolchain` is also a Lean toolchain in `.elan/`, in the project or in a directory of the repository above it, because `verify` takes `lean` from there |
| `requirement`, `scenario`, `enum`, `type`, `range` | In each capability that [`[openspec]`](config.md#keys) lists, with its listed changes applied: requirement names with their text, scenario values, `@enum` variants, and `@int`, `@optional` and `@range` tags |
| `openspec` | Every other file in the OpenSpec directory, by file. Also a listed spec whose text changed outside the requirements and scenario values |
| `file` | Any other file under `specs/`, `formal/` or a required Lake package |

Each change has one class:

| Class | Changes |
|---|---|
| `weakening` | Anything above that was removed or reads differently, except as listed under `other`. Also a loosened setting, a setting `diff` does not know, a first `[suites]` table (it turns suite detection off), a second lakefile, a capability taken off `[openspec] capabilities`, a version whose OpenSpec specs cannot be read, a new, narrower or shifted `@range`, and any change that lets the model return numbers that a `@range` refused |
| `other` | A `@range` of inputs that became wider or was removed, because more is compared then. Also changes `diff` cannot place: edited Lean definitions and proofs, feature text outside rules and scenarios, `specs/README.md`, files of OpenSpec changes, the `[openspec]` keys `changes` and `root`, kind `file`, files that differ only in comments, spacing or the order of entries, and a toolchain in `.elan/` that is not in a commit or was removed |
| `addition` | New items, and settings made stricter |

Read the `other` changes too. A theorem keeps its text when a definition it uses changes,
yet it can then state something weaker. `diff` does not look at test files, so it does not
notice a parity test that was edited.

The `json` format has `schemaVersion` `1`, `status` (`unchanged`, `changed`, `behind` or
`unavailable`), `base`, `head`, `mergeBases`, `summary` with a count per class and for `behind`,
`changes`, `behind` and `notes`. `behind` has the same form as `changes` and lists what the base
has and this version lacks. The status is `behind` when that is all there is. A change has `class`, `action` (`removed`, `changed` or `added`), `kind` and
`path`, and `name`, `before`, `after`, `detail` and `error` where they apply. Paths start
at the top of the Git repository. The `github` format is Markdown of at most about 20 KB
that shows text from the repository as code.

Every file whose bytes differ has at least one entry, except when only its line endings changed.

Limits keep a small file or commit from taking all memory. A commit may hold 1,000,000 files
and directories with paths of 128 MiB together, and the compared files 256 MiB. Past that, `diff`
exits 2, and so do `plan` and `check-approved`. In a Lean file, the names of nested namespaces may
have 2,000 bytes together. `diff` compares a file past that as a whole, and `verify` refuses it.

When the comparison cannot be made, `diff` exits 2 and says why, never "no changes". For a
missing commit, a shallow clone or a missing merge base it prints the `git fetch` command
to run.

## check-approved

<!-- output: bluffproof check-approved --help -->
```text
Check that specs, proofs, oracle tests and build settings are those of an approved commit.

USAGE
  bluffproof check-approved --commit <hash> [options]

The commit decides which files are protected. They are compared byte for byte. Changed,
deleted and new files, symlinks and changed modes all fail. The report tells specs, proofs,
settings and tests (rules) from build and test configuration (buildConfig). Who approved the
commit is for the caller to check.

OPTIONS
  --commit <hash>    The approved commit, as a full hash
  --all              Check every package of the repository, not only the current one
  --format <format>  Render human or json (default: human)
  -h, --help         Print help

EXIT CODES
  0   The protected files are identical
  2   Invalid arguments, or the comparison could not be made
  15  A protected file differs
```

Run it before `verify` when a coding agent can write to the project. It answers whether the
agent changed the rules it is checked against. The approved commit decides what is protected:

| Protected | Files |
|---|---|
| Settings | `.bluffproof.toml` |
| Proofs | Everything in `formal/`, and in each Lake package it requires by `path` |
| Specs | Everything in `specs/`, with `specs/corpus/` |
| OpenSpec | With an `[openspec]` table: everything in `<root>/specs/`, and `proposal.md` and `specs/` of each listed change |
| Oracle tests | Files named `*_oracle.rs`, `*.oracle.test.ts` or `test_*_oracle.py` anywhere in the package |
| Tests a suite names | Files in the `command` and `env` of a `[suites]` table, the test targets a Cargo command selects, and directories named there that are called `test`, `tests` or `__tests__` or lie in one |
| Your own list | Files that [`[protect] paths`](config.md#keys) matches |
| Build and test configuration | `Cargo.toml`, `Cargo.lock`, `build.rs`, `.cargo/config.toml`, `rust-toolchain.toml`, `package.json`, `tsconfig*.json`, `vitest.*`, `vite.config.*`, `jest.config.*`, `pyproject.toml`, `setup.cfg`, `setup.py`, `pytest.ini`, `tox.ini`, `conftest.py`, `requirements*.txt`, lockfiles, `Makefile`, `justfile` and similar files of these tools: anywhere in the package, and in every directory above it, above a suite's `cwd` and above a protected test |

A changed, deleted or new file fails, also one that Git ignores. So do a changed executable
bit, a symlink in place of a file or of a directory above it, a submodule, and a new package.
Files are compared as bytes, without the index, filters, attributes, line-ending settings,
replacement objects or `GIT_*` variables. The hash of the commit and of every tree and file read
from it is computed again. Names that differ from a protected one only in letter case count as
new files.

Each change has a `class`. `rules` is everything a person approves as the specification: specs,
proofs, settings and parity tests. `buildConfig` is the last row of the table. It is protected
because `autotests = false` in `Cargo.toml` or an `exclude` for Vitest keeps an unchanged parity
test from running. An honest change such as a new dependency has this class too, and it needs an
approval like any other: the command exits 15 for both. `changedClasses` lists the classes found, so
a caller can send a change that is only `["buildConfig"]` to a shorter review. New
configuration in `node_modules`, `target`, `.venv`, `venv`, `.tox`, `.nox` and `__pycache__` is
not compared when the commit holds no such directory.

The commit must be named by its full hash, because a branch, tag or short hash can be moved.

`json` output has `schemaVersion` `1`, `command`, `decision` (`identical`, `different` or
`error`), `passed`, `changedClasses`, `commit`, `repository`, `packages` and `notes`. A package has
`path`, `decision`, `protectedFiles`, `changedClasses`, `changes`, `exclusions` and `notes`. A change
has `class`, `path`, `action`
(`added`, `deleted`, `changed`, `mode`, `symlink`, `notRegular` or `submodule`) and sometimes
`detail`. An error has `error` and no packages. `failedStage`, `diagnostics`, `nextAction` and
`logPath` are those of [every report](json-report.md#fields-of-every-report).

Nothing is left out silently. `exclusions` lists:

| `kind` | What it is |
|---|---|
| `buildOutput` | An existing `.lake` or Lake `buildDir`. Its files are not to be trusted: verify with `--fresh` |
| `toolchain` | A Lean toolchain in `.elan/` at or above the package. A changed one can report any proof as checked. `--fresh` does not use it |
| `package` | A package inside this one. `--all` checks it too |
| `link` | A symlink to a directory outside the protected places, which was not searched for oracle tests |
| `submodule` | A submodule in the package. Build and test configuration in it is not compared |
| `git` | The `.git` directory at the top |

The command does not check who made, signed or approved the commit, and the implementation may
differ. So may a file that a build or test configuration imports or a script that it runs: add
such files to `[protect] paths`. It is as reliable as the `bluffproof` and `git` programs that run it, so take both from
a place the agent cannot write to. In a repository with SHA-1 object names it is also as strong
as SHA-1. Stop the agent first: a file that changes during the check is an error, and one that
changes after it is not seen.

## plan

<!-- output: bluffproof plan --help -->
```text
Say which packages a change needs a proof or a comparison for, without starting Lean.

USAGE
  bluffproof plan --base <ref> [options]

The working tree is compared with the commit <ref> itself, for every package of the
repository. The decision is needs_proof, needs_comparison, not_needed or error.

OPTIONS
  --base <ref>         Branch, tag or commit that was verified
  --proof-cache <dir>  Look for saved proofs in this trusted directory
  --format <format>    Render human or json (default: human)
  -h, --help           Print help

EXIT CODES
  0  A decision was made
  2  Invalid arguments, or no decision could be made
```

`plan` reads files only. It starts no Lean, Lake or test suite and needs no network. The bytes on
disk, with untracked files, are compared with the commit `--base` names. Give it a commit that
passed `verify`: `not_needed` means that the files are still those, and says nothing about the
base itself. No history is needed, only that commit. If `--base` is a branch that moved on, its
later changes count as differences and a note says so. Name the verified commit by its full
hash to see only what changed since. Whoever can write to the repository can also move a branch or
a tag.

| `decision` | `proofNeeded` | `comparisonNeeded` | Cause |
|---|---|---|---|
| `needs_proof` | `true` | `true` | A spec, a Lean or Lake file, the toolchain or the `[openspec]` settings changed, the proofs have no key, or something the package depends on cannot be compared |
| `needs_comparison` | `false` | `true` | Only the implementation, tests, saved inputs or other settings changed |
| `not_needed` | `false` | `false` | Nothing the package depends on changed |
| `error` | `true` | `true` | No decision could be made. The exit code is 2 |

Without [`inputs`](config.md#files-outside-the-package) in `.bluffproof.toml`, a change anywhere
outside the package needs a comparison, except for the files of prose named below. With `inputs`, only these outside changes do:

- a file that `inputs` matches, at the base or now, so a change cannot shorten its own list.
  One in a `formal/` or `specs/` directory, or a `.lean` file, needs a proof as well
- build and test configuration in a directory above the package, such as `Cargo.toml`,
  `Cargo.lock`, `.cargo/config.toml`, `package.json`, lockfiles or `conftest.py`
- code that the package's Cargo manifests or Rust files refer to by a written path: path
  dependencies, `#[path]` and `include!`. `warnings` names it when `inputs` does not cover it
- a `.gitignore`

`README.md`, `CHANGELOG.md`, `CONTRIBUTING.md`, `CODE_OF_CONDUCT.md`, `SECURITY.md`, `LICENSE`,
`AGENTS.md`, `CLAUDE.md` and `GEMINI.md` need nothing when they are outside the package, unless
`inputs` matches them or Rust code includes them. If your code or tests read one of these at run
time, list it in `inputs`. Inside a package, every file counts, because code in any language can
read it without a trace that `plan` could find. If the package is the top of the repository, that
includes its `README.md`.

Files that a `.gitignore` leaves out are not compared, except in the proof directories. A symlink
among the proof inputs always needs a proof. Elsewhere in the package, a symlink counts as a
reference to its target. When it, or a Cargo path dependency, leads out of the repository or to
ignored files, a change there would go unseen, so the package needs a proof.

`json` output has `schemaVersion` `1`, `command`, `decision`, `reason`, `proofNeeded`,
`comparisonNeeded`, `base`, `baseCommit`, `affectedPackages`, `packages`,
`irrelevantChanges`, `irrelevantChangeCount` and `notes`. Each package has `path`, `decision`,
`reason`, both flags, `specs`, `proofKey`, `proofCached`, `changeCount`, `changes` and `warnings`. `specs` names
the Lean modules the change concerns. It is there to read, not to narrow a run: `verify` the
whole package. The lists of changes stop at 50 entries. An error has `error`. `failedStage`,
`diagnostics`, `nextAction` and `logPath` are those of
[every report](json-report.md#fields-of-every-report). There is no `passed`, because a decision is
not a verdict.

`proofKey` is a hash of everything the proofs depend on: specs, Lean files, lakefiles, the
manifest, the pinned toolchain, the `[openspec]` settings and the version of Bluffproof. It is
`null` when a symlink or a Lean file with `include_str` is among them, and the package then
`needs_proof`. The files `specs/corpus/<slug>.jsonl` do not count, because no proof reads them.
`proofCached` says whether
the [proof cache](#proof-cache) that `verify` would read here holds that key. It does not change
`proofNeeded`, and it is no promise: `plan` does not start Lean, so only `verify` notices that
another Lean version made the entry.

## agents

<!-- output: bluffproof agents --help -->
```text
Install or check the rules, skills, and hooks for Claude Code, Codex, and Antigravity.

USAGE
  bluffproof agents [options]

OPTIONS
  --check            Write nothing and exit 10 when a file is missing or out of date
  --format <format>  Render human or json (default: human)
  -h, --help         Print help
```

`agents` writes the rules, skills, hook settings and hook wrapper for Claude Code, Codex
and Antigravity into the project root. Existing files are merged. Only the block between
`<!-- BEGIN BLUFFPROOF -->` and `<!-- END BLUFFPROOF -->` of a Markdown file belongs to
Bluffproof, and JSON settings keep every hook they already had. With `--check`, it writes
nothing and exits 10 listing each file that is missing or out of date, or a wrapper that is
not executable, followed by ``Run `bluffproof agents`.``. Without `--check`, it prints how many
files it wrote.
[Managed files](hooks.md#managed-files) lists the ten files.

## hook

<!-- output: bluffproof hook --help -->
```text
Answer one agent lifecycle event. The installed hooks run this command.

USAGE
  bluffproof hook --agent <agent> [--event <event>]

OPTIONS
  --agent <agent>  Reply in the format of claude, codex, or antigravity
  --event <event>  Handle SessionStart, PreToolUse, PostToolUse, or Stop
                   (default: the event named in the payload)
  -h, --help       Print help

The JSON payload is read from stdin and the reply is written to stdout.
```

The installed hook wrapper calls `hook`. It reads the agent's JSON payload from stdin and
writes the agent's decision to stdout. `--event` falls back to the payload's
`hook_event_name`, `hookEventName` or `event` field.

| Event | Effect |
|---|---|
| `SessionStart` | Records the session's baseline fingerprint in `formal/.lake/bluffproof-sessions.json`, keyed by the payload's session, conversation or thread id, and the state of the protected files in `formal/.lake/bluffproof-guard/` |
| `PreToolUse` | Asks before an edit of an existing `specs/*.feature.md` or `specs/*.feature`, or of a verified [OpenSpec](../guides/openspec.md) spec, or refuses it for Codex. Denies edits to generated Lean blocks, `OracleWire.lean`, the hook wrapper, the hook settings files, the verification stamp and session files and the repository's own `bluffproof` builds, and git commands that skip or redirect hooks. While `specs/` holds a feature, it also denies edits to `formal/Main.lean`, `formal/Specs.lean` and `formal/lakefile.toml` with `Keep generated formal entrypoints intact; run 'bluffproof compile' instead.` Checks file tool edits, shell commands and Codex `apply_patch` calls, including the native payload with `tool_name: "apply_patch"` and the patch in `tool_input.command`. Asks, or refuses for Codex, when a shell command does something the hook does not model and could reach a protected file. |
| `PostToolUse` | Reminds Claude Code and Codex to run `compile` after a feature edit, or `verify` after a Lean edit, and repeats the entrypoint message after an edit to a formal entrypoint. Reports features, `.bluffproof.toml` and hook registrations that changed without an approval prompt, whatever changed them. |
| `Stop` | Sends the agent back once with the `verify` command, unless a complete, passing `verify` has stamped the current files, or the verified paths have no uncommitted change and still match the session's baseline. With the hooks installed, a session without a baseline needs the stamp. Also sends the agent back once for each protected file that changed without an approval prompt. |

`hook` exits 0 with a JSON reply, except that a Codex denial or blocked stop exits 2 with
the reason on stderr. Invalid arguments or an unreadable payload exit 2.
[Agent hooks](hooks.md#lifecycle-events) has the matchers, the reply formats
and the stamp.

## toolchain

```text
bluffproof toolchain [--local]
```

Installs the toolchain named in `formal/lean-toolchain`, or `leanprover/lean4:stable`
when the file is missing. A name that is not an official Lean release is an error. With
`--local` the elan home is `.elan/` in the project root.
Without it, `$ELAN_HOME`, else `~/.elan`.

Set `BLUFFPROOF_ELAN_HOME` to share a cache used by `toolchain --local`, `verify` and
`doctor`. See [Lean 4 installation](../install.md#lean-4).

When elan is already there and `lean --version` and `lake --version` both succeed for the
pinned toolchain, through `elan run`, `toolchain` prints `<toolchain> is already installed.`
and exits 0. A global install uses `$ELAN_HOME` or `~/.elan` for those checks. Otherwise it runs
`elan toolchain install` for the pinned version, including when elan only has that name
recorded and has not downloaded it. The command does not return until both binaries run.
If elan is missing, it downloads a pinned elan release with `curl`, checks its SHA-256 and
installs it with the pinned version as its default, without editing shell profiles, then
installs and checks the toolchain the same way. A checksum mismatch installs nothing and
exits 2. Running it twice is safe.

An elan home inside the project is refused with exit 2 when Git tracks a file in it, when it is or
lies behind a symbolic link, and, outside a Git repository, when it already holds files. Files that
came with the project can then never take the place of the checked download. Remove the directory,
or set `BLUFFPROOF_ELAN_HOME` to one outside the project. Without `--local`, an `elan` on `PATH`
that lies in the project or in a virtual environment is passed over.

## doctor

```text
bluffproof doctor [--config <path>] [--suite <name>] [--require-suites] [--format <format>]
```

Output for a project at `/home/dev/app` with two configured suites and no `pytest` on
`PATH`:

```text
Repository: /home/dev/app
Pinned Lean toolchain: leanprover/lean4:v4.36.0
  lean: available
  lake: available
  Toolchain: installed
  Config: /home/dev/app/.bluffproof.toml (valid)
  Oracle: ready to build `bluffproof-oracle` from formal/Main.lean
  Suite python: program pytest is missing; install pytest in PATH or .venv/bin
  Suite rust: cargo test (/home/dev/app)
Not ready: program pytest is missing; install pytest in PATH or .venv/bin
```

`Not ready:` is the one problem that has to be fixed first. It is printed on stderr.
`Ready.` is printed on stdout when there is nothing to fix. This run exits with 2.
`--format json` lists every problem. See [JSON reports](json-report.md).

| Line | Checks |
|---|---|
| `lean`, `lake` | The binaries are on the `PATH` that `verify` builds. `in the project, not run` when they lie inside the repository |
| `Toolchain` | elan lists the pinned version as installed, and its `lean --version` and `lake --version` succeed. For an elan home inside the repository, only that the files of the pinned version exist: `installed in the project, not run` |
| `Config` | `.bluffproof.toml`, or the `--config` file, parses |
| `Oracle` | `built` with its path, `ready to build` with the target and its entry file when the Lake configuration declares the oracle executable and its root module exists, the override note when `BLUFFPROOF_ORACLE_BIN` or `LEAN_ORACLE_BIN` is set, or the problem |
| `Suite <name>` | The working directory exists and the program is found |
| `Parity suites` | Printed when no suite is selected, as `none selected` or `required but none selected` |
| `Ready.` / `Not ready:` | `Ready.` when every check passed. Otherwise the first failure, on stderr |

`doctor` resolves the oracle from `formal/lakefile.toml` the way `verify` does, and reports
what breaks the [Lake configuration](stages.md#lake-configuration) or
toolchain rules. See [Oracle Parity](stages.md#oracle-parity).

`doctor` runs no program that lies in the repository, so it is safe in a clone you have not
reviewed. A toolchain that Git tracks is a problem it reports. See
[Commands on code you have not reviewed](../../SECURITY.md#commands-on-code-you-have-not-reviewed).

`doctor` exits 0 when everything is ready and 2 when something is not. A missing `--config`
file is `Not ready:` as well.

## Exit codes

| Code | Meaning |
|---|---|
| `0` | Success |
| `1` | Unexpected error: a file could not be read or written, or the project changed while `verify` or `prove` ran |
| `2` | Invalid arguments, config or feature, a `diff`, `check-approved` or `plan` that could not be made, a report path that is a verification input, `doctor` found a problem, or `lake` not found |
| `10` | Generated files or agent files are out of date, or code you wrote no longer fits the feature |
| `11` | A Lean file does not build or uses a forbidden construct, or a rule is false or not proved |
| `12` | The Lean model or the compiled oracle disagrees with a scenario |
| `13` | Oracle Parity failed: an implementation differs from the model, a suite failed or compared too little, `--require-suites` found no suite, or `min_percent` is set and a strength score is lower or missing |
| `14` | `diff --fail-on-weakening` found a possible weakening |
| `15` | `check-approved` found a protected file that differs |

`hook` keeps the codes its agents expect: see [hook](#hook). The [codes](json-report.md#codes)
in a JSON report say more about each failure.
