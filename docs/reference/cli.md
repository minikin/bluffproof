# Command line

| Command | Purpose |
|---|---|
| `bluffproof verify` | Run the Lean stages and the oracle parity suites |
| `bluffproof init` | Scaffold a spec, its Lean modules and a starter parity test |
| `bluffproof toolchain` | Install the Lean toolchain pinned in `formal/lean-toolchain` |
| `bluffproof doctor` | Report on the toolchain, `.bluffproof.toml`, the oracle and each suite |

`bluffproof help verify` prints the same text as `bluffproof verify --help`.
`bluffproof --version` prints the version.

Settings resolve in one order everywhere: a command-line flag overrides
[`.bluffproof.toml`](config.md), which overrides the built-in default.

## Project root

`verify`, `toolchain` and `doctor` work on the nearest directory, starting from the current
one and walking up, that contains `formal/lakefile.toml` or `.git`. `.bluffproof.toml`,
`formal/`, `.elan/` and `.venv/` are all looked up there.

`init` uses the current directory when it holds `formal/lakefile.toml`, `Cargo.toml`,
`package.json`, `pyproject.toml` or `.git`, and otherwise falls back to the same walk.

## verify

<!-- output: bluffproof verify --help -->
```text
USAGE
  bluffproof verify [options]

OPTIONS
  --config <path>          Load a config file (default: .bluffproof.toml at repo root)
  --suite <name>           Run a configured suite by name (repeatable)
  --spec <filter>          Match Lean module names by substring
  --require-suites         Fail if no oracle parity suites are selected
  --proof-only             Verify Lean proofs and skip oracle parity
  --format <format>        Render human, json, markdown, or pr-comment (default: human)
  --pr-comment             Alias for --format pr-comment
  --comment-marker <text>  Set the sticky PR comment marker
  --output <path>          Write the rendered report to a file
  --json-output <path>     Also write the JSON report to a file
  --github-output <path>   Append verification outputs for GitHub Actions
  -h, --help               Print help

EXAMPLES
  bluffproof verify --proof-only
  bluffproof verify --suite rust --suite python --require-suites
  bluffproof verify --format markdown --output verification.md

EXIT CODES
  0  Success
  1  Verification, setup, or output failed
  2  Invalid arguments, invalid config, or missing Lean tools
```

### Choosing what runs

| Flag | Default | Effect |
|---|---|---|
| `--proof-only` | off | Run Forbidden Scan, Lake Build (the `Specs` library only), Kernel Check and Axiom Audit. Skip suite discovery and execution while still reading `.bluffproof.toml` and validating any `--suite` names. A passing run prints `Lean proofs passed. Oracle parity skipped.` |
| `--require-suites` | off, or `require_suites` from the config | Fail with exit 1 when no suite is selected. |
| `--suite <name>` | every configured suite | Run only the named `[suites.<name>]` table. Repeatable. |
| `--config <path>` | `.bluffproof.toml` in the project root | Read this config file instead. A missing default file is fine. A missing `--config` file is an error. |
| `--spec <filter>` | every spec module | Run Kernel Check and Axiom Audit, and count theorems, only for modules whose name (`Specs.TokenBucket`) or file stem (`TokenBucket`) contains `<filter>`, case-insensitively. The Forbidden Scan still covers every file and Lake still builds every module. |

`--proof-only` and `--require-suites` together are rejected with exit 2:
`--proof-only conflicts with --require-suites`. `require_suites = true` in the config is
ignored under `--proof-only`.

Every suite that runs must receive at least one non-error reply from
`BLUFFPROOF_ORACLE_BIN`, or it fails Oracle Parity even when its tests pass.
`--require-suites` governs only the case where no suite is selected at all: without it,
such a run passes on the Lean stages alone.

`--suite` needs a `[suites]` table. With automatic detection there is nothing to select,
and `verify` stops with `--suite requires at least one configured suite`. An unknown name
stops it with `unknown suite "<name>"; configured suites: <list>`. Both exit with 2.

`--spec` is unrelated to the `spec` key of a suite table. The flag filters Lean modules,
and the key sets `BLUFFPROOF_SPEC` for one suite.

### Output

| Flag | Default | Effect |
|---|---|---|
| `--format <format>` | `human` | `human`, `json`, `markdown` or `pr-comment`. `markdown` and `pr-comment` produce the same text. |
| `--pr-comment` | off | Same as `--format pr-comment`. |
| `--comment-marker <text>` | `<!-- bluffproof-report -->` | First line of `markdown` and `pr-comment` output, used to find the sticky PR comment. Must be one non-empty HTML comment on one line. |
| `--output <path>` | none | Also write the rendered report to `<path>`, creating parent directories. |
| `--json-output <path>` | none | Also write the JSON report to `<path>`, whatever `--format` is. |
| `--github-output <path>` | none | Append `name=value` lines for GitHub Actions to `<path>`, usually `"$GITHUB_OUTPUT"`. |

The rendered report always goes to stdout as well.

`human` output on this repository with `--proof-only`:

```text
bluffproof verify PASSED: 36/36 specs, 316 theorems, 139 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: skipped
  Duration: 17.5s
Lean proofs passed. Oracle parity skipped.
```

A failed run adds a `Failed stage:` line under the header, a `Counterexample` section when
the suite output contains one, and the stage or suite log. See
[Failure evidence](../explanation/how-it-works.md#failure-evidence).

`--github-output` writes these keys.

| Key | Value |
|---|---|
| `status` | `passed` when the exit code is 0, else `failed` |
| `exit-code` | The process exit code |
| `failed-stage` | `Config`, `Toolchain`, `Forbidden Scan`, `Spec Discovery`, `Lake Build`, `Kernel Check`, `Axiom Audit` or `Oracle Parity`. Empty on success. |
| `specs` | Spec modules that passed the Lean stages |
| `theorems` | Theorems audited |
| `axiom-free` | Spec modules whose theorems use no axiom at all |
| `oracle-suites` | Suites that ran |
| `failed-suites` | Suites that failed |
| `report-path` | The `--output` path, or empty |

### JSON report

`--format json` and `--json-output` write one object with `camelCase` keys.

| Field | Type | Meaning |
|---|---|---|
| `passed` | bool | Overall result |
| `toolchain` | string | Contents of `formal/lean-toolchain` |
| `specsTotal`, `specsPassed` | number | Spec modules discovered and passed |
| `theoremsVerified`, `examplesVerified` | number | Audited theorems and `example` declarations |
| `forbiddenScan`, `lakeBuild`, `kernelCheck`, `axiomAudit`, `oracleParity` | string | `pending`, `passed` or `failed` |
| `failureExcerpt` | string or null | The log of the first failure |
| `specs` | array | `moduleName`, `relPath`, `theoremCount`, `exampleCount`, `axioms`, `passed` per module |
| `suites` | array | `language` (the suite name), `command`, `passed`, `durationMs`, `detail` per suite |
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
| `PATH` | The suite's `env.PATH` when set. Otherwise the Lean `bin` directory and `.venv/bin` from the project root, then the inherited `PATH`. |
| `ELAN_HOME` | The elan directory `verify` found, unless the suite's `env` sets it |

Values from the suite's `env` table are applied first, then `spec` sets `BLUFFPROOF_SPEC` over any `env.BLUFFPROOF_SPEC`. `BLUFFPROOF_ORACLE_BIN`, `LEAN_ORACLE_BIN`, `__BLUFFPROOF_REAL_ORACLE` and `__BLUFFPROOF_ORACLE_REPLIES` cannot be overridden.

## init

```text
bluffproof init <slug> [--lang rust|ts|python]
bluffproof init --name <slug> [--lang rust|ts|python]
```

`--lang` defaults to `rust`. `ts` writes the starter test for vitest, `python` for pytest
and `rust` for `cargo test`. `init` writes the spec document, the Lean model and check
modules, and a starter parity test, and creates `formal/` with its toolchain pin, lakefile,
`OracleWire.lean`, `Specs.lean` and `Main.lean` when they are missing. It never overwrites
a file. When `Specs.lean` or `Main.lean` already exists, it prints the lines to add under
`Next steps`. [Writing a spec](../guides/writing-a-spec.md) lists every file.

The slug must match `[0-9a-z][0-9a-z_-]*`, be at most 80 characters, not be `oracle-wire` or `oracle_wire`,
and yield a Lean module name that does not start with a digit once a numeric prefix such
as `01-` is removed.

Start with `bluffproof verify --proof-only` before writing tests against the model.

## toolchain

```text
bluffproof toolchain [--local]
```

Installs the toolchain named in `formal/lean-toolchain`, or `leanprover/lean4:stable`
when the file is missing. With `--local` the elan home is `.elan/` in the project root.
Without it, `$ELAN_HOME`, else `~/.elan`.

When elan is already there, `toolchain` runs `elan toolchain install` for the pinned
version, or prints `<toolchain> is already installed.` and exits 0. Otherwise it downloads
`elan-init.sh` with `curl` and installs elan with the pinned version as its default,
without editing shell profiles. Running it twice is safe.

## doctor

```text
bluffproof doctor [--config <path>] [--suite <name>] [--require-suites]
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
  Oracle: ready to build
  Suite python: program pytest is missing; install pytest in PATH or .venv/bin
  Suite rust: cargo test (/home/dev/app)
```

This run exits with 1.

| Line | Checks |
|---|---|
| `lean`, `lake` | The binaries are on the `PATH` that `verify` builds |
| `Toolchain` | elan lists the pinned version as installed |
| `Config` | `.bluffproof.toml`, or the `--config` file, parses |
| `Oracle` | `built` with its path, `ready to build` when the lakefile declares `bluffproof-oracle` and its root module exists, or the problem |
| `Suite <name>` | The working directory exists and the program is found |
| `Parity suites` | Printed when no suite is selected, as `none selected` or `required but none selected` |

`doctor` exits 0 when everything is ready, 1 when the oracle, a suite or a required suite
is not, and 2 when Lean, Lake or the pinned toolchain is missing or the config is invalid.

## Exit codes

| Code | Meaning |
|---|---|
| `0` | Success |
| `1` | A verification stage or suite failed, `--require-suites` found no suite, or a report file could not be written |
| `2` | Invalid arguments, an invalid or unreadable config file, or `lake` not found |
