# Configuration file

`bluffproof verify` and `bluffproof doctor` read `.bluffproof.toml` from the
[project root](cli.md#project-root), the nearest directory at or above the current one that
holds `formal/lakefile.toml`, a `specs/` directory with a `.feature` or `.feature.md` file,
a `.bluffproof.toml` with an `[openspec]` table, or `.git`. `compile` reads the `[openspec]`
table of the same file. `--config <path>` reads another file instead. The
file is optional: without it, suites are detected from manifests. It has to be a regular file of at
most 1 MiB, not a symbolic link.

A command-line flag overrides the file, and the file overrides the built-in default.
Unknown keys are rejected, so a misspelt key fails the run with exit 2 instead of being
ignored.

A `[suites.<name>]` table runs any command array, so one file can drive a TypeScript front
end, a Python service and a Rust crate in the same repository, each against the same
`formal/`:

```toml
# .bluffproof.toml
version = 1
require_suites = true
max_parallel_suites = 2

[suites.web]
command = ["pnpm", "exec", "vitest", "run", "tests/oracle"]
cwd = "web"

[suites.api]
command = ["uv", "run", "pytest", "tests/test_01_clamp_oracle.py"]
cwd = "services/api"

[suites.engine]
command = ["cargo", "test", "--locked", "-p", "engine", "--test", "01_clamp_oracle"]
spec = "clamp"
timeout_seconds = 180
env = { RUST_BACKTRACE = "1" }
```

## Keys

| Key | Type | Default | Meaning |
|---|---|---|---|
| `version` | number | `1` | The version of this format. `1` is the only one so far. A later version is refused with a message that says so, instead of an unknown key. |
| `require_suites` | bool | `false` | Fail when no suite is selected. `--require-suites` turns it on for one run. `--proof-only` ignores it. |
| `max_parallel_suites` | positive integer | half the CPU cores, at least 1 | How many suites run at the same time. `1` runs them one after another. |
| `inputs` | array of patterns | none | Files outside the package that its implementation is built from. `plan` reads it: see [Files outside the package](#files-outside-the-package). |
| `[suites.<name>]` | table | none | One test suite. `<name>` is what `--suite` selects and what the report shows. |
| `command` | array of strings | required | The program and its arguments, run without a shell. The first element must not be empty. |
| `cwd` | string | the config file's directory | Working directory, resolved relative to the directory holding the config file (relative segments such as `..` are allowed). Absolute paths are rejected. |
| `spec` | string | none | Exported to the suite as `BLUFFPROOF_SPEC`, for a harness that serves several specs and picks the `spec` slug of its wire requests from the environment. |
| `env` | table of strings | none | Extra environment variables for the suite. |
| `timeout_seconds` | positive integer | `600` | Time limit for the suite process and for its output streams to close. |
| `[hook]` | table | none | Settings for the agent hook. |
| `unsure` | `"ask"` or `"allow"` | `"ask"` | What the `PreToolUse` hook does with a command it cannot model. See [Allowing commands the hook cannot model](hooks.md#allowing-commands-the-hook-cannot-model). |
| `[strength]` | table | none | Settings for the [strength score](evidence.md#strength-score). |
| `enabled` | bool | `true` | `false` turns the score off, and with it the warning about [answers that the rules leave open](evidence.md#answers-that-the-rules-leave-open). |
| `min_percent` | integer from 0 to 100 | none | Fail the run when a suite notices a smaller share of the faults of a feature, or when a feature has no score. Without it, the score never fails a run. It cannot be set together with `enabled = false` or used with hand-written specs. [Threshold](evidence.md#threshold) says how the percentage is computed. `--proof-only` ignores it. |
| `[openspec]` | table | none | The [OpenSpec](../guides/openspec.md) capabilities to compile and verify. |
| `capabilities` | array of strings or `"all"` | required | Capability paths under `<root>/specs/`, such as `"identity/user-auth"`. |
| `changes` | array of strings | none | Changes under `<root>/changes/` whose deltas are applied to those capabilities, in this order. |
| `root` | string | `"openspec"` | The OpenSpec directory, relative to the project root. The verification stamp does not cover `docs/`, `target/` and `node_modules/`, so specs there are refused. |
| `[protect]` | table | none | More files for [`check-approved`](cli.md#check-approved) to protect. |
| `paths` | array of patterns | required | Files of the repository, such as a hand-written parity test and what it includes, or a script and a shared configuration file that the build or the tests use. `check-approved` protects `Cargo.toml`, `package.json` and similar files itself. A pattern that matches no file of the approved commit is an error. |

`require_suites` is spelt with an underscore. The GitHub Action input is `require-suites`.

`command` runs as given. A bare program name such as `cargo` or `pytest` is looked up on
`PATH`. A name containing a path separator, such as `./node_modules/.bin/vitest`, is
resolved against `cwd`. `verify` puts the Lean `bin` directory and `.venv/bin` from the
project root in front of the inherited `PATH`. Setting `PATH` in `env` replaces that whole
value for the suite.

`env` cannot change `BLUFFPROOF_ORACLE_BIN`, `LEAN_ORACLE_BIN`, `BLUFFPROOF_PARITY_REPORT`,
`BLUFFPROOF_PARITY_INPUTS`, `BLUFFPROOF_PARITY_FAILURES` or `BLUFFPROOF_PARITY_RUN`. `verify` always points the first two at its recording shim,
and records what the suite did. A suite with `spec` set to a feature's slug covers only that
feature, and a suite without `spec` must cover every selected spec. [Parity evidence](evidence.md#what-a-suite-must-show) says how much a suite must show.

Every generated parity test needs a suite that runs it. A `[suites]` table that leaves one
out fails `verify`, and the message names the test. Delete the test if the project has no
implementation in that language. `compile` does not write it again.

Up to `max_parallel_suites` suites run at the same time, and the report lists them in name
order. Most test runners already use several cores, so the default leaves half of the cores
free. Set `max_parallel_suites = 1` when suites share a port, a database or files, or when a
suite comes close to its `timeout_seconds`. Ctrl-C stops every suite that is running.

If a suite exceeds its time limit, `verify` stops its process group and reports the timeout
and any output it captured. The other suites continue.

## Files outside the package

A package in a larger repository often compiles code from other directories. `inputs` lists it,
so that [`plan`](cli.md#plan) can tell a change to that code from a change that does not matter:

```toml
inputs = ["backend/crates/**", "backend/Cargo.lock", "services/quota/tests/shared.rs"]

[protect]
paths = ["services/quota/tests/shared.rs"]
```

Without `inputs`, or with an empty list, `plan` counts every change outside the package, except for
[files such as `README.md`](cli.md#plan). A list
that is too short makes `plan` answer `not_needed` for a change that matters, so prefer whole
directories.

The patterns of `inputs` and of `[protect] paths` start at the top of the Git repository, also
when the package is in a subdirectory. `*` and `?` match inside one name, `**` matches any number
of directories, and a directory stands for everything in it. Absolute paths, `..`, `[`, `{` and
`!` are rejected.

## Settings outside the file

The [proof cache](cli.md#proof-cache) has no key here, because whoever changes the project could
then choose where proofs come from. `BLUFFPROOF_PROOF_CACHE` names a trusted directory for `verify`
and `plan`, like `--proof-cache`. `XDG_CACHE_HOME` moves the local one.

## Automatic detection

Without a `[suites]` table, `verify` looks for these manifests in the project root and runs
one suite for each it finds, in this order:

| Manifest | Command | Used when |
|---|---|---|
| `Cargo.toml` | `cargo test --locked --workspace` | Always |
| `package.json` | `./node_modules/.bin/vitest run` | vitest is installed in `node_modules/.bin` or declared in `package.json`, or the fallback below does not apply |
| `package.json` | `node --test tests/<name>.oracle.test.ts` for every generated TypeScript test | vitest is neither installed nor declared, and at least one `tests/*.oracle.test.ts` file exists |
| `pyproject.toml` | `pytest`, from `.venv/bin` or `PATH` | `.venv/bin/pytest` exists, or the fallback below does not apply |
| `pyproject.toml` | `python3 -m unittest discover -s tests -p test_*_oracle.py` | `.venv/bin/pytest` is absent, `specs/` holds a `.feature.md` or `.feature` file, and at least one `tests/*_oracle.py` file exists |
| `go.mod` | `go test -count=1 ./tests/...` | `specs/` holds a `.feature.md` or `.feature` file, or a generated Go test exists |

When vitest is declared in `package.json` but `npm ci` has not run, `verify` and `doctor`
report `./node_modules/.bin/vitest` as missing and tell you to run `npm ci`. When vitest is not declared and no generated test exists
yet, the message says to run `bluffproof init` first. The fallbacks let
the parity tests that `bluffproof compile` generates run without extra packages. A
TypeScript test under `node --test` needs a Node.js release that strips TypeScript types by
default. The generated Rust test needs only `cargo`. When `proptest`, `fast-check`,
`hypothesis` or vitest becomes a dependency, the next `bluffproof compile` switches the
generated test to it.

The suites are named `Rust`, `TypeScript`, `Python` and `Go` in the report.

Every suite runs in the project root. Manifests in subdirectories are not detected. A
monorepo whose tests live below the root needs `[suites]` tables with `cwd`. The
[TypeScript](../guides/typescript.md#where-the-suite-runs),
[Python](../guides/python.md#where-the-suite-runs) and
[Rust](../guides/rust.md#workspaces-and-other-commands) guides show the usual cases.

Any `[suites]` table replaces detection completely, including an empty one. A project with
proofs and no harness yet can turn detection off:

```toml
[suites]
```

`--suite <name>` selects from configured suites only. With automatic detection it stops
with `--suite requires at least one configured suite`.

## Errors

All of these exit with 2 and report `Config` as the failed stage.

| Message | Cause |
|---|---|
| `invalid config <path>: TOML parse error at line 1, column 1` and ``unknown field `requires_suites`, expected one of `version`, `require_suites`, `max_parallel_suites`, `inputs`, `suites`, `hook`, `openspec`, `protect`, `strength` `` | A misspelt or unsupported key |
| ``invalid config <path>: TOML parse error at line 2, column 10`` and ``unknown variant `deny`, expected `ask` or `allow` `` | `unsure` set to anything else |
| `invalid config <path>: suite "web" must have a non-empty command` | `command = []` or an empty first element |
| `invalid config <path>: suite "web" cwd must be relative to the config directory` | An absolute `cwd` |
| ``invalid config <path>: openspec capability "../x" must be a path under specs/, such as "identity/user-auth"`` | A capability that is not a plain path |
| ``invalid config <path>: inputs: pattern "../x" must stay inside the repository`` | A pattern in `inputs` or `[protect] paths` that cannot be used |
| `[strength] min_percent cannot be used with a hand-written spec such as Specs.Clamp. ...` | `min_percent` in a run that covers a [hand-written spec](evidence.md#threshold) |
| `cannot read config <path>: No such file or directory (os error 2)` | `--config` names a missing file |
| `unknown suite "rust"; configured suites: api, engine, web` | `--suite` names a table that does not exist |

A `cwd` that does not exist, or a program that cannot be found, fails only that suite at
run time: `working directory does not exist: <path>` or `program <path> is missing`.
`bluffproof doctor` reports both before a run.
