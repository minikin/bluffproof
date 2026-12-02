# Install

`bluffproof` is one executable. It also needs Lean 4 for the proofs, and your project's own
test runner for the parity suites. In CI, the [GitHub Action](guides/github-action.md)
installs both the CLI and Lean.

With the CLI installed as [the next section](#the-cli) describes, three commands from your
project root take a TypeScript project from nothing to a checked setup:

```bash
bluffproof init 01-clamp --bdd --lang ts    # a feature, its Lean module, agent files
bluffproof toolchain --local                # elan and the pinned Lean, into .elan/
bluffproof doctor                           # Lean, Lake, config, oracle and suites
```

Use `--lang python` or `--lang rust` for those projects. [Getting started](getting-started.md)
continues from here.

## The CLI

### Before the first release

The first release, `v0.1.0`, is not published yet. Until it is, crates.io has no
`bluffproof` package, `cargo binstall` and the archives below have nothing to download, and
the `minikin/bluffproof@v1` Action tag does not exist.

The `main` branch on GitHub does not carry `bluffproof compile`, `bluffproof agents`,
`bluffproof hook` or `bluffproof init --bdd` yet. A CLI built from `main` does not know
them, and the hook wrapper skips it. Until they are merged, build the
CLI from a local checkout of the branch that has them, with Rust 1.88 or later:

```bash
git clone https://github.com/minikin/bluffproof
cd bluffproof
git checkout <branch-or-commit>    # a revision with `bluffproof compile`
cargo install --locked --path crates/bluffproof
bluffproof compile --help          # errors on a CLI built from main
```

Inside a checkout, `just install-cli` or `mise run install-cli` runs the same
`cargo install`. Once that revision is on GitHub, and until `v0.1.0` is tagged, Cargo can
build it without a checkout. Pin the commit, so that every machine and CI run gets the same
CLI:

```bash
cargo install --locked --git https://github.com/minikin/bluffproof --rev <commit> bluffproof
```

In CI, pin the Action to the same `<commit>` and pass the CLI built in an earlier step
through its `binary` input, as the [README](../README.md#github-action) shows.

### After the first release

**Pre-built binary.** `cargo-binstall` downloads the release archive for your platform:

```bash
cargo binstall bluffproof
```

**From source**, with Rust 1.88 or later:

```bash
cargo install --locked bluffproof
cargo install --locked --git https://github.com/minikin/bluffproof --tag v0.1.0 bluffproof
```

**Release archive**, which needs no Rust toolchain. Each `v*` release carries archives for
four Unix targets and a `SHA256SUMS` file.

| Target | Archive |
|---|---|
| Linux x86_64 (glibc) | `bluffproof-<tag>-x86_64-unknown-linux-gnu.tar.gz` |
| Linux aarch64 (glibc) | `bluffproof-<tag>-aarch64-unknown-linux-gnu.tar.gz` |
| macOS Intel | `bluffproof-<tag>-x86_64-apple-darwin.tar.gz` |
| macOS Apple Silicon | `bluffproof-<tag>-aarch64-apple-darwin.tar.gz` |

On Windows, run Bluffproof inside WSL2 using the Linux target. Native Windows shells are
not supported.

For Linux x86_64 and release `v0.1.0`, this downloads the archive and `SHA256SUMS`, checks
the archive against its line in `SHA256SUMS` and unpacks the `bluffproof` binary. Each
command runs only after the previous one succeeded, so a failed download stops the chain
before stale files from an earlier attempt can be checked:

```bash
tag=v0.1.0
target=x86_64-unknown-linux-gnu
archive="bluffproof-$tag-$target.tar.gz"
base="https://github.com/minikin/bluffproof/releases/download/$tag"
curl --proto '=https' --tlsv1.2 -fsSLO "$base/$archive" \
  && curl --proto '=https' --tlsv1.2 -fsSLO "$base/SHA256SUMS" \
  && hash=$(awk -v f="$archive" '{ h = substr($0, 1, 64); s = substr($0, 65, 2) } length(h) == 64 && h !~ /[^0-9a-fA-F]/ && (s == "  " || s == " *") && substr($0, 67) == f { print h; n++ } END { exit (n == 1 ? 0 : 1) }' SHA256SUMS) \
  && printf '%s  %s\n' "$hash" "$archive" | sha256sum -c - \
  && mkdir -p ~/.local/bin \
  && tar xzf "$archive" -C ~/.local/bin bluffproof
```

On macOS, replace `sha256sum -c -` with `shasum -a 256 -c -`, and make sure `~/.local/bin`
is on `PATH`.

Check the install:

```bash
bluffproof --version
```

## Lean 4

Run this from your project root once `formal/lean-toolchain` exists. `bluffproof init`
creates it, pinned to `leanprover/lean4:v4.36.0`.

```bash
bluffproof toolchain --local
```

`--local` installs elan and the pinned toolchain into `.elan/` in the project root, which
`verify` and `doctor` find without any `PATH` change. Add `.elan/` to `.gitignore`.
Without `--local`, the toolchain goes into `$ELAN_HOME`, or `~/.elan` when that is unset.
When elan is not installed yet, `toolchain` downloads its installer with `curl` and runs it
with `sh`.

The command is idempotent. A second run prints
`leanprover/lean4:v4.36.0 is already installed.`

## Test runners

`verify` runs your tests with the tools you already use. Without a `.bluffproof.toml`, it
picks one suite per manifest at the project root.

| Manifest | Command | Used when |
|---|---|---|
| `Cargo.toml` | `cargo test --locked --workspace` | Always |
| `package.json` | `./node_modules/.bin/vitest run` | vitest is installed in `node_modules/.bin` or declared in `package.json`, or the fallback below does not apply |
| `package.json` | `node --test tests/<name>.oracle.test.ts` for every generated TypeScript test | vitest is neither installed nor declared, and at least one `tests/*.oracle.test.ts` file exists |
| `pyproject.toml` | `pytest`, from `.venv/bin` or `PATH` | `.venv/bin/pytest` exists, or the fallback below does not apply |
| `pyproject.toml` | `python3 -m unittest discover -s tests -p test_*_oracle.py` | `.venv/bin/pytest` is absent, `specs/` holds a `.feature` file, and at least one `tests/*_oracle.py` file exists |

When vitest is declared in `package.json` but `npm ci` has not run, `verify` and `doctor`
report `./node_modules/.bin/vitest` as missing and tell you to run `npm ci`. The fallbacks let
the parity tests that `bluffproof compile` generates run without extra packages. A
TypeScript test under `node --test` needs a Node.js release that strips TypeScript types by
default. The generated Rust test needs only `cargo`. When `proptest`, `fast-check`,
`hypothesis` or vitest becomes a dependency, the next `bluffproof compile` switches the
generated test to it.

Hand-written property tests use the usual runners. Install them as you normally would.

| Suite | Needs | Guide |
|---|---|---|
| TypeScript | `npm ci`, so that `./node_modules/.bin/vitest` exists, with `fast-check` installed | [TypeScript](guides/typescript.md) |
| Python | `pytest` and `hypothesis` on `PATH` or in `.venv/bin` at the project root | [Python](guides/python.md) |
| Rust | `cargo`, and `proptest` and `serde_json` as dev-dependencies | [Rust](guides/rust.md) |

A virtual environment in `.venv/` works without activation.

```bash
uv venv .venv
uv pip install --python .venv/bin/python pytest hypothesis
```

## Coding agent hooks

`bluffproof init` and `bluffproof compile` install rules, a skill and lifecycle hooks for
Claude Code, Codex and Antigravity, unless you pass `--no-agents`. To install or refresh
them on their own, and to check them in CI:

```bash
bluffproof agents
bluffproof agents --check
```

The hooks call `.agents/hooks/bluffproof-hook.sh`, which runs `$BLUFFPROOF_BIN`, else
`bluffproof` from `PATH`. It probes each with `hook --help` and falls through past a
missing binary or a release without the `hook` subcommand. It never runs a build from your
project's `target/` directory. Only inside Bluffproof's own Cargo workspace, which has
`crates/bluffproof/Cargo.toml`, does it try `target/release/bluffproof` and then
`target/debug/bluffproof` between those two. Without a usable binary the hooks allow
everything, so install the CLI on every machine where an agent works on the project.
[Coding agents](guides/agents.md#how-a-hook-runs) covers the lookup and what the hooks do.

## Check the setup

```bash
bluffproof doctor
```

`doctor` reports Lean, Lake, the pinned toolchain, `.bluffproof.toml`, the oracle build and
each suite it would run. It exits 0 when everything is ready. See
[Command line](reference/cli.md#doctor) for each line.
