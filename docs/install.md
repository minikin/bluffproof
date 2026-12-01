# Install

`bluffproof` is one executable. It also needs Lean 4 for the proofs, and your project's own
test runner for the parity suites. In CI, the [GitHub Action](guides/github-action.md)
installs both the CLI and Lean.

## The CLI

**Pre-built binary.** With `cargo-binstall`:

```bash
cargo binstall bluffproof
```

Or download an archive directly, which needs no Rust toolchain. Each `v*` release carries archives for four Unix
targets and a `SHA256SUMS` file.

| Target | Archive |
|---|---|
| Linux x86_64 (glibc) | `bluffproof-<tag>-x86_64-unknown-linux-gnu.tar.gz` |
| Linux aarch64 (glibc) | `bluffproof-<tag>-aarch64-unknown-linux-gnu.tar.gz` |
| macOS Intel | `bluffproof-<tag>-x86_64-apple-darwin.tar.gz` |
| macOS Apple Silicon | `bluffproof-<tag>-aarch64-apple-darwin.tar.gz` |

On Windows, run Bluffproof inside WSL2 using the Linux target. Native Windows shells are
not supported.

Download one, check it, and unpack the `bluffproof` binary onto your `PATH`. For Linux
x86_64 and release `v0.1.0`:

```bash
tag=v0.1.0
target=x86_64-unknown-linux-gnu
archive="bluffproof-$tag-$target.tar.gz"
base="https://github.com/minikin/bluffproof/releases/download/$tag"
curl --proto '=https' --tlsv1.2 -LsSfO "$base/$archive"
curl --proto '=https' --tlsv1.2 -LsSfO "$base/SHA256SUMS"
hash=$(awk -v f="$archive" '{ h = substr($0, 1, 64); s = substr($0, 65, 2) } length(h) == 64 && h !~ /[^0-9a-fA-F]/ && (s == "  " || s == " *") && substr($0, 67) == f { print h; n++ } END { exit (n == 1 ? 0 : 1) }' SHA256SUMS) \
  && printf '%s  %s\n' "$hash" "$archive" | sha256sum -c - \
  && mkdir -p ~/.local/bin \
  && tar xzf "$archive" -C ~/.local/bin bluffproof
```

On macOS, replace `sha256sum -c -` with `shasum -a 256 -c -`, and make sure `~/.local/bin`
is on `PATH`.

**From source** (Rust 1.88 or later):

```bash
cargo install --locked bluffproof
cargo install --locked --git https://github.com/minikin/bluffproof --tag v0.1.0 bluffproof
```

Drop `--tag` to build the latest commit on `main`. From a checkout of this repository,
`just install-cli` or `mise run install-cli` runs
`cargo install --locked --path crates/bluffproof`.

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

`verify` runs your tests with the tools you already use. Install them as you normally
would.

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

## Check the setup

```bash
bluffproof doctor
```

`doctor` reports Lean, Lake, the pinned toolchain, `.bluffproof.toml`, the oracle build and
each suite it would run. It exits 0 when everything is ready. See
[Command line](reference/cli.md#doctor) for each line.
