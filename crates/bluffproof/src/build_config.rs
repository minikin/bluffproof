//! Which files decide what a build compiles and what a test runner runs. `check-approved`
//! protects them, because `autotests = false` in `Cargo.toml` or an `exclude` in
//! `vitest.config.ts` keeps an unchanged parity test from running. `plan` counts a change to one
//! above a package.

use crate::repository::{file_name, parent};

/// By whole name, in lower case.
const NAMES: [&str; 62] = [
    // Rust
    "cargo.toml",
    "cargo.lock",
    "build.rs",
    "rust-toolchain",
    "rust-toolchain.toml",
    // Go
    "go.mod",
    "go.sum",
    "go.work",
    "go.work.sum",
    // JavaScript and TypeScript
    "package.json",
    "package.json5",
    "package.yaml",
    "package-lock.json",
    "npm-shrinkwrap.json",
    "pnpm-lock.yaml",
    "pnpm-workspace.yaml",
    ".pnpmfile.cjs",
    "yarn.lock",
    ".yarnrc",
    ".yarnrc.yml",
    ".pnp.cjs",
    "bun.lock",
    "bun.lockb",
    "bunfig.toml",
    "deno.json",
    "deno.jsonc",
    "deno.lock",
    ".npmrc",
    ".nvmrc",
    ".node-version",
    ".swcrc",
    "jsconfig.json",
    // Python
    "pyproject.toml",
    "setup.py",
    "setup.cfg",
    "pytest.ini",
    ".pytest.ini",
    "pytest.toml",
    ".pytest.toml",
    "tox.ini",
    "noxfile.py",
    "conftest.py",
    "sitecustomize.py",
    "usercustomize.py",
    "uv.toml",
    "uv.lock",
    "poetry.toml",
    "poetry.lock",
    "pdm.toml",
    "pdm.lock",
    "pipfile",
    "pipfile.lock",
    "constraints.txt",
    ".python-version",
    // Tool versions and task runners
    ".tool-versions",
    "mise.toml",
    ".mise.toml",
    "mise.lock",
    "makefile",
    "gnumakefile",
    "justfile",
    ".justfile",
];

/// By the start of the name, for tools that read their configuration in several formats.
const PREFIXES: [&str; 8] = [
    "tsconfig.",
    "vitest.",
    "vite.config.",
    "jest.config.",
    "babel.config.",
    ".babelrc",
    ".mocharc",
    ".pnp.",
];

/// Directories a tool fills: installed packages and build output. Nothing in them applies outside
/// of them, and they hold thousands of files with the names above.
const FILLED: [&str; 7] = [
    "node_modules",
    "target",
    ".venv",
    "venv",
    ".tox",
    ".nox",
    "__pycache__",
];

/// Whether `path` configures the build or the tests of `config_dir(path)` and what is below it.
/// `.cargo` itself counts when it is not a directory, because a link there leads to a `config.toml`.
pub(crate) fn is_build_config(path: &[u8]) -> bool {
    let name = file_name(path).to_ascii_lowercase();
    let dir = file_name(parent(path)).to_ascii_lowercase();
    match &dir[..] {
        b".cargo" => return matches!(&name[..], b"config" | b"config.toml"),
        b".config" if matches!(&name[..], b"nextest.toml" | b"mise.toml") => return true,
        b".mise" if name == b"config.toml" => return true,
        _ => {}
    }
    name == b".cargo"
        || (name.starts_with(b"requirements") && name.ends_with(b".txt"))
        || NAMES.iter().any(|known| name == known.as_bytes())
        || PREFIXES
            .iter()
            .any(|prefix| name.starts_with(prefix.as_bytes()))
}

/// The directory a build configuration file applies to.
pub(crate) fn config_dir(path: &[u8]) -> &[u8] {
    let dir = parent(path);
    if is_config_subdir(file_name(dir)) {
        parent(dir)
    } else {
        dir
    }
}

/// Whether tools look for their configuration in a directory of this name.
pub(crate) fn is_config_subdir(name: &[u8]) -> bool {
    [&b".cargo"[..], b".config", b".mise"]
        .iter()
        .any(|known| name.eq_ignore_ascii_case(known))
}

pub(crate) fn is_filled_by_tools(name: &[u8]) -> bool {
    FILLED.iter().any(|known| name == known.as_bytes())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn build_and_test_configuration_is_told_from_other_files() {
        for (path, dir) in [
            ("Cargo.toml", ""),
            ("a/cargo.TOML", "a"),
            ("a/.cargo/config.toml", "a"),
            ("a/.cargo", "a"),
            ("a/.config/nextest.toml", "a"),
            ("a/tsconfig.build.json", "a"),
            ("vitest.config.mts", ""),
            ("a/tests/conftest.py", "a/tests"),
        ] {
            assert!(is_build_config(path.as_bytes()), "{path}");
            assert_eq!(config_dir(path.as_bytes()), dir.as_bytes(), "{path}");
        }
        for path in ["a/lib.rs", "a/.cargo/bin", "a/.config/x.toml", "a/tsconfig"] {
            assert!(!is_build_config(path.as_bytes()), "{path}");
        }
    }
}
