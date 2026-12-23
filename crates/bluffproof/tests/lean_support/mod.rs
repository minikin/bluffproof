//! Helpers shared by the integration tests that drive `bluffproof` with the real Lean toolchain.

#![allow(dead_code)]

use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::Value;

pub(crate) fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

pub(crate) fn write(path: &Path, source: &str) {
    fs::create_dir_all(path.parent().expect("parent")).expect("create parent");
    fs::write(path, source).expect("write fixture");
}

/// Whether a missing Lean toolchain fails the test instead of skipping it. CI must not report a
/// Lean regression as passed because the runner had no `lake`.
pub(crate) fn missing_lean_is_fatal(ci: Option<&OsStr>) -> bool {
    ci.is_some_and(|value| !value.is_empty() && value != "false" && value != "0")
}

/// Skips a Lean-backed test locally, or fails it when the `CI` variable is set.
pub(crate) fn lean_unavailable(what: &str) {
    assert!(
        !missing_lean_is_fatal(std::env::var_os("CI").as_deref()),
        "{what}: lake is unavailable, and CI requires the Lean toolchain"
    );
    eprintln!("skipping {what}: lake is unavailable");
}

/// Whether a test can use a tool. Without it the test is skipped locally and fails in CI, like
/// one that needs Lean.
pub(crate) fn has_tool(what: &str, found: bool) -> bool {
    assert!(
        found || !missing_lean_is_fatal(std::env::var_os("CI").as_deref()),
        "{what} is unavailable, and CI requires it"
    );
    if !found {
        eprintln!("skipping: {what} is unavailable");
    }
    found
}

/// `bluffproof` in `root` with the workspace Lean toolchain, or `None` when there is none. The
/// override variables are removed because a parity run of this workspace sets them.
pub(crate) fn bluffproof(root: &Path) -> Option<Command> {
    let mut command = Command::new(env!("CARGO_BIN_EXE_bluffproof"));
    command
        .current_dir(root)
        // Keeps the test out of the proof cache of whoever runs it.
        .env("CI", "true")
        .env_remove("BLUFFPROOF_ORACLE_BIN")
        .env_remove("LEAN_ORACLE_BIN");
    let local = workspace_root().join(".elan");
    if local.join("bin/lake").is_file() {
        let paths = std::env::var_os("PATH").unwrap_or_default();
        let paths = std::iter::once(local.join("bin")).chain(std::env::split_paths(&paths));
        command
            .env_remove("BLUFFPROOF_ELAN_HOME")
            .env("ELAN_HOME", &local)
            .env(
                "PATH",
                std::env::join_paths(paths).expect("Lean toolchain PATH"),
            );
        return Some(command);
    }
    if Command::new("lake")
        .arg("--version")
        .output()
        .is_ok_and(|output| output.status.success())
    {
        return Some(command);
    }
    lean_unavailable("real Lean regression");
    None
}

pub(crate) fn report(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|err| {
        panic!(
            "{err}\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

pub(crate) fn toolchain() -> String {
    fs::read_to_string(workspace_root().join("formal/lean-toolchain")).expect("toolchain")
}

#[cfg(test)]
mod tests {
    use super::missing_lean_is_fatal;
    use std::ffi::OsStr;

    #[test]
    fn a_missing_lean_toolchain_fails_only_under_ci() {
        assert!(!missing_lean_is_fatal(None));
        assert!(!missing_lean_is_fatal(Some(OsStr::new(""))));
        assert!(!missing_lean_is_fatal(Some(OsStr::new("false"))));
        assert!(missing_lean_is_fatal(Some(OsStr::new("true"))));
        assert!(missing_lean_is_fatal(Some(OsStr::new("1"))));
    }
}
