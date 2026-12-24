//! A suite such as `cargo test` writes `Cargo.lock` when it is missing. The lock file belongs to the
//! inputs of `verify`, so it has to be there before the inputs are recorded.

use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use super::{Suite, SuitePlan, augmented_env, suite_process};

const TIME_LIMIT: Duration = Duration::from_secs(120);

/// Writes the lock files that the Cargo suites of `plan`, if any run, would write. A failure is left to the
/// suite, which meets it again and reports it.
pub(super) fn write_missing(root: &Path, plan: Option<&SuitePlan>) {
    if plan.is_none() {
        return;
    }
    let Ok((path_env, _)) = augmented_env(root) else {
        return;
    };
    for suite in plan.iter().flat_map(|plan| &plan.suites) {
        if let Some(options) = options(suite) {
            write_for(suite, &options, &path_env);
        }
    }
}

/// The toolchain of a suite that runs Cargo, and the options that name its package. A suite with
/// `--locked` or `--frozen` asks to fail without a lock file.
fn options(suite: &Suite) -> Option<(Vec<&str>, Vec<&str>)> {
    let mut args = suite.argv.iter().map(String::as_str).peekable();
    if Path::new(args.next()?).file_name() != Some(OsStr::new("cargo")) {
        return None;
    }
    let toolchain = args.next_if(|arg| arg.starts_with('+'));
    let mut package = Vec::new();
    while let Some(arg) = args.next_if(|arg| *arg != "--") {
        match arg {
            "--locked" | "--frozen" => return None,
            "--manifest-path" => package.extend([arg, args.next()?]),
            _ if arg.starts_with("--manifest-path=") || arg == "--offline" => package.push(arg),
            _ => {}
        }
    }
    Some((toolchain.into_iter().collect(), package))
}

fn write_for(suite: &Suite, (toolchain, package): &(Vec<&str>, Vec<&str>), path_env: &OsStr) {
    let cargo = |args: &[&str]| {
        let mut cmd = Command::new(suite.program());
        cmd.args(toolchain)
            .args(args)
            .args(package)
            .current_dir(&suite.cwd)
            .envs(&suite.env)
            .env("PATH", suite.path_env(path_env));
        let output = suite_process::output(cmd, TIME_LIMIT).ok()?;
        output.status.success().then_some(output.stdout)
    };
    let find = ["locate-project", "--workspace", "--message-format=plain"];
    let manifest = cargo(&find).and_then(|out| String::from_utf8(out).ok());
    let lock = manifest.map(|path| PathBuf::from(path.trim_end()).with_file_name("Cargo.lock"));
    if lock.is_some_and(|lock| !lock.exists()) {
        cargo(&["generate-lockfile"]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_cargo_suite_that_may_write_the_lock_file_gets_one() {
        let read = |argv: &[&str]| {
            let suite = Suite::new("s", Path::new("."), argv);
            options(&suite).map(|(toolchain, package)| [toolchain, package].concat().join(" "))
        };
        assert_eq!(read(&["cargo", "test"]).as_deref(), Some(""));
        let toolchain = [
            "cargo",
            "+nightly",
            "test",
            "--manifest-path",
            "a/Cargo.toml",
            "--",
            "--locked",
        ];
        assert_eq!(
            read(&toolchain).as_deref(),
            Some("+nightly --manifest-path a/Cargo.toml")
        );
        assert_eq!(
            read(&["cargo", "test", "--manifest-path=a", "--offline"]).as_deref(),
            Some("--manifest-path=a --offline")
        );
        for argv in [
            &["cargo", "test", "--locked"][..],
            &["cargo", "test", "--frozen"],
            &["go", "test"],
        ] {
            assert_eq!(read(argv), None, "{argv:?}");
        }
    }
}
