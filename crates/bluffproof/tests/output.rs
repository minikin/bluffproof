//! What every command writes to its terminal: no escape sequence of the project gets through, and
//! a closed stdout is an error and not a panic.

use std::fs;
use std::path::Path;
use std::process::{Command, Output, Stdio};

const ESCAPE: &str = "\u{1b}]0;owned\u{7}\u{9b}31m";

fn bluffproof(root: &Path, args: &[&str]) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_bluffproof"));
    command.current_dir(root).args(args).stdin(Stdio::null());
    command
}

fn run(root: &Path, args: &[&str]) -> Output {
    bluffproof(root, args).output().expect("run bluffproof")
}

/// A project whose toolchain, configuration, names and commands hold escape sequences. TOML and
/// Lean do not accept a raw control character everywhere, so some are written as escapes.
fn hostile_project() -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("temp dir");
    let write = |path: &str, text: &str| {
        let path = dir.path().join(path);
        fs::create_dir_all(path.parent().expect("parent")).expect("create parent");
        fs::write(path, text).expect("write file");
    };
    write("formal/lean-toolchain", &format!("lean{ESCAPE}\n"));
    write("formal/lakefile.toml", "name = \"formal\"\n");
    write(
        ".bluffproof.toml",
        "[suites.\"a\\u001b[2J\\u009b\"]\ncommand = [\"\\u001b[31mtest\"]\nnope = 1\n",
    );
    write(
        &format!("specs/01-a{ESCAPE}.feature.md"),
        &format!("# Feature: {ESCAPE}\n## Rule: {ESCAPE}\n"),
    );
    Command::new("git")
        .current_dir(dir.path())
        .args(["init", "-q"])
        .status()
        .expect("git init");
    dir
}

#[test]
fn no_command_passes_escape_sequences_to_the_terminal() {
    let project = hostile_project();
    let mut shown = 0;
    for args in [
        &["verify"][..],
        &["verify", "--format", "json"],
        &["verify", "--github-annotations"],
        &["verify", "--suite", ESCAPE],
        &["doctor"],
        &["doctor", "--format", "json"],
        &["compile"],
        &["compile", "--format", "json"],
        &["diff", "--base", ESCAPE],
        &["plan", "--base", ESCAPE],
        &["check-approved", "--commit", ESCAPE],
        &["init", ESCAPE],
        &["help", ESCAPE],
        &[ESCAPE],
    ] {
        let output = run(project.path(), args);
        assert!(!output.status.success(), "{args:?}: {output:?}");
        for stream in [&output.stdout, &output.stderr] {
            let text = String::from_utf8_lossy(stream);
            assert!(
                !text.contains(|ch: char| ch.is_control() && !"\n\t".contains(ch)),
                "{args:?}: {text:?}"
            );
            shown += usize::from(text.contains("\\u001b"));
        }
    }
    assert!(shown > 5, "too few commands quoted the project: {shown}");
}

#[test]
fn a_closed_stdout_is_an_error_and_not_a_panic() {
    let project = hostile_project();
    for args in [
        &["help"][..],
        &["help", "verify"],
        &["--version"],
        &["guide"],
        &["doctor"],
        &["doctor", "--format", "json"],
        &["verify"],
        &["verify", "--format", "json"],
        &["compile", "--format", "json"],
        &["diff", "--base", "none", "--format", "json"],
        &["plan", "--base", "none", "--format", "json"],
        &["check-approved", "--commit", "none", "--format", "json"],
    ] {
        let (reader, writer) = std::io::pipe().expect("pipe");
        drop(reader);
        let output = bluffproof(project.path(), args)
            .stdout(writer)
            .stderr(Stdio::piped())
            .spawn()
            .and_then(std::process::Child::wait_with_output)
            .expect("run bluffproof");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(2), "{args:?}: {stderr}");
        assert!(!stderr.contains("panicked"), "{args:?}: {stderr}");
        assert!(
            stderr.contains("cannot write to stdout"),
            "{args:?}: {stderr}"
        );
    }
}
