//! What a failed run says first, and what it tells the person to do next.
#![cfg(unix)]

mod lean_support;

use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use lean_support::{bluffproof, report, toolchain, write};
use serde_json::Value;

const FEATURE: &str = "# Feature: Twice

## Rule: The result is twice the value

### Scenario: Three

* Given value is 3
* Then result is 6
";

fn run(root: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(root)
        .args(args)
        .output()
        .expect("run bluffproof")
}

fn text(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn replace(path: &Path, begin: &str, end: &str, new: &str) {
    let mut source = fs::read_to_string(path).expect("module");
    let start = source.find(begin).expect(begin);
    let end = source.rfind(end).expect(end);
    source.replace_range(start..end, &format!("{new}\n\n"));
    fs::write(path, source).expect("module");
}

/// A compiled project with a model and a proof, and the scaffolded Python adapter.
fn project(statement: &str) -> tempfile::TempDir {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join("specs/01-twice.feature.md"), FEATURE);
    write(&root.join("formal/lean-toolchain"), &toolchain());
    write(
        &root.join(".bluffproof.toml"),
        "[suites.Python]\ncommand = [\"python3\", \"-m\", \"unittest\", \"discover\", \"-s\", \"tests\"]\n",
    );
    let compiled = run(root, &["compile", "--no-agents", "--lang", "python"]);
    assert!(compiled.status.success(), "{compiled:?}");
    let spec = root.join("formal/Specs/Twice.lean");
    replace(
        &spec,
        "def evaluate",
        "-- BEGIN GENERATED WIRE",
        "def evaluate (input : SpecInput) : SpecOutput :=\n  { result := 2 * input.value }",
    );
    replace(
        &spec,
        "theorem rule_1",
        "end Specs.Twice",
        &format!(
            "theorem rule_1_the_result_is_twice_the_value {statement} :\n    (evaluate input).result = 2 * input.value := by\n  simp [evaluate]"
        ),
    );
    project
}

/// The report of a failing `verify` and its first diagnostic.
fn failing(root: &Path, args: &[&str], code: i32) -> Option<(Value, Value)> {
    let output = bluffproof(root)?
        .args(["verify", "--format", "json"])
        .args(args)
        .output()
        .expect("run verify");
    let report = report(&output);
    assert_eq!(output.status.code(), Some(code), "{report}");
    let first = report["diagnostics"][0].clone();
    Some((report, first))
}

fn said<'a>(diagnostic: &'a Value, key: &str) -> &'a str {
    diagnostic[key].as_str().expect("text")
}

#[test]
fn a_directory_without_a_project_is_named_as_that() {
    let empty = tempfile::tempdir().expect("directory");
    for args in [&["verify"][..], &["verify", "--proof-only"], &["doctor"]] {
        let output = run(empty.path(), args);
        let shown = text(&output);
        assert_eq!(output.status.code(), Some(2), "{shown}");
        assert!(args[0] == "doctor" || shown.contains("BP017"), "{shown}");
        assert!(shown.contains("no Bluffproof project here"), "{shown}");
        assert!(shown.contains("bluffproof init <slug> --bdd"), "{shown}");
        assert!(!shown.contains("failed to read"), "{shown}");
    }
    write(&empty.path().join("specs/01-twice.feature.md"), FEATURE);
    let shown = text(&run(empty.path(), &["verify"]));
    assert!(shown.contains("run `bluffproof compile`"), "{shown}");
}

#[test]
fn compile_without_a_feature_says_so_and_writes_nothing() {
    let empty = tempfile::tempdir().expect("directory");
    let output = run(empty.path(), &["compile"]);
    let shown = text(&output);
    assert!(output.status.success(), "{shown}");
    assert!(shown.starts_with("No feature in this project"), "{shown}");
    assert_eq!(fs::read_dir(empty.path()).expect("directory").count(), 0);
}

#[test]
fn a_number_a_feature_cannot_hold_is_reported_at_its_step() {
    for (value, expected) in [("-1", "is negative"), ("1.5", "decimals")] {
        let project = tempfile::tempdir().expect("project");
        let feature = FEATURE.replace("value is 3", &format!("value is {value}"));
        write(&project.path().join("specs/01-twice.feature.md"), &feature);
        let shown = text(&run(project.path(), &["compile", "--no-agents"]));
        assert!(shown.contains(expected), "{shown}");
        assert!(shown.contains("line 7:"), "{shown}");
    }
}

#[test]
fn a_renamed_theorem_is_not_the_feature_authors_mistake() {
    let project = project("(input : SpecInput)");
    let spec = project.path().join("formal/Specs/Twice.lean");
    let source = fs::read_to_string(&spec).expect("module").replace(
        "theorem rule_1_the_result_is_twice_the_value",
        "-- Rule 1: The result is twice the value\ntheorem doubles",
    );
    write(&spec, &source);
    let Some((report, first)) = failing(project.path(), &["--proof-only"], 10) else {
        return;
    };
    assert_eq!(first["code"], "BP102", "{report}");
    let message = said(&first, "message");
    assert!(
        message.contains("`Specs.Twice.rule_1_the_result_is_twice_the_value`")
            && message.contains("restore its name"),
        "{report}"
    );
    assert_eq!(said(&first, "hint"), "Run `bluffproof compile`.");
}

#[test]
fn a_missing_check_module_of_a_hand_written_spec_says_what_to_add() {
    let project = project("(input : SpecInput)");
    write(
        &project.path().join("formal/Specs/Extra.lean"),
        "namespace Specs.Extra\nend Specs.Extra\n",
    );
    let Some((report, first)) = failing(project.path(), &["--proof-only"], 10) else {
        return;
    };
    assert_eq!(first["code"], "BP103", "{report}");
    assert_eq!(
        said(&first, "hint"),
        "Add the check module that the message names.",
        "{report}"
    );
}

#[test]
fn a_project_of_openspec_capabilities_is_told_to_compile() {
    let project = tempfile::tempdir().expect("project");
    write(
        &project.path().join(".bluffproof.toml"),
        "[openspec]\ncapabilities = \"all\"\n",
    );
    let shown = text(&run(project.path(), &["verify"]));
    assert!(shown.contains("selects OpenSpec capabilities"), "{shown}");
    assert!(!shown.contains("`specs/` holds"), "{shown}");
}

#[test]
fn a_placeholder_is_not_read_into_a_model_that_computes() {
    let project = project("(input : SpecInput)");
    let spec = project.path().join("formal/Specs/Twice.lean");
    replace(
        &spec,
        "def evaluate",
        "-- BEGIN GENERATED WIRE",
        "def evaluate (_input : SpecInput) : SpecOutput :=\n    { result := 2 * _input.value : SpecOutput }",
    );
    let output = run(project.path(), &["compile", "--check"]);
    assert!(output.status.success(), "{}", text(&output));
}

#[test]
fn a_mistyped_spec_or_suite_name_is_named_with_those_there_are() {
    let project = project("(input : SpecInput)");
    let Some((report, first)) = failing(project.path(), &["--proof-only", "--spec", "Nope"], 2)
    else {
        return;
    };
    assert_eq!(first["code"], "BP011", "{report}");
    let message = said(&first, "message");
    assert!(message.contains("no spec is called `Nope`"), "{report}");
    assert!(message.ends_with("Twice."), "{report}");

    let mut config = String::new();
    for at in 0..12 {
        let _ = writeln!(config, "[suites.s{at:02}]\ncommand = [\"true\"]");
    }
    write(&project.path().join(".bluffproof.toml"), &config);
    let shown = text(&run(project.path(), &["verify", "--suite", "Nope"]));
    assert!(shown.contains("unknown suite \"Nope\""), "{shown}");
    assert!(shown.contains("s09 and 2 more"), "{shown}");
}

#[test]
fn committed_build_output_has_a_code_and_a_next_step_of_its_own() {
    let project = project("(input : SpecInput)");
    write(&project.path().join("formal/.lake/committed"), "");
    for args in [
        &["init", "--quiet"][..],
        &["add", "--force", "formal/.lake/committed"],
    ] {
        let status = Command::new("git")
            .args(args)
            .current_dir(project.path())
            .status()
            .expect("run git");
        assert!(status.success(), "{args:?}");
    }
    let Some((report, first)) = failing(project.path(), &["--proof-only"], 11) else {
        return;
    };
    assert_eq!(first["code"], "BP208", "{report}");
    assert!(
        said(&first, "message").starts_with("Git tracks"),
        "{report}"
    );
    assert!(
        said(&first, "hint").contains("git rm -r --cached"),
        "{report}"
    );
}

#[test]
fn an_unused_hypothesis_is_refused_and_the_theorem_is_not_called_unproved() {
    let project = project("(input : SpecInput) (h : input.value > 0)");
    let Some((report, first)) = failing(project.path(), &["--proof-only"], 11) else {
        return;
    };
    assert_eq!(first["code"], "BP202", "{report}");
    let message = said(&first, "message");
    assert!(message.contains("is proved, but Lean warns"), "{report}");
    let hint = said(&first, "hint");
    assert!(hint.starts_with("Remove `h` from"), "{report}");
    assert!(!hint.contains("set_option"), "{report}");
}

#[test]
fn an_unconnected_adapter_is_reported_before_lean_builds() {
    let project = project("(input : SpecInput)");
    let Some((report, first)) = failing(project.path(), &["--require-suites"], 13) else {
        return;
    };
    assert_eq!(first["code"], "BP304", "{report}");
    assert!(said(&first, "message").contains("scaffolded"), "{report}");
    assert_eq!(report["lakeBuild"], "pending", "{report}");
    assert!(!project.path().join("formal/.lake/build").exists());
}

#[test]
fn a_missing_cargo_lock_is_reported_before_lean_builds() {
    let project = project("(input : SpecInput)");
    let root = project.path();
    write(
        &root.join("Cargo.toml"),
        "[package]\nname = \"twice\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    write(
        &root.join(".bluffproof.toml"),
        "[suites.Rust]\ncommand = [\"cargo\", \"test\", \"--locked\"]\n",
    );
    let Some((report, first)) = failing(root, &[], 13) else {
        return;
    };
    assert_eq!(first["code"], "BP304", "{report}");
    let message = said(&first, "message");
    assert!(message.contains("cargo generate-lockfile"), "{report}");
    assert!(!root.join("formal/.lake/build").exists());
}
