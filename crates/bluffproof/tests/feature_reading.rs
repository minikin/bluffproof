//! How `compile` reports what it read from a feature: the field types, misreadings, and a
//! feature that was renamed. None of these tests runs Lean.

mod lean_support;

use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use lean_support::{workspace_root, write};
use serde_json::{Value, json};
use tempfile::TempDir;

const FEATURE: &str = "Feature: Seal\n  Rule: Even numbers pass\n    Scenario: Two\n      Given a is 2\n      Then ok is true\n";

fn project(files: &[(&str, &str)]) -> TempDir {
    let root = tempfile::tempdir().expect("project");
    write(&root.path().join("Cargo.toml"), "[package]\nname = \"x\"\n");
    for (path, text) in files {
        write(&root.path().join(path), text);
    }
    root
}

fn compile(root: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(root)
        .args(["compile", "--no-agents"])
        .args(args)
        .output()
        .expect("run bluffproof")
}

#[track_caller]
fn passes(root: &Path, args: &[&str]) -> (String, String) {
    let output = compile(root, args);
    assert!(output.status.success(), "{output:?}");
    let text = |bytes| String::from_utf8(bytes).expect("UTF-8");
    (text(output.stdout), text(output.stderr))
}

#[track_caller]
fn fails(root: &Path, args: &[&str], code: i32) -> String {
    let output = compile(root, args);
    assert_eq!(output.status.code(), Some(code), "{output:?}");
    String::from_utf8(output.stderr).expect("UTF-8")
}

fn read(root: &Path, path: &str) -> String {
    fs::read_to_string(root.join(path)).unwrap_or_else(|err| panic!("{path}: {err}"))
}

fn replace(root: &Path, path: &str, from: &str, to: &str) {
    let text = read(root, path);
    assert!(text.contains(from), "{path} has no {from:?}");
    write(&root.join(path), &text.replace(from, to));
}

#[test]
fn compile_prints_how_it_read_every_field() {
    let root = project(&[
        (
            "specs/01-order.feature",
            "@enum(speed: slow, fast) @int(delta) @optional(note, speed)\nFeature: Order\n  Scenario: S\n    Given x\n      \"\"\"\n      {\"speed\": \"slow\", \"delta\": -1, \"note\": null, \"lines\": [{\"sku\": \"a\", \"tags\": [\"x\"]}]}\n      \"\"\"\n    Then ok is true and code is \"1\"\n  Scenario: T\n    Given x\n      \"\"\"\n      {\"speed\": null, \"delta\": 1, \"note\": \"n\", \"lines\": []}\n      \"\"\"\n    Then ok is false and code is \"2\"\n",
        ),
        ("specs/05-seal.feature", FEATURE),
    ]);
    let (stdout, _) = passes(root.path(), &[]);
    assert!(
        stdout.contains(
            "Fields read from the scenarios, input => output:\n  Order: delta: Int, lines: List {sku: String, tags: List String}, note: String or null, speed: (slow|fast) or null => code: String, ok: Bool\n  Seal: a: Nat => ok: Bool\n"
        ),
        "{stdout}"
    );
    let (stdout, _) = passes(root.path(), &["--format", "json"]);
    let report: Value = serde_json::from_str(&stdout).expect("JSON");
    assert_eq!(
        report["features"][1],
        json!({"slug": "05-seal", "module": "Seal", "input": {"a": "Nat"}, "output": {"ok": "Bool"}})
    );
    assert_eq!(report["features"][0]["input"]["delta"], "Int");
    assert!(passes(root.path(), &["--check"]).0.is_empty());
}

#[test]
fn a_misreading_names_the_file_and_the_line() {
    let root = project(&[(
        "specs/05-seal.feature",
        &FEATURE.replace("ok is true", "ok is not true"),
    )]);
    for args in [&[][..], &["--check"]] {
        let stderr = fails(root.path(), args, 2);
        assert!(
            stderr.contains("specs/05-seal.feature: line 5: "),
            "{stderr}"
        );
        assert!(stderr.contains("write `false`"), "{stderr}");
    }
    assert!(!root.path().join("formal").exists());
}

/// The commands a rename message tells the reader to run.
fn follow(root: &Path, message: &str) {
    for line in message.lines() {
        let words: Vec<_> = line.split_whitespace().collect();
        match words.as_slice() {
            ["mv", from, to] => fs::rename(root.join(from), root.join(to)).expect("mv"),
            ["rm", path] => fs::remove_file(root.join(path)).expect("rm"),
            ["and", "replace", from, "with", to, "in", path] => replace(
                root,
                path.trim_end_matches('.'),
                from.trim_matches('`'),
                to.trim_matches('`'),
            ),
            _ => {}
        }
    }
}

#[test]
fn a_renamed_feature_keeps_its_model_proofs_and_adapter() {
    let start = || {
        let root = project(&[("specs/05-seal.feature", FEATURE)]);
        passes(root.path(), &[]);
        let path = "formal/Specs/Seal.lean";
        replace(root.path(), path, "  sorry", "  exact my_proof input");
        let test = "tests/05_seal_oracle.rs";
        replace(
            root.path(),
            test,
            "// Replace the initial",
            "// Mine, not the initial",
        );
        fs::rename(
            root.path().join("specs/05-seal.feature"),
            root.path().join("specs/06-limit.feature"),
        )
        .expect("rename the feature");
        root
    };
    let kept = |root: &Path, module: &str, test: &str| {
        let model = read(root, &format!("formal/Specs/{module}.lean"));
        assert!(model.contains("exact my_proof input"), "{model}");
        assert!(model.contains(&format!("namespace Specs.{module}")));
        assert!(read(root, test).contains("// Mine, not the initial"));
        passes(root, &["--check"]);
    };

    let root = start();
    let message = fails(root.path(), &[], 10);
    assert!(
        message.contains("specs/06-limit.feature has its rules"),
        "{message}"
    );
    assert!(message.contains("Keep the old files"), "{message}");
    assert_eq!(fails(root.path(), &["--check"], 10), message);
    follow(root.path(), &message);
    passes(root.path(), &[]);
    kept(root.path(), "Limit", "tests/06_limit_oracle.rs");
    assert!(!root.path().join("tests/05_seal_oracle.rs").exists());

    let root = start();
    let message = fails(root.path(), &[], 10);
    let tag = "@slug(05-seal)";
    assert!(message.contains(&format!("put `{tag}` above")), "{message}");
    write(
        &root.path().join("specs/06-limit.feature"),
        &format!("{tag}\n{FEATURE}"),
    );
    passes(root.path(), &[]);
    kept(root.path(), "Seal", "tests/05_seal_oracle.rs");
}

#[test]
fn a_deleted_feature_is_not_taken_for_a_renamed_one() {
    let root = project(&[("specs/05-seal.feature", FEATURE)]);
    passes(root.path(), &[]);
    fs::remove_file(root.path().join("specs/05-seal.feature")).expect("delete");
    let other = FEATURE.replace("Even", "Odd").replace("Two", "Three");
    write(&root.path().join("specs/06-other.feature"), &other);
    let message = fails(root.path(), &[], 10);
    assert!(message.contains("without a matching feature"), "{message}");

    // Two features that fit leave the choice to the reader.
    write(&root.path().join("specs/06-other.feature"), FEATURE);
    write(&root.path().join("specs/07-third.feature"), FEATURE);
    let message = fails(root.path(), &[], 10);
    assert!(message.contains("without a matching feature"), "{message}");
}

const SPEC: &str = "# Orders\n\n## Purpose\n\nPrice orders.\n\n## Requirements\n\n### Requirement: One\n\nThe system SHALL work.\n\n#### Scenario: S\n\n- **GIVEN** a is 1\n- **WHEN** it runs\n- **THEN** b is 2\n";

fn openspec(delta: &str) -> TempDir {
    project(&[
        (
            ".bluffproof.toml",
            "[openspec]\ncapabilities = [\"orders\"]\nchanges = [\"edit\"]\n",
        ),
        ("openspec/specs/orders/spec.md", SPEC),
        ("openspec/changes/edit/specs/orders/spec.md", delta),
    ])
}

#[test]
fn a_removal_without_a_target_is_reported() {
    let root = openspec("## REMOVED Requirements\n\n### Requirement: Won\n");
    let expected = "openspec/changes/edit/specs/orders/spec.md: line 3: REMOVED requirement \"Won\" is not in the main spec, so nothing is removed; check its name, it has \"One\"";
    let (_, stderr) = passes(root.path(), &[]);
    assert!(stderr.contains(&format!("note: {expected}")), "{stderr}");
    let (stdout, _) = passes(root.path(), &["--format", "json"]);
    let report: Value = serde_json::from_str(&stdout).expect("JSON");
    assert_eq!(report["notes"], json!([expected]));
}

#[test]
fn a_conflict_between_a_spec_and_a_change_names_both_files() {
    let root = openspec(
        "## ADDED Requirements\n\n### Requirement: Two\n\nThe system SHALL work.\n\n#### Scenario: T\n\n- **GIVEN** a is gold\n- **WHEN** it runs\n- **THEN** b is 2\n",
    );
    let stderr = fails(root.path(), &[], 2);
    assert!(
        stderr.contains("openspec/changes/edit/specs/orders/spec.md: line 7: input.a: inconsistent value types, \"gold\", but 1 on line 13 of openspec/specs/orders/spec.md"),
        "{stderr}"
    );
}

/// The features shown in the guides are the first thing people copy.
#[test]
fn features_in_the_docs_compile() {
    let mut compiled = 0;
    for guide in [
        "docs/guides/writing-a-spec.md",
        "docs/reference/gherkin.md",
        "docs/getting-started.md",
    ] {
        let text = fs::read_to_string(workspace_root().join(guide)).expect("guide");
        let mut lines = text.lines();
        while let Some(line) = lines.next() {
            let ticks: String = line.chars().take_while(|&ch| ch == '`').collect();
            if ticks.len() < 3 {
                continue;
            }
            let body: Vec<_> = lines.by_ref().take_while(|line| *line != ticks).collect();
            let name = if body.iter().any(|line| line.starts_with("Feature:")) {
                "specs/09-guide.feature"
            } else if body.iter().any(|line| line.starts_with("# Feature:")) {
                "specs/09-guide.feature.md"
            } else {
                continue;
            };
            let root = project(&[(name, &body.join("\n"))]);
            passes(root.path(), &[]);
            compiled += 1;
        }
    }
    assert!(compiled >= 5, "{compiled} features found");
}

#[test]
fn a_decimal_in_a_json_block_gets_the_message_of_a_step_value() {
    for (number, advice) in [
        ("1.5", "use whole minor units, such as cents"),
        ("1.0", "without a decimal point or an exponent"),
        ("1e3", "without a decimal point or an exponent"),
        ("-0", "write 0, because an integer has no negative zero"),
    ] {
        let feature = format!(
            "Feature: Sum\n  Scenario: S\n    Given x\n      \"\"\"\n      {{\"a\": [{{\"b\": {number}}}]}}\n      \"\"\"\n    Then ok is true\n"
        );
        let root = project(&[("specs/05-sum.feature", &feature)]);
        let error = fails(root.path(), &[], 2);
        assert!(error.contains("line 2: \"b\": "), "{number}: {error}");
        assert!(error.contains(advice), "{number}: {error}");
        assert!(!error.contains("serde_json"), "{number}: {error}");
    }
}

#[test]
fn int_on_array_elements_says_how_to_write_it() {
    let root = project(&[(
        "specs/05-seal.feature",
        &format!("@int(deltas[])\n{FEATURE}"),
    )]);
    let error = fails(root.path(), &[], 2);
    assert!(
        error.contains("line 1: write `@int(deltas)`, not `@int(deltas[])`"),
        "{error}"
    );
}

#[test]
fn a_struck_through_heading_is_refused() {
    let steps = "- Given a is 2\n- Then ok is true\n";
    let feature = format!("# Feature: Seal\n## Rule: Even\n### Scenario: Two\n{steps}");
    for (from, to) in [
        ("# Feature: Seal", "# Feature: ~~Seal~~"),
        ("## Rule: Even", "## Rule: ~~Even~~"),
        ("### Scenario: Two", "### Scenario: ~~Two~~"),
        ("### Scenario: Two", "### Scenario: Two ~or three~"),
    ] {
        let root = project(&[("specs/05-seal.feature.md", &feature.replace(from, to))]);
        let error = fails(root.path(), &[], 2);
        assert!(error.contains("is struck through"), "{to}: {error}");
    }
    let plain = feature.replace("Scenario: Two", "Scenario: ~5 to ~10, or `~~x~~`");
    let root = project(&[("specs/05-seal.feature.md", &plain)]);
    passes(root.path(), &[]);
}
