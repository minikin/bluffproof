//! `bluffproof prove`: what it finds, what it writes, and what it must never do.
#![cfg(unix)]

mod lean_support;

use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use lean_support::{bluffproof, report, toolchain, workspace_root, write};
use serde_json::{Value, json};

const FEATURE: &str = "# Feature: Parking

## Rule: The first ten minutes are free

### Scenario: A short stay

- Given minutes is 10
- Then fee is 0

## Rule: A fee is never above 20

### Scenario: A long stay

- Given minutes is 125
- Then fee is 5

### Scenario: One minute more than free

- Given minutes is 11
- Then fee is 1
";

/// The fee has no limit, so the second rule is false from 501 minutes on.
const MODEL: &str = "def evaluate (input : SpecInput) : SpecOutput :=
  { fee := if input.minutes ≤ 10 then 0 else (input.minutes + 24) / 25 }";

const RULES: &str = "-- Rule 1: The first ten minutes are free
theorem rule_1_the_first_ten_minutes_are_free (input : SpecInput) (h : input.minutes ≤ 10) :
    (evaluate input).fee = 0 := by
  sorry -- to do

-- Rule 2: A fee is never above 20
theorem rule_2_a_fee_is_never_above_20 (input : SpecInput) :
    (evaluate input).fee ≤ 20 := by
  sorry";

const SPEC: &str = "formal/Specs/Parking.lean";

fn compile(root: &Path) {
    let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(root)
        .args(["compile", "--no-agents", "--lang", "python"])
        .output()
        .expect("run compile");
    assert!(output.status.success(), "{output:?}");
}

/// A compiled project with `model` and `rules` in place of the placeholders.
fn project(model: &str, rules: &str) -> tempfile::TempDir {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join("specs/parking.feature.md"), FEATURE);
    write(&root.join("formal/lean-toolchain"), &toolchain());
    compile(root);
    let mut source = read(root);
    let mut replace = |begin: &str, end: &str, text: &str| {
        if !text.is_empty() {
            let start = source.find(begin).expect(begin);
            let end = source.rfind(end).expect(end);
            source.replace_range(start..end, &format!("{text}\n\n"));
        }
    };
    replace("def evaluate", "-- BEGIN GENERATED WIRE", model);
    replace("-- Rule 1", "end Specs.Parking", rules);
    write(&root.join(SPEC), &source);
    project
}

fn read(root: &Path) -> String {
    fs::read_to_string(root.join(SPEC)).expect("spec")
}

fn prove(root: &Path, args: &[&str]) -> Option<Output> {
    Some(
        bluffproof(root)?
            .arg("prove")
            .args(args)
            .output()
            .expect("run prove"),
    )
}

/// Runs `prove` with a JSON report and checks what holds for each.
fn proved(root: &Path, args: &[&str], code: i32) -> Option<Value> {
    let output = prove(root, &[&["--format", "json"], args].concat())?;
    let report = report(&output);
    assert_eq!(output.status.code(), Some(code), "{report:#}");
    assert_eq!(report["schemaVersion"], 1);
    assert_eq!(report["command"], "prove");
    assert_eq!(report["verification"], false);
    assert!(report.get("passed").is_none() && report.get("decision").is_none());
    Some(report)
}

fn verify(root: &Path, args: &[&str]) -> Output {
    bluffproof(root)
        .expect("Lean was there")
        .args(["verify", "--proof-only"])
        .args(args)
        .output()
        .expect("run verify")
}

/// Every file below `root`, except what Lake builds.
fn files(root: &Path) -> Vec<(String, Vec<u8>)> {
    let mut found = Vec::new();
    let mut pending = vec![root.to_path_buf()];
    while let Some(dir) = pending.pop() {
        for entry in fs::read_dir(dir).expect("directory") {
            let path = entry.expect("entry").path();
            if path.ends_with("formal/.lake/build") || path.ends_with("formal/.lake/config") {
                continue;
            }
            if path.is_dir() {
                pending.push(path);
            } else {
                let name = path.strip_prefix(root).expect("below root");
                found.push((name.display().to_string(), fs::read(&path).expect("file")));
            }
        }
    }
    found.sort();
    found
}

#[test]
fn a_false_rule_gets_an_input_and_the_others_a_proof() {
    let project = project(MODEL, RULES);
    let root = project.path();
    let before = files(root);
    let Some(report) = proved(root, &["--check"], 11) else {
        return;
    };
    assert_eq!(files(root), before, "--check writes nothing");
    assert_eq!(report["written"], json!([]));
    let spec = &report["specs"][0];
    assert_eq!(spec["scenariosCompared"], 3);
    assert_eq!(spec["mismatches"], json!([]));
    assert_eq!(spec["rules"][0]["status"], "found");
    let rule = &spec["rules"][1];
    assert_eq!(rule["status"], "false", "{rule:#}");
    assert_eq!(rule["rule"], "A fee is never above 20");
    let found = &rule["counterexample"];
    assert_eq!(found["input"], json!({"minutes": 501}));
    assert_eq!(found["model"], json!({"fee": 21}));
    assert_eq!(found["left"], "21");
    assert_eq!(found["right"], "20");
    assert_eq!(found["confirmedBy"], "kernel");
    let next = report["nextAction"].as_str().expect("next action");
    assert!(
        next.starts_with("Fix the model, or ask the user about the rule"),
        "{next}"
    );
    assert!(!next.contains("theorem"), "{next}");

    let output = prove(root, &[]).expect("Lean was there");
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    assert_eq!(output.status.code(), Some(11), "{text}");
    for line in [
        "  scenarios  the model matches all 3",
        "    Input:  {\"minutes\":501}",
        "    Model:  {\"fee\":21}",
        "left side: 21, right side: 20",
        "Wrote 1 new proof to formal/Specs/Parking.lean",
    ] {
        assert!(text.contains(line), "{line}\n{text}");
    }
    assert!(
        text.ends_with(
            "This is not a verification. Finish with `bluffproof verify --require-suites`.\n"
        ),
        "{text}"
    );
    // One proof changed, and the comment behind it stayed.
    let after = read(root);
    let line = after.lines().find(|line| line.ends_with(" -- to do"));
    let proof = line.expect("the line of the proof").trim();
    let proof = proof.strip_suffix(" -- to do").expect("proof");
    let source = String::from_utf8(
        (before.iter().find(|(name, _)| name == SPEC))
            .expect("spec")
            .1
            .clone(),
    )
    .expect("text");
    assert_eq!(
        after,
        source.replacen("sorry -- to do", &format!("{proof} -- to do"), 1)
    );
    assert!(!verify(root, &[]).status.success(), "a sorry is left");
}

#[test]
fn a_proof_it_wrote_passes_verify_and_nothing_else_changes() {
    let fixed = MODEL.replace(
        "(input.minutes + 24) / 25",
        "min 20 ((input.minutes + 24) / 25)",
    );
    let project = project(&fixed, RULES);
    let root = project.path();
    let before = files(root);
    let Some(report) = proved(root, &[], 0) else {
        return;
    };
    assert_eq!(report["result"], "proved");
    assert_eq!(report["written"], json!([SPEC]));
    let after = files(root);
    let changed: Vec<_> = (before.iter().zip(&after))
        .filter(|(before, after)| before != after)
        .map(|(before, _)| before.0.as_str())
        .collect();
    assert_eq!(changed, [SPEC], "no stamp, no cache entry, no other file");
    assert_eq!(before.len(), after.len());

    let output = verify(root, &[]);
    assert!(output.status.success(), "{output:?}");
    let again = proved(root, &[], 0).expect("Lean was there");
    assert_eq!(again["written"], json!([]));
    assert_eq!(again["specs"][0]["rules"][0]["status"], "proved");
}

#[test]
fn the_rules_of_every_example_are_proved_without_help() {
    for (example, rules) in [
        ("bdd-access", 2),
        ("bdd-rate-limit", 3),
        ("openspec-shipping", 3),
    ] {
        let project = tempfile::tempdir().expect("project");
        let root = project.path();
        copy(&workspace_root().join("examples").join(example), root);
        let mut stripped = 0;
        for entry in fs::read_dir(root.join("formal/Specs")).expect("Specs") {
            let path = entry.expect("entry").path();
            let source = fs::read_to_string(&path).expect("module");
            if let Some((start, tail)) = source.split_once("-- END GENERATED EXAMPLES") {
                let (tail, count) = without_proofs(tail);
                stripped += count;
                write(&path, &format!("{start}-- END GENERATED EXAMPLES{tail}"));
            }
        }
        assert_eq!(stripped, rules, "{example}");
        let Some(report) = proved(root, &[], 0) else {
            return;
        };
        let written = report["specs"].as_array().expect("specs").iter();
        let written = written.flat_map(|spec| spec["rules"].as_array().expect("rules"));
        assert_eq!(
            written.filter(|rule| rule["status"] == "written").count(),
            rules,
            "{report:#}"
        );
        let output = verify(root, &[]);
        assert!(output.status.success(), "{example}: {output:?}");
    }
}

/// `text` with `sorry` as the proof of every theorem, and how many there are. A proof starts after
/// the first `:= by` at the end of a line and ends before an empty line.
fn without_proofs(text: &str) -> (String, usize) {
    let mut kept = String::new();
    let (mut count, mut in_proof) = (0, false);
    for line in text.lines() {
        if line.is_empty() || line.starts_with("end ") {
            in_proof = false;
        }
        if in_proof {
            continue;
        }
        kept.push_str(line);
        kept.push('\n');
        if line.ends_with(":= by") {
            kept.push_str("  sorry\n");
            count += 1;
            in_proof = true;
        }
    }
    (kept, count)
}

fn copy(from: &Path, to: &Path) {
    for entry in fs::read_dir(from).expect("example") {
        let path = entry.expect("entry").path();
        let name = path.file_name().expect("name");
        if [".lake", "target", "node_modules"]
            .iter()
            .any(|skipped| name == *skipped)
        {
            continue;
        }
        let to = to.join(name);
        if path.is_dir() {
            fs::create_dir_all(&to).expect("directory");
            copy(&path, &to);
        } else {
            fs::copy(&path, to).expect("copy");
        }
    }
}

#[test]
fn placeholders_are_named_and_never_proved() {
    let project = project("", "");
    let root = project.path();
    let before = files(root);
    let Some(report) = proved(root, &[], 11) else {
        return;
    };
    assert_eq!(report["specs"][0]["placeholderModel"], true);
    let next = report["nextAction"].as_str().expect("next action");
    assert!(next.starts_with("Write `evaluate`"), "{next}");
    assert_eq!(files(root), before);

    // The model is there, and the rules still say nothing.
    let source = read(root);
    let start = source.find("def evaluate").expect("model");
    let end = source.find("-- BEGIN GENERATED WIRE").expect("wire");
    write(
        &root.join(SPEC),
        &format!("{}{MODEL}\n\n{}", &source[..start], &source[end..]),
    );
    let before = files(root);
    let report = proved(root, &[], 11).expect("Lean was there");
    for rule in report["specs"][0]["rules"].as_array().expect("rules") {
        assert_eq!(rule["status"], "unstated", "{rule:#}");
    }
    assert_eq!(files(root), before);
}

#[test]
fn a_model_that_contradicts_a_scenario_is_the_first_thing_to_fix() {
    let project = project(&MODEL.replace("+ 24", "+ 0"), RULES);
    let Some(report) = proved(project.path(), &["--check"], 12) else {
        return;
    };
    let found = &report["specs"][0]["mismatches"];
    assert_eq!(found.as_array().map(Vec::len), Some(1), "{found:#}");
    assert_eq!(found[0]["scenario"], "One minute more than free");
    assert_eq!(found[0]["expected"], json!({"fee": 1}));
    assert_eq!(found[0]["actual"], json!({"fee": 0}));
}

#[test]
fn a_rule_without_a_tested_input_is_not_called_true() {
    let rules = RULES.replace(
        "(input : SpecInput) :\n    (evaluate input).fee ≤ 20",
        "(input : SpecInput) (h : input.minutes = 1234 * 1000 + 567) :\n    (evaluate input).fee ≤ 20",
    );
    let project = project(MODEL, &rules);
    let Some(report) = proved(project.path(), &["--check"], 11) else {
        return;
    };
    let rule = &report["specs"][0]["rules"][1];
    assert_eq!(rule["status"], "unproved", "{rule:#}");
    let search = rule["search"].as_str().expect("search");
    assert!(
        search.contains("meets the conditions") && search.contains("not evidence"),
        "{search}"
    );
}

#[test]
fn proofs_that_are_there_stay_as_they_are() {
    // The first proof fails and the second holds a `sorry` in a longer proof.
    let rules = RULES.replacen("sorry -- to do", "omega", 1).replacen(
        "  sorry",
        "  have h : 1 = 1 := by sorry\n  exact h.elim",
        1,
    );
    let project = project(MODEL, &rules);
    let root = project.path();
    let before = files(root);
    let Some(report) = proved(root, &[], 11) else {
        return;
    };
    assert_eq!(files(root), before);
    let rules = &report["specs"][0]["rules"];
    assert_eq!(rules[0]["status"], "unproved", "{rules:#}");
    assert!(rules[0]["proof"].is_string(), "a suggestion: {rules:#}");
    assert_eq!(rules[1]["status"], "false", "{rules:#}");
}

#[test]
fn a_model_that_does_not_finish_ends_in_an_answer() {
    let model = "def count : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + count n

def evaluate (input : SpecInput) : SpecOutput :=
  { fee := if input.minutes ≤ 10 then 0
      else if input.minutes ≤ 125 then (input.minutes + 24) / 25
      else count (input.minutes * 1000000000) }";
    let project = project(model, &RULES.replace("≤ 20", "≤ 20000000000000000"));
    let Some(report) = proved(project.path(), &["--check"], 11) else {
        return;
    };
    let rules = report["specs"][0]["rules"].as_array().expect("rules");
    assert_eq!(rules.len(), 2, "{report:#}");
    assert_eq!(report["specs"][0]["problems"], json!([]), "{report:#}");
}

#[test]
fn a_rule_that_does_not_finish_hides_no_input_of_another() {
    let rules = RULES.replace(
        "(h : input.minutes ≤ 10)",
        "(h : (List.replicate (input.minutes * 1000000000) 0).length ≤ 10)",
    );
    let project = project(MODEL, &rules);
    let Some(report) = proved(project.path(), &["--check"], 11) else {
        return;
    };
    let rule = &report["specs"][0]["rules"][1];
    assert_eq!(rule["status"], "false", "{report:#}");
    assert_eq!(rule["counterexample"]["input"], json!({"minutes": 501}));
}

#[test]
fn code_that_verify_refuses_does_not_run() {
    let evil = "#eval show IO Unit from IO.FS.writeFile \"ran\" \"\"";
    for (text, word) in [
        (evil, "#eval"),
        ("axiom free : 1 = 2", "axiom"),
        ("macro \"sorry'\" : tactic => `(tactic| rfl)", "macro"),
        ("theorem fast : 1 = 1 := by native_decide", "native_decide"),
        ("initialize IO.FS.writeFile \"ran\" \"\"", "initialize"),
    ] {
        let project = project(MODEL, &format!("{text}\n\n{RULES}"));
        let root = project.path();
        let before = files(root);
        let Some(report) = proved(root, &[], 11) else {
            return;
        };
        assert_eq!(report["result"], "error", "{word}");
        assert_eq!(report["diagnostics"][0]["code"], "BP201", "{report:#}");
        let message = report["diagnostics"][0]["message"].as_str().expect("text");
        assert!(
            message.contains(word) && message.contains(SPEC),
            "{message}"
        );
        assert_eq!(files(root), before, "{word}");
    }
}

#[test]
fn a_linked_file_is_not_replaced() {
    let project = project(MODEL, RULES);
    let root = project.path();
    let elsewhere = tempfile::tempdir().expect("elsewhere");
    let target = elsewhere.path().join("Parking.lean");
    fs::rename(root.join(SPEC), &target).expect("move");
    std::os::unix::fs::symlink(&target, root.join(SPEC)).expect("link");
    let before = fs::read(&target).expect("target");
    let Some(output) = prove(root, &[]) else {
        return;
    };
    assert!(!output.status.success());
    assert_eq!(fs::read(&target).expect("target"), before, "{output:?}");
    assert!(root.join(SPEC).is_symlink());
}

#[test]
fn wrong_arguments_and_projects_say_what_is_wrong() {
    let project = project(MODEL, RULES);
    let root = project.path();
    let Some(output) = prove(root, &["--spec", "Nothing"]) else {
        return;
    };
    let text = String::from_utf8_lossy(&output.stderr).into_owned();
    assert_eq!(output.status.code(), Some(2), "{text}");
    assert!(
        text.contains("no spec matches --spec \"Nothing\""),
        "{text}"
    );

    write(
        &root.join("specs/parking.feature.md"),
        &FEATURE.replace("fee is 5", "fee is 6"),
    );
    let report = proved(root, &[], 10).expect("Lean was there");
    assert_eq!(report["diagnostics"][0]["code"], "BP102", "{report:#}");
}
