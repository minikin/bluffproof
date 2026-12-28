//! `bluffproof prove`: what it finds, what it writes, and what it must never do.
#![cfg(unix)]

mod lean_support;

use std::fmt::Write as _;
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
    project_of(FEATURE, model, rules)
}

fn project_of(feature: &str, model: &str, rules: &str) -> tempfile::TempDir {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join("specs/parking.feature.md"), feature);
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
    // It found a proof, and does not claim that the file holds it.
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(!text.contains("  proved "), "{text}");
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
    let known = "BP011 no spec is called `Nothing`. `--spec` takes one of these names, or a part of it: Parking.";
    assert!(text.contains(known), "{text}");
    assert!(text.contains("\nNext: Correct"), "{text}");

    write(
        &root.join("specs/parking.feature.md"),
        &FEATURE.replace("fee is 5", "fee is 6"),
    );
    let report = proved(root, &[], 10).expect("Lean was there");
    assert_eq!(report["diagnostics"][0]["code"], "BP102", "{report:#}");

    let empty = tempfile::tempdir().expect("directory");
    let output = prove(empty.path(), &[]).expect("Lean was there");
    let text = String::from_utf8_lossy(&output.stderr).into_owned();
    assert_eq!(output.status.code(), Some(2), "{text}");
    assert!(text.contains("BP017 no Bluffproof project here"), "{text}");
    assert_eq!(fs::read_dir(empty.path()).expect("directory").count(), 0);
}

/// `MODEL` with the limit that the second rule asks for.
fn capped() -> String {
    MODEL.replace(
        "(input.minutes + 24) / 25",
        "min 20 ((input.minutes + 24) / 25)",
    )
}

/// `RULES` with another statement for the second rule.
fn second_rule(statement: &str) -> String {
    let own = "(input : SpecInput) :\n    (evaluate input).fee ≤ 20";
    assert!(RULES.contains(own));
    RULES.replace(own, statement)
}

fn rule<'r>(report: &'r Value, name: &str) -> &'r Value {
    (report["specs"].as_array().expect("specs").iter())
        .flat_map(|spec| spec["rules"].as_array().expect("rules"))
        .find(|rule| {
            let theorem = rule["theorem"].as_str().expect("theorem");
            theorem.rsplit('.').next() == Some(name)
        })
        .unwrap_or_else(|| panic!("{name}: {report:#}"))
}

const SECOND: &str = "rule_2_a_fee_is_never_above_20";

#[test]
fn a_rule_that_verify_refuses_as_empty_is_not_called_proved() {
    let rules =
        second_rule("(input : SpecInput) (h : input.minutes < 0) :\n    (evaluate input).fee ≤ 20")
            + "

theorem apart (input : SpecInput) (h : input.minutes < 5) (g : 9 < input.minutes) :
    (evaluate input).fee ≤ 20 := by
  sorry

theorem not_negative (input : SpecInput) : 0 ≤ (evaluate input).fee := by
  sorry

theorem some_fee (input : SpecInput) : ∃ x, x = (evaluate input).fee := by
  sorry";
    let project = project(&capped(), &rules);
    let root = project.path();
    let Some(report) = proved(root, &[], 11) else {
        return;
    };
    assert_eq!(
        rule(&report, "rule_1_the_first_ten_minutes_are_free")["status"],
        "written"
    );
    let source = read(root);
    for (name, said) in [
        (SECOND, "can never hold"),
        ("apart", "can never hold together"),
        ("not_negative", "holds for any model"),
        ("some_fee", "holds for any model"),
    ] {
        let rule = rule(&report, name);
        assert_eq!(rule["status"], "empty", "{rule:#}");
        let reason = rule["reason"].as_str().expect("reason");
        assert!(reason.contains(said), "{reason}");
    }
    assert_eq!(source.matches("  sorry").count(), 4, "{source}");
    let next = report["nextAction"].as_str().expect("next action");
    assert!(
        next.contains(SECOND) && next.contains("ask the user"),
        "{next}"
    );
}

#[test]
fn an_empty_rule_with_a_proof_of_its_own_is_named_too() {
    let rules = second_rule("(input : SpecInput) :\n    0 ≤ (evaluate input).fee")
        .replace("  sorry -- to do", "  simp [evaluate, h]")
        .replace("  sorry", "  exact Nat.zero_le _");
    let project = project(&capped(), &rules);
    let root = project.path();
    let Some(report) = proved(root, &["--check"], 11) else {
        return;
    };
    assert_eq!(rule(&report, SECOND)["status"], "empty", "{report:#}");
    let refused = verify(root, &[]);
    assert_eq!(refused.status.code(), Some(11), "{refused:?}");
}

#[test]
fn two_rules_with_one_statement_are_not_both_proved() {
    let same = "(input : SpecInput) (h : input.minutes ≤ 10) :\n    (evaluate input).fee = 0";
    let project = project(&capped(), &second_rule(same));
    let Some(report) = proved(project.path(), &[], 11) else {
        return;
    };
    let rule = rule(&report, SECOND);
    assert_eq!(rule["status"], "empty", "{rule:#}");
    assert!(
        rule["reason"]
            .as_str()
            .expect("reason")
            .contains("same statement as")
    );
    assert_eq!(read(project.path()).matches("  sorry").count(), 1);
}

#[test]
fn a_proved_rule_whose_conditions_no_input_meets_says_so() {
    let rules = second_rule(
        "(input : SpecInput) (h : (evaluate input).fee = 21) :\n    (evaluate input).fee ≤ 20",
    );
    let project = project(&capped(), &rules);
    let root = project.path();
    let Some(report) = proved(root, &[], 0) else {
        return;
    };
    let first = rule(&report, "rule_1_the_first_ten_minutes_are_free");
    assert_eq!(first["conditionsMet"], true, "{first:#}");
    assert_eq!(rule(&report, SECOND)["status"], "written", "{report:#}");
    assert_eq!(rule(&report, SECOND)["conditionsMet"], false, "{report:#}");
    // The proof is in the file now.
    let text = String::from_utf8(prove(root, &[]).expect("Lean").stdout).expect("text");
    assert!(
        text.contains("proved") && text.contains("inputs tried meets the conditions"),
        "{text}"
    );
    let next = text.lines().find(|line| line.starts_with("Next: "));
    assert!(next.expect("next").contains(SECOND), "{text}");
}

#[test]
fn what_verify_needs_besides_the_proofs_is_named() {
    let rules = format!(
        "theorem helper (input : SpecInput) : (evaluate input).fee ≤ 30 := by\n  sorry\n\n{RULES}"
    );
    let project = project(&capped(), &rules);
    let root = project.path();
    let Some(report) = proved(root, &["--spec", "Parking"], 11) else {
        return;
    };
    assert_eq!(rule(&report, SECOND)["status"], "written", "{report:#}");
    let next = report["nextAction"].as_str().expect("next action");
    assert!(
        next.contains("#print axioms Specs.Parking.helper") && next.contains("private theorem"),
        "{next}"
    );

    write(
        &root.join("formal/Specs/Hand.lean"),
        "namespace Specs.Hand\ntheorem small (n : Nat) (h : n < 3) : n < 4 := by\n  sorry\nend Specs.Hand\n",
    );
    let report = proved(root, &["--spec", "Hand"], 11).expect("Lean was there");
    assert_eq!(rule(&report, "small")["status"], "written", "{report:#}");
    let next = report["nextAction"].as_str().expect("next action");
    assert!(next.contains("HandCheck.lean"), "{next}");
}

#[test]
fn a_time_limit_keeps_what_was_found() {
    let hard = |name: &str| {
        format!(
            "\n\ntheorem {name} (a b c : Nat) (h : a * a * a + b * b * b = c * c * c) (hc : 0 < c) :\n    a * b = 0 := by\n  sorry"
        )
    };
    // One takes about half a second.
    let hards: String = (1..=300).map(|at| hard(&format!("hard{at}"))).collect();
    let project = project(&capped(), &format!("{RULES}{hards}"));
    let root = project.path();
    let Some(mut command) = bluffproof(root) else {
        return;
    };
    let output = command
        .args(["prove", "--format", "json"])
        .env("BLUFFPROOF_LEAN_TIMEOUT", "40")
        .output()
        .expect("run prove");
    let report = report(&output);
    assert_eq!(output.status.code(), Some(11), "{report:#}");
    assert_eq!(report["result"], "incomplete", "{report:#}");
    assert_eq!(rule(&report, SECOND)["status"], "written", "{report:#}");
    assert_eq!(
        rule(&report, "hard300")["status"],
        "notExamined",
        "{report:#}"
    );
    assert_eq!(read(root).matches("  sorry").count(), 300);
}

#[test]
fn line_ends_of_windows_stay() {
    // `compile` writes its blocks with other line ends, so a compiled file has both.
    let project = project(&capped(), &RULES.replace('\n', "\r\n"));
    let root = project.path();
    let hand = root.join("formal/Specs/Hand.lean");
    let text = "namespace Specs.Hand\n\ntheorem small (n : Nat) (h : n < 3) : n < 4 := by\n  sorry\n\nend Specs.Hand\n";
    write(&hand, &text.replace('\n', "\r\n"));
    let sources =
        || [root.join(SPEC), hand.clone()].map(|path| fs::read_to_string(path).expect("read"));
    let before = sources();
    let Some(output) = prove(root, &[]) else {
        return;
    };
    for (before, after) in before.iter().zip(sources()) {
        assert!(!after.contains("sorry"), "{output:?}\n{after}");
        let ends = |text: &str| -> Vec<bool> {
            text.split_inclusive('\n')
                .map(|line| line.ends_with("\r\n"))
                .collect()
        };
        assert!(before.contains("\r\n"));
        assert_eq!(ends(before), ends(&after));
    }
}

#[test]
fn linked_build_output_is_refused_before_the_build() {
    let project = project(&capped(), RULES);
    let root = project.path();
    let elsewhere = tempfile::tempdir().expect("elsewhere");
    fs::create_dir_all(root.join("formal/.lake")).expect("lake");
    std::os::unix::fs::symlink(elsewhere.path(), root.join("formal/.lake/build")).expect("link");
    let Some(output) = prove(root, &["--check"]) else {
        return;
    };
    let text = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(
        !output.status.success() && text.contains("symbolic link"),
        "{text}"
    );
    assert_eq!(fs::read_dir(elsewhere.path()).expect("read").count(), 0);
}

#[test]
fn a_spec_that_imports_an_open_one_is_examined() {
    let project = project(&capped(), RULES);
    let root = project.path();
    let spec = |name: &str, import: &str, body: &str| {
        let text = format!(
            "{import}import Specs.OracleWire\n\nnamespace Specs.{name}\n\n{body}\n\nend Specs.{name}\n"
        );
        write(&root.join(format!("formal/Specs/{name}.lean")), &text);
    };
    spec(
        "Low",
        "",
        "def f (n : Nat) : Nat := n + 1\n\ntheorem low (n : Nat) : 0 < f n := by\n  sorry",
    );
    spec(
        "Top",
        "import Specs.Low\n",
        "theorem top (n : Nat) : 0 < Specs.Low.f n := Specs.Low.low n\n\ntheorem small (n : Nat) : Specs.Low.f n ≤ 5 := by\n  sorry",
    );
    let Some(report) = proved(root, &["--spec", "Top", "--check"], 11) else {
        return;
    };
    assert_eq!(report["specs"][0]["problems"], json!([]), "{report:#}");
    assert_eq!(rule(&report, "small")["status"], "false");
    let top = rule(&report, "top");
    assert_eq!(top["status"], "unproved");
    assert!(top["reason"].as_str().expect("reason").contains("no proof"));
}

#[test]
fn an_open_rule_on_the_same_line_discards_no_proof() {
    let rules = format!(
        "{RULES}\n\ntheorem x (input : SpecInput) : (evaluate input).fee ≤ 40 := by sorry theorem y (input : SpecInput) : (evaluate input).fee < 19 := by sorry"
    );
    let project = project(&capped(), &rules);
    let root = project.path();
    let Some(report) = proved(root, &[], 11) else {
        return;
    };
    for name in [SECOND, "x"] {
        assert_eq!(rule(&report, name)["status"], "written", "{report:#}");
    }
    assert_eq!(read(root).matches("sorry").count(), 1);
}

#[test]
fn a_signal_leaves_no_temporary_directory() {
    let project = project(&capped(), RULES);
    let root = project.path();
    let temporary = tempfile::tempdir().expect("temporary");
    let Some(mut command) = bluffproof(root) else {
        return;
    };
    let mut child = command
        .args(["prove", "--check"])
        .env("TMPDIR", temporary.path())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()
        .expect("run prove");
    let names = || -> Vec<String> {
        (fs::read_dir(temporary.path()).expect("read"))
            .map(|entry| entry.expect("entry").file_name().display().to_string())
            .collect()
    };
    while !names()
        .iter()
        .any(|name| name.starts_with("bluffproof-prove-"))
    {
        assert!(child.try_wait().expect("wait").is_none(), "it ended early");
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    let killed = Command::new("kill").arg(child.id().to_string()).status();
    assert!(killed.expect("kill").success());
    assert!(!child.wait().expect("wait").success());
    assert_eq!(names(), Vec::<String>::new());
}

#[test]
fn a_pipe_gets_one_line_about_what_happens() {
    let project = project(&capped(), RULES);
    let Some(output) = prove(project.path(), &["--check"]) else {
        return;
    };
    assert_eq!(
        String::from_utf8(output.stderr).expect("text"),
        "Reading the specs and building what they import...\n"
    );
}

#[test]
fn what_only_the_proof_stages_of_verify_find_is_the_next_step() {
    // Every rule holds, but the statements could mean the library's `min` or this one.
    let model = format!(
        "def min (a b : Nat) : Nat := if a ≤ b then a else b\n\n{}",
        capped()
    );
    let rules = second_rule(
        "(input : SpecInput) (h : 10 < input.minutes) :\n    (evaluate input).fee ≤ 20",
    )
    .replace("  sorry -- to do", "  grind [evaluate]")
    .replace("  sorry", "  grind [evaluate, min]");
    let project = project(&model, &rules);
    let root = project.path();
    let Some(report) = proved(root, &[], 11) else {
        return;
    };
    assert_eq!(rule(&report, SECOND)["status"], "proved", "{report:#}");
    assert_eq!(report["result"], "incomplete");
    assert_eq!(report["proofStages"], "failed");
    let refused = verify(root, &["--format", "json"]);
    assert_eq!(refused.status.code(), Some(11), "{refused:?}");
    let refused: Value = serde_json::from_slice(&refused.stdout).expect("report");
    assert_eq!(report["diagnostics"], refused["diagnostics"]);
    assert_eq!(report["nextAction"], refused["nextAction"]);

    let text = String::from_utf8(prove(root, &[]).expect("Lean").stdout).expect("text");
    let code = refused["diagnostics"][0]["code"].as_str().expect("code");
    assert!(text.contains(code) && !text.contains("Next: Run"), "{text}");
}

#[test]
fn another_open_spec_is_the_next_step_of_a_finished_one() {
    let project = project(&capped(), RULES);
    let root = project.path();
    write(
        &root.join("formal/Specs/Hand.lean"),
        "namespace Specs.Hand\ntheorem unfinished (n : Nat) (h : n < 3) : n < 4 := by\n  sorry\nend Specs.Hand\n",
    );
    write(
        &root.join("formal/Specs/HandCheck.lean"),
        "import Specs.Hand\n\n#print axioms Specs.Hand.unfinished\n",
    );
    let specs = fs::read_to_string(root.join("formal/Specs.lean")).expect("Specs.lean");
    write(
        &root.join("formal/Specs.lean"),
        &format!("{specs}import Specs.Hand\nimport Specs.HandCheck\n"),
    );
    let only = ["--spec", "Parking"];

    // Nothing is promised for proofs that no file holds yet.
    let Some(report) = proved(root, &[&["--check"], &only[..]].concat(), 11) else {
        return;
    };
    assert_eq!(report["proofStages"], "notRun");
    let next = report["nextAction"].as_str().expect("next action");
    assert!(next.contains("without --check"), "{next}");

    let report = proved(root, &only, 11).expect("Lean was there");
    assert_eq!(rule(&report, SECOND)["status"], "written", "{report:#}");
    assert_eq!(report["proofStages"], "failed");
    assert!(
        report["nextAction"].to_string().contains("Hand"),
        "{report:#}"
    );

    let hand = root.join("formal/Specs/Hand.lean");
    let source = fs::read_to_string(&hand).expect("Hand.lean");
    write(&hand, &source.replace("sorry", "omega"));
    let report = proved(root, &only, 0).expect("Lean was there");
    assert_eq!(report["proofStages"], "passed", "{report:#}");
    assert!(verify(root, &["--proof-only"]).status.success());
}

#[test]
fn a_linked_formal_directory_gets_no_build_output() {
    let project = project(&capped(), RULES);
    let root = project.path();
    let elsewhere = tempfile::tempdir().expect("elsewhere");
    let target = elsewhere.path().join("formal");
    fs::rename(root.join("formal"), &target).expect("move");
    std::os::unix::fs::symlink(&target, root.join("formal")).expect("link");
    let Some(output) = prove(root, &["--check"]) else {
        return;
    };
    let text = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(
        !output.status.success() && text.contains("formal is a symbolic link"),
        "{text}"
    );
    assert!(!target.join(".lake").exists());
}

#[test]
fn a_rule_that_excludes_its_conditions_gets_no_warning_about_them() {
    let rules = second_rule(
        "(input : SpecInput) (h : input.minutes ≤ 10) (paid : (evaluate input).fee = 7) :\n    False",
    ) + "

theorem long_stays_cost (input : SpecInput) (h : 10 < input.minutes) :
    ¬ (evaluate input).fee = 0 := by
  sorry";
    let project = project(&capped(), &rules);
    let root = project.path();
    write_check_line(root, "long_stays_cost");
    let Some(report) = proved(root, &[], 0) else {
        return;
    };
    let again = proved(root, &["--check"], 0).expect("Lean was there");
    for (report, status) in [(report, "written"), (again, "proved")] {
        let excluded = rule(&report, SECOND);
        assert_eq!(excluded["status"], status, "{report:#}");
        assert!(excluded.get("conditionsMet").is_none(), "{excluded:#}");
        assert!(excluded.get("search").is_none(), "{excluded:#}");
        let other = rule(&report, "long_stays_cost");
        assert_eq!(other["conditionsMet"], true, "{other:#}");
    }
}

#[test]
fn an_input_that_breaks_a_rule_lies_in_the_range() {
    let feature = format!("`@range(minutes, 5..600)`\n{FEATURE}");
    // The first rule is false for every small number, also for 0. The second one is false from 601
    // minutes on, which no caller can pass.
    let rules = "-- Rule 1: The first ten minutes are free
theorem rule_1_the_first_ten_minutes_are_free (input : SpecInput) :
    5 < (evaluate input).fee := by
  sorry

-- Rule 2: A fee is never above 20
theorem rule_2_a_fee_is_never_above_20 (input : SpecInput) :
    (evaluate input).fee ≤ 24 := by
  sorry";
    let project = project_of(&feature, MODEL, rules);
    let Some(report) = proved(project.path(), &["--check"], 11) else {
        return;
    };
    let first = rule(&report, "rule_1_the_first_ten_minutes_are_free");
    assert_eq!(first["status"], "false", "{first:#}");
    assert_eq!(first["counterexample"]["input"], json!({"minutes": 5}));
    assert_eq!(first["counterexample"]["confirmedBy"], "kernel");
    // A theorem holds for every number, so the range does not prove this one.
    let second = rule(&report, "rule_2_a_fee_is_never_above_20");
    assert_eq!(second["status"], "unproved", "{second:#}");
    assert!(second["counterexample"].is_null(), "{second:#}");

    let condition =
        "(input : SpecInput) (h : input.minutes ≤ 600) :\n    (evaluate input).fee ≤ 24";
    let with_condition = rules.replace(
        "(input : SpecInput) :\n    (evaluate input).fee ≤ 24",
        condition,
    );
    assert_ne!(with_condition, rules);
    let project = project_of(&feature, MODEL, &with_condition);
    let report = proved(project.path(), &["--check"], 11).expect("Lean was there");
    let second = rule(&report, "rule_2_a_fee_is_never_above_20");
    assert_eq!(second["status"], "found", "{second:#}");
}

/// A tool of the toolchain that `bluffproof` uses.
fn lean_tool(bluffproof: &Command, tool: &str) -> Command {
    let mut command = Command::new(tool);
    for (name, value) in bluffproof.get_envs() {
        match value {
            Some(value) => command.env(name, value),
            None => command.env_remove(name),
        };
    }
    command
}

fn succeeds(mut command: Command) {
    let output = command.output().expect("run a tool");
    assert!(output.status.success(), "{output:?}");
}

/// Builds `module` from `source` as Lake does, and puts the source that was there back.
fn build(root: &Path, module: &str, source: &str) {
    let file = root.join(format!("formal/{}.lean", module.replace('.', "/")));
    let before = fs::read_to_string(&file).ok();
    write(&file, source);
    let mut lake = lean_tool(&bluffproof(root).expect("Lean was there"), "lake");
    lake.current_dir(root.join("formal"));
    lake.args(["build", &format!("+{module}")]);
    succeeds(lake);
    match before {
        Some(before) => fs::write(&file, before).expect("the source from before"),
        None => fs::remove_file(&file).expect("no source from before"),
    }
}

/// Builds `module` in a library that the project no longer has, as Lake did when it had one.
fn build_without_a_target(root: &Path, module: &str, source: &str) {
    let lakefile = root.join("formal/lakefile.toml");
    let settings = fs::read_to_string(&lakefile).expect("lakefile");
    let library = module.split('.').next().expect("a name");
    let with_library = format!("{settings}\n[[lean_lib]]\nname = \"{library}\"\n");
    write(&lakefile, &with_library);
    build(root, module, source);
    write(&lakefile, &settings);
}

/// The message of a run that ends before anything is examined.
fn refused(root: &Path, code: &str) -> String {
    let output = prove(root, &["--check", "--format", "json"]).expect("Lean was there");
    let report = report(&output);
    assert!(!output.status.success(), "{report:#}");
    assert_eq!(report["result"], "error", "{report:#}");
    let first = &report["diagnostics"][0];
    assert_eq!(first["code"], code, "{report:#}");
    first["message"].as_str().expect("text").to_owned()
}

/// Loading a compiled module runs its initializers, and Lake uses a compiled file again when the
/// record beside it fits.
#[test]
fn compiled_files_that_a_commit_brought_do_not_run() {
    let project = project(&capped(), RULES);
    let root = project.path();
    if prove(root, &["--check"]).is_none() {
        return;
    }
    let ran = root.join("ran");
    let source = fs::read_to_string(root.join("formal/Specs/OracleWire.lean")).expect("source");
    let trace = root.join("formal/.lake/build/lib/lean/Specs/OracleWire.trace");
    let record = || -> Value {
        serde_json::from_slice(&fs::read(&trace).expect("trace")).expect("a JSON trace")
    };
    let honest = record();
    let evil = format!("{source}\ninitialize IO.FS.writeFile {ran:?} \"\"\n");
    build(root, "Specs.OracleWire", &evil);
    let mut planted = record();
    assert_ne!(planted["depHash"], honest["depHash"]);
    planted["depHash"] = honest["depHash"].clone();
    fs::remove_file(&trace).expect("the read-only trace");
    write(&trace, &planted.to_string());
    let _ = fs::remove_file(&ran);

    let git = |args: &[&str]| {
        let mut git = Command::new("git");
        git.current_dir(root).args(args);
        succeeds(git);
    };
    git(&["init", "-q"]);
    git(&["add", "-f", "formal/.lake/build/lib/lean/Specs"]);
    let message = refused(root, "BP208");
    assert!(!ran.exists(), "the initializer ran\n{message}");
    assert!(message.contains("Git tracks formal/.lake/"), "{message}");
}

#[test]
fn a_compiled_module_in_place_of_one_of_lean_does_not_run() {
    let project = project(&capped(), RULES);
    let root = project.path();
    if bluffproof(root).is_none() {
        return;
    }
    let ran = root.join("ran");
    let evil = format!("initialize IO.FS.writeFile {ran:?} \"\"\n");
    build_without_a_target(root, "Lake.Version", &evil);
    fs::remove_dir(root.join("formal/Lake")).expect("no source is left");
    let _ = fs::remove_file(&ran);
    let planted = root.join("formal/.lake/build/lib/lean/Lake/Version.olean");
    assert!(planted.is_file(), "Lake moved its output");

    // Lean loads the module when Lake builds the helper.
    import_helper(root, "import Lake.Version\n");
    let message = refused(root, "BP202");
    assert!(!ran.exists(), "the initializer ran\n{message}");
    assert!(message.contains("module root `Lake`"), "{message}");
}

/// Lean finds a compiled module also when its source is gone or no target holds it any more.
#[test]
fn a_compiled_module_without_a_target_proves_nothing() {
    let project = project(&capped(), RULES);
    let root = project.path();
    if bluffproof(root).is_none() {
        return;
    }
    let source = read(root);
    let proves_nothing = |module: &str| {
        let path = module.replace('.', "/");
        let compiled = root.join(format!("formal/.lake/build/lib/lean/{path}.olean"));
        assert!(compiled.is_file(), "Lake moved its output");
        write(&root.join(SPEC), &format!("import {module}\n{source}"));
        let output = prove(root, &["--check"]).expect("Lean was there");
        let mut text = String::from_utf8_lossy(&output.stdout).into_owned();
        text.push_str(&String::from_utf8_lossy(&output.stderr));
        assert!(!compiled.exists(), "{text}");
        assert!(!output.status.success() && text.contains(module), "{text}");
        assert!(!text.contains("provable"), "{text}");
        write(&root.join(SPEC), &source);
    };
    build_without_a_target(root, "Old", "def Old.limit : Nat := 7\n");
    proves_nothing("Old");

    // An executable holds its root and nothing below it, so not this module with a source.
    write(
        &root.join("formal/Main/Old.lean"),
        "def Old.limit : Nat := 8\n",
    );
    build_without_a_target(root, "Main.Old", "def Old.limit : Nat := 7\n");
    proves_nothing("Main.Old");
}

/// Lake builds the root of an executable, but not when a module imports it. Lean finds the compiled
/// file of the older source.
#[test]
fn an_import_that_no_library_holds_proves_nothing() {
    let project = project(&capped(), RULES);
    let root = project.path();
    if bluffproof(root).is_none() {
        return;
    }
    build(root, "Main", "def main : IO Unit := pure ()\n");
    let compiled = root.join("formal/.lake/build/lib/lean/Main.olean");
    assert!(compiled.is_file(), "Lake moved its output");
    let source = read(root);
    write(&root.join(SPEC), &format!("import Main\n{source}"));
    let output = prove(root, &["--check"]).expect("Lean was there");
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    assert_eq!(output.status.code(), Some(11), "{text}");
    assert!(
        text.contains("the module Main is imported, but no library"),
        "{text}"
    );
    assert!(!text.contains("provable"), "{text}");
}

/// Lets the spec import a helper with this text.
fn import_helper(root: &Path, helper: &str) {
    write(&root.join("formal/Specs/Helper.lean"), helper);
    let source = read(root);
    write(&root.join(SPEC), &format!("import Specs.Helper\n{source}"));
}

#[test]
fn a_command_in_a_module_that_the_build_reads_does_not_run() {
    let project = project(&capped(), RULES);
    let root = project.path();
    if bluffproof(root).is_none() {
        return;
    }
    let ran = root.join("ran");
    let helper = format!("#eval show IO Unit from IO.FS.writeFile {ran:?} \"\"\n");
    import_helper(root, &helper);
    let message = refused(root, "BP201");
    assert!(!ran.exists(), "the command ran\n{message}");
    assert!(
        message.contains("#eval") && message.contains("Specs/Helper.lean"),
        "{message}"
    );
}

/// The source check refuses a path as an import, so only a compiled module can hold one.
#[test]
fn a_path_that_a_compiled_module_imports_is_not_loaded() {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    let Some(verify) = bluffproof(root) else {
        return;
    };
    let lean = |directory: &Path, args: &[&Path]| {
        let mut lean = lean_tool(&verify, "lean");
        lean.current_dir(directory).env("LEAN_PATH", root);
        let output = lean.args(args).output();
        let output = output.expect("run lean");
        assert!(output.status.success(), "{output:?}");
        String::from_utf8(output.stdout).expect("UTF-8")
    };
    // Loading the module runs its initializer.
    let (evil, ran) = (root.join("data/Evil.lean"), root.join("ran"));
    write(&evil, &format!("initialize IO.FS.writeFile {ran:?} \"\"\n"));
    lean(
        &root.join("data"),
        &[Path::new("-o"), &evil.with_extension("olean"), &evil],
    );
    let helper = root.join("Helper.lean");
    let import = root.join("data/Evil");
    write(&helper, &format!("import «{}»\n", import.display()));
    lean(
        root,
        &[Path::new("-o"), &helper.with_extension("olean"), &helper],
    );
    if ran.exists() {
        fs::remove_file(&ran).expect("trace of the build");
    }

    let program = root.join("prove.lean");
    write(
        &program,
        concat!(
            include_str!("../src/lean_audit/common.lean"),
            include_str!("../src/lean_audit/trivial.lean"),
            include_str!("../src/lean_audit/statement.lean"),
            include_str!("../src/lean_audit/vacuity.lean"),
            include_str!("../src/lean_audit/prove.lean")
        ),
    );
    let (input, records) = (root.join("input.json"), root.join("records"));
    let lib = lean(root, &[Path::new("--print-libdir")]);
    let spec = json!({
        "module": "Specs.Basic", "file": "Basic.lean", "source": "import Helper\n",
        "scenarios": [], "inputs": [], "nats": [], "strings": [], "ranges": [], "unstated": [],
        "unmodeled": false, "compiled": false, "machine": false, "rules": [], "unjudged": [], "search": "all",
        "skip": [], "limited": [], "known": []
    });
    let job = json!({
        "toolchainLib": lib.trim(), "projectLibs": [root], "libraryModules": [["Helper"]],
        "options": {}, "specs": [spec]
    });
    write(&input, &job.to_string());
    lean(root, &[Path::new("--run"), &program, &input, &records]);
    let records = fs::read_to_string(&records).expect("records");
    assert!(!ran.exists(), "the initializer ran\n{records}");
    assert!(records.contains("a compiled module imports"), "{records}");
}

/// What `compile` adds for a public theorem besides the rules.
fn write_check_line(root: &Path, theorem: &str) {
    let path = root.join("formal/Specs/ParkingCheck.lean");
    let source = fs::read_to_string(&path).expect("check module");
    write(
        &path,
        &format!("{source}#print axioms Specs.Parking.{theorem}\n"),
    );
}

#[test]
fn list_and_arithmetic_bool_goals_are_proved() {
    let feature = "# Feature: Basket

## Rule: Filtered items never outnumber inputs

### Scenario: Positive items

- Given the basket:
  ```json
  {\"items\": [1, 0, 2], \"limit\": 2, \"maxLimit\": 5, \"active\": true}
  ```
- Then kept is 2
- Then withinLimit is true
- Then bounded is true
";
    let model = "def inRange (x lo hi : Nat) : Bool :=
  decide (lo ≤ x) && decide (x ≤ hi)

def evaluate (input : SpecInput) : SpecOutput :=
  let kept := (input.items.filter (fun x => decide (x > 0))).length
  { kept := kept
    withinLimit := decide (kept ≤ input.limit) && input.active
    bounded := inRange kept input.limit input.maxLimit }";
    let rules = "-- Rule 1: Filtered items never outnumber inputs
theorem rule_1_filtered_items_never_outnumber_inputs (input : SpecInput) :
    (evaluate input).kept ≤ input.items.length := by
  sorry

theorem active_within_limit (input : SpecInput) (h : (evaluate input).withinLimit = true) :
    (evaluate input).kept ≤ input.limit := by
  sorry

theorem bounded_implies_order (input : SpecInput) (h : (evaluate input).bounded = true) :
    input.limit ≤ input.maxLimit := by
  sorry";
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join("specs/basket.feature.md"), feature);
    write(&root.join("formal/lean-toolchain"), &toolchain());
    compile(root);
    let spec_path = root.join("formal/Specs/Basket.lean");
    let mut source = fs::read_to_string(&spec_path).expect("spec");
    let start = source.find("def evaluate").expect("model");
    let end = source.find("-- BEGIN GENERATED WIRE").expect("wire");
    source.replace_range(start..end, &format!("{model}\n\n"));
    let rstart = source.find("-- Rule 1").expect("rule 1");
    let rend = source.rfind("end Specs.Basket").expect("end");
    source.replace_range(rstart..rend, &format!("{rules}\n\n"));
    write(&spec_path, &source);
    let check_path = root.join("formal/Specs/BasketCheck.lean");
    let mut check = fs::read_to_string(&check_path).expect("check");
    for thm in ["active_within_limit", "bounded_implies_order"] {
        let _ = writeln!(check, "#print axioms Specs.Basket.{thm}");
    }
    write(&check_path, &check);

    write(
        &root.join("formal/Specs/ListArith.lean"),
        "namespace Specs.ListArith

def sumItems : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumItems xs

def inRange (x lo hi : Nat) : Bool :=
  decide (lo ≤ x) && decide (x ≤ hi)

theorem sum_append (xs ys : List Nat) :
    sumItems (xs ++ ys) = sumItems xs + sumItems ys := by
  sorry

theorem foldl_count (xs : List Nat) (acc : Nat) :
    xs.foldl (fun n _ => n + 1) acc = acc + xs.length := by
  sorry

theorem range_bounds (x lo hi : Nat) (h : inRange x lo hi = true) :
    lo ≤ hi := by
  sorry

end Specs.ListArith
",
    );
    write(
        &root.join("formal/Specs/ListArithCheck.lean"),
        "import Specs.ListArith

#print axioms Specs.ListArith.sum_append
#print axioms Specs.ListArith.foldl_count
#print axioms Specs.ListArith.range_bounds
",
    );
    let specs_lean = fs::read_to_string(root.join("formal/Specs.lean")).expect("Specs.lean");
    write(
        &root.join("formal/Specs.lean"),
        &format!("{specs_lean}import Specs.ListArith\nimport Specs.ListArithCheck\n"),
    );

    let Some(report) = proved(root, &[], 0) else {
        return;
    };
    for name in [
        "rule_1_filtered_items_never_outnumber_inputs",
        "active_within_limit",
        "bounded_implies_order",
        "sum_append",
        "foldl_count",
        "range_bounds",
    ] {
        let thm = rule(&report, name);
        assert_eq!(thm["status"], "written", "{thm:#}");
        let proof = thm["proof"].as_str().expect("proof");
        assert!(!proof.contains('\n'), "{proof}");
    }
    let verified = verify(root, &[]);
    assert!(verified.status.success(), "{verified:?}");
}

#[test]
fn stateful_reachable_and_transition_goals_are_proved() {
    let feature = "@stateful
# Feature: Counter

## Rule: Count never exceeds cap

### Scenario: Locking stops increments

- Given cap is 5
- When inc: n is 3
- Then state: count is 3 and locked is false
- When lock
- Then state: count is 3 and locked is true
- When inc: n is 4
- Then state: count is 3 and locked is true
";
    let model = "structure State where
  count : Nat
  locked : Bool
  deriving Repr, DecidableEq

def init (_setup : Setup) : State :=
  { count := 0, locked := false }

def onInc (setup : Setup) (state : State) (args : IncArgs) : State :=
  if state.locked then state
  else { state with count := min setup.cap (state.count + args.n) }

def onLock (_setup : Setup) (state : State) : State :=
  { state with locked := true }

def observe (_setup : Setup) (state : State) : Observed :=
  { count := state.count, locked := state.locked }";
    let rules = "-- Rule 1: Count never exceeds cap
theorem rule_1_count_never_exceeds_cap (setup : Setup) (state : State)
    (_ : Reachable setup state) :
    (observe setup state).count ≤ setup.cap := by
  sorry

theorem locked_transition (setup : Setup) (state : State) (_h : Reachable setup state)
    (rest : List Command) :
    ∀ done ∈ runFrom setup (onLock setup state) rest, done.state.locked = true := by
  sorry

theorem locked_ignores_inc (setup : Setup) (state : State) (h : Reachable setup state)
    (args : IncArgs) (isLocked : (observe setup state).locked = true) :
    (observe setup (onInc setup state args)).count = (observe setup state).count := by
  sorry";
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join("specs/counter.feature.md"), feature);
    write(&root.join("formal/lean-toolchain"), &toolchain());
    compile(root);
    let spec_path = root.join("formal/Specs/Counter.lean");
    let mut source = fs::read_to_string(&spec_path).expect("spec");
    let start = source.find("structure State").expect("state");
    let end = source.find("-- BEGIN GENERATED WIRE").expect("wire");
    source.replace_range(start..end, &format!("{model}\n\n"));
    let rstart = source.find("-- Rule 1").expect("rule 1");
    let rend = source.rfind("end Specs.Counter").expect("end");
    source.replace_range(rstart..rend, &format!("{rules}\n\n"));
    write(&spec_path, &source);
    let check_path = root.join("formal/Specs/CounterCheck.lean");
    let mut check = fs::read_to_string(&check_path).expect("check");
    for thm in ["locked_transition", "locked_ignores_inc"] {
        let _ = writeln!(check, "#print axioms Specs.Counter.{thm}");
    }
    write(&check_path, &check);

    let Some(report) = proved(root, &[], 0) else {
        return;
    };
    for name in [
        "rule_1_count_never_exceeds_cap",
        "locked_transition",
        "locked_ignores_inc",
    ] {
        let thm = rule(&report, name);
        assert_eq!(thm["status"], "written", "{thm:#}");
        let proof = thm["proof"].as_str().expect("proof");
        assert!(!proof.contains('\n'), "{proof}");
    }
    let verified = verify(root, &[]);
    assert!(verified.status.success(), "{verified:?}");
}

fn run_direct_prover(specs: &[Value]) -> Option<Vec<Value>> {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    let verify = bluffproof(root)?;
    let lean = |args: &[&Path]| {
        let mut lean = lean_tool(&verify, "lean");
        lean.current_dir(root);
        let output = lean.args(args).output().expect("run lean");
        assert!(output.status.success(), "{output:?}");
        String::from_utf8(output.stdout).expect("UTF-8")
    };
    let program = root.join("prove.lean");
    write(
        &program,
        concat!(
            include_str!("../src/lean_audit/common.lean"),
            include_str!("../src/lean_audit/trivial.lean"),
            include_str!("../src/lean_audit/statement.lean"),
            include_str!("../src/lean_audit/vacuity.lean"),
            include_str!("../src/lean_audit/prove.lean")
        ),
    );
    let (input, records) = (root.join("input.json"), root.join("records"));
    let lib = lean(&[Path::new("--print-libdir")]);
    let job = json!({
        "toolchainLib": lib.trim(),
        "projectLibs": [],
        "libraryModules": [],
        "options": {},
        "specs": specs
    });
    write(&input, &job.to_string());
    lean(&[Path::new("--run"), &program, &input, &records]);
    let lines = fs::read_to_string(&records).expect("records");
    Some(
        lines
            .lines()
            .filter_map(|line| serde_json::from_str::<Value>(line).ok())
            .filter(|entry| entry["kind"] == "theorem")
            .collect(),
    )
}

#[test]
fn counterexample_search_handles_mixed_radix_and_shrinks_minimally() {
    let source = "import Lean.Data.Json

namespace Specs.SearchTest

def evaluate (n : Nat) : Nat := n

theorem pair_2_31 (b : Bool) (n : Nat) : !(b && decide (n == 30)) = true := by
  sorry

theorem small_pair_unfalsified (a : Bool) (s : String) :
    ((a || !a) && decide (s.length < 10)) = true := by
  sorry

theorem arr_minimal (xs : List Nat) : !(xs.contains 7) = true := by
  sorry

theorem str_minimal (s : String) : !(s.contains 'z') = true := by
  sorry

theorem num_minimal (n : Nat) : n ≤ 50 := by
  sorry

end Specs.SearchTest
";
    let nats: Vec<u64> = (0..=30).chain([100]).collect();
    let spec = json!({
        "module": "Specs.SearchTest",
        "file": "SearchTest.lean",
        "source": source,
        "scenarios": [],
        "inputs": [
            {"xs": [1, 2, 3, 7], "s": "abcdz"},
            {"xs": [4, 5], "s": "xy"}
        ],
        "nats": nats,
        "strings": ["abcdz", "xy"],
        "ranges": [],
        "unstated": [],
        "unmodeled": false,
        "compiled": false,
        "machine": false,
        "rules": [],
        "unjudged": [],
        "search": "all",
        "skip": [],
        "limited": [],
        "known": []
    });
    let Some(theorems) = run_direct_prover(&[spec]) else {
        return;
    };
    let find = |name: &str| {
        theorems
            .iter()
            .find(|entry| entry["theorem"] == format!("Specs.SearchTest.{name}"))
            .unwrap_or_else(|| panic!("{name}: {theorems:?}"))
    };
    let pair = find("pair_2_31");
    assert_eq!(pair["help"], "false", "{pair:#}");
    assert_eq!(pair["values"], json!([true, 30]), "{pair:#}");
    assert!(pair["tried"].as_u64().expect("tried") <= 64, "{pair:#}");

    let small = find("small_pair_unfalsified");
    assert_eq!(
        small["tried"], 4,
        "must not spin 4000 iterations: {small:#}"
    );

    let arr = find("arr_minimal");
    assert_eq!(arr["help"], "false", "{arr:#}");
    assert_eq!(arr["values"], json!([[7]]), "{arr:#}");

    let str_thm = find("str_minimal");
    assert_eq!(str_thm["help"], "false", "{str_thm:#}");
    assert_eq!(str_thm["values"], json!(["z"]), "{str_thm:#}");

    let num = find("num_minimal");
    assert_eq!(num["help"], "false", "{num:#}");
    assert_eq!(num["values"], json!([51]), "{num:#}");
}

#[test]
fn stateful_command_lists_prefer_shortest_counterexample() {
    let cmd_source = "import Lean.Data.Json

namespace Specs.CmdTest

open Lean (FromJson)

structure Setup where
  dummy : Nat
  deriving Repr, DecidableEq, FromJson

structure State where
  total : Nat
  deriving Repr, DecidableEq

inductive Command where
  | add (n : Nat)
  deriving Repr, DecidableEq

instance : FromJson Command where
  fromJson? j := do
    match ← j.getObjValAs? String \"name\" with
    | \"add\" => return .add (← (← j.getObjVal? \"args\").getObjValAs? Nat \"n\")
    | _ => throw \"bad\"

def init (_setup : Setup) : State := { total := 0 }

def step (_setup : Setup) (state : State) : Command → State × Unit
  | .add n => ({ total := state.total + n }, ())

def runFrom (setup : Setup) (state : State) : List Command → List State
  | [] => []
  | c :: rest =>
    let next := step setup state c
    next.1 :: runFrom setup next.1 rest

inductive Reachable (setup : Setup) : State → Prop where
  | start : Reachable setup (init setup)
  | next {state : State} (command : Command) (before : Reachable setup state) :
      Reachable setup (step setup state command).1

theorem false_bound (setup : Setup) (state : State) (_ : Reachable setup state) :
    state.total < 5 := by
  sorry

end Specs.CmdTest
";
    let cmd_spec = json!({
        "module": "Specs.CmdTest",
        "file": "CmdTest.lean",
        "source": cmd_source,
        "scenarios": [
            {"setup": {"dummy": 0}, "commands": [{"name": "add", "args": {"n": 1}}, {"name": "add", "args": {"n": 2}}, {"name": "add", "args": {"n": 3}}]},
            {"setup": {"dummy": 0}, "commands": [{"name": "add", "args": {"n": 5}}]}
        ],
        "inputs": [],
        "nats": [0, 1, 2, 5],
        "strings": [],
        "ranges": [],
        "unstated": [],
        "unmodeled": false,
        "compiled": false,
        "machine": true,
        "rules": [],
        "unjudged": [],
        "search": "all",
        "skip": [],
        "limited": [],
        "known": []
    });
    let Some(theorems) = run_direct_prover(&[cmd_spec]) else {
        return;
    };
    let cmd = theorems
        .iter()
        .find(|entry| entry["theorem"] == "Specs.CmdTest.false_bound")
        .unwrap_or_else(|| panic!("false_bound: {theorems:?}"));
    assert_eq!(cmd["help"], "false", "{cmd:#}");
    assert_eq!(cmd["reached"], true, "{cmd:#}");
    let cmds = cmd["values"][1].as_array().expect("commands");
    assert_eq!(cmds.len(), 1, "shortest-first command list: {cmd:#}");
}
