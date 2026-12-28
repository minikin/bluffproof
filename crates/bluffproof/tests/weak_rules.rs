//! What `bluffproof verify` says about rules whose theorems leave an answer open, and that nothing
//! about it changes the score or what the checks decide. Skipped when `lake` is unavailable, unless
//! `CI` is set.
#![cfg(unix)]

mod lean_support;
mod report_schema;

use std::fs;
use std::path::Path;

use lean_support::{bluffproof, report, write};
use report_schema::assert_matches_schema;
use serde_json::{Value, json};
use tempfile::TempDir;

const FEATURE: &str = "# Feature: Parking

## Rule: Up to 30 minutes are free

### Scenario: Short stay

* Given minutes is 30 and resident is false
* Then fee is 0

## Rule: A longer stay costs 2 per started hour, at most 20

### Scenario: Just over the free time

* Given minutes is 31 and resident is false
* Then fee is 2

### Scenario: A long stay

* Given minutes is 700 and resident is false
* Then fee is 20

## Rule: Residents pay half

### Scenario: Resident

* Given minutes is 125 and resident is true
* Then fee is 3
";

const MODEL: &str = "def evaluate (input : SpecInput) : SpecOutput :=
  if input.minutes ≤ 30 then { fee := 0 }
  else
    let fee := Nat.min (2 * ((input.minutes + 59) / 60)) 20
    { fee := if input.resident then fee / 2 else fee }";
const FREE: &str = "if minutes <= 30";

const RULE_1: &str = "theorem rule_1_up_to_30_minutes_are_free (input : SpecInput)
    (h : input.minutes ≤ 30) : (evaluate input).fee = 0 := by
  grind [evaluate]";
const RULE_2: &str = "rule_2_a_longer_stay_costs_2_per_started_hour_at_most_20";
/// All that the rule says.
const EXACT: &str = "(input : SpecInput) (h : input.minutes > 30) (hr : input.resident = false) :
    (evaluate input).fee = Nat.min (2 * ((input.minutes + 59) / 60)) 20 := by
  grind [evaluate]";
/// Only the end of the rule.
const AT_MOST: &str = "(input : SpecInput) : (evaluate input).fee ≤ 20 := by
  grind [evaluate]";
const RULE_3: &str = "theorem rule_3_residents_pay_half (input : SpecInput)
    (h : input.resident = true) :
    (evaluate input).fee = (evaluate { input with resident := false }).fee / 2 := by
  grind [evaluate]";

struct Project {
    dir: TempDir,
}

impl Project {
    fn new() -> Option<Self> {
        Self::with(FEATURE)
    }

    fn with(feature: &str) -> Option<Self> {
        let project = Self {
            dir: tempfile::tempdir().expect("project"),
        };
        let root = project.dir.path();
        write(&root.join("specs/01-parking.feature.md"), feature);
        project.compile()?;
        Some(project)
    }

    /// Writes the files that the features in `specs` need.
    fn compile(&self) -> Option<()> {
        let root = self.dir.path();
        write(
            &root.join("formal/lean-toolchain"),
            &lean_support::toolchain(),
        );
        self.config("");
        let output = bluffproof(root)?
            .args(["compile", "--no-agents", "--lang", "python"])
            .output()
            .expect("run compile");
        assert!(output.status.success(), "{output:?}");
        Some(())
    }

    fn config(&self, more: &str) {
        let suite = "[suites.Python]\ncommand = [\"python3\", \"-m\", \"unittest\", \"discover\", \"-s\", \"tests\"]\n";
        write(&self.path(".bluffproof.toml"), &format!("{suite}{more}"));
    }

    fn path(&self, path: &str) -> std::path::PathBuf {
        self.dir.path().join(path)
    }

    /// Writes the model, the second rule and code that is free under the condition `free`.
    fn write(&self, model: &str, rule: &str, free: &str) {
        let module = self.path("formal/Specs/Parking.lean");
        splice(&module, "def evaluate", "-- BEGIN GENERATED WIRE", model);
        let rules = format!(
            "{RULE_1}\n\n-- Rule 2: A longer stay costs 2 per started hour, at most 20\ntheorem {RULE_2} {rule}\n\n-- Rule 3: Residents pay half\n{RULE_3}"
        );
        splice(&module, "theorem rule_1", "end Specs.Parking", &rules);
        self.adapter(&format!(
            "minutes = value[\"minutes\"]\n    {free}:\n        return {{\"fee\": 0}}\n    fee = min(2 * ((minutes + 59) // 60), 20)\n    return {{\"fee\": fee // 2 if value[\"resident\"] else fee}}"
        ));
    }

    /// Writes the body of the Python function `evaluate(value)`.
    fn adapter(&self, body: &str) {
        splice(
            &self.path("tests/test_01_parking_oracle.py"),
            "def evaluate(value)",
            "# BEGIN GENERATED PARITY TESTS",
            &format!("def evaluate(value):\n    {body}\n\n"),
        );
    }

    fn run(&self, format: &str) -> std::process::Output {
        bluffproof(self.dir.path())
            .expect("toolchain")
            .args(["verify", "--require-suites", "--format", format])
            .output()
            .expect("run verify")
    }

    /// The strength of a run that must pass and leave a stamp.
    fn strength(&self) -> Value {
        let stamp = self.path("formal/.lake/bluffproof-verified.json");
        let _ = fs::remove_file(&stamp);
        let output = self.run("json");
        let report = report(&output);
        assert!(output.status.success(), "{report:#}");
        assert_eq!(report["decision"], "passed", "{report:#}");
        assert_matches_schema(&report);
        assert!(stamp.is_file(), "a passing run left no stamp");
        report["strength"][0].clone()
    }

    fn text(&self) -> String {
        String::from_utf8(self.run("human").stdout).expect("text")
    }
}

fn splice(path: &Path, begin: &str, end: &str, text: &str) {
    let mut source = fs::read_to_string(path).expect("generated file");
    let start = source.find(begin).expect(begin);
    let end = start + source[start..].find(end).expect(end);
    source.replace_range(start..end, &format!("{text}\n\n"));
    write(path, &source);
}

fn count(value: &Value, field: &str) -> u64 {
    value[field]
        .as_u64()
        .unwrap_or_else(|| panic!("{field} in {value:#}"))
}

const NEXT_STEP: &str = "The owner of the feature decides this, not an agent.";

#[test]
fn a_rule_that_says_too_little_is_named_and_a_complete_one_is_not() {
    let Some(project) = Project::new() else {
        return;
    };
    // The model and the code let a car stay for free from a day on.
    let model = MODEL.replacen(
        "  else\n",
        "  else if input.minutes ≥ 1440 then { fee := 0 }\n  else\n",
        1,
    );
    assert_ne!(model, MODEL);
    project.write(&model, AT_MOST, &format!("{FREE} or minutes >= 1440"));
    // The warning is no part of the threshold.
    project.config("[strength]\nmin_percent = 90\n");
    let spec = project.strength();
    let rules = &spec["rules"];
    assert!(count(rules, "accepted") > 0, "{spec:#}");
    let gaps = rules["gaps"].as_array().expect("gaps");
    let [gap] = gaps.as_slice() else {
        panic!("one gap for the one field: {rules:#}");
    };
    assert_eq!(gap["fields"], json!(["fee"]));
    assert_ne!(gap["model"], gap["fault"]);
    let named = gap["theorems"].as_array().expect("theorems");
    let rule = named
        .iter()
        .find(|found| found["theorem"] == format!("Specs.Parking.{RULE_2}"));
    assert_eq!(
        rule.unwrap_or_else(|| panic!("{gap:#}"))["rule"],
        "A longer stay costs 2 per started hour, at most 20"
    );
    assert_eq!(project.strength()["rules"], *rules, "a second run differs");
    let text = project.text();
    for part in [
        "No rule or scenario excludes these faults",
        "All were tried together",
        "rule \"A longer stay costs 2 per started hour, at most 20\"",
        "Then a rule or its proof is too weak: tell your agent which answer is right.",
        NEXT_STEP,
    ] {
        assert!(text.contains(part), "{part}\n{text}");
    }

    project.write(MODEL, EXACT, FREE);
    let spec = project.strength();
    let rules = &spec["rules"];
    assert!(count(rules, "contradicted") > 10, "{spec:#}");
    for field in ["accepted", "unclear"] {
        assert_eq!(count(rules, field), 0, "{field}: {rules:#}");
    }
    assert_eq!(rules["gaps"], json!([]));
    assert_eq!(rules["unread"], json!([]));
    // Every fault that the score lists is contradicted or counted as not checked.
    let decided = count(&spec, "decidedEveryRun");
    assert_eq!(count(rules, "contradicted"), decided, "{spec:#}");
    let text = project.text();
    assert!(text.contains("Strength: "), "{text}");
    assert!(!text.contains(NEXT_STEP), "{text}");

    project.config("[strength]\nenabled = false\n");
    let output = project.run("json");
    assert_eq!(report(&output).get("strength"), None);
}

#[test]
fn a_statement_that_cannot_be_evaluated_leaves_its_faults_open() {
    let Some(project) = Project::new() else {
        return;
    };
    // Lean cannot search all numbers for `rest`.
    let rule = "(input : SpecInput) : ∃ rest : Nat, (evaluate input).fee + rest = 20 := by
  exact ⟨20 - (evaluate input).fee, by grind [evaluate]⟩";
    project.write(MODEL, rule, FREE);
    let spec = project.strength();
    let rules = &spec["rules"];
    assert_eq!(count(rules, "accepted"), 0, "{rules:#}");
    assert!(count(rules, "unclear") > 0, "{rules:#}");
    assert!(count(rules, "contradicted") > 0, "{rules:#}");
    let unread = rules["unread"].as_array().expect("unread");
    assert_eq!(unread.len(), 1, "{rules:#}");
    assert_eq!(unread[0]["theorem"], format!("Specs.Parking.{RULE_2}"));
    let reason = unread[0]["reason"].as_str().expect("reason");
    assert!(reason.starts_with("Lean has no way to decide"), "{reason}");
    let text = project.text();
    let line = format!("faults: {} unclear, ", count(rules, "unclear"));
    assert!(text.contains(&line), "{text}");
}

#[test]
fn a_statement_that_ends_the_program_costs_only_this_check() {
    let Some(project) = Project::new() else {
        return;
    };
    project.write(MODEL, EXACT, FREE);
    let before = project.strength();

    // Only the statement asks for this much memory, which ends the program at once.
    let rule = EXACT.replace(
        "(evaluate input).fee = Nat.min (2 * ((input.minutes + 59) / 60)) 20 := by\n",
        "(evaluate input).fee = Nat.min (2 * (((Array.replicate (input.minutes * 10000000000000) 0).size / 10000000000000 + 59) / 60)) 20 := by\n  rw [Array.size_replicate, Nat.mul_div_cancel _ (by decide)]\n",
    );
    assert_ne!(rule, EXACT);
    project.write(MODEL, &rule, FREE);
    let after = project.strength();
    assert_eq!(after["status"], "scored", "{after:#}");
    for field in ["suites", "decidedEveryRun", "undecided", "untried"] {
        assert_eq!(after[field], before[field], "{field}: {after:#}");
    }
    let reason = after["rules"]["reason"].as_str();
    let reason = reason.unwrap_or_else(|| panic!("{after:#}"));
    assert!(reason.starts_with("the program ended with"), "{reason}");
    assert_eq!(after["rules"]["gaps"], json!([]));
    let text = project.text();
    assert!(
        text.contains("Not checked whether the rules of Specs.Parking exclude the faults"),
        "{text}"
    );
}

#[test]
fn a_fault_that_ends_the_program_costs_only_itself() {
    // Without the scenario that contradicts a fee above 20 at once.
    let long = "### Scenario: A long stay\n\n* Given minutes is 700 and resident is false\n* Then fee is 20\n\n";
    let feature = FEATURE.replace(long, "");
    assert_ne!(feature, FEATURE);
    let Some(project) = Project::with(&feature) else {
        return;
    };
    // Such a fee asks for memory that no computer has.
    let huge = "(input : SpecInput) :
    (Array.replicate (((evaluate input).fee - 20) * 10000000000000) 0).size = 0 := by
  rw [Array.size_replicate]
  grind [evaluate]";
    project.write(MODEL, huge, FREE);
    let spec = project.strength();
    let rules = &spec["rules"];
    assert_eq!(rules.get("reason"), None, "{rules:#}");
    assert!(count(rules, "unclear") > 0, "{rules:#}");
    assert!(count(rules, "contradicted") > 0, "{rules:#}");
    assert!(count(rules, "accepted") > 0, "{rules:#}");
    assert_eq!(count(rules, "outOfTime"), 0, "{rules:#}");
    assert_eq!(count(rules, "untried"), 0, "{rules:#}");
}

/// The place that `slot` gives is inside of three elements only as long as its proof is right.
const SLOT: &str = "def slot (n : Nat) : { place : Nat // place < 3 } :=
  if h : n < 3 then ⟨n, h⟩ else ⟨2, by decide⟩

def evaluate (input : SpecInput) : SpecOutput :=
  { fee := if input.resident then (slot (input.minutes / 60)).val else 5 }";

#[test]
fn a_statement_does_not_read_with_a_proof_that_a_fault_breaks() {
    let feature = "# Feature: Parking\n\n## Rule: Residents pay by the hour\n\n### Scenario: Resident\n\n* Given minutes is 60 and resident is true\n* Then fee is 1\n";
    let Some(project) = Project::with(feature) else {
        return;
    };
    let module = project.path("formal/Specs/Parking.lean");
    splice(&module, "def evaluate", "-- BEGIN GENERATED WIRE", SLOT);
    let rule = "theorem rule_1_residents_pay_by_the_hour (input : SpecInput) (h : input.resident = true) :
    (evaluate input).fee = #[0, 1, 2][(slot (input.minutes / 60)).val]'(slot (input.minutes / 60)).property := by
  simp only [evaluate, h, ↓reduceIte]
  generalize slot (input.minutes / 60) = found
  obtain ⟨place, inside⟩ := found
  match place, inside with
  | 0, _ | 1, _ | 2, _ => rfl";
    splice(&module, "theorem rule_1", "end Specs.Parking", rule);
    project.adapter(
        "return {\"fee\": min(value[\"minutes\"] // 60, 2) if value[\"resident\"] else 5}",
    );
    let spec = project.strength();
    let rules = &spec["rules"];
    assert_eq!(rules.get("reason"), None, "{rules:#}");
    assert_eq!(rules["unread"], json!([]), "{rules:#}");
    // `n < 3` as `n ≤ 3` and as always true. Nobody can say what the statement then means.
    assert!(count(rules, "unclear") >= 2, "{rules:#}");
}

/// With the fault `0` in the place of `1`, `walk` never ends, while a short stay still has an answer.
const WALK: &str = "def step : Nat := 1

def walk (n acc : Nat) : Nat :=
  if n < 1 then acc else walk (n - step) (acc + 1)
termination_by n
decreasing_by simp [step]; omega

private theorem walk_eq (n acc : Nat) : walk n acc = n + acc := by
  fun_induction walk n acc <;> simp_all [step] <;> omega

def evaluate (input : SpecInput) : SpecOutput :=
  { fee := if input.resident then walk (input.minutes % 200) 0 else step }";

/// With `n ≤ 3` in the place of `n < 3`, `BOUND` takes an element that is not there.
const BOUND: &str = "def evaluate (input : SpecInput) : SpecOutput :=
  let n := input.minutes
  { fee := if h : n < 3 then #[0, 1, 2][n] else 2 }";

/// What the check says about a feature with one rule, whose code returns `fee`.
fn rules_of(feature: &str, model: &str, fee: &str, theorems: &str) -> Option<Value> {
    let project = Project::with(feature)?;
    let module = project.path("formal/Specs/Parking.lean");
    splice(&module, "def evaluate", "-- BEGIN GENERATED WIRE", model);
    splice(&module, "theorem rule_1", "end Specs.Parking", theorems);
    project.adapter(&format!("return {{\"fee\": {fee}}}"));
    Some(project.strength()["rules"].clone())
}

/// How the check counts the faults of a model, for a rule with its proof and a resident who stays for
/// that many minutes and pays as much.
fn resident_pays(model: &str, adapter: &str, rule: &str, minutes: u32) -> Option<Value> {
    let feature = format!(
        "# Feature: Parking\n\n## Rule: Residents pay by the minute\n\n### Scenario: Resident\n\n* Given minutes is {minutes} and resident is true\n* Then fee is {minutes}\n"
    );
    let rule = format!("theorem rule_1_residents_pay_by_the_minute (input : SpecInput) {rule}");
    let rules = rules_of(&feature, model, adapter, &rule)?;
    // The statements themselves are fine.
    assert_eq!(rules["unread"], json!([]), "{rules:#}");
    assert_eq!(rules.get("reason"), None, "{rules:#}");
    assert_eq!(count(&rules, "outOfTime"), 0, "{rules:#}");
    Some(rules)
}

fn gap_changes(rules: &Value) -> Vec<&str> {
    let gaps = rules["gaps"].as_array().expect("gaps").iter();
    gaps.map(|gap| gap["change"].as_str().expect("change"))
        .collect()
}

#[test]
fn a_value_made_up_after_the_last_step_decides_nothing() {
    let adapter = "value[\"minutes\"] % 200 if value[\"resident\"] else 1";
    let proof = ":= by\n  grind [evaluate, step, walk_eq]";
    // The value that takes the place of the missing answer is 0. It breaks this rule and scenario.
    let exact = format!(
        "(h : input.resident = true) :\n    (evaluate input).fee = input.minutes % 200 {proof}"
    );
    let Some(contradicting) = resident_pays(WALK, adapter, &exact, 40) else {
        return;
    };
    // And it fits these.
    let loose = format!(":\n    (evaluate input).fee ≤ input.minutes % 200 + 1 {proof}");
    let accepting = resident_pays(WALK, adapter, &loose, 0).expect("toolchain");
    for rules in [contradicting, accepting] {
        assert_eq!(count(&rules, "unclear"), 1, "{rules:#}");
        assert!(
            !gap_changes(&rules).contains(&"`1` became `0`"),
            "{rules:#}"
        );
    }
}

#[test]
fn a_value_made_up_for_an_element_that_is_missing_decides_nothing() {
    let adapter = "min(value[\"minutes\"], 2)";
    // The value that takes the place of the element is the index. It breaks this rule.
    let exact = ":\n    (evaluate input).fee = min input.minutes 2 := by
  simp only [evaluate]
  split
  · rename_i h
    have : input.minutes = 0 ∨ input.minutes = 1 ∨ input.minutes = 2 := by omega
    rcases this with e | e | e <;> simp [e]
  · omega";
    let Some(contradicting) = resident_pays(BOUND, adapter, exact, 1) else {
        return;
    };
    // And it fits this one.
    let loose = "(h : input.minutes ≥ 3) :\n    (evaluate input).fee ≥ 2 := by
  simp [evaluate, Nat.not_lt.mpr h]";
    let accepting = resident_pays(BOUND, adapter, loose, 1).expect("toolchain");
    for rules in [contradicting, accepting] {
        // `n < 3` as `n ≤ 3`, as `n < 4` and as always true.
        assert_eq!(count(&rules, "unclear"), 3, "{rules:#}");
        for change in gap_changes(&rules) {
            assert!(!change.contains("n < 3"), "{rules:#}");
        }
    }
}

#[test]
fn a_fault_that_a_limit_of_time_leaves_out_is_not_examined() {
    let Some(project) = Project::new() else {
        return;
    };
    // Only the statement uses `spin`, which needs no stack and practically never ends.
    let model = format!(
        "{MODEL}\n\ndef spin : Nat → Nat → Nat\n  | 0, n => n\n  | k + 1, n => spin k n\n\nprivate theorem spin_eq (k n : Nat) : spin k n = n := by\n  induction k with\n  | zero => rfl\n  | succ k ih => simp [spin, ih]"
    );
    let rule = EXACT.replace(
        "(evaluate input).fee = Nat.min (2 * ((input.minutes + 59) / 60)) 20 := by\n",
        "(evaluate input).fee = Nat.min (2 * ((spin (input.minutes * 1000000000000) input.minutes + 59) / 60)) 20 := by\n  rw [spin_eq]\n",
    );
    assert_ne!(rule, EXACT);
    project.write(&model, &rule, FREE);
    let spec = project.strength();
    assert_eq!(spec["status"], "scored", "{spec:#}");
    let rules = &spec["rules"];
    let late = count(rules, "outOfTime");
    assert!(late > 0, "{rules:#}");
    assert!(count(rules, "untried") >= late, "{rules:#}");
    // The other statements still decide what they can.
    assert!(count(rules, "contradicted") > 0, "{rules:#}");
    for field in ["accepted", "unclear"] {
        assert_eq!(count(rules, field), 0, "{field}: {rules:#}");
    }
    let unread = &rules["unread"][0];
    assert_eq!(unread["reason"], "its evaluation takes too long");
    let text = project.text();
    let line = format!(
        "Not checked whether the rules of Specs.Parking exclude {late} faults: the time ran out."
    );
    assert!(text.contains(&line), "{text}");
}

const WEIGHTS: &str = "# Feature: Parking

## Rule: Heavy cars pay 7

### Scenario: No car

* Given a is 0, b is 0, c is 0 and d is 0
* Then fee is 0
";
const WEIGHTS_MODEL: &str = "def evaluate (input : SpecInput) : SpecOutput :=
  { fee := if input.a * 7 + input.b * 11 + input.c * 13 + input.d * 17 ≥ 100003 then 7 else 0 }";
const WEIGHTS_FEE: &str = "7 if value[\"a\"] * 7 + value[\"b\"] * 11 + value[\"c\"] * 13 + value[\"d\"] * 17 >= 100003 else 0";

#[test]
fn a_rule_about_the_fields_is_tried_with_those_of_the_input() {
    let rule = |shape: &str, vars: &str, condition: &str, fee: &str| {
        format!(
            "theorem rule_1_heavy_cars_pay_7 {vars}{condition} :\n    (evaluate {shape}).fee = {fee} := by\n  simp_all [evaluate]"
        )
    };
    let fee = "if a * 7 + b * 11 + c * 13 + d * 17 ≥ 100003 then 7 else 0";
    let complete = rule("{ a, b, c, d }", "(a b c d : Nat)", "", fee);
    let Some(rules) = rules_of(WEIGHTS, WEIGHTS_MODEL, WEIGHTS_FEE, &complete) else {
        return;
    };
    assert!(count(&rules, "contradicted") > 10, "{rules:#}");
    for field in ["accepted", "unclear"] {
        assert_eq!(count(&rules, field), 0, "{field}: {rules:#}");
    }

    // One for the cars with `d := 0`, and none for the others.
    let part = rule(
        "{ input with d := 0 }",
        "(input : SpecInput)",
        "",
        "if input.a * 7 + input.b * 11 + input.c * 13 ≥ 100003 then 7 else 0",
    );
    let rules = rules_of(WEIGHTS, WEIGHTS_MODEL, WEIGHTS_FEE, &part).expect("toolchain");
    assert!(count(&rules, "contradicted") > 0, "{rules:#}");
    assert!(count(&rules, "accepted") > 0, "{rules:#}");
    assert_eq!(count(&rules, "unclear"), 0, "{rules:#}");
    for gap in rules["gaps"].as_array().expect("gaps") {
        assert_ne!(gap["input"]["d"], 0, "{gap:#}");
    }
}

#[test]
fn a_rule_that_was_not_tried_with_the_input_leaves_its_faults_open() {
    let feature = "# Feature: Parking\n\n## Rule: One for each 37, and 3 more from 5000 on\n\n### Scenario: Short\n\n* Given minutes is 74\n* Then fee is 2\n";
    let model = "def evaluate (input : SpecInput) : SpecOutput :=
  { fee := if input.minutes ≥ 5000 then input.minutes / 37 + 3 else input.minutes / 37 }";
    // Complete, but only for the right `k` and `r`.
    let rule =
        "theorem rule_1_one_for_each_37_and_3_more_from_5000_on (input : SpecInput) (k r : Nat)
    (h : input.minutes = 37 * k + r) (hr : r < 37) :
    (evaluate input).fee = if input.minutes ≥ 5000 then k + 3 else k := by
  have : input.minutes / 37 = k := by omega
  simp [evaluate, this]";
    let fee = "value[\"minutes\"] // 37 + (3 if value[\"minutes\"] >= 5000 else 0)";
    let Some(rules) = rules_of(feature, model, fee, rule) else {
        return;
    };
    assert_eq!(rules["gaps"], json!([]), "{rules:#}");
    assert!(count(&rules, "unclear") > 0, "{rules:#}");
}

#[test]
fn a_theorem_inside_of_another_command_is_read() {
    let theorem = |name: &str| {
        format!(
            "theorem {name} (a b c d : Nat) :\n    (evaluate {{ a, b, c, d }}).fee = if a * 7 + b * 11 + c * 13 + d * 17 ≥ 100003 then 7 else 0 := rfl"
        )
    };
    let mutual = format!("mutual\n{}\nend", theorem("rule_1_heavy_cars_pay_7"));
    let Some(rules) = rules_of(WEIGHTS, WEIGHTS_MODEL, WEIGHTS_FEE, &mutual) else {
        return;
    };
    assert!(count(&rules, "contradicted") > 10, "{rules:#}");
    assert_eq!(rules["gaps"], json!([]), "{rules:#}");
    assert_eq!(rules["unread"], json!([]), "{rules:#}");
}

#[test]
fn a_rule_about_each_place_of_a_list_is_tried_with_all_places() {
    let feature = "# Feature: Parking\n\n## Rule: Each stay has its fee\n\n### Scenario: Two\n\n* Given the stays\n\n```json\n{\"stays\": [1, 60]}\n```\n\n* Then the answer is\n\n```json\n{\"fee\": [3, 7]}\n```\n";
    let model = "def evaluate (input : SpecInput) : SpecOutput :=
  { fee := input.stays.map fun n => if n ≥ 50 then 7 else 2 * n + 1 }";
    let rule =
        "theorem rule_1_each_stay_has_its_fee (input : SpecInput) (output : SpecOutput) (i n : Nat)
    (h : input.stays[i]? = some n) (ho : evaluate input = output) :
    output.fee[i]? = some (if n ≥ 50 then 7 else 2 * n + 1) := by
  simp [← ho, evaluate, h]";
    let fee = "[7 if n >= 50 else 2 * n + 1 for n in value[\"stays\"]]";
    let Some(rules) = rules_of(feature, model, fee, rule) else {
        return;
    };
    assert!(count(&rules, "contradicted") > 5, "{rules:#}");
    for field in ["accepted", "unclear"] {
        assert_eq!(count(&rules, field), 0, "{field}: {rules:#}");
    }
}

const PAYMENTS: &str = "`@stateful`

# Feature: Parking

## Rule: From 100 paid in all there is no bonus

### Scenario: The payments add up

* When pay: amount is 40
* Then bonus is 7
* When pay: amount is 60
* Then bonus is 0
";

/// No answer shows the sum of the payments, only the bonus.
const PAYMENTS_MODEL: &str = "structure State where
  total : Nat
  deriving Repr, DecidableEq

def init : State := { total := 0 }

def onPay (state : State) (args : PayArgs) : State × PayResult :=
  let total := state.total + args.amount
  ({ total }, { bonus := if total ≥ 100 then 0 else 7 })";

/// A fault can break the first rule only through the state, so nothing may call it weak. The second one is
/// weak, but nothing says so about the first one.
#[test]
fn the_rules_of_a_stateful_feature_are_not_judged_and_the_report_says_so() {
    let Some(project) = Project::with(PAYMENTS) else {
        return;
    };
    let module = project.path("formal/Specs/Parking.lean");
    let types = "-- END GENERATED TYPES\n";
    let model = format!("{types}\n{PAYMENTS_MODEL}");
    splice(&module, types, "-- BEGIN GENERATED WIRE", &model);
    splice(
        &project.path("tests/test_01_parking_oracle.py"),
        "class Adapter",
        "# BEGIN GENERATED PARITY TESTS",
        "class Adapter:
    def __init__(self):
        self.total = 0

    def pay(self, args):
        self.total += args[\"amount\"]
        return {\"bonus\": 0 if self.total >= 100 else 7}

",
    );
    let complete = "(onPay state args).1.total = state.total + args.amount ∧
    (onPay state args).2.bonus = if state.total + args.amount ≥ 100 then 0 else 7 := by
  simp [onPay]";
    let weak = "(onPay state args).2.bonus ≤ 7 := by
  simp only [onPay]
  split <;> simp";
    for conclusion in [complete, weak] {
        let rule = format!(
            "theorem rule_1_from_100_paid_in_all_there_is_no_bonus (state : State)
    (_h : Reachable state) (args : PayArgs) :
    {conclusion}"
        );
        splice(&module, "theorem rule_1", "end Specs.Parking", &rule);
        let spec = project.strength();
        assert_eq!(spec["status"], "scored", "{spec:#}");
        let rules = &spec["rules"];
        let reason = "this check does not look at the rules of a @stateful feature";
        assert_eq!(rules["reason"], reason, "{rules:#}");
        assert_eq!(rules["gaps"], json!([]), "{rules:#}");
        for field in ["accepted", "contradicted", "unclear", "untried"] {
            assert_eq!(count(rules, field), 0, "{field}: {rules:#}");
        }
        let text = project.text();
        let line =
            format!("Not checked whether the rules of Specs.Parking exclude the faults: {reason}");
        assert_eq!(text.matches(&line).count(), 1, "{text}");
        assert!(!text.contains("No rule or scenario excludes"), "{text}");
    }
}

/// What the check has to find out about the rules of a small spec.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Expected {
    /// They leave an answer open, and the report warns.
    Weak,
    /// They exclude every fault.
    Complete,
    /// They exclude some faults. For others nobody can tell, and no warning may say more.
    Unclear,
    /// They leave answers open, but no fault that is tried shows one.
    FewFaults(u64),
}

/// The specs in `tests/weak_rules`.
const SPECS: [(&str, Expected); 71] = [
    // Rules about the fields, in one variable each.
    ("curry", Expected::Complete),
    ("curry2", Expected::Complete),
    ("natural", Expected::Complete),
    ("pair", Expected::Complete),
    ("quot", Expected::Complete),
    // The same as rules about the input.
    ("whole", Expected::Complete),
    ("whole2", Expected::Complete),
    // Other ways to state all that a rule says.
    ("iff", Expected::Complete),
    ("mut", Expected::Complete),
    ("onout", Expected::Complete),
    ("onout2", Expected::Complete),
    ("opt", Expected::Complete),
    ("text", Expected::Complete),
    ("combined", Expected::Complete),
    ("least", Expected::Complete),
    ("onlyif", Expected::Complete),
    ("positive", Expected::Complete),
    ("bound", Expected::Complete),
    ("each", Expected::Complete),
    ("nested", Expected::Complete),
    // One rule gives an answer, and another one compares it with that for a second input.
    ("members6", Expected::Complete),
    ("members7", Expected::Complete),
    ("members9", Expected::Complete),
    ("members10", Expected::Complete),
    ("symm", Expected::Complete),
    ("symm2", Expected::Complete),
    ("last", Expected::Complete),
    ("periodic", Expected::Complete),
    ("shift", Expected::Complete),
    ("step", Expected::Complete),
    ("members7b", Expected::Complete),
    // The other input is given by an equation: as it is, turned around, inside a conjunction, and twice.
    ("given", Expected::Complete),
    ("giventurned", Expected::Complete),
    ("givenboth", Expected::Complete),
    ("giventhree", Expected::Complete),
    ("symm3", Expected::Complete),
    ("twelve", Expected::Complete),
    ("folded", Expected::Complete),
    ("monotone", Expected::Complete),
    // The places before an empty one. The first of these is about two lists.
    ("twolists", Expected::Complete),
    ("twolistsb", Expected::Complete),
    ("outsidec", Expected::Complete),
    // The same, but the place that decides is behind the last item, and no list has it.
    ("outside", Expected::Unclear),
    ("outsideb", Expected::Unclear),
    // For one fault, only a value that was not tried would do.
    ("succ", Expected::Unclear),
    ("twoin", Expected::Complete),
    // The model and the rules hold for every number, but only those of the range are compared.
    ("ranged", Expected::Complete),
    ("rangedperiodic", Expected::Complete),
    ("rangedrule", Expected::Complete),
    // A type repeats the condition, so a fault changes several places.
    ("repeated", Expected::Complete),
    // Statements that Lean cannot evaluate, or not for all values.
    ("exi", Expected::Unclear),
    ("bounded", Expected::Unclear),
    ("instance", Expected::Unclear),
    ("optional", Expected::Unclear),
    ("inst", Expected::Unclear),
    ("mapped", Expected::Unclear),
    ("propdef", Expected::Unclear),
    ("quot2", Expected::Unclear),
    ("uniq", Expected::Unclear),
    // Only private theorems say what a definition in the rule does.
    ("viahelper", Expected::Unclear),
    ("weak", Expected::Weak),
    ("cap", Expected::Weak),
    ("nestedweak", Expected::Weak),
    ("givenweak", Expected::Weak),
    ("either", Expected::Weak),
    ("members", Expected::Weak),
    ("rangedweak", Expected::Weak),
    ("repeatedweak", Expected::Weak),
    // Only a private theorem says all of it.
    ("priv", Expected::Weak),
    ("smaller", Expected::FewFaults(1)),
    ("nofault", Expected::FewFaults(0)),
];

/// Writes the specs in `tests/weak_rules` into one project. Each file has the feature, the model, the
/// theorems and the code.
fn small_specs() -> Option<Project> {
    let files = SPECS.map(|(name, _)| {
        let path = format!("{}/tests/weak_rules/{name}.txt", env!("CARGO_MANIFEST_DIR"));
        let text = fs::read_to_string(&path).unwrap_or_else(|error| panic!("{path}: {error}"));
        let part = |title: &str| {
            let (_, rest) = text.split_once(&format!("=== {title}\n")).expect(title);
            rest.split("\n=== ").next().expect(title).to_owned()
        };
        let feature = text.split("=== model").next().expect("feature").to_owned();
        (name, feature, part("model"), part("rules"), part("code"))
    });
    let project = Project {
        dir: tempfile::tempdir().expect("project"),
    };
    for (index, (name, feature, ..)) in files.iter().enumerate() {
        let number = index + 1;
        write(
            &project.path(&format!("specs/{number:02}-{name}.feature.md")),
            feature,
        );
    }
    project.compile()?;
    for (index, (name, _, model, rules, code)) in files.iter().enumerate() {
        let (number, module) = (index + 1, module_of(name));
        let lean = project.path(&format!("formal/Specs/{module}.lean"));
        splice(&lean, "def evaluate", "-- BEGIN GENERATED WIRE", model);
        let end = format!("end Specs.{module}");
        splice(&lean, "-- Rule 1: ", &end, rules);
        splice(
            &project.path(&format!("tests/test_{number:02}_{name}_oracle.py")),
            "def evaluate(value)",
            "# BEGIN GENERATED PARITY TESTS",
            &format!("{}\n", code.trim_end()),
        );
    }
    Some(project)
}

fn module_of(name: &str) -> String {
    format!("{}{}", name[..1].to_uppercase(), &name[1..])
}

/// One project for all, because Lean starts and builds only once then.
#[test]
fn only_a_rule_that_surely_says_too_little_is_a_warning() {
    let Some(project) = small_specs() else {
        return;
    };
    let output = project.run("json");
    let report = report(&output);
    assert_eq!(report["decision"], "passed", "{report:#}");
    let specs = report["strength"].as_array().expect("strength");
    let mut wrong = Vec::new();
    for (name, expected) in SPECS {
        let module = format!("Specs.{}", module_of(name));
        let spec = specs.iter().find(|spec| spec["moduleName"] == module);
        let spec = spec.unwrap_or_else(|| panic!("{module} in {report:#}"));
        let rules = &spec["rules"];
        let [accepted, unclear, contradicted] =
            ["accepted", "unclear", "contradicted"].map(|field| count(rules, field));
        let is_right = rules.get("reason").is_none()
            && match expected {
                Expected::Weak => accepted > 0 && contradicted > 0,
                Expected::Complete => accepted + unclear == 0 && contradicted > 1,
                Expected::Unclear => accepted == 0 && contradicted > 0,
                Expected::FewFaults(faults) => {
                    accepted + unclear == 0
                        && count(&spec["suites"][0], "noticed")
                            + count(&spec["suites"][0], "missed")
                            == faults
                }
            };
        if !is_right {
            wrong.push(format!("{name} is not {expected:?}: {rules:#}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));

    let gaps = |name: &str| {
        let module = format!("Specs.{}", module_of(name));
        let spec = specs.iter().find(|spec| spec["moduleName"] == module);
        let gaps = spec.expect("spec")["rules"]["gaps"].as_array();
        gaps.expect("gaps").clone()
    };
    for gap in gaps("rangedweak") {
        assert!(count(&gap["input"], "total") <= 1000, "{gap:#}");
    }
    // Their rules hold for these inputs whatever the answer is.
    for name in ["priv", "either", "members"] {
        for gap in gaps(name) {
            assert_eq!(gap["theorems"], json!([]), "{gap:#}");
        }
    }
    for name in [
        "weak",
        "cap",
        "nestedweak",
        "givenweak",
        "rangedweak",
        "repeatedweak",
    ] {
        for gap in gaps(name) {
            let theorems = gap["theorems"].as_array().expect("theorems");
            assert_eq!(theorems.len(), 1, "{gap:#}");
        }
    }
    let bounded = specs
        .iter()
        .find(|spec| spec["moduleName"] == "Specs.Bounded");
    assert_eq!(
        bounded.expect("spec")["rules"]["unread"][0]["reason"],
        "the type of the variable `i` is `Fin input.prices.length`, which depends on another variable. \
         A number with a condition works, such as `place < items.length`"
    );

    let text = project.text();
    for line in [
        "0 faults change an answer of Specs.Nofault: the score says nothing about this spec",
        "Only 1 fault changes an answer of Specs.Smaller: the score says little about this spec",
    ] {
        assert!(text.contains(line), "{line}\n{text}");
    }
}

const PROBE_FEATURE: &str = "# Feature: Parking

## Rule: Wrapped items and probe helpers are checked

### Scenario: Valid item and text

* Given the input
```json
{\"items\": [10, 20], \"index\": 1, \"text\": \"ab\"}
```
* Then the output
```json
{\"fee\": 32}
```

## Rule: Char count matches length

### Scenario: Empty text

* Given the input
```json
{\"items\": [], \"index\": 0, \"text\": \"\"}
```
* Then the output
```json
{\"fee\": 0}
```

## Rule: Step pair is non-negative

### Scenario: Zero index

* Given the input
```json
{\"items\": [5], \"index\": 0, \"text\": \"a\"}
```
* Then the output
```json
{\"fee\": 11}
```

## Rule: Out of bounds index uses first item

### Scenario: Missing index

* Given the input
```json
{\"items\": [5], \"index\": 1, \"text\": \"a\"}
```
* Then the output
```json
{\"fee\": 6}
```

## Rule: Empty items uses text length

### Scenario: Empty list

* Given the input
```json
{\"items\": [], \"index\": 1, \"text\": \"ab\"}
```
* Then the output
```json
{\"fee\": 2}
```
";

const PROBE_MODEL: &str = "structure PairState where
  a : Nat
  b : Nat
  deriving Repr, DecidableEq

def firstItem : List Nat → Except String (List Nat)
  | [] => Except.error \"empty\"
  | x :: _ => Except.ok [x]

def charCount (cs : List Char) : Nat := cs.length

def sumInts : List Int → Int
  | [] => 0
  | x :: xs => x + sumInts xs

def stepPair (s : PairState) (d : Int) : Nat :=
  s.a % 1000 + s.b % 1000 + (sumInts [d]).natAbs

def evaluate (input : SpecInput) : SpecOutput :=
  let base := match firstItem input.items with
    | Except.ok [x] => match input.items[input.index]? with
      | some y => stepPair { a := x, b := y } 0
      | none => x % 1000
    | _ => 0
  { fee := base + charCount input.text.toList }";

const PROBE_RULES: &str = "theorem rule_1_wrapped_items_and_probe_helpers_are_checked
    (input : SpecInput) (x y : Nat)
    (hx : firstItem input.items = Except.ok [x])
    (hy : input.items[input.index]? = some y) :
    (evaluate input).fee = x % 1000 + y % 1000 + input.text.toList.length := by
  simp [evaluate, hx, hy, stepPair, sumInts, charCount]

theorem rule_2_char_count_matches_length (cs : List Char) :
    (evaluate { items := [], index := 0, text := String.ofList cs }).fee = charCount cs := by
  simp [evaluate, firstItem, charCount, String.toList_ofList]

theorem rule_3_step_pair_is_non_negative (s : PairState) (d : Int) (xs : List Int) :
    (evaluate { items := [s.a, s.b], index := 1, text := \"\" }).fee = stepPair s 0 ∧
      (xs = [d] → stepPair s d = s.a % 1000 + s.b % 1000 + (sumInts xs).natAbs) := by
  refine ⟨by simp [evaluate, firstItem, charCount], ?_⟩
  rintro rfl
  simp [stepPair, sumInts]

theorem rule_4_out_of_bounds_index_uses_first_item (input : SpecInput) (x : Nat)
    (hx : firstItem input.items = Except.ok [x])
    (hy : input.items[input.index]? = none) :
    (evaluate input).fee = x % 1000 + input.text.toList.length := by
  simp [evaluate, hx, hy, charCount]

theorem rule_5_empty_items_uses_text_length (input : SpecInput) (h : input.items = []) :
    (evaluate input).fee = input.text.toList.length := by
  simp [evaluate, firstItem, h, charCount]";

const PROBE_ADAPTER: &str = "((value[\"items\"][0] % 1000 + value[\"items\"][value[\"index\"]] % 1000) if value[\"items\"] and value[\"index\"] < len(value[\"items\"]) else (value[\"items\"][0] % 1000 if value[\"items\"] else 0)) + len(value[\"text\"])";

#[test]
fn wrapped_variables_and_probe_pools_expand_coverage_without_false_passes() {
    let Some(rules) = rules_of(PROBE_FEATURE, PROBE_MODEL, PROBE_ADAPTER, PROBE_RULES) else {
        return;
    };
    assert_eq!(rules.get("reason"), None, "{rules:#}");
    assert_eq!(rules["unread"], json!([]), "{rules:#}");
    assert!(count(&rules, "contradicted") > 0, "{rules:#}");
    // Non-finite helper domains (`PairState`, `Int`, `List Int`, `List Char`) must never be marked accepted.
    assert_eq!(count(&rules, "accepted"), 0, "{rules:#}");
}

const ODD_FEATURE: &str = "# Feature: Parking

## Rule: Odd inputs yield one

### Scenario: Odd minutes

* Given minutes is 3 and resident is false
* Then fee is 1

### Scenario: Even minutes

* Given minutes is 4 and resident is false
* Then fee is 0
";

const ODD_MODEL: &str = "structure OddInput where
  n : Nat
  odd : ∃ k, n = 2 * k + 1

def toInput (o : OddInput) : SpecInput :=
  { minutes := o.n, resident := false }

def evaluate (input : SpecInput) : SpecOutput :=
  { fee := if input.minutes = 0 then 1 else input.minutes % 2 }";

const ODD_RULES: &str = "theorem rule_1_odd_inputs_yield_one (o : OddInput) :
    (evaluate (toInput o)).fee = 1 := by
  rcases o with ⟨n, k, rfl⟩
  simp [toInput, evaluate]";

#[test]
fn struct_with_undecidable_prop_field_is_not_fabricated_with_lc_proof() {
    let Some(rules) = rules_of(
        ODD_FEATURE,
        ODD_MODEL,
        "1 if value[\"minutes\"] == 0 else value[\"minutes\"] % 2",
        ODD_RULES,
    ) else {
        return;
    };
    assert_eq!(rules.get("reason"), None, "{rules:#}");
    assert_eq!(count(&rules, "accepted"), 0, "{rules:#}");
    assert!(count(&rules, "unclear") > 0, "{rules:#}");
    let unread = rules["unread"].as_array().expect("unread");
    assert_eq!(unread.len(), 1, "{rules:#}");
    assert_eq!(
        unread[0]["theorem"],
        "Specs.Parking.rule_1_odd_inputs_yield_one"
    );
    assert_eq!(
        unread[0]["reason"],
        "no input holds a value of the type `Specs.Parking.OddInput`"
    );
}
