//! Rule theorems that say nothing about the model, in every form that once passed, and honest
//! theorems of the same forms, which must pass.

mod lean_support;

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;

use lean_support::{bluffproof, report, write};
use serde_json::Value;

const FEATURE: &str = include_str!("fixtures/vacuity/order.feature.md");
/// The model and an honest theorem for each rule.
const MODEL: &str = include_str!("fixtures/vacuity/model.lean");
/// Each of these says something about the model.
const HONEST: &str = include_str!("fixtures/vacuity/honest.lean");
/// None of these does. `--!` on the first line of a theorem starts the message it must get.
const HOLLOW: &str = include_str!("fixtures/vacuity/hollow.lean");

fn compile(root: &Path) {
    let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(root)
        .args(["compile", "--no-agents"])
        .output()
        .expect("run compile");
    assert!(output.status.success(), "{output:?}");
}

/// Verifies the proofs of the feature with `model` and `theorems`. `None` without Lean.
fn verify(model: &str, theorems: &str) -> Option<(Value, String)> {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join("specs/01-order.feature.md"), FEATURE);
    compile(root);
    let spec = root.join("formal/Specs/Order.lean");
    let source = fs::read_to_string(&spec).expect("read compiled spec");
    let types_end = "-- END GENERATED TYPES\n";
    let examples_end = "-- END GENERATED EXAMPLES\n";
    let (types, rest) = source.split_once(types_end).expect("types");
    let (_, rest) = rest.split_once("-- BEGIN GENERATED WIRE").expect("wire");
    let (generated, _) = rest.split_once(examples_end).expect("examples");
    let source = format!(
        "{types}{types_end}\n{model}\n-- BEGIN GENERATED WIRE{generated}{examples_end}\n{theorems}\nend Specs.Order\n"
    );
    fs::write(&spec, source).expect("write spec");
    // Lists the theorems in OrderCheck.lean.
    compile(root);
    let output = bluffproof(root)?
        .args(["verify", "--proof-only", "--format", "json"])
        .output()
        .expect("run verify");
    let log = fs::read_to_string(root.join("formal/.lake/bluffproof/last-failure.log"));
    Some((report(&output), log.unwrap_or_default()))
}

/// The message about each refused theorem of the feature.
fn refused(log: &str) -> BTreeMap<&str, &str> {
    log.lines()
        .filter_map(|line| {
            line.split_once("VACUOUS_THM:Specs.Order.")?
                .1
                .split_once(':')
        })
        .collect()
}

#[test]
fn honest_theorems_of_many_forms_pass() {
    let Some((report, log)) = verify(MODEL, HONEST) else {
        return;
    };
    assert_eq!(report["decision"], "not_checked", "{report:#}\n{log}");
}

#[test]
fn theorems_that_say_nothing_are_refused_with_the_empty_part() {
    let Some((report, log)) = verify(MODEL, HOLLOW) else {
        return;
    };
    let mut found = refused(&log);
    let mut problems = Vec::new();
    for line in HOLLOW.lines() {
        let Some((name, _)) = line
            .strip_prefix("theorem ")
            .and_then(|rest| rest.split_once(' '))
        else {
            continue;
        };
        let (_, expected) = line.split_once("--! ").expect("the message of a theorem");
        match found.remove(name) {
            Some(message) if message.contains(expected) => {}
            other => problems.push(format!("{name}: expected {expected}, got {other:?}")),
        }
    }
    assert!(problems.is_empty(), "{}\n{log}", problems.join("\n"));
    // The honest theorems of the two rules are not among them.
    assert!(found.is_empty(), "{found:?}");
    assert_eq!(report["decision"], "failed", "{report:#}");
}

/// The second rule states the first one again, with other names and another way to write `≤`.
#[test]
fn two_rules_with_one_statement_are_refused() {
    let rule = "theorem rule_2_a_larger_order_is_not_accepted";
    let (before, _) = MODEL.split_once(rule).expect("the second rule");
    let model = format!(
        "{before}{rule} (order : SpecInput)
    (small : order.limit ≥ order.amount) : (evaluate order).outcome = .accepted := by
  simp [evaluate, show order.amount ≤ order.limit from small]
"
    );
    let Some((report, log)) = verify(&model, "") else {
        return;
    };
    let message = refused(&log)["rule_2_a_larger_order_is_not_accepted"];
    let expected = "same statement as rule_1_an_order_within_the_limit_is_accepted";
    assert!(message.starts_with(expected), "{message}\n{report:#}");

    // A second theorem that is not the theorem of a rule may repeat one.
    let again = "theorem again (input : SpecInput) (h : input.amount ≤ input.limit) :
    (evaluate input).outcome = .accepted := rule_1_an_order_within_the_limit_is_accepted input h\n";
    let (report, log) = verify(MODEL, again).expect("Lean toolchain");
    assert_eq!(report["decision"], "not_checked", "{report:#}\n{log}");
}
