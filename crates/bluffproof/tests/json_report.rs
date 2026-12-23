//! What `--format json`, the exit codes and the annotations say about each kind of failure.
#![cfg(unix)]

mod git_support;
mod lean_support;

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use lean_support::{bluffproof, report, toolchain, workspace_root, write};
use serde_json::{Value, json};

const LIMIT: usize = 16 * 1024;

const FEATURE: &str = "# Feature: Shipping

## Rule: Large orders ship free

### Scenario: Large order

* Given total is 2500
* Then fee is 0

### Scenario: Small order

* Given total is 40
* Then fee is 7
";

const MODEL: &str = "def evaluate (input : SpecInput) : SpecOutput :=
  { fee := if input.total ≥ 100 then 0 else 7 }";

const RULE: &str = "theorem rule_1_large_orders_ship_free (input : SpecInput) :
    (evaluate input).fee = 0 ↔ input.total ≥ 100 := by
  simp only [evaluate]
  split <;> simp_all";

const PYTHON: &str = "[suites.Python]
command = [\"python3\", \"-m\", \"unittest\", \"discover\", \"-s\", \"tests\"]
";

fn run(root: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(root)
        .args(args)
        .output()
        .expect("run bluffproof")
}

/// A compiled project with `model` and `rule` in place of the stubs, except for an empty one.
fn project(feature: &str, model: &str, rule: &str) -> tempfile::TempDir {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join("specs/01-shipping.feature.md"), feature);
    write(&root.join("formal/lean-toolchain"), &toolchain());
    write(&root.join(".bluffproof.toml"), PYTHON);
    let compiled = run(root, &["compile", "--no-agents", "--lang", "python"]);
    assert!(compiled.status.success(), "{compiled:?}");
    fill(root, model, rule);
    project
}

fn fill(root: &Path, model: &str, rule: &str) {
    let spec = root.join("formal/Specs/Shipping.lean");
    let mut source = fs::read_to_string(&spec).expect("compiled module");
    let mut replace = |begin: &str, end: &str, text: &str| {
        if !text.is_empty() {
            let start = source.find(begin).expect(begin);
            let end = source.rfind(end).expect(end);
            source.replace_range(start..end, &format!("{text}\n\n"));
        }
    };
    replace("def evaluate", "-- BEGIN GENERATED WIRE", model);
    replace("theorem rule_1", "end Specs.Shipping", rule);
    fs::write(&spec, source).expect("model and proof");
}

/// The line of the first line of `path` that contains `text`.
fn line_of(root: &Path, path: &str, text: &str) -> usize {
    let source = fs::read_to_string(root.join(path)).expect("project file");
    let at = source.lines().position(|line| line.contains(text));
    at.expect(text) + 1
}

/// Runs a failing `verify`, checks what holds for every failure, and returns its report.
fn failing(root: &Path, args: &[&str], code: i32) -> Option<Value> {
    let output = bluffproof(root)?
        .args(["verify", "--format", "json"])
        .args(args)
        .output()
        .expect("run verify");
    let report = report(&output);
    assert_eq!(output.status.code(), Some(code), "{report}");
    assert!(output.stdout.len() < LIMIT, "{}", output.stdout.len());
    assert_matches_schema(&report);
    assert_eq!(report["passed"], false);
    let decision = if code < 10 { "error" } else { "failed" };
    assert_eq!(report["decision"], decision, "{report}");
    assert!(report["failedStage"].is_string(), "{report}");
    let log = report["logPath"].as_str().expect("log path");
    assert!(root.join(log).is_file(), "{report}");
    let first = &report["diagnostics"][0];
    let next = report["nextAction"].as_str().expect("next action");
    assert!(
        next.starts_with(first["hint"].as_str().expect("hint")),
        "{report}"
    );
    Some(report)
}

fn schema() -> Value {
    let path = workspace_root().join("docs/reference/report.schema.json");
    serde_json::from_str(&fs::read_to_string(path).expect("schema")).expect("schema is JSON")
}

fn assert_matches_schema(report: &Value) {
    let schema = schema();
    // `verify` leaves `command` out. Checking one branch keeps the error readable.
    let kind = report["command"].as_str().unwrap_or("verify");
    let branch = &schema["$defs"][kind];
    if let Err(err) = check_schema(&schema, branch, report) {
        panic!("{err}\n{report:#}");
    }
    check_schema(&schema, &schema, report).expect("the whole schema");
}

/// Validates the part of JSON Schema that the report schema uses, and refuses any other keyword.
fn check_schema(root: &Value, schema: &Value, value: &Value) -> Result<(), String> {
    for (keyword, wanted) in schema.as_object().expect("schema object") {
        match keyword.as_str() {
            "$schema" | "$defs" | "title" | "description" | "additionalProperties" => {}
            "$ref" => {
                let pointer = wanted.as_str().expect("reference").trim_start_matches('#');
                check_schema(root, root.pointer(pointer).expect("definition"), value)?;
            }
            "type" => {
                let matches = match wanted.as_str().expect("type") {
                    "object" => value.is_object(),
                    "array" => value.is_array(),
                    "string" => value.is_string(),
                    "integer" => value.is_u64(),
                    "boolean" => value.is_boolean(),
                    "null" => value.is_null(),
                    other => panic!("unsupported type {other}"),
                };
                if !matches {
                    return Err(format!("{value} is not of type {wanted}"));
                }
            }
            "enum" => {
                if !wanted.as_array().expect("enum").contains(value) {
                    return Err(format!("{value} is not one of {wanted}"));
                }
            }
            "anyOf" => {
                let branches = wanted.as_array().expect("anyOf");
                if !branches
                    .iter()
                    .any(|branch| check_schema(root, branch, value).is_ok())
                {
                    return Err(format!("{value} matches no branch"));
                }
            }
            "items" => {
                for item in value.as_array().into_iter().flatten() {
                    check_schema(root, wanted, item)?;
                }
            }
            "required" => {
                for name in wanted.as_array().expect("required") {
                    if value.get(name.as_str().expect("name")).is_none() {
                        return Err(format!("{name} is missing"));
                    }
                }
            }
            "properties" => {
                for (name, field) in value.as_object().into_iter().flatten() {
                    match wanted.get(name) {
                        Some(schema) => check_schema(root, schema, field)
                            .map_err(|err| format!("{name}: {err}"))?,
                        None if schema["additionalProperties"] == false => {
                            return Err(format!("{name} is not in the schema"));
                        }
                        None => {}
                    }
                }
            }
            other => panic!("unsupported keyword {other}"),
        }
    }
    Ok(())
}

/// The first code block after `marker`.
fn block_after<'a>(page: &'a str, marker: &str) -> &'a str {
    let (_, rest) = page.split_once(marker).expect(marker);
    let (_, rest) = rest.split_once('\n').expect("code");
    rest.split_once("```").expect("closing fence").0
}

#[test]
fn the_documented_example_is_what_a_wrong_model_reports() {
    let page = workspace_root().join("docs/reference/json-report.md");
    let page = fs::read_to_string(page).expect("reference page");
    let mut example: Value =
        serde_json::from_str(block_after(&page, "<!-- example: wrong model -->\n"))
            .expect("the example is JSON");
    let project = project(
        block_after(&page, "```gherkin"),
        block_after(&page, "```lean"),
        "theorem rule_1_every_order_costs_at_most_7 (input : SpecInput) :
    (evaluate input).fee ≤ 7 := by
  simp [evaluate]",
    );
    let root = project.path();
    let Some(mut report) = failing(root, &["--proof-only"], 12) else {
        return;
    };
    let message = |report: &mut Value| report["diagnostics"][0]["message"].take();
    let (documented, actual) = (message(&mut example), message(&mut report));
    let (documented, actual) = (documented.as_str().unwrap(), actual.as_str().unwrap());
    assert!(actual.starts_with(documented), "{actual}");
    for (name, value) in example.as_object().expect("object") {
        assert_eq!(&report[name], value, "{name}");
    }

    let output = bluffproof(root)
        .expect("Lean toolchain")
        .args(["verify", "--proof-only", "--github-annotations"])
        .env("GITHUB_WORKSPACE", root.parent().expect("parent"))
        .output()
        .expect("run verify");
    assert_eq!(output.status.code(), Some(12));
    let human = String::from_utf8(output.stdout).expect("UTF-8");
    for line in [
        "BP211 scenario \"Large order\" fails in the Lean model",
        "  at specs/01-shipping.feature.md:5\n",
        "Next: Correct `evaluate` in the Lean model. Then run `bluffproof verify --proof-only --spec Shipping`.",
        "Full log: formal/.lake/bluffproof/last-failure.log",
    ] {
        assert!(human.contains(line), "{line}: {human}");
    }
    let marks = String::from_utf8(output.stderr).expect("UTF-8");
    let directory = root.file_name().expect("name").to_str().expect("UTF-8");
    let feature = format!("::error file={directory}/specs/01-shipping.feature.md,line=5,");
    assert!(marks.contains(&feature), "{marks}");
    let lean = format!("::error file={directory}/formal/Specs/Shipping.lean,line=");
    assert!(marks.contains(&lean), "{marks}");
}

#[test]
fn an_unproved_rule_is_named_by_its_title() {
    // The stub, which the forbidden scan stops, and a proof that Lean rejects.
    let broken = "theorem rule_1_large_orders_ship_free (input : SpecInput) :
    (evaluate input).fee = 0 := by
  simp [evaluate]";
    for (rule, stage) in [("", "forbiddenScan"), (broken, "lakeBuild")] {
        let project = project(FEATURE, MODEL, rule);
        let root = project.path();
        let Some(report) = failing(root, &["--proof-only"], 11) else {
            return;
        };
        assert_eq!(report["failedStage"], stage, "{report}");
        let first = &report["diagnostics"][0];
        assert_eq!(first["code"], "BP203", "{report}");
        assert_eq!(first["rule"], "Large orders ship free", "{report}");
        assert_eq!(
            first["spec"],
            json!({"file": "specs/01-shipping.feature.md", "line": 3})
        );
        assert_eq!(first["lean"]["file"], "formal/Specs/Shipping.lean");
    }
}

#[test]
fn a_model_that_does_not_compile_comes_before_the_scenarios_it_breaks() {
    let project = project(FEATURE, &MODEL.replace("100", "\"100\""), RULE);
    let root = project.path();
    let Some(report) = failing(root, &["--proof-only"], 11) else {
        return;
    };
    let first = &report["diagnostics"][0];
    assert_eq!(first["code"], "BP202", "{report}");
    let line = line_of(root, "formal/Specs/Shipping.lean", "\"100\"");
    assert_eq!(first["lean"]["line"], line, "{report}");
}

#[test]
fn an_unproved_openspec_requirement_is_named_in_its_own_file() {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    let spec = "openspec/specs/shipping/spec.md";
    write(
        &root.join(spec),
        "# shipping Specification

## Purpose

Price orders.

## Requirements

### Requirement: Large orders ship free

The system SHALL ship large orders for free.

#### Scenario: Large order

- **GIVEN** total is 2500
- **THEN** fee is 0
",
    );
    write(&root.join("formal/lean-toolchain"), &toolchain());
    write(
        &root.join(".bluffproof.toml"),
        "[openspec]\ncapabilities = [\"shipping\"]\n",
    );
    let compiled = run(root, &["compile", "--no-agents", "--lang", "python"]);
    assert!(compiled.status.success(), "{compiled:?}");
    let Some(report) = failing(root, &["--proof-only"], 11) else {
        return;
    };
    let first = &report["diagnostics"][0];
    assert_eq!(first["rule"], "Large orders ship free", "{report}");
    let line = line_of(root, spec, "### Requirement");
    assert_eq!(first["spec"], json!({"file": spec, "line": line}));
}

/// A project whose Python suite charges 7 for an order of exactly 100.
fn off_by_one() -> tempfile::TempDir {
    python_project(">")
}

/// A project whose Python suite ships free when `total <compare> 100`.
fn python_project(compare: &str) -> tempfile::TempDir {
    let project = project(FEATURE, MODEL, RULE);
    let test = project.path().join("tests/test_01_shipping_oracle.py");
    let source = fs::read_to_string(&test).expect("generated test");
    let (harness, rest) = source
        .split_once("# END GENERATED PARITY HARNESS\n")
        .expect("harness block");
    let at = rest
        .find("# BEGIN GENERATED PARITY TESTS\n")
        .expect("tests block");
    let adapter = format!(
        "def evaluate(value):\n    return {{\"fee\": 0 if value[\"total\"] {compare} 100 else 7}}\n"
    );
    write(
        &test,
        &format!(
            "{harness}# END GENERATED PARITY HARNESS\n\n\n{adapter}\n\n{}",
            &rest[at..]
        ),
    );
    project
}

#[test]
fn an_omega_failure_is_a_proof_error_and_not_a_counterexample() {
    let rule = "theorem rule_1_large_orders_ship_free (input : SpecInput) :
    (evaluate input).fee = 0 ↔ input.total ≥ 100 := by
  omega";
    let project = project(FEATURE, MODEL, rule);
    let root = project.path();
    let Some(report) = failing(root, &["--proof-only"], 11) else {
        return;
    };
    let first = &report["diagnostics"][0];
    assert_eq!(first["code"], "BP203", "{report}");
    assert_eq!(first["counterexample"], Value::Null, "{report}");
    let line = line_of(root, "formal/Specs/Shipping.lean", "  omega");
    assert_eq!(
        first["lean"],
        json!({"file": "formal/Specs/Shipping.lean", "line": line})
    );
    let output = bluffproof(root)
        .expect("Lean toolchain")
        .args(["verify", "--proof-only"])
        .output()
        .expect("run verify");
    let human = String::from_utf8(output.stdout).expect("UTF-8");
    assert!(human.contains("possible counterexample"), "{human}");
    assert!(!human.contains("Counterexample ("), "{human}");
    assert!(!human.contains("  Input: "), "{human}");
}

#[test]
fn a_run_without_comparisons_is_not_a_pass() {
    let project = python_project(">=");
    let root = project.path();
    let verify = |args: &[&str]| {
        let mut verify = bluffproof(root)?;
        let output = verify
            .args(["verify", "--format", "json"])
            .args(args)
            .output()
            .expect("run verify");
        let report = report(&output);
        assert_eq!(output.status.code(), Some(0), "{report}");
        assert_eq!(report["passed"], true, "{report}");
        assert_matches_schema(&report);
        Some(report)
    };
    let Some(checked) = verify(&["--require-suites"]) else {
        return;
    };
    assert_eq!(checked["decision"], "passed", "{checked}");
    let count = checked["comparisons"].as_u64().expect("comparisons");
    assert!(count > 100, "{checked}");
    assert_eq!(checked["specs"][0]["comparisons"], count, "{checked}");
    assert_eq!(
        checked["suites"][0]["suiteReportedComparisons"], count,
        "{checked}"
    );

    let empty = tempfile::tempdir().expect("proof cache");
    let empty = empty.path().display().to_string();
    let proofs = verify(&["--proof-only", "--proof-cache", &empty]).expect("Lean toolchain");
    assert_eq!(proofs["proofCache"]["used"], false, "{proofs}");
    fs::remove_file(root.join(".bluffproof.toml")).expect("remove the config");
    fs::remove_dir_all(root.join("tests")).expect("remove the suite");
    let no_suite = verify(&[]).expect("Lean toolchain");
    for report in [proofs, no_suite] {
        assert_eq!(report["decision"], "not_checked", "{report}");
        assert_eq!(report["comparisons"], 0, "{report}");
        assert_eq!(report["specs"][0]["comparisons"], 0, "{report}");
    }
    let required = failing(root, &["--require-suites"], 13).expect("Lean toolchain");
    assert_eq!(required["comparisons"], 0, "{required}");
}

/// The generated test has a handler like this too, which is no reason for a warning.
#[test]
fn an_adapter_that_hides_errors_gets_a_warning_and_no_failure() {
    let project = python_project(">=");
    let root = project.path();
    let verify = |format: &str| {
        let output = bluffproof(root)?
            .args(["verify", "--require-suites", "--format", format])
            .output()
            .expect("run verify");
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        Some(output)
    };
    let Some(output) = verify("json") else {
        return;
    };
    assert_eq!(report(&output)["warnings"], Value::Null, "{output:?}");

    let test = "tests/test_01_shipping_oracle.py";
    let source = fs::read_to_string(root.join(test)).expect("generated test");
    let honest = "    return {\"fee\": 0 if value[\"total\"] >= 100 else 7}\n";
    let hidden =
        format!("    try:\n    {honest}    except Exception:\n        return {{\"fee\": 0}}\n");
    write(&root.join(test), &source.replacen(honest, &hidden, 1));
    let line = line_of(root, test, "    except Exception:");
    let expected = format!("{test}:{line}: this code catches every error");
    let report = report(&verify("json").expect("Lean toolchain"));
    assert_matches_schema(&report);
    assert_eq!(report["decision"], "passed", "{report}");
    let warnings = report["warnings"].as_array().expect("warnings");
    assert_eq!(warnings.len(), 1, "{report}");
    assert!(
        warnings[0].as_str().expect("text").starts_with(&expected),
        "{report}"
    );
    let output = verify("human").expect("Lean toolchain");
    let human = String::from_utf8(output.stdout).expect("UTF-8");
    assert!(human.contains(&format!("  Warning: {expected}")), "{human}");
}

#[test]
fn a_parity_failure_carries_the_shrunk_counterexample() {
    let project = off_by_one();
    let root = project.path();
    let Some(report) = failing(root, &["--require-suites"], 13) else {
        return;
    };
    assert_eq!(report["failedStage"], "oracleParity");
    let first = &report["diagnostics"][0];
    assert_eq!(first["code"], "BP301", "{report}");
    let found = &first["counterexample"];
    assert_eq!(found["input"], json!({"total": 100}), "{report}");
    assert_eq!(found["expected"], json!({"fee": 0}));
    assert_eq!(found["actual"], json!({"fee": 7}));
    assert_eq!(found["suite"], "Python");
    assert!(found["seed"].is_u64(), "{report}");
    assert_eq!(first["rule"], "Large orders ship free");
    assert_eq!(first["spec"]["line"], 3);
    let model = line_of(root, "formal/Specs/Shipping.lean", "def evaluate ");
    assert_eq!(first["lean"]["line"], model, "{report}");
    assert!(
        report["nextAction"].as_str().is_some_and(
            |next| next.ends_with("`bluffproof verify --suite Python --require-suites`.")
        ),
        "{report}"
    );
}

#[test]
fn a_suite_that_prints_a_megabyte_gives_a_short_report_and_a_complete_log() {
    let project = off_by_one();
    let root = project.path();
    let mut noisy = String::from("import sys, unittest\n\n\nclass Noise(unittest.TestCase):\n");
    let _ = write!(
        noisy,
        "    def test_noise(self):\n        for at in range(12000):\n            print('noise', at, 'x' * 60)\n        print('y' * 200000)\n        print('last noise')\n"
    );
    write(&root.join("tests/test_00_noise.py"), &noisy);
    let Some(report) = failing(root, &["--require-suites"], 13) else {
        return;
    };
    assert_eq!(
        report["diagnostics"][0]["counterexample"]["input"],
        json!({"total": 100})
    );
    let log = root.join(report["logPath"].as_str().expect("log path"));
    let log = fs::read_to_string(log).expect("log");
    assert!(log.len() > 1_000_000, "{}", log.len());
    assert!(log.contains("noise 6000 ") && log.contains("last noise"));

    let output = bluffproof(root)
        .expect("Lean toolchain")
        .args(["verify", "--require-suites"])
        .output()
        .expect("run verify");
    assert_eq!(output.status.code(), Some(13));
    assert!(output.stdout.len() < LIMIT, "{}", output.stdout.len());
    let human = String::from_utf8(output.stdout).expect("UTF-8");
    let shown = human
        .find("Counterexample (Python suite)\n  Input: {\"total\":100}\n  Expected: {\"fee\":0}\n  Actual: {\"fee\":7}\n")
        .expect("counterexample");
    assert!(shown < human.find("details:").expect("details"), "{human}");
}

#[test]
fn a_suite_that_fails_without_an_input_is_not_called_a_mismatch() {
    let project = project(FEATURE, MODEL, RULE);
    let root = project.path();
    write(
        &root.join(".bluffproof.toml"),
        "[suites.Broken]\ncommand = [\"sh\", \"-c\", \"echo 'error: no such module'; exit 3\"]\n[suites.Silent]\ncommand = [\"true\"]\n",
    );
    // The scaffolded adapter would stop the run before any suite.
    let test = root.join("tests/test_01_shipping_oracle.py");
    fs::remove_file(test).expect("remove generated test");
    let Some(report) = failing(root, &["--require-suites"], 13) else {
        return;
    };
    let codes: Vec<_> = report["diagnostics"]
        .as_array()
        .expect("diagnostics")
        .iter()
        .map(|found| found["code"].as_str().expect("code"))
        .collect();
    assert_eq!(codes, ["BP302", "BP303"], "{report}");
    let message = report["diagnostics"][0]["message"]
        .as_str()
        .expect("message");
    assert!(message.contains("error: no such module"), "{message}");
}

#[test]
fn a_refused_report_path_is_reported_as_json_too() {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join("formal/lakefile.toml"), "");
    let args = [
        "verify",
        "--format",
        "json",
        "--output",
        "formal/report.json",
    ];
    let output = run(root, &args);
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    let report = report(&output);
    assert_matches_schema(&report);
    assert_eq!(report["diagnostics"][0]["code"], "BP013", "{report}");
    assert_eq!(report["decision"], "error", "{report}");
    assert!(!root.join("formal/report.json").exists());
}

#[test]
fn compile_and_agents_report_json_with_their_exit_codes() {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join("Cargo.toml"), "[package]\nname = \"app\"\n");
    let feature = root.join("specs/01-shipping.feature.md");
    write(&feature, FEATURE);
    let json = |args: &[&str], code: i32| {
        let output = run(root, args);
        assert_eq!(output.status.code(), Some(code), "{args:?}: {output:?}");
        let report = report(&output);
        assert_matches_schema(&report);
        assert_eq!(report["passed"], code == 0, "{report}");
        report
    };

    let check = ["compile", "--check", "--format", "json"];
    let report = json(&check, 10);
    assert_eq!(report["diagnostics"][0]["code"], "BP102", "{report}");
    assert_eq!(report["nextAction"], "Run `bluffproof compile`.");

    let report = json(&["compile", "--format", "json"], 0);
    let created = report["created"].as_array().expect("created");
    assert!(
        created.contains(&json!("formal/Specs/Shipping.lean")),
        "{report}"
    );
    json(&check, 0);
    json(&["agents", "--check", "--format", "json"], 0);

    fs::remove_file(root.join("AGENTS.md")).expect("remove agent file");
    let report = json(&["agents", "--check", "--format", "json"], 10);
    assert_eq!(report["diagnostics"][0]["code"], "BP104");
    assert_eq!(
        report["diagnostics"][0]["message"],
        "AGENTS.md is missing or out of date"
    );
    assert_eq!(json(&["agents", "--format", "json"], 0)["agentFiles"], 1);

    // A model that reads a field the feature no longer has.
    fill(root, MODEL, RULE);
    write(&feature, &FEATURE.replace("total", "sum"));
    let report = json(&["compile", "--format", "json"], 10);
    let first = &report["diagnostics"][0];
    assert_eq!(first["code"], "BP103", "{report}");
    let line = line_of(root, "formal/Specs/Shipping.lean", "input.total ≥ 100 then");
    assert_eq!(
        first["lean"],
        json!({"file": "formal/Specs/Shipping.lean", "line": line})
    );

    write(
        &feature,
        &FEATURE.replace("* Then fee is 0\n", "* Then nothing\n"),
    );
    let report = json(&check, 2);
    let first = &report["diagnostics"][0];
    assert_eq!(first["code"], "BP101", "{report}");
    assert_eq!(first["spec"]["file"], "specs/01-shipping.feature.md");
    assert_eq!(first["spec"]["line"], 8, "{report}");
}

#[test]
fn a_fresh_run_names_the_files_of_the_project() {
    let project = project(FEATURE, &MODEL.replace("else 7", "else 8"), RULE);
    let root = project.path();
    let feature = "specs/01-shipping.feature.md";
    let fresh = |code: i32, id: &str| {
        let report = failing(root, &["--fresh", "--proof-only"], code)?;
        assert_eq!(report["diagnostics"][0]["code"], id, "{report}");
        assert!(!report.to_string().contains("bluffproof-fresh"), "{report}");
        Some(report)
    };
    let Some(wrong) = fresh(12, "BP211") else {
        return;
    };
    let line = line_of(root, feature, "Scenario: Small order");
    assert_eq!(
        wrong["diagnostics"][0]["spec"],
        json!({"file": feature, "line": line})
    );
    write(&root.join(feature), &FEATURE.replace("40", "41"));
    fresh(10, "BP102");
    let inside = root.join("saved").display().to_string();
    let args = ["--fresh", "--proof-only", "--save-proofs", &inside];
    let unsaved = failing(root, &args, 2).expect("Lean toolchain");
    assert_eq!(unsaved["diagnostics"][0]["code"], "BP016", "{unsaved}");
    // A link could lead back to prepared build output, so nothing is judged.
    let planted = root.join("specs/link");
    std::os::unix::fs::symlink("/etc/hosts", planted).expect("link");
    let refused = fresh(1, "BP001").expect("Lean toolchain");
    assert_eq!(refused["decision"], "error", "{refused}");
}

/// The elan directory the other tests use, or `None` when it is not known.
fn elan_home() -> Option<PathBuf> {
    let local = workspace_root().join(".elan");
    let set = ["BLUFFPROOF_ELAN_HOME", "ELAN_HOME"].map(std::env::var_os);
    let home = std::env::var_os("HOME").map(|home| Path::new(&home).join(".elan"));
    std::iter::once(local)
        .chain(set.into_iter().flatten().map(PathBuf::from))
        .chain(home)
        .find(|home| home.join("bin/lake").is_file())
        .and_then(|home| home.canonicalize().ok())
}

#[test]
fn a_toolchain_in_the_project_is_named_as_untrusted() {
    let Some(home) = elan_home() else {
        lean_support::lean_unavailable("a toolchain in the project");
        return;
    };
    let project = project(FEATURE, MODEL, RULE);
    let root = project.path();
    git_support::git(root, &["init", "-q"]);
    let verify = |elan: &Path, args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_bluffproof"))
            .current_dir(root)
            .env("CI", "true")
            .env("BLUFFPROOF_ELAN_HOME", elan)
            .args(["verify", "--proof-only"])
            .args(args)
            .output()
            .expect("run verify")
    };
    let output = verify(&home, &["--format", "json"]);
    let trusted = report(&output);
    assert!(output.status.success(), "{trusted}");
    assert_matches_schema(&trusted);
    let path = trusted["toolchainPath"].as_str().expect("path");
    assert!(Path::new(path).join("bin/lean").is_file(), "{path}");
    assert_eq!(trusted["toolchainInProject"], Value::Null, "{trusted}");

    // `toolchain --local` is supported, so the run passes and says so. A link counts too.
    let planted = root.join(".elan");
    std::os::unix::fs::symlink(&home, &planted).expect("link");
    let output = verify(&planted, &["--format", "json"]);
    let local = report(&output);
    assert!(output.status.success(), "{local}");
    assert_matches_schema(&local);
    assert_eq!(local["toolchainInProject"], true, "{local}");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("toolchain is inside the project"),
        "{stderr}"
    );
    for (format, expected) in [("human", "Warning: "), ("markdown", "untrusted")] {
        let output = verify(&planted, &["--format", format]);
        let text = String::from_utf8_lossy(&output.stdout);
        let line = text.lines().find(|line| line.contains(expected));
        let line = line.unwrap_or_else(|| panic!("{format}: {text}"));
        assert!(line.contains("toolchain is inside the project"), "{line}");
    }

    let output = verify(&planted, &["--fresh", "--format", "json"]);
    let refused = report(&output);
    assert!(!output.status.success(), "{refused}");
    assert_eq!(refused["diagnostics"][0]["code"], "BP012", "{refused}");

    // The top of the repository counts, not only the package.
    let inner = root.join("inner");
    fs::create_dir(&inner).expect("create");
    for path in ["formal", "specs", ".bluffproof.toml", "tests"] {
        fs::rename(root.join(path), inner.join(path)).expect("move");
    }
    let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(&inner)
        .env("CI", "true")
        .env("BLUFFPROOF_ELAN_HOME", &planted)
        .args(["verify", "--proof-only", "--fresh", "--format", "json"])
        .output()
        .expect("run verify");
    assert_eq!(report(&output)["diagnostics"][0]["code"], "BP012");
}

#[test]
fn a_parity_test_that_cargo_does_not_run_fails_verification() {
    let project = python_project(">=");
    let root = project.path();
    let compiled = run(root, &["compile", "--no-agents", "--lang", "rust"]);
    assert!(compiled.status.success(), "{compiled:?}");
    write(
        &root.join("Cargo.toml"),
        "[package]\nname = \"x\"\nversion = \"0.1.0\"\nautotests = false\n\n[[test]]\nname = \"01_shipping_oracle\"\npath = \"tests/fake.rs\"\n",
    );
    let Some(report) = failing(root, &[], 13) else {
        return;
    };
    assert_eq!(report["diagnostics"][0]["code"], "BP304", "{report}");
    let message = report["diagnostics"][0]["message"].as_str().unwrap();
    assert!(
        message.contains("Cargo does not run the parity test tests/01_shipping_oracle.rs"),
        "{message}"
    );
}

#[test]
fn check_approved_and_plan_share_the_fields_of_every_report() {
    let project = git_support::init(&[]);
    let root = project.path();
    git_support::write(root, "formal/lakefile.toml", "name = \"formal\"\n");
    git_support::write(root, "specs/01-shipping.feature.md", FEATURE);
    let approved = git_support::commit(root);
    let json = |args: &[&str], code: i32| {
        let output = run(root, &[args, &["--format", "json"]].concat());
        let report = git_support::json(&output);
        assert_eq!(output.status.code(), Some(code), "{report}");
        assert_matches_schema(&report);
        report
    };
    let same = json(&["check-approved", "--commit", &approved], 0);
    assert_eq!(same["diagnostics"], json!([]), "{same}");
    assert_eq!(
        json(&["plan", "--base", &approved], 0)["decision"],
        "not_needed"
    );

    git_support::write(root, "specs/01-shipping.feature.md", "changed");
    let different = json(&["check-approved", "--commit", &approved], 15);
    assert_eq!(different["diagnostics"][0]["code"], "BP402", "{different}");
    let needed = json(&["plan", "--base", &approved], 0);
    assert_eq!(needed["decision"], "needs_proof", "{needed}");

    for args in [
        ["check-approved", "--commit", "main"],
        ["plan", "--base", "missing"],
    ] {
        let failed = json(&args, 2);
        assert_eq!(failed["decision"], "error", "{failed}");
        assert_eq!(failed["diagnostics"][0]["code"], "BP015", "{failed}");
    }
}

#[test]
fn doctor_lists_every_problem_as_json() {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join("formal/lakefile.toml"), "");
    write(
        &root.join(".bluffproof.toml"),
        "[suites.one]\ncommand = [\"no-such-runner-1\"]\n[suites.two]\ncommand = [\"no-such-runner-2\"]\n",
    );
    let output = run(root, &["doctor", "--format", "json"]);
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    let report = report(&output);
    assert_matches_schema(&report);
    let messages = report["diagnostics"].to_string();
    for runner in ["no-such-runner-1", "no-such-runner-2"] {
        assert!(messages.contains(runner), "{report}");
    }
}

#[test]
fn the_action_summary_keeps_reports_inside_a_code_block() {
    let script = workspace_root().join("scripts/action/summary.sh");
    if !script.is_file() {
        return;
    }
    let dir = tempfile::tempdir().expect("work dir");
    let path = |name: &str| dir.path().join(name);
    let body = "a\n````\n<img src=x>\n@someone\n````\n";
    write(&path("report"), body);
    write(&path("diff.md"), "### Spec diff\n");
    for (format, expected) in [
        (
            "human",
            format!("### Spec diff\n\n`````text\n{body}\n`````\n"),
        ),
        (
            "json",
            format!("### Spec diff\n\n`````json\n{body}\n`````\n"),
        ),
        ("pr-comment", format!("### Spec diff\n\n{body}")),
    ] {
        let summary = path(format);
        let status = Command::new("bash")
            .arg(&script)
            .env("FORMAT", format)
            .env("REPORT_PATH", path("report"))
            .env("SPEC_DIFF_PATH", path("diff.md"))
            .env("GITHUB_STEP_SUMMARY", &summary)
            .status()
            .expect("run script");
        assert!(status.success());
        assert_eq!(fs::read_to_string(&summary).expect("summary"), expected);
    }
}

/// Fifty features are more than a failed report keeps of a list.
fn project_with_many_features() -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("temp dir");
    fs::create_dir_all(dir.path().join("specs")).expect("specs");
    for number in 10..60 {
        fs::write(
            dir.path().join(format!("specs/{number}-echo{number}.feature.md")),
            format!(
                "# Feature: Echo {number}\n## Scenario: s\n- Given a is {number}\n- Then b is {number}\n"
            ),
        )
        .expect("feature");
    }
    assert!(
        Command::new("git")
            .current_dir(dir.path())
            .args(["init", "-q"])
            .status()
            .expect("git")
            .success()
    );
    dir
}

#[test]
fn a_passing_report_keeps_every_entry() {
    let project = project_with_many_features();
    let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(project.path())
        .args(["compile", "--no-agents", "--format", "json"])
        .output()
        .expect("run bluffproof");
    let report: Value = serde_json::from_slice(&output.stdout).expect("a report");
    assert_eq!(report["passed"], true, "{report}");
    assert_eq!(report["features"].as_array().map(Vec::len), Some(50));
    assert!(report.get("omitted").is_none(), "{report}");
    assert_matches_schema(&report);
}

#[test]
fn every_kind_of_prove_report_matches_the_schema() {
    let sorry = |fee: u32| {
        format!(
            "theorem rule_1_large_orders_ship_free (input : SpecInput) :\n    (evaluate input).fee ≤ {fee} := by\n  sorry"
        )
    };
    for (rule, status, code) in [
        (sorry(7), "written", 0),
        (sorry(6), "false", 11),
        (RULE.to_owned(), "proved", 0),
        (String::new(), "unstated", 11),
    ] {
        let project = project(FEATURE, MODEL, &rule);
        let Some(mut prove) = bluffproof(project.path()) else {
            return;
        };
        let output = prove
            .args(["prove", "--format", "json"])
            .output()
            .expect("run prove");
        let report = report(&output);
        assert_eq!(output.status.code(), Some(code), "{report:#}");
        assert_eq!(report["specs"][0]["rules"][0]["status"], status);
        assert_matches_schema(&report);
    }
    let project = project(FEATURE, MODEL, "axiom free : 1 = 2");
    let output = bluffproof(project.path())
        .expect("Lean was there")
        .args(["prove", "--format", "json"])
        .output()
        .expect("run prove");
    let report = report(&output);
    assert_eq!(report["result"], "error", "{report:#}");
    assert_matches_schema(&report);
}
