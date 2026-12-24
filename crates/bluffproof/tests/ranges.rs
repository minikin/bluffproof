//! `@range` and the constants of the production code, from the feature to the report of `verify`.
#![cfg(unix)]

mod lean_support;
mod report_schema;

use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use lean_support::{bluffproof, missing_lean_is_fatal, report, toolchain, write};
use report_schema::assert_matches_schema;
use serde_json::{Value, json};

const TIMER: &str = "@slug(01-timer) @range(minutes, 0..525600)
Feature: Timer
  Rule: The seconds are the minutes times the unit
    Scenario: One hour
      Given minutes is 60 and unit is short
      Then seconds is 3600
";

const MODEL: &str = "def evaluate (input : SpecInput) : SpecOutput :=
  { seconds := input.minutes * 60 }";

const RULE: &str = "theorem rule_1_the_seconds_are_the_minutes_times_the_unit (input : SpecInput) :
    (evaluate input).seconds = input.minutes * 60 := by
  simp [evaluate]";

/// Wrong at 777, and for the unit `promo-x`. Right only for numbers that a `u32` holds.
const TIMER_RS: &str = "pub fn seconds(minutes: u32, unit: &str) -> u32 {
    if BUG && (minutes == 777 || unit == \"promo-x\") { 1 } else { minutes * 60 }
}
const BUG: bool = false;
";

const TIMER_TS: &str = "const bug = false;
export function seconds(minutes: number, unit: string): number {
  if (minutes < 0 || minutes >= 2 ** 32) throw new Error('not a u32');
  return bug && (minutes === 777 || unit === 'promo-x') ? 1 : minutes * 60;
}
";

const TIMER_PY: &str = "BUG = False


def seconds(minutes, unit):
    assert 0 <= minutes < 2**32
    if BUG and (minutes == 777 or unit == 'promo-x'):
        return 1
    return minutes * 60
";

const SUITES: &str = r#"[suites.Rust]
command = ["cargo", "test"]
[suites.TypeScript]
command = ["node", "--experimental-strip-types", "--test", "tests/*.test.ts"]
[suites.Python]
command = ["python3", "-m", "unittest", "discover", "-s", "tests"]
"#;

fn compile(root: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(root)
        .args(["compile", "--no-agents"])
        .args(args)
        .output()
        .expect("run compile")
}

/// Puts `adapter` between the generated blocks.
fn connect(path: &Path, comment: &str, adapter: &str) {
    let source = fs::read_to_string(path).expect("generated parity test");
    let end = format!("{comment} END GENERATED PARITY HARNESS\n");
    let begin = format!("{comment} BEGIN GENERATED PARITY TESTS\n");
    let (harness, rest) = source.split_once(&end).expect("harness block");
    let (_, tests) = rest.split_once(&begin).expect("tests block");
    fs::write(path, format!("{harness}{end}\n{adapter}\n\n{begin}{tests}")).expect("adapter");
}

/// A project with a proven model and an implementation in each language.
fn timer() -> tempfile::TempDir {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join("specs/01-timer.feature"), TIMER);
    write(&root.join("formal/lean-toolchain"), &toolchain());
    write(
        &root.join("Cargo.toml"),
        "[package]\nname = \"timer\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n",
    );
    write(&root.join("package.json"), "{\"type\":\"module\"}\n");
    write(&root.join("src/lib.rs"), "pub mod timer;\n");
    write(&root.join("src/timer.rs"), TIMER_RS);
    write(&root.join("src/timer.ts"), TIMER_TS);
    write(&root.join("src/timer.py"), TIMER_PY);
    let locked = Command::new("cargo")
        .current_dir(root)
        .arg("generate-lockfile")
        .status()
        .expect("run cargo");
    assert!(locked.success());
    for language in ["rust", "ts", "python"] {
        let output = compile(root, &["--lang", language]);
        assert!(output.status.success(), "{output:?}");
    }
    write(&root.join(".bluffproof.toml"), SUITES);
    let spec = root.join("formal/Specs/Timer.lean");
    let source = fs::read_to_string(&spec).expect("compiled module");
    let start = source.find("def evaluate").expect("evaluator stub");
    let end = source.find("-- BEGIN GENERATED WIRE").expect("wire block");
    let source = format!("{}{MODEL}\n\n{}", &source[..start], &source[end..]);
    let start = source.find("theorem rule_1").expect("rule stub");
    let end = source.rfind("end Specs.Timer").expect("namespace end");
    let source = format!("{}{RULE}\n\n{}", &source[..start], &source[end..]);
    fs::write(&spec, source).expect("model and proof");
    connect(
        &root.join("tests/01_timer_oracle.rs"),
        "//",
        "use timer::timer::seconds;

fn evaluate(input: &Json) -> Json {
    let Json::Object(fields) = input else { panic!(\"an object\") };
    let (Json::Nat(minutes), Json::String(unit)) = (&fields[\"minutes\"], &fields[\"unit\"]) else {
        panic!(\"a number and a text\");
    };
    let minutes = u32::try_from(*minutes).expect(\"a u32\");
    Json::Object([(\"seconds\".to_owned(), Json::Nat(seconds(minutes, unit).into()))].into())
}",
    );
    connect(
        &root.join("tests/01_timer.oracle.test.ts"),
        "//",
        "import { seconds } from '../src/timer.ts';

function evaluate(input: Json): Json {
  const { minutes, unit } = input as { minutes: number; unit: string };
  return { seconds: seconds(minutes, unit) };
}",
    );
    connect(
        &root.join("tests/test_01_timer_oracle.py"),
        "#",
        "from src.timer import seconds


def evaluate(value):
    return {'seconds': seconds(value['minutes'], value['unit'])}
",
    );
    project
}

fn verify(root: &Path, args: &[&str]) -> Option<Output> {
    let output = bluffproof(root)?
        .arg("verify")
        .args(args)
        .env("CARGO_TARGET_DIR", root.join("target"))
        .env_remove("BLUFFPROOF_PARITY_SEED")
        .output()
        .expect("run verify");
    Some(output)
}

fn missing_node() -> bool {
    let runs = Command::new("node")
        .args(["-e", "process.exit(process.features.typescript ? 0 : 1)"])
        .status()
        .is_ok_and(|status| status.success());
    assert!(
        runs || !missing_lean_is_fatal(std::env::var_os("CI").as_deref()),
        "Node with TypeScript support is required in CI"
    );
    !runs
}

#[test]
fn a_range_and_a_constant_in_the_code_reach_every_language_and_the_report() {
    if missing_node() {
        return;
    }
    let project = timer();
    let root = project.path();
    let Some(output) = verify(root, &["--require-suites", "--format", "json"]) else {
        return;
    };
    let passed = report(&output);
    assert_eq!(passed["decision"], "passed", "{passed:#}");
    let range = json!({
        "spec": "Timer", "field": "minutes", "min": 0, "max": 525_600, "input": true, "output": false
    });
    assert_eq!(passed["ranges"], json!([range]));
    assert_eq!(passed["strength"][0]["status"], "scored", "{passed:#}");
    assert_matches_schema(&passed);
    let constants = &passed["codeConstants"][0];
    assert_eq!(constants["spec"], "Timer", "{passed:#}");
    assert_eq!(constants["skippedFiles"], 0, "{constants}");
    // The three adapters, the file that each of them imports, and the root of the Rust crate.
    assert_eq!(constants["files"], 7, "{constants}");

    // A branch on a number or a text that the feature and the model do not have.
    for file in ["src/timer.rs", "src/timer.ts", "src/timer.py"] {
        let path = root.join(file);
        let source = fs::read_to_string(&path).expect("source");
        let bug = source.replace("bug = false", "bug = true");
        let bug = bug.replace("bool = false", "bool = true");
        fs::write(&path, bug.replace("BUG = False", "BUG = True")).expect("bug");
    }
    let output = verify(root, &["--require-suites", "--format", "json"]).expect("Lean toolchain");
    let failed = report(&output);
    let suites = failed["suites"].as_array().expect("suites");
    assert_eq!(suites.len(), 3, "{failed:#}");
    for suite in suites {
        assert_eq!(suite["passed"], false, "{suite}");
        let detail = suite["detail"].as_str().expect("detail");
        assert!(
            detail.contains("\"minutes\":777") || detail.contains("promo-x"),
            "{detail}"
        );
    }
    assert_eq!(failed["ranges"], passed["ranges"]);

    // The proofs hold for every number, so a run without suites names the range too.
    let output = verify(root, &["--proof-only"]).expect("Lean toolchain");
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success(), "{output:?}");
    assert!(
        text.contains(
            "Range: Timer compares `minutes` only from 0 to 525600; nothing outside is compared"
        ),
        "{text}"
    );
    let output = verify(root, &["--proof-only", "--format", "pr-comment"]).expect("Lean toolchain");
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(text.contains("> Ranges: Timer compares"), "{text}");
}

#[test]
fn the_oracle_refuses_numbers_outside_a_range() {
    let project = small(DIAL, DIAL_MODEL, DIAL_RULE, DIAL_PY);
    let root = project.path();
    let Some(mut run) = bluffproof(root) else {
        return;
    };
    let cases = [
        ("9", "{\"y\":9}"),
        ("10", "field 'payload.x' is 10, outside its range 0..9"),
        ("1.0", "containing '.'"),
        ("1e0", "containing 'e'"),
        ("1e3", "containing 'e'"),
        ("-1", "error"),
        ("-0", "'-0'"),
        ("\"5\"", "error"),
        ("null", "error"),
        ("true", "error"),
        ("9007199254740992", "error"),
        ("99999999999999999999999999", "error"),
    ];
    let requests: Vec<_> = (cases.iter())
        .map(|(x, _)| format!("{{\"spec\":\"timer\",\"input\":{{\"x\":{x},\"on\":true}}}}\n"))
        .collect();
    write(&root.join("requests"), &requests.concat());
    write(
        &root.join(".bluffproof.toml"),
        "[suites.probe]\ncommand = [\"sh\", \"-c\", \"$BLUFFPROOF_ORACLE_BIN < requests > replies; exit 1\"]\n",
    );
    let output = run.args(["verify"]).output().expect("run verify");
    let replies =
        fs::read_to_string(root.join("replies")).unwrap_or_else(|err| panic!("{err}: {output:?}"));
    let replies: Vec<_> = replies.lines().collect();
    assert_eq!(replies.len(), cases.len(), "{replies:?}");
    for ((x, wanted), reply) in cases.iter().zip(replies) {
        assert!(reply.contains(wanted), "{x}: {reply}");
        assert_eq!(*x == "9", !reply.contains("error"), "{x}: {reply}");
    }
}

#[test]
fn a_scenario_or_a_range_that_cannot_hold_stops_compile() {
    for (from, to, message) in [
        ("0..525600", "0..59", "60"),
        ("0..525600", "9..0", "holds no number"),
        ("minutes, 0", "hours, 0", "hours"),
    ] {
        let project = tempfile::tempdir().expect("project");
        let root = project.path();
        write(
            &root.join("specs/01-timer.feature"),
            &TIMER.replace(from, to),
        );
        let output = compile(root, &[]);
        let text = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && text.contains(message), "{text}");
        assert!(!root.join("formal").exists());
    }
}

/// A project in Python with one module `Timer`.
fn small(feature: &str, model: &str, rule: &str, code: &str) -> tempfile::TempDir {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join("specs/01-timer.feature"), feature);
    write(&root.join("formal/lean-toolchain"), &toolchain());
    write(&root.join("src/timer.py"), code);
    let output = compile(root, &["--lang", "python"]);
    assert!(output.status.success(), "{output:?}");
    write(
        &root.join(".bluffproof.toml"),
        "[suites.Python]\ncommand = [\"python3\", \"-m\", \"unittest\", \"discover\", \"-s\", \"tests\"]\n",
    );
    let spec = root.join("formal/Specs/Timer.lean");
    let source = fs::read_to_string(&spec).expect("compiled module");
    let start = source.find("def evaluate").expect("evaluator stub");
    let end = source.find("-- BEGIN GENERATED WIRE").expect("wire block");
    let source = format!("{}{model}\n\n{}", &source[..start], &source[end..]);
    let start = source.find("theorem rule_1").expect("rule stub");
    let end = source.rfind("end Specs.Timer").expect("namespace end");
    let source = format!("{}{rule}\n\n{}", &source[..start], &source[end..]);
    fs::write(&spec, source).expect("model and proof");
    connect(
        &root.join("tests/test_01_timer_oracle.py"),
        "#",
        "from src.timer import evaluate",
    );
    project
}

fn verify_json(root: &Path) -> Option<Value> {
    Some(report(&verify(
        root,
        &["--require-suites", "--format", "json"],
    )?))
}

const DIAL: &str = "@slug(01-timer) @range(x, 0..9)
Feature: Timer
  Rule: Y is x
    Scenario: One
      Given x is 5 and on is true
      Then y is 5
";
const DIAL_MODEL: &str = "def evaluate (input : SpecInput) : SpecOutput :=
  { y := input.x }";
const DIAL_RULE: &str = "theorem rule_1_y_is_x (input : SpecInput) :
    (evaluate input).y = input.x := by
  simp [evaluate]";
const DIAL_PY: &str = "def evaluate(value):
    return {'y': value['x']}
";

#[test]
fn a_model_that_leaves_the_range_of_its_output_is_named_as_the_cause() {
    let feature = DIAL.replace("@range(x, 0..9)", "@range(y, 0..10)");
    let project = small(&feature, DIAL_MODEL, DIAL_RULE, DIAL_PY);
    let Some(failed) = verify_json(project.path()) else {
        return;
    };
    assert_eq!(failed["decision"], "failed", "{failed:#}");
    let found = &failed["diagnostics"][0];
    let message = found["message"].as_str().expect("message");
    assert!(
        message.contains("the model's own result `y` is 11, outside its range 0..10")
            && message.contains("nothing about your code"),
        "{message}"
    );
    let hint = found["hint"].as_str().expect("hint");
    assert!(
        hint.contains("`evaluate` in the Lean model") && !hint.contains("Fix the implementation"),
        "{hint}"
    );
}

#[test]
fn a_full_comparison_of_a_range_leaves_nothing_out() {
    let project = small(DIAL, DIAL_MODEL, DIAL_RULE, DIAL_PY);
    let root = project.path();
    let Some(passed) = verify_json(root) else {
        return;
    };
    assert_eq!(passed["decision"], "passed", "{passed:#}");
    // Ten numbers and a switch.
    assert!(
        passed["comparisons"].as_u64().expect("count") >= 20,
        "{passed:#}"
    );
    assert_eq!(passed["codeConstants"], Value::Null);

    // An adapter that keeps the test from most combinations.
    let test = root.join("tests/test_01_timer_oracle.py");
    let source = fs::read_to_string(&test).expect("test");
    let adapter = "from src.timer import evaluate";
    let skips = "from src.timer import evaluate as real
import unittest


def evaluate(value):
    if value['x'] == 7:
        raise unittest.SkipTest('seven')
    return real(value)";
    fs::write(&test, source.replace(adapter, skips)).expect("adapter");
    let failed = verify_json(root).expect("Lean toolchain");
    assert_eq!(failed["decision"], "failed", "{failed:#}");

    // Changes to what `compile` wrote, in the test and in the oracle.
    for (path, from, to) in [
        ("tests/test_01_timer_oracle.py", "7", "6"),
        ("formal/Specs/Timer.lean", "number ≤ 9", "number ≤ 8"),
    ] {
        let path = root.join(path);
        fs::write(&test, &source).expect("test");
        let whole = fs::read_to_string(&path).expect("generated file");
        assert!(whole.contains(from), "{whole}");
        fs::write(&path, whole.replacen(from, to, 1)).expect("edit");
        let failed = verify_json(root).expect("Lean toolchain");
        assert_eq!(failed["failedStage"], "specDiscovery", "{failed:#}");
        fs::write(&path, whole).expect("restore");
    }
}
