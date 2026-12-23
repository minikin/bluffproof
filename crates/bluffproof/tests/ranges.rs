//! `@range` and the constants of the production code, from the feature to the report of `verify`.
#![cfg(unix)]

mod lean_support;

use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use lean_support::{bluffproof, missing_lean_is_fatal, report, toolchain, write};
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
    let constants = &passed["codeConstants"][0];
    assert_eq!(constants["spec"], "Timer", "{passed:#}");
    assert_eq!(constants["skippedFiles"], 0, "{constants}");
    // The three adapters and the file that each of them imports.
    assert_eq!(constants["files"], 6, "{constants}");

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
    let project = timer();
    let root = project.path();
    let Some(mut run) = bluffproof(root) else {
        return;
    };
    write(
        &root.join(".bluffproof.toml"),
        "[suites.probe]\ncommand = [\"sh\", \"-c\", \"for n in 525600 525601; do printf '{\\\"spec\\\":\\\"timer\\\",\\\"input\\\":{\\\"minutes\\\":%s,\\\"unit\\\":\\\"a\\\"}}\\n' $n | $BLUFFPROOF_ORACLE_BIN > out-$n.txt 2>&1; done; exit 1\"]\n",
    );
    let output = run.args(["verify"]).output().expect("run verify");
    let read = |name: &str| {
        fs::read_to_string(root.join(name)).unwrap_or_else(|err| panic!("{err}: {output:?}"))
    };
    let inside: Value = serde_json::from_str(read("out-525600.txt").trim()).expect("JSON");
    assert!(inside.to_string().contains("31536000"), "{inside}");
    let outside = read("out-525601.txt");
    assert!(
        outside.contains("field 'payload.minutes' is 525601, outside its range 0..525600"),
        "{outside}"
    );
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
