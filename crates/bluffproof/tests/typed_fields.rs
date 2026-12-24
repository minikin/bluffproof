//! Signed integers and optional values from the feature to the parity suites, with real Lean.
#![cfg(unix)]

mod lean_support;

use std::fmt::Write as _;
use std::fs;
use std::os::unix::fs::symlink;
use std::path::Path;
use std::process::Command;

use lean_support::{bluffproof, report, toolchain, workspace_root, write};
use serde_json::Value;

/// No scenario is at the floor, and none has a null limit.
const ACCOUNT: &str = "@slug(01-account) @int(balance, change) @optional(limit, owed)
Feature: Account changes
  Rule: The balance never falls below the overdraft
    Scenario: Withdrawal into the overdraft
      Given balance is 10, change is -30, limit is 100
      Then accepted is true, balance is -20, owed is 20
    Scenario: Withdrawal past the overdraft
      Given balance is 10, change is -500, limit is 1000
      Then accepted is false, balance is 10, owed is null

  Rule: Without a limit only the overdraft refuses a withdrawal
    Scenario: Withdrawal over the limit
      Given balance is 200, change is -90, limit is 80
      Then accepted is false, balance is 200, owed is null
";

/// Balances are capped, because a larger output has no wire form. `overdraft` is built from other
/// numbers, so a boundary at -50 is found only by evaluating it.
const ACCOUNT_MODEL: &str = "def overdraft : Int := -(10 * 5)

def most : Int := 1000000

def withinLimit (change : Int) : Option Nat → Bool
  | none => true
  | some limit => decide (-change ≤ limit)

def evaluate (input : SpecInput) : SpecOutput :=
  let next := input.balance + input.change
  if overdraft ≤ next ∧ next ≤ most ∧ withinLimit input.change input.limit = true then
    { accepted := true, balance := next, owed := if next < 0 then some next.natAbs else none }
  else
    { accepted := false, balance := input.balance, owed := none }";

const ACCOUNT_PROOFS: &str =
    "theorem rule_1_the_balance_never_falls_below_the_overdraft (input : SpecInput)
    (h : -50 ≤ input.balance) : -50 ≤ (evaluate input).balance := by
  unfold evaluate overdraft most
  by_cases both : -(10 * 5) ≤ input.balance + input.change ∧
      input.balance + input.change ≤ 1000000 ∧ withinLimit input.change input.limit = true
  · simp only [both, and_self, ite_true]; omega
  · simp only [both, ite_false]; exact h

theorem rule_2_without_a_limit_only_the_overdraft_refuses_a_withdrawal (input : SpecInput)
    (h : input.limit = none) (small : input.balance + input.change ≤ 1000000) :
    (evaluate input).accepted = true ↔ -50 ≤ input.balance + input.change := by
  by_cases floor : -50 ≤ input.balance + input.change <;>
    simp [evaluate, overdraft, most, h, small, withinLimit, floor]
";

/// Every place a signed or optional value can be in, copied from the input to the output.
const COPY: &str = r#"@slug(02-copy) @int(delta, deltas) @optional(owner, nick, mood, notes, notes[], delta) @enum(mood: good, bad)
Feature: Copy
  Rule: The output is the input
    Scenario: Everything is present
      Given this value:
        """json
        {"delta": -7, "deltas": [-1, 0, 2], "notes": ["a", null], "mood": "good",
         "owner": {"nick": "Ada", "delta": 3, "age": 40}}
        """
      Then the copy is:
        """json
        {"delta": -7, "deltas": [-1, 0, 2], "notes": ["a", null], "mood": "good",
         "owner": {"nick": "Ada", "delta": 3, "age": 40}}
        """
    Scenario: Everything is absent
      Given this value:
        """json
        {"delta": null, "deltas": [], "notes": null, "mood": null, "owner": null}
        """
      Then the copy is:
        """json
        {"delta": null, "deltas": [], "notes": null, "mood": null, "owner": null}
        """
"#;

const COPY_MODEL: &str = "def copyMood : SpecInput_Mood_Enum → SpecOutput_Mood_Enum
  | .good => .good
  | .bad => .bad

def copyOwner (owner : SpecInput_Owner) : SpecOutput_Owner :=
  { nick := owner.nick, delta := owner.delta, age := owner.age }

def evaluate (input : SpecInput) : SpecOutput :=
  { delta := input.delta, deltas := input.deltas, notes := input.notes
    mood := input.mood.map copyMood, owner := input.owner.map copyOwner }";

const COPY_PROOFS: &str = "theorem rule_1_the_output_is_the_input (input : SpecInput) :
    (evaluate input).delta = input.delta ∧ (evaluate input).notes = input.notes := by
  simp [evaluate]
";

/// Six inputs, so parity compares all of them.
const FINITE: &str = "@slug(03-access) @enum(role: admin, guest) @optional(role, reason) @int(code)
Feature: Access
  Rule: Nobody gets in without a role
    Scenario: Admin
      Given role is admin and active is true
      Then code is 0 and reason is null
    Scenario: Nobody
      Given role is null and active is true
      Then code is -1 and reason is \"no role\"
";

const FINITE_MODEL: &str = "def evaluate (input : SpecInput) : SpecOutput :=
  match input.role with
  | some .admin => { code := 0, reason := none }
  | some .guest => { code := if input.active then 0 else -2, reason := none }
  | none => { code := -1, reason := some \"no role\" }";

const FINITE_PROOFS: &str = "theorem rule_1_nobody_gets_in_without_a_role (input : SpecInput)
    (h : input.role = none) : (evaluate input).code = -1 := by
  simp [evaluate, h]
";

/// A number with a range in every place, copied from the input to the output.
const RANGED: &str = r#"@slug(04-ranged) @int(shift, shifts) @optional(level, owner, spare)
@range(minutes, 0..525600) @range(shift, -5..70000) @range(shifts, -900..-3)
@range(scores, 10..2000) @range(level, 1..3) @range(spare, 7..9007199254740991)
Feature: Ranged
  Rule: The output is the input
    Scenario: Everything is present
      Given this value:
        """json
        {"minutes": 60, "shift": -1, "shifts": [-7, -3], "scores": [10, 11], "spare": 8,
         "free": 1, "owner": {"level": 2, "minutes": 3}}
        """
      Then the copy is:
        """json
        {"minutes": 60, "shift": -1, "shifts": [-7, -3], "scores": [10, 11], "spare": 8,
         "free": 1, "owner": {"level": 2, "minutes": 3}}
        """
"#;

const RANGED_MODEL: &str = "def copyOwner (owner : SpecInput_Owner) : SpecOutput_Owner :=
  { level := owner.level, minutes := owner.minutes }

def evaluate (input : SpecInput) : SpecOutput :=
  { minutes := input.minutes, shift := input.shift, shifts := input.shifts
    scores := input.scores, spare := input.spare, free := input.free
    owner := input.owner.map copyOwner }";

const RANGED_PROOFS: &str = "theorem rule_1_the_output_is_the_input (input : SpecInput) :
    (evaluate input).minutes = input.minutes ∧ (evaluate input).shift = input.shift := by
  simp [evaluate]
";

/// The adapters stop on a number outside its range, and with a bug they are wrong at one end.
const RUST_RANGED: &str = r#"fn number(input: &Json, name: &str) -> i64 {
    let Json::Object(fields) = input else { panic!("an object") };
    match &fields[name] {
        Json::Nat(value) => i64::try_from(*value).expect("number"),
        Json::Int(value) => *value,
        other => panic!("{name}: {other:?}"),
    }
}

fn evaluate(input: &Json) -> Json {
    let bug = std::env::var("TYPES_BUG").unwrap_or_default();
    let (minutes, shift) = (number(input, "minutes"), number(input, "shift"));
    assert!((0..=525_600).contains(&minutes) && (-5..=70_000).contains(&shift));
    let Json::Object(mut fields) = input.clone() else { panic!("an object") };
    if let Json::Array(scores) = &fields["scores"] {
        assert!(scores.iter().all(|score| matches!(score, Json::Nat(10..=2000))));
    }
    if let Json::Array(shifts) = &fields["shifts"] {
        assert!(shifts.iter().all(|shift| matches!(shift, Json::Int(-900..=-3))));
    }
    assert!(matches!(fields["spare"], Json::Null | Json::Nat(7..)));
    if fields["owner"] != Json::Null {
        assert!((0..=525_600).contains(&number(&fields["owner"], "minutes")));
    }
    if bug == "range" && minutes == 525_600 {
        fields.insert("minutes".into(), Json::Nat(0));
    }
    Json::Object(fields)
}"#;

const TYPESCRIPT_RANGED: &str = "function evaluate(input: Json): Json {
  type Owner = { level: number | null; minutes: number };
  const value = input as {
    minutes: number; shift: number; shifts: number[]; scores: number[]; spare: number | null;
    owner: Owner | null;
  };
  const inside = (low: number, item: number, high: number) => {
    if (!(low <= item && item <= high)) throw new Error(`${item} is outside`);
  };
  inside(0, value.minutes, 525600);
  inside(-5, value.shift, 70000);
  for (const shift of value.shifts) inside(-900, shift, -3);
  for (const score of value.scores) inside(10, score, 2000);
  if (value.spare !== null) inside(7, value.spare, Number.MAX_SAFE_INTEGER);
  if (value.owner) inside(0, value.owner.minutes, 525600);
  if (value.owner && value.owner.level !== null) inside(1, value.owner.level, 3);
  const wrong = process.env.TYPES_BUG === 'range' && value.minutes === 525600;
  return { ...(input as { [key: string]: Json }), minutes: wrong ? 0 : value.minutes };
}";

const PYTHON_RANGED: &str = "
def evaluate(value):
    owner = value['owner'] or {'level': None, 'minutes': 0}
    assert 0 <= value['minutes'] <= 525600 and -5 <= value['shift'] <= 70000
    assert all(-900 <= shift <= -3 for shift in value['shifts'])
    assert all(10 <= score <= 2000 for score in value['scores'])
    assert value['spare'] is None or 7 <= value['spare'] <= 9007199254740991
    assert 0 <= owner['minutes'] <= 525600 and owner['level'] in (None, 1, 2, 3)
    wrong = os.environ.get('TYPES_BUG') == 'range' and value['minutes'] == 525600
    return {**value, 'minutes': 0 if wrong else value['minutes']}
";

/// Eight inputs, so parity compares all of them.
const FINITE_RANGED: &str = "@slug(05-dial) @int(step) @range(step, -1..2)
Feature: Dial
  Rule: The dial turns by the step
    Scenario: Up
      Given step is 2 and locked is false
      Then turned is true
    Scenario: Locked
      Given step is 2 and locked is true
      Then turned is false
";

const FINITE_RANGED_MODEL: &str = "def evaluate (input : SpecInput) : SpecOutput :=
  { turned := input.step != 0 && !input.locked }";

const FINITE_RANGED_PROOFS: &str =
    "theorem rule_1_the_dial_turns_by_the_step (input : SpecInput) (h : input.step ≠ 0) :
    (evaluate input).turned = !input.locked := by
  simp [evaluate, h]
";

const RUST_DIAL: &str = r#"fn evaluate(input: &Json) -> Json {
    let Json::Object(fields) = input else { panic!("an object") };
    let Json::Int(step @ -1..=2) = fields["step"] else { panic!("{input:?}") };
    let turned = step != 0 && fields["locked"] == Json::Bool(false);
    Json::Object(BTreeMap::from([("turned".into(), Json::Bool(turned))]))
}"#;

const TYPESCRIPT_DIAL: &str = "function evaluate(input: Json): Json {
  const { step, locked } = input as { step: number; locked: boolean };
  return { turned: step !== 0 && !locked };
}";

const PYTHON_DIAL: &str = "
def evaluate(value):
    return {'turned': value['step'] != 0 and not value['locked']}
";

const RUST: &str = r#"pub fn change(balance: i64, change: i64, limit: Option<u64>) -> (bool, i64) {
    let bug = std::env::var("TYPES_BUG").unwrap_or_default();
    let next = balance + change;
    let floor = if bug == "floor" { -49 } else { -50 };
    let limit = if bug == "null" { Some(limit.unwrap_or(0)) } else { limit };
    let within = limit.is_none_or(|limit| i128::from(-change) <= i128::from(limit));
    if next >= floor && next <= 1_000_000 && within { (true, next) } else { (false, balance) }
}
"#;

// For a balance of 0 this returns -0, which is not a bug.
const TYPESCRIPT: &str =
    "export function change(balance: number, change: number, limit: number | null) {
  const bug = process.env.TYPES_BUG;
  const next = balance + change;
  const floor = bug === 'floor' ? -49 : -50;
  const most = bug === 'null' ? (limit ?? 0) : (limit ?? Infinity);
  const accepted = next >= floor && next <= 1000000 && -change <= most;
  return { accepted, balance: -(0 - (accepted ? next : balance)) };
}
";

const PYTHON: &str = "import os


def change(balance, change, limit):
    bug = os.environ.get('TYPES_BUG')
    after = balance + change
    floor = -49 if bug == 'floor' else -50
    if bug == 'null':
        limit = limit or 0
    accepted = floor <= after <= 1000000 and (limit is None or -change <= limit)
    return accepted, after if accepted else balance
";

const RUST_ACCOUNT: &str = r#"fn evaluate(input: &Json) -> Json {
    let Json::Object(fields) = input else {
        return Json::Null;
    };
    let (Json::Int(balance), Json::Int(change)) = (&fields["balance"], &fields["change"]) else {
        return Json::Null;
    };
    let limit = if let Json::Nat(limit) = &fields["limit"] { Some(*limit) } else { None };
    let (accepted, balance) = types::change(*balance, *change, limit);
    let owed = if accepted && balance < 0 { Json::Nat(balance.unsigned_abs()) } else { Json::Null };
    Json::Object(BTreeMap::from([
        ("accepted".into(), Json::Bool(accepted)),
        ("balance".into(), Json::Int(balance)),
        ("owed".into(), owed),
    ]))
}"#;

const TYPESCRIPT_ACCOUNT: &str = "import { change } from '../src/account.ts';

function evaluate(input: Json): Json {
  const account = input as { balance: number; change: number; limit: number | null };
  const { accepted, balance } = change(account.balance, account.change, account.limit);
  return { accepted, balance, owed: accepted && balance < 0 ? -balance : null };
}";

const PYTHON_ACCOUNT: &str = "
def evaluate(value):
    from account import change
    accepted, balance = change(value['balance'], value['change'], value['limit'])
    return {'accepted': accepted, 'balance': balance, 'owed': -balance if accepted and balance < 0 else None}
";

// A signed field may hold `Json::Nat`, because both variants are the same JSON.
const RUST_ACCESS: &str = r#"fn evaluate(input: &Json) -> Json {
    let Json::Object(fields) = input else {
        return Json::Null;
    };
    let (code, reason) = match (&fields["role"], &fields["active"]) {
        (Json::Null, _) => (Json::Int(-1), Json::String("no role".into())),
        (Json::String(role), Json::Bool(false)) if role == "guest" => (Json::Int(-2), Json::Null),
        _ => (Json::Nat(0), Json::Null),
    };
    Json::Object(BTreeMap::from([("code".into(), code), ("reason".into(), reason)]))
}"#;

const TYPESCRIPT_ACCESS: &str = "function evaluate(input: Json): Json {
  const { role, active } = input as { role: string | null; active: boolean };
  if (role === null) return { code: -1, reason: 'no role' };
  return { code: role === 'guest' && !active ? -2 : 0, reason: null };
}";

const PYTHON_ACCESS: &str = "
def evaluate(value):
    if value['role'] is None:
        return {'code': -1, 'reason': 'no role'}
    return {'code': -2 if value['role'] == 'guest' and not value['active'] else 0, 'reason': None}
";

/// Puts `adapter` between the generated blocks.
fn connect(path: &Path, comment: &str, adapter: &str) {
    let source = fs::read_to_string(path).unwrap_or_else(|err| panic!("{}: {err}", path.display()));
    let end = format!("{comment} END GENERATED PARITY HARNESS\n");
    let begin = format!("{comment} BEGIN GENERATED PARITY TESTS\n");
    let (harness, rest) = source.split_once(&end).expect("harness block");
    let (_, tests) = rest.split_once(&begin).expect("tests block");
    fs::write(path, format!("{harness}{end}\n{adapter}\n\n{begin}{tests}")).expect("adapter");
}

/// Replaces the placeholder model and the rule stubs of `module`.
fn model(root: &Path, module: &str, model: &str, proofs: &str) {
    let spec = root.join(format!("formal/Specs/{module}.lean"));
    let source = fs::read_to_string(&spec).expect("compiled module");
    let start = source.find("def evaluate").expect("evaluator stub");
    let end = source.find("-- BEGIN GENERATED WIRE").expect("wire block");
    let source = format!("{}{model}\n\n{}", &source[..start], &source[end..]);
    let start = source.find("-- Rule 1").expect("rule stub");
    let end = source
        .rfind(&format!("end Specs.{module}"))
        .expect("namespace end");
    fs::write(
        &spec,
        format!("{}{proofs}\n{}", &source[..start], &source[end..]),
    )
    .expect("model and proofs");
}

fn python() -> Option<String> {
    [workspace_root().join(".venv/bin/python"), "python3".into()]
        .into_iter()
        .find(|python| {
            Command::new(python)
                .args(["-c", "import hypothesis"])
                .output()
                .is_ok_and(|output| output.status.success())
        })
        .map(|path| path.to_str().expect("python path").to_owned())
}

fn node_runs_typescript() -> bool {
    Command::new("node")
        .args(["-e", "process.exit(process.features.typescript ? 0 : 1)"])
        .status()
        .is_ok_and(|status| status.success())
}

/// A project that tests Rust, TypeScript and Python, with or without property libraries.
fn project(features: &[(&str, &str)], python: &str, libraries: bool) -> tempfile::TempDir {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    for (slug, source) in features {
        write(&root.join(format!("specs/{slug}.feature")), source);
    }
    let (proptest, fast_check, hypothesis) = if libraries {
        (
            "[dev-dependencies]\nproptest = \"1\"\n",
            "{\"type\":\"module\",\"devDependencies\":{\"fast-check\":\"*\"}}\n",
            "\"hypothesis\"",
        )
    } else {
        ("", "{\"type\":\"module\"}\n", "")
    };
    write(
        &root.join("Cargo.toml"),
        &format!(
            "[package]\nname = \"types\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n{proptest}"
        ),
    );
    write(&root.join("src/lib.rs"), "");
    // A lockfile that the first run wrote would count as a change during verification.
    let locked = Command::new("cargo")
        .current_dir(root)
        .arg("generate-lockfile")
        .status()
        .expect("run cargo");
    assert!(locked.success());
    write(&root.join("package.json"), fast_check);
    write(
        &root.join("pyproject.toml"),
        &format!(
            "[project]\nname = \"types\"\nversion = \"0.1.0\"\ndependencies = [{hypothesis}]\n"
        ),
    );
    write(&root.join("formal/lean-toolchain"), &toolchain());
    let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(root)
        .args(["compile", "--no-agents"])
        .output()
        .expect("run compile");
    assert!(output.status.success(), "{output:?}");
    write(
        &root.join(".bluffproof.toml"),
        &format!(
            "[suites.Rust]\ncommand = [\"cargo\", \"test\"]
[suites.TypeScript]\ncommand = [\"node\", \"--experimental-strip-types\", \"--test\", \"tests/*.test.ts\"]
[suites.Python]\ncommand = [{python:?}, \"-m\", \"unittest\", \"discover\", \"-s\", \"tests\"]\n"
        ),
    );
    if libraries {
        symlink(
            workspace_root().join("node_modules"),
            root.join("node_modules"),
        )
        .expect("link Node dependencies");
    }
    project
}

/// Runs `verify` with `TYPES_BUG` set to `bug`, and returns whether it passed and its report.
fn verify(root: &Path, bug: &str) -> Option<(bool, Value)> {
    let output = bluffproof(root)?
        .args(["verify", "--require-suites", "--format", "json"])
        .env("TYPES_BUG", bug)
        // Projects that share a target directory can run each other's test binaries.
        .env("CARGO_TARGET_DIR", root.join("target"))
        .env_remove("BLUFFPROOF_PARITY_SEED")
        .output()
        .expect("run verify");
    Some((output.status.success(), report(&output)))
}

fn suite_details(report: &Value) -> Vec<(&str, &str)> {
    let suites = report["suites"].as_array().expect("suites");
    assert_eq!(suites.len(), 3, "{report}");
    (suites.iter())
        .map(|suite| {
            assert_eq!(suite["passed"], false, "{suite}");
            let text = |key: &str| suite[key].as_str().expect("text");
            (text("language"), text("detail"))
        })
        .collect()
}

fn check_every_language(python: &str, libraries: bool) {
    let project = project(
        &[
            ("01-account", ACCOUNT),
            ("02-copy", COPY),
            ("03-access", FINITE),
            ("04-ranged", RANGED),
            ("05-dial", FINITE_RANGED),
        ],
        python,
        libraries,
    );
    let root = project.path();
    model(root, "Account", ACCOUNT_MODEL, ACCOUNT_PROOFS);
    model(root, "Copy", COPY_MODEL, COPY_PROOFS);
    model(root, "Access", FINITE_MODEL, FINITE_PROOFS);
    model(root, "Ranged", RANGED_MODEL, RANGED_PROOFS);
    model(root, "Dial", FINITE_RANGED_MODEL, FINITE_RANGED_PROOFS);
    write(&root.join("src/lib.rs"), RUST);
    write(&root.join("src/account.ts"), TYPESCRIPT);
    write(&root.join("src/account.py"), PYTHON);
    for (slug, rust, typescript, python) in [
        (
            "01_account",
            RUST_ACCOUNT,
            TYPESCRIPT_ACCOUNT,
            PYTHON_ACCOUNT,
        ),
        (
            "02_copy",
            "fn evaluate(input: &Json) -> Json {\n    input.clone()\n}",
            "function evaluate(input: Json): Json {\n  return input;\n}",
            "\ndef evaluate(value):\n    return value\n",
        ),
        ("03_access", RUST_ACCESS, TYPESCRIPT_ACCESS, PYTHON_ACCESS),
        ("04_ranged", RUST_RANGED, TYPESCRIPT_RANGED, PYTHON_RANGED),
        ("05_dial", RUST_DIAL, TYPESCRIPT_DIAL, PYTHON_DIAL),
    ] {
        let tests = root.join("tests");
        connect(&tests.join(format!("{slug}_oracle.rs")), "//", rust);
        connect(
            &tests.join(format!("{slug}.oracle.test.ts")),
            "//",
            typescript,
        );
        connect(&tests.join(format!("test_{slug}_oracle.py")), "#", python);
    }
    let Some((passed, report)) = verify(root, "") else {
        return;
    };
    assert!(passed, "{report:#}");

    // The implementation is wrong only at the end of a range, and shrinking stays inside.
    let (passed, report) = verify(root, "range").expect("Lean toolchain");
    assert!(!passed, "{report}");
    let smallest = "{\"free\":0,\"minutes\":525600,\"owner\":null,\"scores\":[],\"shift\":0,\"shifts\":[],\"spare\":null}\n";
    suite_details(&report);
    // Every language saved the same input, because an equal line is not added again.
    let ranged = root.join("specs/corpus/04-ranged.jsonl");
    let saved = fs::read_to_string(&ranged).expect("saved failing input");
    assert_eq!(saved, smallest);
    // A saved input outside a range that somebody narrowed later stops the run.
    write(&ranged, &smallest.replace("525600", "525601"));
    let (passed, report) = verify(root, "").expect("Lean toolchain");
    assert!(!passed);
    let reason = report["failureExcerpt"].as_str().expect("reason");
    assert!(
        reason.contains("input.minutes is not a whole number in its range 0..525600"),
        "{reason}"
    );
    fs::remove_file(&ranged).expect("remove corpus");

    // The implementation treats an absent limit as a limit of 0.
    let (passed, report) = verify(root, "null").expect("Lean toolchain");
    assert!(!passed, "{report}");
    for (name, detail) in suite_details(&report) {
        assert!(
            detail.contains("counterexample input: {\"balance\":0,\"change\":-1,\"limit\":null}\n"),
            "{name}: {detail}"
        );
    }
    let corpus = root.join("specs/corpus/01-account.jsonl");
    assert_eq!(
        fs::read_to_string(&corpus).expect("saved failing input"),
        "{\"balance\":0,\"change\":-1,\"limit\":null}\n"
    );
    fs::remove_file(&corpus).expect("remove corpus");

    // The implementation is wrong only at a balance of -50.
    let (passed, report) = verify(root, "floor").expect("Lean toolchain");
    assert!(!passed, "{report}");
    suite_details(&report);
    let saved = fs::read_to_string(&corpus).expect("saved failing inputs");
    for line in saved.lines() {
        let input: Value = serde_json::from_str(line).expect("input");
        let sum = input["balance"].as_i64().zip(input["change"].as_i64());
        assert_eq!(sum.map(|(old, change)| old + change), Some(-50), "{line}");
    }
    // The corpus with negative numbers is an input of the next run.
    let (passed, report) = verify(root, "").expect("Lean toolchain");
    assert!(passed, "{report:#}");
}

fn missing(what: &str) {
    assert!(
        !lean_support::missing_lean_is_fatal(std::env::var_os("CI").as_deref()),
        "{what} is required in CI"
    );
    eprintln!("skipping: {what} is required");
}

#[test]
fn signed_and_optional_fields_hold_in_every_language_without_property_libraries() {
    if !node_runs_typescript() {
        return missing("Node with TypeScript support");
    }
    check_every_language("python3", false);
}

#[test]
fn signed_and_optional_fields_hold_in_every_language_with_property_libraries() {
    let fast_check = workspace_root().join("node_modules/fast-check/package.json");
    if !(node_runs_typescript() && fast_check.is_file()) {
        return missing("the workspace Node dependencies");
    }
    let Some(python) = python() else {
        return missing("Hypothesis");
    };
    check_every_language(&python, true);
}

const ARITHMETIC: &str = "@slug(arithmetic) @int(x, y, ratio)
Feature: Lean arithmetic
  Rule: The quotient times the divisor is at most the dividend
    Scenario: Whole results
      Given a is 9, b is 3, x is 8, y is 2
      Then difference is 6, quotient is 3, ratio is 4
";

const ARITHMETIC_MODEL: &str = "def evaluate (input : SpecInput) : SpecOutput :=
  { difference := input.a - input.b, quotient := input.a / input.b, ratio := input.x / input.y }";

const ARITHMETIC_PROOFS: &str =
    "theorem rule_1_the_quotient_times_the_divisor_is_at_most_the_dividend (input : SpecInput) :
    (evaluate input).quotient * input.b ≤ input.a := by
  simpa [evaluate] using Nat.div_mul_le_self input.a input.b
";

const RUST_ARITHMETIC: &str = r#"fn evaluate(input: &Json) -> Json {
    let Json::Object(fields) = input else {
        return Json::Bool(false);
    };
    let (Json::Nat(a), Json::Nat(b)) = (&fields["a"], &fields["b"]) else {
        return Json::Bool(false);
    };
    let (Json::Int(x), Json::Int(y)) = (&fields["x"], &fields["y"]) else {
        return Json::Bool(false);
    };
    let bug = std::env::var("TYPES_BUG").unwrap_or_default();
    let difference = if bug == "subtract" { a - b } else { a.saturating_sub(*b) };
    let quotient = if bug == "zero" { a / b } else { a.checked_div(*b).unwrap_or(0) };
    let ratio = match (y, bug.as_str()) {
        (0, _) => 0,
        (_, "divide") => x / y,
        _ => x.div_euclid(*y),
    };
    Json::Object(BTreeMap::from([
        ("difference".into(), Json::Nat(difference)),
        ("quotient".into(), Json::Nat(quotient)),
        ("ratio".into(), Json::Int(ratio)),
    ]))
}"#;

const TYPESCRIPT_ARITHMETIC: &str = "function evaluate(input: Json): Json {
  const { a, b, x, y } = input as { a: number; b: number; x: number; y: number };
  const bug = process.env.TYPES_BUG;
  const euclid = () => {
    const [n, d] = [BigInt(x), BigInt(y)];
    return Number(n % d < 0n ? n / d - (d > 0n ? 1n : -1n) : n / d);
  };
  const whole = (n: number, d: number) => (n - n % d) / d;
  const quotient = bug === 'zero' ? whole(a, b) : b === 0 ? 0 : whole(a, b);
  const ratio = y === 0 ? 0 : bug === 'divide' ? whole(x, y) : euclid();
  return { difference: bug === 'subtract' ? a - b : Math.max(0, a - b), quotient, ratio };
}";

const PYTHON_ARITHMETIC: &str = "
def evaluate(value):
    a, b, x, y = (value[key] for key in 'abxy')
    bug = os.environ.get('TYPES_BUG')
    euclid = 0 if y == 0 else (x - x % abs(y)) // y
    return {
        'difference': a - b if bug == 'subtract' else max(0, a - b),
        'quotient': a // b if bug == 'zero' or b else 0,
        'ratio': x // y if bug == 'divide' and y else euclid,
    }
";

/// The three places where Lean's arithmetic differs from that of the languages it is compared
/// with. The model is the expected side, so native arithmetic has to fail.
#[test]
fn native_arithmetic_that_differs_from_lean_is_caught_in_every_language() {
    if !node_runs_typescript() {
        return missing("Node with TypeScript support");
    }
    let project = project(&[("arithmetic", ARITHMETIC)], "python3", false);
    let root = project.path();
    model(root, "Arithmetic", ARITHMETIC_MODEL, ARITHMETIC_PROOFS);
    let tests = root.join("tests");
    connect(&tests.join("arithmetic_oracle.rs"), "//", RUST_ARITHMETIC);
    connect(
        &tests.join("arithmetic.oracle.test.ts"),
        "//",
        TYPESCRIPT_ARITHMETIC,
    );
    connect(
        &tests.join("test_arithmetic_oracle.py"),
        "#",
        PYTHON_ARITHMETIC,
    );
    let Some((passed, report)) = verify(root, "") else {
        return;
    };
    assert!(passed, "{report:#}");
    for bug in ["subtract", "zero", "divide"] {
        let (passed, report) = verify(root, bug).expect("Lean toolchain");
        assert!(!passed, "{bug}: {report}");
        for (name, detail) in suite_details(&report) {
            assert!(
                detail.contains("counterexample input: "),
                "{bug}: {name}: {detail}"
            );
        }
        fs::remove_dir_all(root.join("specs/corpus")).expect("remove corpus");
    }
}

const AUDITED: &str = "@slug(audited) @int(delta, total) @optional(limit, left)
Feature: Audited
  Rule: The total is the change
    Scenario: Decrease
      Given delta is -3 and limit is 4
      Then total is -3 and left is 1
    Scenario: No limit
      Given delta is 2 and limit is null
      Then total is 2 and left is null
";

const AUDITED_MODEL: &str = "def evaluate (input : SpecInput) : SpecOutput :=
  { total := input.delta, left := input.limit.map fun limit => (limit - input.delta.natAbs : Nat) }";

const USEFUL: &[(&str, &str, &str, &str)] = &[
    (
        "negative",
        "(h : input.delta < 0)",
        "(evaluate input).total < 0",
        "simpa [evaluate] using h",
    ),
    (
        "between",
        "(low : -5 ≤ input.delta) (high : input.delta ≤ -5)",
        "(evaluate input).total = -5",
        "simp only [evaluate]; omega",
    ),
    (
        "absent",
        "(h : input.limit = none)",
        "(evaluate input).left = none",
        "simp [evaluate, h]",
    ),
    (
        "present",
        "(limit : Nat) (h : input.limit = some limit) (zero : input.delta = 0)",
        "(evaluate input).left = some limit",
        "simp [evaluate, h, zero]",
    ),
    (
        "is_some",
        "(h : input.limit.isSome = true)",
        "(evaluate input).left.isSome = true",
        "simpa [evaluate] using h",
    ),
    (
        "not_none",
        "(h : input.limit ≠ none)",
        "(evaluate input).left ≠ none",
        "simpa [evaluate] using h",
    ),
];

const CONTRADICTORY: &[(&str, &str)] = &[
    ("sign", "(low : 0 < input.delta) (high : input.delta < 0)"),
    ("gap", "(low : -5 < input.delta) (high : input.delta < -4)"),
    (
        "none_and_some",
        "(limit : Nat) (h : input.limit = none) (other : input.limit = some limit)",
    ),
    (
        "none_and_is_some",
        "(h : input.limit = none) (other : input.limit.isSome = true)",
    ),
    (
        "neither",
        "(h : input.limit ≠ none) (other : ∀ limit, input.limit ≠ some limit)",
    ),
    (
        "is_none_and_is_some",
        "(h : input.limit.isNone = true) (other : input.limit.isSome = true)",
    ),
    (
        "two_values",
        "(h : input.limit = some 1) (other : input.limit = some 2)",
    ),
];

const TAUTOLOGICAL: &[(&str, &str)] = &[
    (
        "any_sign",
        "(evaluate input).total < 0 ∨ 0 ≤ (evaluate input).total",
    ),
    (
        "none_or_some",
        "(evaluate input).left = none ∨ (evaluate input).left.isSome = true",
    ),
    (
        "none_or_exists",
        "(evaluate input).left = none ∨ ∃ left, (evaluate input).left = some left",
    ),
    (
        "is_none_or_is_some",
        "(evaluate input).left.isNone = true ∨ (evaluate input).left.isSome = true",
    ),
];

/// The vacuity audit of one theorem per entry: `(name, hypotheses, conclusion, proof)`.
fn audit(theorems: &[(&str, &str, &str, &str)]) -> Option<(bool, Value)> {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join("specs/audited.feature"), AUDITED);
    write(&root.join("formal/lean-toolchain"), &toolchain());
    let mut command = bluffproof(root)?;
    command.args(["compile", "--no-agents"]);
    let mut compile = || {
        let output = command.output().expect("run compile");
        assert!(output.status.success(), "{output:?}");
    };
    compile();
    let mut proofs = String::from(
        "theorem rule_1_the_total_is_the_change (input : SpecInput) :
    (evaluate input).total = input.delta := by
  simp [evaluate]
",
    );
    for (name, hypotheses, conclusion, proof) in theorems {
        writeln!(
            proofs,
            "\ntheorem {name} (input : SpecInput) {hypotheses} :\n    {conclusion} := by\n  {proof}"
        )
        .expect("write theorem");
    }
    model(root, "Audited", AUDITED_MODEL, &proofs);
    // Lists the new theorems in AuditedCheck.lean.
    compile();
    let output = bluffproof(root)?
        .args(["verify", "--proof-only", "--format", "json"])
        .output()
        .expect("run verify");
    Some((output.status.success(), report(&output)))
}

#[test]
fn the_vacuity_audit_reads_signed_and_optional_hypotheses() {
    let Some((passed, report)) = audit(USEFUL) else {
        return;
    };
    assert!(passed, "{report:#}");

    let close = "rcases input with ⟨delta, limit⟩; cases limit <;> simp_all <;> omega";
    let mut theorems: Vec<_> = CONTRADICTORY
        .iter()
        .map(|(name, hypotheses)| (*name, *hypotheses, "(evaluate input).total = 1", close))
        .collect();
    theorems.extend(TAUTOLOGICAL.iter().map(|(name, conclusion)| {
        (
            *name,
            "",
            *conclusion,
            "first | omega | (cases (evaluate input).left <;> simp)",
        )
    }));
    let (passed, report) = audit(&theorems).expect("Lean toolchain");
    assert!(!passed, "{report}");
    let excerpt = report["failureExcerpt"].as_str().expect("excerpt");
    let expected = (CONTRADICTORY
        .iter()
        .map(|(name, _)| (name, "contradictory hypothesis")))
    .chain(
        TAUTOLOGICAL
            .iter()
            .map(|(name, _)| (name, "tautological conclusion")),
    );
    for (name, reason) in expected {
        let line = format!("VACUOUS_THM:Specs.Audited.{name}:{reason}");
        assert!(excerpt.contains(&line), "{line}: {excerpt}");
    }
}

#[test]
fn signed_model_constants_reach_the_suites() {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join("specs/audited.feature"), AUDITED);
    write(&root.join("formal/lean-toolchain"), &toolchain());
    let Some(mut compile) = bluffproof(root) else {
        return;
    };
    let output = compile
        .args(["compile", "--no-agents"])
        .output()
        .expect("run compile");
    assert!(output.status.success(), "{output:?}");
    model(
        root,
        "Audited",
        "def low : Int := -(10 * 7)

def special (delta : Int) : Bool :=
  delta == low || delta == (-2) ^ 5 * 5 || delta == Int.negSucc 998 || delta == ((20 * 21 : Nat) : Int)

def evaluate (input : SpecInput) : SpecOutput :=
  { total := if special input.delta then input.delta else input.delta
    left := input.limit.map fun limit => (limit - input.delta.natAbs : Nat) }",
        "theorem rule_1_the_total_is_the_change (input : SpecInput) :
    (evaluate input).total = input.delta := by
  simp [evaluate]
",
    );
    write(
        &root.join(".bluffproof.toml"),
        "[suites.dump]\ncommand = [\"sh\", \"-c\", \"cp $BLUFFPROOF_PARITY_INPUTS inputs.json; exit 1\"]\n",
    );
    connect(
        &root.join("tests/audited_oracle.rs"),
        "//",
        "fn evaluate(input: &Json) -> Json {\n    input.clone()\n}",
    );
    let (_, report) = verify(root, "").expect("Lean toolchain");
    let dumped = fs::read_to_string(root.join("inputs.json"))
        .unwrap_or_else(|err| panic!("{err}: {report:#}"));
    let guide: Value = serde_json::from_str(&dumped).expect("inputs JSON");
    let inputs = guide["audited"]["inputs"].as_array().expect("inputs");
    for constant in [70_i64, 160, 999, 420] {
        for size in [constant - 1, constant, constant + 1] {
            for delta in [size, -size] {
                assert!(
                    inputs.iter().any(|input| input["delta"] == delta),
                    "{delta}: {inputs:?}"
                );
            }
        }
    }
    assert!(
        inputs.iter().any(|input| input["limit"].is_null()),
        "{inputs:?}"
    );
}
