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
        ],
        python,
        libraries,
    );
    let root = project.path();
    model(root, "Account", ACCOUNT_MODEL, ACCOUNT_PROOFS);
    model(root, "Copy", COPY_MODEL, COPY_PROOFS);
    model(root, "Access", FINITE_MODEL, FINITE_PROOFS);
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
