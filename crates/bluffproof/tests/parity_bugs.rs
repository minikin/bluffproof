//! Mistakes planted in Rust, TypeScript and Python code that a parity test must find. One project
//! serves every case, because building its Lean files is slow.
#![cfg(unix)]

mod lean_support;

use std::fs;
use std::path::Path;
use std::process::Command;

use lean_support::{bluffproof, report, toolchain, write};
use serde_json::{Value, json};

/// Uses every type a schema can declare. The note of the first scenario has a U+FFFD.
const CART: &str = "@slug(01-cart) @int(credit) @optional(note) @enum(tier: basic, gold)
Feature: Cart
  Rule: A cart has at most 100 units
    Scenario: Basic
      Given cart
        \"\"\"
        {\"tier\": \"basic\", \"credit\": 5, \"note\": \"a\u{fffd}b\", \"lines\": [{\"sku\": \"a\", \"qty\": 2}, {\"sku\": \"b\", \"qty\": 3}]}
        \"\"\"
      Then result
        \"\"\"
        {\"ok\": true, \"off\": 0, \"note\": \"a\u{fffd}b\", \"skus\": [\"a\", \"b\"]}
        \"\"\"
    Scenario: Gold
      Given cart
        \"\"\"
        {\"tier\": \"gold\", \"credit\": -8, \"note\": null, \"lines\": [{\"sku\": \"a\", \"qty\": 60}]}
        \"\"\"
      Then result
        \"\"\"
        {\"ok\": true, \"off\": 20, \"note\": \"\", \"skus\": [\"a\"]}
        \"\"\"
";

/// Uses none of the types that only some schemas have, so its Rust test cannot read a cart.
const BATCH: &str = "@slug(02-batch)
Feature: Batch
  Rule: A batch has at most 500 numbers
    Scenario: Small
      Given batch
        \"\"\"
        {\"ids\": [1, 2], \"text\": \"hello\", \"weight\": 3, \"rate\": 7, \"used\": 4, \"quota\": 10}
        \"\"\"
      Then ok is true
      And free is false
      And high is false
";

const CART_MODEL: &str = "def units (lines : List SpecInput_Lines_Item) : Nat :=
  (lines.map (·.qty)).foldl (· + ·) 0

def evaluate (input : SpecInput) : SpecOutput :=
  let sum := units input.lines
  let note := input.note.getD \"\"
  { ok := decide (sum ≤ 100 ∧ -50 ≤ input.credit ∧ note.length ≤ 20),
    off := if input.tier = .«gold» ∧ 50 ≤ sum then 20 else 0,
    note := note, skus := input.lines.map (·.sku) }";

const CART_RULE: &str = "theorem rule_1_a_cart_has_at_most_100_units (input : SpecInput)
    (h : (evaluate input).ok = true) : units input.lines ≤ 100 := by
  simp [evaluate] at h; exact h.1";

const BATCH_MODEL: &str = "def evaluate (input : SpecInput) : SpecOutput :=
  { ok := decide (input.ids.length ≤ 500 ∧ input.text.length ≤ 2000),
    free := decide (5000 ≤ input.weight * input.rate),
    high := decide (input.quota * 90 ≤ input.used * 100) }";

const BATCH_RULE: &str = "theorem rule_1_a_batch_has_at_most_500_numbers (input : SpecInput)
    (h : (evaluate input).ok = true) : input.ids.length ≤ 500 := by
  simp [evaluate] at h; exact h.1";

const RUST: &str = r#"fn bug(name: &str) -> bool {
    std::env::var("BUGS").is_ok_and(|bugs| bugs.split(',').any(|bug| bug == name))
}

pub fn cart(gold: bool, credit: i64, note: &str, lines: &[(String, u64)]) -> (bool, u64, String, Vec<String>) {
    let sum: u64 = lines.iter().map(|line| line.1).sum();
    if bug("exit") && sum > 1_000 {
        std::process::exit(0);
    }
    let length = if bug("utf8") {
        note.len()
    } else if bug("utf16") {
        note.encode_utf16().count()
    } else {
        note.chars().count()
    };
    let few = if bug("sum") { sum < 100 } else { sum <= 100 };
    let many = if bug("gold") && gold { sum > 50 } else { sum >= 50 };
    let mut skus: Vec<String> = lines.iter().map(|line| line.0.clone()).collect();
    if bug("sort") {
        skus.sort();
    }
    let note = if bug("trim") { note.trim() } else { note };
    (few && credit >= -50 && length <= 20, if gold && many { 20 } else { 0 }, note.into(), skus)
}

pub fn batch(ids: &[u64], text: &str, weight: u64, rate: u64, used: u64, quota: u64) -> (bool, bool, bool) {
    let length = text.chars().count();
    let short = if bug("items") { ids.len() < 500 } else { ids.len() <= 500 };
    let brief = if bug("text") { length < 2000 } else { length <= 2000 };
    let product = u128::from(weight) * u128::from(rate);
    let high = if bug("float") && quota > 0 {
        used as f64 / quota as f64 >= 0.9
    } else {
        u128::from(quota) * 90 <= u128::from(used) * 100
    };
    (short && brief, if bug("product") { product > 5000 } else { product >= 5000 }, high)
}
"#;

const RUST_CART: &str = r#"fn evaluate(input: &Json) -> Json {
    let Json::Object(cart) = input else { panic!("not an object") };
    let Json::Array(lines) = &cart["lines"] else { panic!("no lines") };
    let lines: Vec<_> = lines.iter().map(|line| match line {
        Json::Object(line) => match (&line["sku"], &line["qty"]) {
            (Json::String(sku), Json::Nat(qty)) => (sku.clone(), *qty),
            _ => panic!("not a line"),
        },
        _ => panic!("not a line"),
    }).collect();
    let credit = match cart["credit"] {
        Json::Nat(credit) => i64::try_from(credit).unwrap(),
        Json::Int(credit) => credit,
        _ => panic!("no credit"),
    };
    let note = match &cart["note"] { Json::String(note) => note.as_str(), _ => "" };
    let gold = cart["tier"] == Json::String("gold".into());
    let (ok, off, note, skus) = planted::cart(gold, credit, note, &lines);
    Json::Object([
        ("ok".to_owned(), Json::Bool(ok)),
        ("off".to_owned(), Json::Nat(off)),
        ("note".to_owned(), Json::String(note)),
        ("skus".to_owned(), Json::Array(skus.into_iter().map(Json::String).collect())),
    ].into())
}"#;

const RUST_BATCH: &str = r#"fn evaluate(input: &Json) -> Json {
    let Json::Object(batch) = input else { panic!("not an object") };
    let nat = |json: &Json| match json { Json::Nat(nat) => *nat, _ => panic!("not a number") };
    let Json::Array(ids) = &batch["ids"] else { panic!("no ids") };
    let Json::String(text) = &batch["text"] else { panic!("no text") };
    let ids: Vec<_> = ids.iter().map(nat).collect();
    let (ok, free, high) = planted::batch(
        &ids, text, nat(&batch["weight"]), nat(&batch["rate"]), nat(&batch["used"]), nat(&batch["quota"]),
    );
    Json::Object([
        ("ok".to_owned(), Json::Bool(ok)),
        ("free".to_owned(), Json::Bool(free)),
        ("high".to_owned(), Json::Bool(high)),
    ].into())
}"#;

const TYPESCRIPT: &str = "const bugs = (process.env.BUGS ?? '').split(',');
const bug = (name: string): boolean => bugs.includes(name);

type Line = { sku: string; qty: number };
type Cart = { tier: string; credit: number; note: string | null; lines: Line[] };

export function cart(input: any): any {
  const { tier, credit, lines, ...rest } = input as Cart;
  const sum = lines.reduce((sum, line) => sum + BigInt(line.qty), 0n);
  if (bug('exit') && sum > 1000n) process.exit(0);
  let note = rest.note ?? '';
  const length = bug('utf8') ? Buffer.byteLength(note) : bug('utf16') ? note.length : [...note].length;
  const few = bug('sum') ? sum < 100n : sum <= 100n;
  const many = bug('gold') && tier === 'gold' ? sum > 50n : sum >= 50n;
  if (bug('sort')) lines.sort((a, b) => (a.sku < b.sku ? -1 : a.sku > b.sku ? 1 : 0));
  if (bug('trim')) note = note.trim();
  const ok = few && credit >= -50 && length <= 20;
  const result = { ok, off: tier === 'gold' && many ? 20 : 0, note, skus: lines.map((line) => line.sku) };
  return bug('class') ? Object.assign(new (class Result {})(), result) : result;
}

export function batch({ ids, text, weight, rate, used, quota }: any): any {
  const length = [...text].length;
  const ok = (bug('items') ? ids.length < 500 : ids.length <= 500) &&
    (bug('text') ? length < 2000 : length <= 2000);
  const product = BigInt(weight) * BigInt(rate);
  const high = bug('float') && quota > 0
    ? used / quota >= 0.9
    : BigInt(quota) * 90n <= BigInt(used) * 100n;
  return { ok, free: bug('product') ? product > 5000n : product >= 5000n, high };
}
";

const PYTHON: &str = "import os


def bug(name):
    return name in os.environ.get('BUGS', '').split(',')


def cart(tier, credit, note, lines):
    total = sum(line['qty'] for line in lines)
    if bug('exit') and total > 1000:
        os._exit(0)
    note = note or ''
    length = len(note)
    if bug('utf8'):
        length = len(note.encode())
    if bug('utf16'):
        length = len(note.encode('utf-16-le')) // 2
    few = total < 100 if bug('sum') else total <= 100
    many = total > 50 if bug('gold') and tier == 'gold' else total >= 50
    if bug('sort'):
        lines.sort(key=lambda line: line['sku'])
    if bug('trim'):
        note = note.strip()
    return {
        'ok': few and credit >= -50 and length <= 20,
        'off': 20 if tier == 'gold' and many else 0,
        'note': note,
        'skus': [line['sku'] for line in lines],
    }


def batch(ids, text, weight, rate, used, quota):
    short = len(ids) < 500 if bug('items') else len(ids) <= 500
    brief = len(text) < 2000 if bug('text') else len(text) <= 2000
    high = used / quota >= 0.9 if bug('float') and quota else quota * 90 <= used * 100
    product = weight * rate
    return {
        'ok': short and brief,
        'free': product > 5000 if bug('product') else product >= 5000,
        'high': high,
    }
";

/// Each suite keeps the failing inputs it reported, so a test can tell the languages apart.
fn suites() -> String {
    [
        ("Rust", "cargo test --no-fail-fast"),
        (
            "TypeScript",
            "node --experimental-strip-types --test tests/01_cart.oracle.test.ts tests/02_batch.oracle.test.ts",
        ),
        ("Python", "python3 -m unittest discover -s tests"),
    ]
    .map(|(name, command)| {
        format!(
            "[suites.{name}]\ncommand = [\"sh\", \"-c\", \"{command}; status=$?; cp $BLUFFPROOF_PARITY_FAILURES {name}.failures 2>/dev/null; exit $status\"]\n"
        )
    })
    .concat()
}

/// Puts the adapter between the generated blocks.
fn connect(path: &Path, comment: &str, adapter: &str) {
    let source = fs::read_to_string(path).expect("generated parity test");
    let end = format!("{comment} END GENERATED PARITY HARNESS\n");
    let begin = format!("{comment} BEGIN GENERATED PARITY TESTS\n");
    let (harness, rest) = source.split_once(&end).expect("harness block");
    let (_, tests) = rest.split_once(&begin).expect("tests block");
    fs::write(path, format!("{harness}{end}\n{adapter}\n\n{begin}{tests}")).expect("adapter");
}

fn fill_model(root: &Path, module: &str, model: &str, rule: &str) {
    let path = root.join(format!("formal/Specs/{module}.lean"));
    let source = fs::read_to_string(&path).expect("compiled module");
    let evaluator = source.find("def evaluate").expect("evaluator stub");
    let wire = source.find("-- BEGIN GENERATED WIRE").expect("wire block");
    let theorem = source.find("theorem rule_1").expect("rule stub");
    let end = source
        .rfind(&format!("end Specs.{module}"))
        .expect("namespace end");
    let source = format!(
        "{}{model}\n\n{}{rule}\n\n{}",
        &source[..evaluator],
        &source[wire..theorem],
        &source[end..]
    );
    fs::write(path, source).expect("model and proof");
}

fn project() -> tempfile::TempDir {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    for (path, source) in [
        ("specs/01-cart.feature", CART),
        ("specs/02-batch.feature", BATCH),
        ("formal/lean-toolchain", &toolchain()),
        (
            "Cargo.toml",
            "[package]\nname = \"planted\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n",
        ),
        // `verify` stops when cargo writes the lock file during a run.
        (
            "Cargo.lock",
            "# This file is automatically @generated by Cargo.\n# It is not intended for manual editing.\nversion = 4\n\n[[package]]\nname = \"planted\"\nversion = \"0.1.0\"\n",
        ),
        ("package.json", "{\"type\":\"module\"}\n"),
        (".bluffproof.toml", &suites()),
        ("src/lib.rs", RUST),
        ("src/planted.ts", TYPESCRIPT),
        ("src/planted.py", PYTHON),
    ] {
        write(&root.join(path), source);
    }
    for language in ["rust", "ts", "python"] {
        let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
            .current_dir(root)
            .args(["compile", "--no-agents", "--lang", language])
            .output()
            .expect("run compile");
        assert!(output.status.success(), "{output:?}");
    }
    fill_model(root, "Cart", CART_MODEL, CART_RULE);
    fill_model(root, "Batch", BATCH_MODEL, BATCH_RULE);
    let tests = root.join("tests");
    connect(&tests.join("01_cart_oracle.rs"), "//", RUST_CART);
    connect(&tests.join("02_batch_oracle.rs"), "//", RUST_BATCH);
    for name in ["cart", "batch"] {
        let number = if name == "cart" { "01" } else { "02" };
        connect(
            &tests.join(format!("{number}_{name}.oracle.test.ts")),
            "//",
            &format!("import {{ {name} as evaluate }} from '../src/planted.ts';"),
        );
        connect(
            &tests.join(format!("test_{number}_{name}_oracle.py")),
            "#",
            &format!(
                "\ndef evaluate(value):\n    from planted import {name}\n    return {name}(**value)\n"
            ),
        );
    }
    project
}

/// Runs `verify` with these mistakes planted.
fn verify(root: &Path, bugs: &str, extra: &[&str]) -> Option<(bool, Value)> {
    let _ = fs::remove_dir_all(root.join("specs/corpus"));
    for suite in ["Rust", "TypeScript", "Python"] {
        let _ = fs::remove_file(root.join(format!("{suite}.failures")));
    }
    let output = bluffproof(root)?
        .args(["verify", "--require-suites", "--format", "json"])
        .args(extra)
        .env("BUGS", bugs)
        .env("PYTHONPATH", root.join("src"))
        .env_remove("BLUFFPROOF_PARITY_SEED")
        .output()
        .expect("run verify");
    Some((output.status.success(), report(&output)))
}

/// The input each spec failed on in `suite`.
fn failures(root: &Path, suite: &str) -> Vec<Value> {
    let text = fs::read_to_string(root.join(format!("{suite}.failures"))).unwrap_or_default();
    let mut found: Vec<Value> = text
        .lines()
        .map(|line| serde_json::from_str(line).expect("failing input"))
        .collect();
    found.sort_by_key(|row| row["spec"].to_string());
    found
}

#[test]
fn planted_bugs_fail_in_every_language() {
    if !Command::new("node")
        .args(["-e", "process.exit(process.features.typescript ? 0 : 1)"])
        .status()
        .is_ok_and(|status| status.success())
    {
        eprintln!("skipping: Node with TypeScript support is required");
        return;
    }
    let project = project();
    let root = project.path();
    // Correct code passes, with a U+FFFD in a scenario and with specs of different types.
    let Some((passed, report)) = verify(root, "", &[]) else {
        return;
    };
    assert!(passed, "{report}");
    assert!(report.get("notRun").is_none(), "{report}");

    let cart = |tier: &str, note: Value, lines: Value| json!({"spec": "01-cart", "input": {"tier": tier, "credit": 0, "note": note, "lines": lines}});
    let batch = |ids: usize, text: usize| json!({"spec": "02-batch", "input": {"ids": vec![0; ids], "text": "a".repeat(text), "weight": 0, "rate": 0, "used": 0, "quota": 0}});
    let line = |sku: &str, qty: u64| json!({"sku": sku, "qty": qty});
    for (bugs, expected) in [
        (
            "sum,items",
            [
                cart("basic", Value::Null, json!([line("", 100)])),
                batch(500, 0),
            ],
        ),
        (
            "gold,text",
            [
                cart("gold", Value::Null, json!([line("", 50)])),
                batch(0, 2000),
            ],
        ),
    ] {
        let (passed, report) = verify(root, bugs, &[]).expect("Lean toolchain");
        assert!(!passed, "{bugs}: {report}");
        for suite in ["Rust", "TypeScript", "Python"] {
            let found = failures(root, suite);
            assert!(found == expected, "{bugs} {suite}: {}", json!(found));
        }
    }
    // The simplest input of these is not unique, so only the specs are compared.
    for bugs in ["utf8,product", "utf16,float", "sort", "trim"] {
        let (passed, report) = verify(root, bugs, &[]).expect("Lean toolchain");
        assert!(!passed, "{bugs}: {report}");
        for suite in ["Rust", "TypeScript", "Python"] {
            let found = failures(root, suite);
            assert_eq!(
                found.len(),
                bugs.split(',').count(),
                "{bugs} {suite}: {report}"
            );
        }
        if bugs == "sort" {
            for suite in report["suites"].as_array().expect("suites") {
                let detail = suite["detail"].as_str().expect("detail");
                assert_eq!(
                    detail.contains("note: evaluate changed the input it was given"),
                    suite["language"] != "Rust",
                    "{detail}"
                );
            }
        }
    }

    // Code that ends the process with status 0 passes no test, however late it does.
    let (passed, report) = verify(root, "exit", &[]).expect("Lean toolchain");
    assert!(!passed, "{report}");
    for suite in report["suites"].as_array().expect("suites") {
        let detail = suite["detail"].as_str().expect("detail");
        assert!(
            detail.contains("parity test of spec \"01-cart\" did not finish"),
            "{suite}"
        );
        assert!(detail.contains("It stopped at the input {"), "{suite}");
    }

    // The two lines of a result that is not plain JSON differ.
    let (passed, report) = verify(root, "class", &["--suite", "TypeScript"]).expect("Lean");
    assert!(!passed, "{report}");
    let detail = report["suites"][0]["detail"].as_str().expect("detail");
    assert!(
        detail.contains("actual: Result {")
            && detail.contains("(evaluate must return plain objects and arrays"),
        "{detail}"
    );
    assert_eq!(
        report["notRun"],
        json!({"specs": [], "suites": ["Python", "Rust"]})
    );

    // A shell can hide the failure of the test, but not what the test left undone.
    let hidden = suites().replace("exit $status", "exit 0");
    write(&root.join(".bluffproof.toml"), &hidden);
    let (passed, report) = verify(root, "sum", &[]).expect("Lean toolchain");
    assert!(!passed, "{report}");
    assert_eq!(report["oracleParity"], "failed", "{report}");
}
