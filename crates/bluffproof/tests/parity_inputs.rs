//! The inputs parity compares: constants of the Lean model, saved failures, and shrinking.
#![cfg(unix)]

mod lean_support;

use std::fmt::Write as _;
use std::fs;
use std::os::unix::fs::symlink;
use std::path::Path;
use std::process::Command;

use lean_support::{bluffproof, report, toolchain, workspace_root, write};
use serde_json::Value;

/// Neither scenario is at a boundary that the planted bugs move.
const FEATURE: &str = "@slug(01-shipping)
Feature: Free shipping
  Rule: Large orders ship free
    Scenario: Large order
      Given total is 2500
      Then fee is 0
    Scenario: Small order
      Given total is 40
      Then fee is 7
";

const FEE_RS: &str = r#"pub fn fee(total: u64) -> u64 {
    match std::env::var("FEE_BUG").as_deref() {
        Ok("above") if total == 100 => 7,
        Ok("5000") if total >= 5000 => 1,
        Ok("exit") if total > 1 << 40 => std::process::exit(0),
        _ if total >= 100 => 0,
        _ => 7,
    }
}
"#;

const FEE_TS: &str = "export function fee(total: number): number {
  if (process.env.FEE_BUG === 'above' && total === 100) return 7;
  if (process.env.FEE_BUG === '5000' && total >= 5000) return 1;
  if (process.env.FEE_BUG === 'exit' && total > 2 ** 40) process.exit(0);
  return total >= 100 ? 0 : 7;
}
";

const FEE_PY: &str = "import os


def fee(total):
    if os.environ.get('FEE_BUG') == 'above' and total == 100:
        return 7
    if os.environ.get('FEE_BUG') == '5000' and total >= 5000:
        return 1
    if os.environ.get('FEE_BUG') == 'exit' and total > 1 << 40:
        os._exit(0)
    return 0 if total >= 100 else 7
";

/// Puts `adapter` between the generated blocks, when the project has this test.
fn connect(path: &Path, comment: &str, adapter: &str) {
    if !path.exists() {
        return;
    }
    let source = fs::read_to_string(path).expect("generated parity test");
    let end = format!("{comment} END GENERATED PARITY HARNESS\n");
    let begin = format!("{comment} BEGIN GENERATED PARITY TESTS\n");
    let (harness, rest) = source.split_once(&end).expect("harness block");
    let (_, tests) = rest.split_once(&begin).expect("tests block");
    fs::write(path, format!("{harness}{end}\n{adapter}\n\n{begin}{tests}")).expect("adapter");
}

fn compile(root: &Path, args: &[&str]) {
    let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(root)
        .args(["compile", "--no-agents"])
        .args(args)
        .output()
        .expect("run compile");
    assert!(output.status.success(), "{output:?}");
}

/// A shipping project with a Lean model, and with `model` in place of the evaluator stub.
fn shipping(model: &str, languages: &[&str], manifests: &[(&str, &str)]) -> tempfile::TempDir {
    let project = tempfile::tempdir().expect("shipping project");
    let root = project.path();
    write(&root.join("specs/01-shipping.feature"), FEATURE);
    write(&root.join("formal/lean-toolchain"), &toolchain());
    for (name, source) in manifests {
        write(&root.join(name), source);
    }
    for language in languages {
        compile(root, &["--lang", language]);
    }
    let spec = root.join("formal/Specs/Shipping.lean");
    let source = fs::read_to_string(&spec).expect("compiled module");
    let start = source.find("def evaluate").expect("evaluator stub");
    let end = source.find("-- BEGIN GENERATED WIRE").expect("wire block");
    let source = format!("{}{model}\n\n{}", &source[..start], &source[end..]);
    let start = source.find("theorem rule_1").expect("rule stub");
    let end = source.rfind("end Specs.Shipping").expect("namespace end");
    let rule = "theorem rule_1_large_orders_ship_free (input : SpecInput) :
    (evaluate input).fee = 0 ↔ input.total ≥ limit := by
  simp only [evaluate]
  split <;> simp_all";
    fs::write(
        &spec,
        format!("{}{rule}\n\n{}", &source[..start], &source[end..]),
    )
    .expect("model and proof");
    project
}

const MODEL: &str = "def limit : Nat := 100

def evaluate (input : SpecInput) : SpecOutput :=
  { fee := if input.total ≥ limit then 0 else 7 }";

const SUITES: &str = r#"[suites.Rust]
command = ["cargo", "test"]
[suites.TypeScript]
command = ["node", "--experimental-strip-types", "--test", "tests/01_shipping.oracle.test.ts"]
[suites.Python]
command = ["python3", "-m", "unittest", "discover", "-s", "tests"]
"#;

fn cargo_manifest(dependencies: &str) -> String {
    format!(
        "[package]\nname = \"shipping\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n{dependencies}"
    )
}

fn connect_all(root: &Path) {
    write(&root.join("src/lib.rs"), FEE_RS);
    write(&root.join("src/fee.ts"), FEE_TS);
    write(&root.join("src/fee.py"), FEE_PY);
    connect(
        &root.join("tests/01_shipping_oracle.rs"),
        "//",
        "fn evaluate(input: &Json) -> Json {
    let Json::Object(fields) = input else {
        return Json::Bool(false);
    };
    let Some(Json::Nat(total)) = fields.get(\"total\") else {
        return Json::Bool(false);
    };
    Json::Object([(\"fee\".to_owned(), Json::Nat(shipping::fee(*total)))].into())
}",
    );
    connect(
        &root.join("tests/01_shipping.oracle.test.ts"),
        "//",
        "import { fee } from '../src/fee.ts';

function evaluate(input: Json): Json {
  return { fee: fee((input as { total: number }).total) };
}",
    );
    connect(
        &root.join("tests/test_01_shipping_oracle.py"),
        "#",
        "
def evaluate(value):
    from fee import fee
    return {\"fee\": fee(value[\"total\"])}
",
    );
}

/// Runs `verify` with `FEE_BUG` set to `bug`, and returns whether it passed and its report.
fn verify(root: &Path, bug: &str, extra: &[&str]) -> Option<(bool, Value)> {
    let output = bluffproof(root)?
        .args(["verify", "--require-suites", "--format", "json"])
        .args(extra)
        .env("FEE_BUG", bug)
        .env_remove("BLUFFPROOF_PARITY_SEED")
        .output()
        .expect("run verify");
    Some((output.status.success(), report(&output)))
}

/// Checks a boundary bug the scenarios miss, exact shrinking, and the saved corpus, in each suite.
fn check_bugs_are_found_and_shrunk(root: &Path) {
    let corpus = root.join("specs/corpus/01-shipping.jsonl");
    for (bug, total, actual) in [("above", 100, 7), ("5000", 5000, 1)] {
        let Some((passed, report)) = verify(root, bug, &[]) else {
            return;
        };
        assert!(!passed, "{bug}: {report}");
        let suites = report["suites"].as_array().expect("suites");
        assert!(!suites.is_empty(), "{report}");
        for suite in suites {
            let detail = suite["detail"].as_str().expect("detail");
            assert_eq!(suite["passed"], false, "{bug}: {suite}");
            for line in [
                format!("counterexample input: {{\"total\":{total}}}\n"),
                format!("actual: {{\"fee\":{actual}}}"),
                "set BLUFFPROOF_PARITY_SEED=".to_owned(),
                "specs/corpus/01-shipping.jsonl".to_owned(),
            ] {
                assert!(detail.contains(&line), "{line}: {detail}");
            }
        }
    }
    let saved = fs::read_to_string(&corpus).expect("saved failing inputs");
    assert_eq!(saved, "{\"total\":100}\n{\"total\":5000}\n");

    let (passed, report) = verify(root, "exit", &[]).expect("Lean toolchain");
    assert!(!passed, "{report}");
    for suite in report["suites"].as_array().expect("suites") {
        let detail = suite["detail"].as_str().expect("detail");
        assert!(
            detail.contains("did not finish, although the suite exited 0"),
            "{suite}"
        );
    }

    let (passed, report) = verify(root, "", &[]).expect("Lean toolchain");
    assert!(passed, "{report}");
    assert_eq!(fs::read_to_string(&corpus).expect("corpus"), saved);
}

fn node_runs_typescript() -> bool {
    Command::new("node")
        .args(["-e", "process.exit(process.features.typescript ? 0 : 1)"])
        .status()
        .is_ok_and(|status| status.success())
}

#[test]
fn boundary_bugs_fail_and_shrink_exactly_without_property_libraries() {
    if !node_runs_typescript() {
        eprintln!("skipping: Node with TypeScript support is required");
        return;
    }
    let cargo = cargo_manifest("");
    let project = shipping(
        MODEL,
        &["rust", "ts", "python"],
        &[
            ("Cargo.toml", cargo.as_str()),
            ("package.json", "{\"type\":\"module\"}\n"),
            (".bluffproof.toml", SUITES),
        ],
    );
    connect_all(project.path());
    check_bugs_are_found_and_shrunk(project.path());
}

#[test]
fn boundary_bugs_fail_and_shrink_exactly_with_property_libraries() {
    let modules = workspace_root().join("node_modules");
    let python = [workspace_root().join(".venv/bin/python"), "python3".into()]
        .into_iter()
        .find(|python| {
            Command::new(python)
                .args(["-c", "import hypothesis"])
                .output()
                .is_ok_and(|output| output.status.success())
        });
    let fast_check = modules.join("fast-check/package.json").is_file() && node_runs_typescript();
    let mut suites = String::from("[suites.Rust]\ncommand = [\"cargo\", \"test\"]\n");
    let mut languages = vec!["rust"];
    if fast_check {
        languages.push("ts");
        suites.push_str("[suites.TypeScript]\ncommand = [\"node\", \"--experimental-strip-types\", \"--test\", \"tests/01_shipping.oracle.test.ts\"]\n");
    } else {
        eprintln!("skipping fast-check: install the workspace Node dependencies first");
    }
    if let Some(python) = &python {
        languages.push("python");
        writeln!(
            suites,
            "[suites.Python]\ncommand = [{:?}, \"-m\", \"unittest\", \"discover\", \"-s\", \"tests\"]",
            python.to_str().expect("python path")
        )
        .expect("write to a string");
    } else {
        eprintln!("skipping Hypothesis: install the workspace Python dependencies first");
    }
    let cargo = cargo_manifest("[dev-dependencies]\nproptest = \"1\"\n");
    let project = shipping(
        MODEL,
        &languages,
        &[
            ("Cargo.toml", cargo.as_str()),
            (
                "package.json",
                "{\"type\":\"module\",\"devDependencies\":{\"fast-check\":\"*\"}}\n",
            ),
            (
                "pyproject.toml",
                "[project]\nname = \"shipping\"\nversion = \"0.1.0\"\ndependencies = [\"hypothesis\"]\n",
            ),
            (".bluffproof.toml", suites.as_str()),
        ],
    );
    let root = project.path();
    let text = |path: &str| fs::read_to_string(root.join(path)).unwrap_or_default();
    assert!(text("tests/01_shipping_oracle.rs").contains("impl Strategy for ParityInputs"));
    assert!(!fast_check || text("tests/01_shipping.oracle.test.ts").contains("fc.asyncProperty"));
    assert!(python.is_none() || text("tests/test_01_shipping_oracle.py").contains("@given"));
    connect_all(root);
    if fast_check {
        symlink(&modules, root.join("node_modules")).expect("link Node dependencies");
    }
    check_bugs_are_found_and_shrunk(root);
}

/// A suite that copies the file parity tests read, so a test can look at it.
const DUMP: &str = "[suites.dump]\ncommand = [\"sh\", \"-c\", \"cp $BLUFFPROOF_PARITY_INPUTS inputs.json; exit 1\"]\n";

#[test]
fn model_constants_reach_the_suites_however_they_are_written() {
    let model = "def limit : Nat := 100

def bulk := 1_000_000

def isGift (code : String) : Bool := code == \"GIFT\"

def evaluate (input : SpecInput) : SpecOutput :=
  if input.total = bulk ∨ input.total = 10*60 ∨ input.total = Tiers.gold ∨ isGift \"\" then
    { fee := if input.total ≥ limit then 0 else 7 }
  else { fee := if input.total ≥ limit then 0 else 7 }";
    let project = shipping(model, &["rust"], &[(".bluffproof.toml", DUMP)]);
    let root = project.path();
    write(
        &root.join("formal/Specs/Tiers.lean"),
        "namespace Specs.Tiers\n\ndef gold : Nat := 70 * 11\n\ntheorem gold_is_positive : 0 < gold := by decide\n\nend Specs.Tiers\n",
    );
    write(
        &root.join("formal/Specs/TiersCheck.lean"),
        "import Specs.Tiers\n\n#print axioms Specs.Tiers.gold_is_positive\n",
    );
    let spec = root.join("formal/Specs/Shipping.lean");
    let source = fs::read_to_string(&spec)
        .expect("module")
        .replacen(
            "import Specs.OracleWire\n",
            "import Specs.OracleWire\nimport Specs.Tiers\n",
            1,
        )
        .replace("  split <;> simp_all", "  split <;> split <;> simp_all");
    fs::write(&spec, source).expect("import");
    connect_all(root);
    let Some((_, report)) = verify(root, "", &[]) else {
        return;
    };
    let dumped = fs::read_to_string(root.join("inputs.json"))
        .unwrap_or_else(|err| panic!("{err}: {report}"));
    let guide: Value = serde_json::from_str(&dumped).expect("inputs JSON");
    let guide = &guide["01-shipping"];
    let nats: Vec<u64> = serde_json::from_value(guide["nats"].clone()).expect("nats");
    let inputs = guide["inputs"].as_array().expect("inputs");
    // The scenarios give 40 and 2500; the model gives the rest.
    for constant in [40, 2500, 100, 1_000_000, 600, 770] {
        for nat in [constant - 1, constant, constant + 1] {
            assert!(nats.contains(&nat), "{nat}: {nats:?}");
            assert!(
                [40, 2500].contains(&nat) || inputs.contains(&serde_json::json!({ "total": nat })),
                "{nat}: {inputs:?}"
            );
        }
    }
    let strings = guide["strings"].as_array().expect("strings");
    assert!(strings.contains(&Value::from("GIFT")), "{strings:?}");
}

#[test]
fn a_corpus_that_cannot_be_replayed_stops_verification() {
    let project = shipping(MODEL, &["rust"], &[(".bluffproof.toml", DUMP)]);
    let root = project.path();
    connect_all(root);
    for (name, source, expected) in [
        (
            "01-shipping.jsonl",
            "{\"total\":3}\n\n{\"total\":\n",
            "specs/corpus/01-shipping.jsonl line 3 is not an input of this feature",
        ),
        (
            "01-shipping.jsonl",
            "{\"total\":3,\"extra\":1}\n",
            "input has an unknown field \"extra\"",
        ),
        (
            "01-shipping.jsonl",
            "{\"total\":-1}\n",
            "input.total is not a whole number",
        ),
        ("02-gone.jsonl", "{}\n", "no feature has that slug"),
    ] {
        let path = root.join("specs/corpus").join(name);
        write(&path, source);
        let Some((passed, report)) = verify(root, "", &[]) else {
            return;
        };
        assert!(!passed, "{report}");
        let excerpt = report["failureExcerpt"].as_str().expect("excerpt");
        assert!(excerpt.contains(expected), "{expected}: {excerpt}");
        assert_eq!(report["oracleParity"], "failed", "{report}");
        assert!(!root.join("inputs.json").exists(), "a suite ran: {report}");
        fs::remove_file(path).expect("remove corpus");
    }
}

#[test]
fn a_generated_test_no_suite_runs_fails_verification() {
    if !node_runs_typescript() {
        eprintln!("skipping: Node with TypeScript support is required");
        return;
    }
    let cargo = cargo_manifest("");
    let only_python = "[suites.Python]\ncommand = [\"python3\", \"-m\", \"unittest\", \"discover\", \"-s\", \"tests\"]\n";
    let project = shipping(
        MODEL,
        &["rust", "ts", "python"],
        &[
            ("Cargo.toml", cargo.as_str()),
            ("package.json", "{\"type\":\"module\"}\n"),
            (".bluffproof.toml", only_python),
        ],
    );
    let root = project.path();
    connect_all(root);
    let Some((passed, report)) = verify(root, "", &[]) else {
        return;
    };
    assert!(!passed, "{report}");
    let excerpt = report["failureExcerpt"].as_str().expect("excerpt");
    assert!(
        excerpt.contains(
            "tests/01_shipping_oracle.rs is a generated parity test, but no suite ran it"
        ),
        "{excerpt}"
    );
    // Running one suite by name is a partial run on purpose.
    let (passed, report) = verify(root, "", &["--suite", "Python"]).expect("Lean toolchain");
    assert!(passed, "{report}");

    // Deleting the tests of the untested languages settles it, and compile leaves them deleted.
    for path in [
        "tests/01_shipping_oracle.rs",
        "tests/01_shipping.oracle.test.ts",
    ] {
        fs::remove_file(root.join(path)).expect("remove generated test");
    }
    compile(root, &[]);
    assert!(!root.join("tests/01_shipping_oracle.rs").exists());
    let (passed, report) = verify(root, "", &[]).expect("Lean toolchain");
    assert!(passed, "{report}");
}
