//! A Go project from `init` to a verified feature, and mistakes that its parity test must find.
//! One project serves every case, because building its Lean files is slow.
#![cfg(unix)]

mod lean_support;

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::os::unix::net::UnixListener;
use std::path::Path;
use std::process::{Command, Stdio};

use lean_support::{bluffproof, has_tool, report, toolchain, write};
use serde_json::{Value, json};

/// Uses every type that a schema can declare.
const CART: &str = r#"@slug(01-cart) @int(credit) @optional(memo) @enum(tier: basic, gold)
Feature: Cart
  Rule: A cart has at most 100 units
    Scenario: Basic
      Given cart
        """
        {"tier": "basic", "credit": 5, "memo": "a", "lines": [{"sku": "a", "qty": 2}, {"sku": "b", "qty": 3}]}
        """
      Then result
        """
        {"ok": true, "off": 0, "note": "a", "skus": ["a", "b"]}
        """
    Scenario: Gold
      Given cart
        """
        {"tier": "gold", "credit": -8, "memo": null, "lines": [{"sku": "a", "qty": 60}]}
        """
      Then result
        """
        {"ok": true, "off": 20, "note": "", "skus": ["a"]}
        """
"#;

const CART_MODEL: &str = r#"def units (lines : List SpecInput_Lines_Item) : Nat :=
  (lines.map (·.qty)).foldl (· + ·) 0

def evaluate (input : SpecInput) : SpecOutput :=
  let sum := units input.lines
  let note := input.memo.getD ""
  { ok := decide (sum ≤ 100 ∧ -50 ≤ input.credit ∧ note.length ≤ 20),
    off := if input.tier = .«gold» ∧ 50 ≤ sum then 20 else 0,
    note := note, skus := input.lines.map (·.sku) }"#;

const CART_RULE: &str = "theorem rule_1_a_cart_has_at_most_100_units (input : SpecInput)
    (h : (evaluate input).ok = true) : units input.lines ≤ 100 := by
  simp [evaluate] at h; exact h.1";

const DOUBLE: &str = "@slug(02-double)
Feature: Double
  Rule: The result is twice the value
    Scenario: Three
      Given value is 3
      Then result is 6
";

const DOUBLE_RULE: &str = "theorem rule_1_the_result_is_twice_the_value (input : SpecInput) :
    (evaluate input).result = 2 * input.value := by
  rfl";

const GO: &str = r#"package cart

import (
	"math/bits"
	"os"
	"unicode/utf8"
)

// Total stops at the largest number instead of starting again at 0.
func Total(quantities []uint64) uint64 {
	var sum uint64
	for _, quantity := range quantities {
		var carry uint64
		if sum, carry = bits.Add64(sum, quantity, 0); carry != 0 {
			return ^uint64(0)
		}
	}
	return sum
}

func Check(gold bool, credit int64, note string, sum uint64) (bool, uint64) {
	length := utf8.RuneCountInString(note)
	few := sum <= 100
	if os.Getenv("BUGS") == "sum" {
		few = sum < 100
	}
	off := uint64(0)
	if gold && sum >= 50 {
		off = 20
	}
	return few && credit >= -50 && length <= 20, off
}
"#;

const ADAPTER: &str = r#"package oracle

import "example.com/shop/cart"

func evaluate(input Input) Output {
	var quantities []uint64
	var skus []string
	for _, line := range input.Lines {
		quantities = append(quantities, line.Qty)
		skus = append(skus, line.Sku)
	}
	note := ""
	if input.Memo != nil {
		note = *input.Memo
	}
	ok, off := cart.Check(input.Tier == InputTierGold, input.Credit, note, cart.Total(quantities))
	return Output{Ok: ok, Off: off, Note: note, Skus: skus}
}
"#;

const DOUBLE_ADAPTER: &str = "package oracle

func evaluate(input Input) Output {
	return Output{Result: 2 * input.Value}
}
";

fn run(root: &Path, args: &[&str]) {
    let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(root)
        .args(args)
        .output()
        .expect("run bluffproof");
    assert!(output.status.success(), "{args:?}: {output:?}");
}

fn fill_model(root: &Path, module: &str, model: &str, rule: &str) {
    let path = root.join(format!("formal/Specs/{module}.lean"));
    let source = fs::read_to_string(&path).expect("compiled module");
    let at = |text: &str| source.find(text).expect(text);
    let source = format!(
        "{}{model}\n\n{}{rule}\n\nend Specs.{module}\n",
        &source[..at("def evaluate")],
        &source[at("-- BEGIN GENERATED WIRE")..at("theorem rule_1")],
    );
    fs::write(path, source).expect("model and proof");
}

/// Runs `verify` with one mistake planted.
fn verify(root: &Path, bug: &str, extra: &[&str]) -> Option<(bool, Value)> {
    let _ = fs::remove_dir_all(root.join("specs/corpus"));
    let output = bluffproof(root)?
        .args(["verify", "--require-suites", "--format", "json"])
        .args(extra)
        .env("BUGS", bug)
        .env_remove("BLUFFPROOF_PARITY_SEED")
        .output()
        .expect("run verify");
    Some((output.status.success(), report(&output)))
}

fn has_go() -> bool {
    has_tool("Go", Command::new("go").arg("version").output().is_ok())
}

fn message(report: &Value) -> String {
    let message = &report["diagnostics"][0]["message"];
    message.as_str().unwrap_or_default().to_owned()
}

/// An empty directory that `init` and `compile` turn into a project with two features.
fn project(root: &Path) {
    write(&root.join("specs/01-cart.feature"), CART);
    write(&root.join("specs/02-double.feature"), DOUBLE);
    write(&root.join("formal/lean-toolchain"), &toolchain());
    write(&root.join("go.mod"), "module example.com/shop\n\ngo 1.21\n");
    write(&root.join("cart/cart.go"), GO);
    run(root, &["compile", "--no-agents", "--lang", "go"]);
    fill_model(root, "Cart", CART_MODEL, CART_RULE);
    let model = "def evaluate (input : SpecInput) : SpecOutput :=\n  { result := 2 * input.value }";
    fill_model(root, "Double", model, DOUBLE_RULE);
}

#[test]
fn a_go_parity_test_finds_planted_mistakes() {
    if !has_go() {
        return;
    }
    let project_dir = tempfile::tempdir().expect("project");
    let root = project_dir.path();
    project(root);
    let cart = root.join("tests/01_cart_oracle/adapter_test.go");

    // The scaffold is not connected, and the message says what to do.
    let Some((passed, report)) = verify(root, "", &[]) else {
        return;
    };
    assert!(!passed, "{report}");
    let text = message(&report);
    assert!(text.contains("still calls notConnected"), "{text}");
    assert!(text.contains("Import your package there"), "{text}");
    assert_eq!(report["diagnostics"][0]["code"], "BP304", "{report}");
    assert_eq!(report["lakeBuild"], "pending", "{report}");

    write(&cart, ADAPTER);
    write(
        &root.join("tests/02_double_oracle/adapter_test.go"),
        DOUBLE_ADAPTER,
    );
    // No implementation can agree where the model's own result is too large, so the model has to
    // change.
    let (passed, report) = verify(root, "", &[]).expect("Lean toolchain");
    assert!(!passed, "{report}");
    let first = json!({"value": 1_u64 << 52});
    let found = &report["diagnostics"][0];
    assert_eq!(found["counterexample"]["input"], first, "{report}");
    assert_eq!(found["code"], "BP307", "{report}");
    let hint = found["hint"].as_str().expect("hint");
    assert!(hint.contains("what happens for large inputs"), "{report}");

    let (passed, report) = verify(root, "", &["--spec", "Cart"]).expect("Lean toolchain");
    assert!(passed, "{report}");
    let suite = &report["suites"][0];
    assert_eq!(suite["comparisonMode"], "runner", "{report}");
    assert!(report["comparisons"].as_u64() > Some(1000), "{report}");

    let (passed, report) = verify(root, "sum", &["--spec", "Cart"]).expect("Lean toolchain");
    assert!(!passed, "{report}");
    let first =
        json!({"tier": "basic", "credit": 0, "memo": null, "lines": [{"sku": "", "qty": 100}]});
    assert_eq!(
        report["diagnostics"][0]["counterexample"]["input"], first,
        "{report}"
    );

    // A suite that never starts the generated test proves nothing.
    write(
        &root.join(".bluffproof.toml"),
        "[suites.Go]\ncommand = [\"go\", \"test\", \"-run\", \"Nothing\", \"./tests/...\"]\n",
    );
    let (passed, report) = verify(root, "", &["--spec", "Cart"]).expect("Lean toolchain");
    assert!(!passed, "{report}");
    assert!(message(&report).contains("01-cart"), "{report}");
    fs::remove_file(root.join(".bluffproof.toml")).expect("remove config");

    // Code that does not compile is named, not only its package.
    write(&cart, &ADAPTER.replace("Off: off", "Off: off + of"));
    let (passed, report) = verify(root, "", &["--spec", "Cart"]).expect("Lean toolchain");
    assert!(!passed, "{report}");
    assert!(message(&report).contains("undefined: of"), "{report}");
    let found = &report["diagnostics"][0];
    assert_eq!(found["code"], "BP302", "{report}");
    let place = json!({"file": "tests/01_cart_oracle/adapter_test.go", "line": 17});
    assert_eq!(found["file"], place, "{report}");
    let hint = "Correct the Go code at tests/01_cart_oracle/adapter_test.go:17.";
    assert_eq!(found["hint"], hint, "{report}");

    // So is an import that leads nowhere.
    write(&cart, &ADAPTER.replace("shop/cart", "shop/crat"));
    let (passed, report) = verify(root, "", &["--spec", "Cart"]).expect("Lean toolchain");
    assert!(!passed, "{report}");
    let found = &report["diagnostics"][0];
    assert_eq!(found["code"], "BP302", "{report}");
    assert_eq!(found["file"]["line"], 3, "{report}");
    let hint = found["hint"].as_str().expect("hint");
    assert!(hint.contains("correct the path of that import"), "{report}");

    // Without Go no suite starts.
    write(
        &root.join(".bluffproof.toml"),
        "[suites.Go]\ncommand = [\"go\", \"test\", \"-count=1\", \"./tests/...\"]\nenv = { PATH = \"/nowhere\" }\n",
    );
    let (passed, report) = verify(root, "", &["--spec", "Cart"]).expect("Lean toolchain");
    assert!(!passed, "{report}");
    assert_eq!(report["diagnostics"][0]["code"], "BP304", "{report}");
    assert!(message(&report).contains("install Go 1.21"), "{report}");
}

const TIMER: &str =
    "@slug(01-timer) @int(offset) @range(minutes, 10..525600) @range(offset, -720..840)
Feature: Timer
  Rule: The seconds are the minutes times 60
    Scenario: One hour
      Given minutes is 60 and offset is 60
      Then seconds is 3600 and ahead is true
";

/// The code takes smaller numbers than the feature's types can hold.
const TIMER_GO: &str = r#"package timer

import "os"

func Seconds(minutes uint32, offset int16) (uint64, bool) {
	bug := os.Getenv("BUGS")
	if bug == "end" && minutes == 525600 || bug == "low" && offset == -720 || bug == "all" {
		return 1, false
	}
	return uint64(minutes) * 60, offset > 0
}
"#;

#[test]
fn numbers_of_a_go_test_stay_in_their_range() {
    if !has_go() {
        return;
    }
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join("specs/01-timer.feature"), TIMER);
    write(&root.join("formal/lean-toolchain"), &toolchain());
    write(&root.join("go.mod"), "module example.com/shop\n\ngo 1.21\n");
    write(&root.join("timer/timer.go"), TIMER_GO);
    run(root, &["compile", "--no-agents", "--lang", "go"]);
    fill_model(
        root,
        "Timer",
        "def evaluate (input : SpecInput) : SpecOutput :=
  { seconds := input.minutes * 60, ahead := decide (0 < input.offset) }",
        "theorem rule_1_the_seconds_are_the_minutes_times_60 (input : SpecInput) :
    (evaluate input).seconds = input.minutes * 60 := rfl",
    );
    // Numbers outside the range would lose digits here, and the comparison would fail.
    write(
        &root.join("tests/01_timer_oracle/adapter_test.go"),
        "package oracle

import \"example.com/shop/timer\"

func evaluate(input Input) Output {
	seconds, ahead := timer.Seconds(uint32(input.Minutes), int16(input.Offset))
	return Output{Seconds: seconds, Ahead: ahead}
}
",
    );
    let Some((passed, report)) = verify(root, "", &[]) else {
        return;
    };
    assert!(passed, "{report}");
    assert_eq!(
        report["ranges"].as_array().map(Vec::len),
        Some(2),
        "{report}"
    );
    assert_eq!(report["codeConstants"], Value::Null, "{report}");
    // Only the proofs are built, so a mistake in the Go code does not show.
    let built = bluffproof(root)
        .expect("Lean toolchain")
        .args(["verify", "--build-only"])
        .env("BUGS", "all")
        .output()
        .expect("run bluffproof");
    assert!(built.status.success(), "{built:?}");
    let text = String::from_utf8_lossy(&built.stdout);
    assert!(text.contains("Nothing is verified yet"), "{text}");
    assert!(!root.join("specs/corpus").exists());
    // Both ends are always tried, and a simpler input never leaves the range.
    for (bug, field, number) in [
        ("end", "minutes", 525_600),
        ("low", "offset", -720),
        ("all", "minutes", 10),
    ] {
        let (passed, report) = verify(root, bug, &[]).expect("Lean toolchain");
        assert!(!passed, "{report}");
        let input = &report["diagnostics"][0]["counterexample"]["input"];
        assert_eq!(input[field], number, "{bug}: {report}");
    }
}

/// Goes wrong in a different way for each credit.
const WRONG: &str = r#"package oracle

import (
	"os"
	"runtime"
)

func evaluate(input Input) Output {
	switch input.Credit {
	case 1:
		var table map[string]int
		table["sum"] = 1
	case 2:
		runtime.Goexit()
	case 3:
		os.Exit(0)
	case 4:
		return Output{Note: "\xff"}
	case 5:
		return notConnected(input)
	}
	return Output{}
}
"#;

/// Plays the part of `verify`: greets the test with `greeting`, sends `messages`, and returns
/// what each was answered with, and whether the test passed.
fn talk(suite: &mut Command, greeting: &str, messages: &[String]) -> (Vec<Value>, bool, String) {
    let directory = tempfile::tempdir_in("/tmp").expect("socket directory");
    let address = directory.path().join("s");
    let listener = UnixListener::bind(&address).expect("listen");
    let suite = suite
        .env("BLUFFPROOF_ADAPTER_SOCKET", &address)
        .env("BLUFFPROOF_ADAPTER_TOKEN", "t0k")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("run the test");
    let (mut socket, _) = listener.accept().expect("connection");
    let mut reader = BufReader::new(socket.try_clone().expect("clone socket"));
    let mut read = || {
        let mut line = String::new();
        reader.read_line(&mut line).expect("answer");
        serde_json::from_str::<Value>(&line).expect("JSON answer")
    };
    let hello = read();
    assert_eq!(hello["type"], "hello");
    assert_eq!(hello["protocols"], json!([1]));
    assert_eq!(hello["token"], "t0k");
    writeln!(socket, "{greeting}").expect("greet");
    let mut answers = Vec::new();
    for message in messages {
        writeln!(socket, "{message}").expect("send");
        if message.contains("\"case\"") {
            answers.push(read());
        }
    }
    let output = suite.wait_with_output().expect("the test");
    let text = [output.stdout, output.stderr].concat();
    let text = String::from_utf8_lossy(&text).into_owned();
    (answers, output.status.success(), text)
}

fn go_test(root: &Path) -> Command {
    let mut command = Command::new("go");
    command
        .args(["test", "-count=1", "-v", "./tests/01_cart_oracle"])
        .current_dir(root);
    command
}

/// The page promises that its program is complete.
#[test]
fn the_adapter_in_the_protocol_page_works() {
    let page = lean_support::workspace_root().join("docs/reference/adapter-protocol.md");
    let page = fs::read_to_string(page).expect("protocol page");
    let (_, program) = page.split_once("```python\n").expect("program");
    let (program, _) = program.split_once("```").expect("end of program");
    let python = || {
        let mut command = Command::new("python3");
        command.args(["-c", program]);
        command
    };
    let welcome = json!({"type": "welcome", "protocol": 1}).to_string();
    let case = |id: u64, total: Value| {
        json!({"type": "case", "id": id, "input": {"total": total}}).to_string()
    };
    let done = |passed: bool| {
        json!({"type": "done", "passed": passed, "message": "they differ"}).to_string()
    };
    let id = (1 << 53) - 1;
    let messages = [case(id, json!(100)), case(2, json!("x")), done(true)];
    let (answers, passed, text) = talk(&mut python(), &welcome, &messages);
    assert!(passed, "{text}");
    assert_eq!(
        answers[0],
        json!({"type": "result", "id": id, "output": {"fee": 0}})
    );
    assert_eq!(answers[1]["type"], "panic");

    let (_, passed, text) = talk(&mut python(), &welcome, &[done(false)]);
    assert!(!passed && text.contains("they differ"), "{text}");
    let refuse = json!({"type": "refuse", "message": "old"}).to_string();
    let (_, passed, text) = talk(&mut python(), &refuse, &[]);
    assert!(!passed && text.contains("old"), "{text}");
    let skip = json!({"type": "skip", "message": "not chosen"}).to_string();
    let (_, passed, text) = talk(&mut python(), &skip, &[]);
    assert!(passed, "{text}");
}

/// Runs the steps of the page for a language that `compile` does not know.
#[test]
fn the_setup_in_the_protocol_page_works() {
    let page = lean_support::workspace_root().join("docs/reference/adapter-protocol.md");
    let page = fs::read_to_string(page).expect("protocol page");
    let (before, steps) = page.split_once("## Set up a project").expect("steps");
    let block = |text: &str, kind: &str, number: usize| {
        let blocks = text.split(&format!("```{kind}\n")).nth(number);
        let block = blocks
            .and_then(|text| text.split_once("```"))
            .expect(kind)
            .0;
        // The blocks are indented as parts of a list.
        let lines: Vec<_> = (block.lines())
            .map(|line| line.strip_prefix("   ").unwrap_or(line))
            .collect();
        lines.join("\n") + "\n"
    };
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    let feature = block(steps, "markdown", 1);
    write(&root.join("specs/01-shipping.feature.md"), &feature);
    write(&root.join(".bluffproof.toml"), &block(steps, "toml", 1));
    let commands = block(steps, "bash", 1);
    assert!(commands.starts_with("bluffproof compile\nrm tests/01_shipping_oracle.rs\n"));
    run(root, &["compile"]);
    fs::remove_file(root.join("tests/01_shipping_oracle.rs")).expect("the Rust test");
    let [model, theorem] = [1, 2].map(|number| block(steps, "lean", number));
    fill_model(root, "Shipping", &model, &theorem);
    let adapter = root.join("tests/shipping_adapter.py");
    let (_, program) = before.split_once("```python\n").expect("program");
    let (program, _) = program.split_once("```").expect("end of program");
    write(&adapter, program);

    let Some((passed, report)) = verify(root, "", &[]) else {
        return;
    };
    assert!(!passed, "{report}");
    let text = message(&report);
    let (_, schema) = text.split_once("schema \"").expect("schema");
    let (schema, _) = schema.split_once('"').expect("schema");
    let program = program.replace("copy the hash that verify prints", schema);
    write(&adapter, &program);
    let (passed, report) = verify(root, "", &[]).expect("Lean toolchain");
    assert!(passed, "{report}");
}

#[test]
fn the_go_adapter_reports_everything_that_can_go_wrong() {
    if !has_go() {
        return;
    }
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join("specs/01-cart.feature"), CART);
    write(&root.join("go.mod"), "module example.com/shop\n\ngo 1.21\n");
    run(root, &["compile", "--no-agents", "--lang", "go"]);
    write(&root.join("tests/01_cart_oracle/adapter_test.go"), WRONG);

    let case = |id: u64, credit: i64| {
        json!({"type": "case", "id": id, "later": true, "input": {"tier": "gold", "credit": credit, "memo": null, "lines": []}}).to_string()
    };
    let largest = (1 << 53) - 1;
    let mut messages: Vec<_> = (1..=5).map(|credit| case(largest, credit)).collect();
    messages.push(case(7, -9));
    messages.push(json!({"type": "done", "passed": true, "message": ""}).to_string());
    let welcome = json!({"type": "welcome", "protocol": 1}).to_string();
    let (answers, passed, text) = talk(&mut go_test(root), &welcome, &messages);
    assert!(passed, "{text}");
    for (answer, expected) in answers.iter().zip([
        "assignment to entry in nil map at tests/01_cart_oracle/adapter_test.go:12",
        "evaluate called runtime.Goexit",
        "unexpected call to os.Exit(0) during test at tests/01_cart_oracle/adapter_test.go:16",
        "output.note is not valid UTF-8: \"\\xff\"",
        "evaluate in adapter_test.go does not call your code yet",
    ]) {
        assert_eq!(answer["type"], "panic", "{answer}");
        assert_eq!(answer["id"], largest, "{answer}");
        let message = answer["message"].as_str().expect("message");
        assert!(message.starts_with(expected), "{message}");
    }
    // A nil slice is an empty list, and zero values are not left out.
    let output = json!({"ok": false, "off": 0, "note": "", "skus": []});
    assert_eq!(
        answers[5],
        json!({"type": "result", "id": 7, "output": output})
    );

    let refuse = json!({"type": "refuse", "message": "the types are old"}).to_string();
    let (_, passed, text) = talk(&mut go_test(root), &refuse, &[]);
    assert!(!passed && text.contains("the types are old"), "{text}");
    let skip = json!({"type": "skip", "message": "not chosen"}).to_string();
    let (_, passed, text) = talk(&mut go_test(root), &skip, &[]);
    assert!(passed && text.contains("SKIP: TestParity"), "{text}");
    let failed = json!({"type": "done", "passed": false, "message": "they differ"}).to_string();
    let (_, passed, text) = talk(&mut go_test(root), &welcome, &[failed]);
    assert!(!passed && text.contains("they differ"), "{text}");
}

#[test]
fn generated_go_is_formatted_and_free_of_warnings() {
    if !has_go() {
        return;
    }
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/compile-snapshot");
    for name in ["every-type.feature", "nested.feature.md", "finite.feature"] {
        let source = fs::read_to_string(fixtures.join(name)).expect("fixture");
        write(&root.join("specs").join(name), &source);
    }
    write(&root.join("specs/01-cart.feature"), CART);
    write(&root.join("go.mod"), "module example.com/shop\n\ngo 1.21\n");
    run(root, &["compile", "--no-agents", "--lang", "go"]);
    for command in [["gofmt", "-l", "."], ["go", "vet", "./..."]] {
        let output = Command::new(command[0])
            .args(&command[1..])
            .current_dir(root)
            .output()
            .expect(command[0]);
        assert!(output.status.success(), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
    }
}

/// Without a `go` line, Go reads a module as Go 1.16, which has no `any`.
#[test]
fn generated_go_needs_no_new_language_version() {
    if !has_go() {
        return;
    }
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    let source = Path::new(env!("CARGO_MANIFEST_DIR"));
    let source = source.join("tests/fixtures/compile-snapshot/every-type.feature");
    let source = fs::read_to_string(source).expect("fixture");
    write(&root.join("specs/every-type.feature"), &source);
    for version in ["", "\ngo 1.16\n"] {
        let module = format!("module example.com/shop\n{version}");
        write(&root.join("go.mod"), &module);
        run(root, &["compile", "--no-agents"]);
        let output = Command::new("go")
            .args(["vet", "-mod=mod", "./..."])
            .current_dir(root)
            .output()
            .expect("go vet");
        assert!(output.status.success(), "{version:?}: {output:?}");
    }
}

#[test]
fn a_new_slug_moves_the_go_test_with_its_adapter() {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    let feature = |number: &str| CART.replace("01-cart", &format!("{number}-cart"));
    write(&root.join("specs/cart.feature"), &feature("01"));
    write(&root.join("go.mod"), "module example.com/shop\n");
    run(root, &["compile", "--no-agents"]);
    let old = root.join("tests/01_cart_oracle");
    write(&old.join("adapter_test.go"), ADAPTER);

    // A second compile keeps the adapter and changes nothing.
    run(root, &["compile", "--no-agents"]);
    run(root, &["compile", "--no-agents", "--check"]);

    write(&root.join("specs/cart.feature"), &feature("02"));
    write(&old.join("helper_test.go"), "package oracle\n");
    let compile = || {
        Command::new(env!("CARGO_BIN_EXE_bluffproof"))
            .current_dir(root)
            .args(["compile", "--no-agents"])
            .output()
            .expect("run compile")
    };
    let output = compile();
    let text = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{text}");
    assert!(
        text.contains("Rename the directory to tests/02_cart_oracle"),
        "{text}"
    );
    assert!(old.join("bluffproof_test.go").is_file());

    fs::remove_file(old.join("helper_test.go")).expect("remove helper");
    let output = compile();
    assert!(output.status.success(), "{output:?}");
    let new = root.join("tests/02_cart_oracle");
    let adapter = fs::read_to_string(new.join("adapter_test.go")).expect("moved adapter");
    assert_eq!(adapter, ADAPTER);
    assert!(new.join("bluffproof_test.go").is_file());
    assert!(!old.join("bluffproof_test.go").exists());
    assert!(!old.join("adapter_test.go").exists());

    // An edit of the generated file is not accepted, and `--check` names the file.
    let generated = new.join("bluffproof_test.go");
    let source = fs::read_to_string(&generated).expect("generated test");
    write(&generated, &source.replace("t.Fatal(message.Message)", ""));
    let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(root)
        .args(["compile", "--no-agents", "--check"])
        .output()
        .expect("run compile --check");
    assert!(!output.status.success(), "{output:?}");
    let text = String::from_utf8_lossy(&output.stderr);
    assert!(text.contains("02_cart_oracle/bluffproof_test.go"), "{text}");
    let output = compile();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(fs::read_to_string(&generated).expect("restored"), source);
}

#[test]
fn init_makes_a_go_module_in_an_empty_directory() {
    let project = tempfile::tempdir().expect("project");
    let root = project.path().join("My Shop");
    fs::create_dir(&root).expect("create project");
    // A manifest of another language does not make the project a Go module.
    write(&root.join("package.json"), "{}");
    run(
        &root,
        &["init", "limit", "--bdd", "--lang", "go", "--no-agents"],
    );
    let module = fs::read_to_string(root.join("go.mod")).expect("go.mod");
    assert_eq!(module, "module example.com/my-shop\n\ngo 1.21\n");
    assert!(root.join("tests/limit_oracle/adapter_test.go").is_file());

    // A spec without a feature has no generated test, so Go cannot serve it.
    let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(project.path())
        .args(["init", "limit", "--lang", "go"])
        .output()
        .expect("run init");
    assert!(!output.status.success());
    let text = String::from_utf8_lossy(&output.stderr);
    assert!(
        text.contains("bluffproof init limit --bdd --lang go"),
        "{text}"
    );
    assert!(!project.path().join("formal").exists());
}
