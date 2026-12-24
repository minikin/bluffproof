//! Mistakes in Rust, TypeScript, Python and Go code that only a sequence of commands shows. One
//! project serves every case, because building its Lean files is slow.
#![cfg(unix)]

mod lean_support;

use std::fs;
use std::path::Path;
use std::process::Command;

use lean_support::{bluffproof, has_tool, report, report as report_of, toolchain, write};
use serde_json::{Value, json};

const FEATURE: &str = include_str!("fixtures/stateful/lease.feature");
const MODEL: &str = include_str!("fixtures/stateful/model.lean");
const RULES: &str = include_str!("fixtures/stateful/rules.lean");

const LANGUAGES: [&str; 4] = ["Rust", "TypeScript", "Python", "Go"];

fn command(language: &str) -> &'static str {
    match language {
        "Rust" => "cargo test --offline",
        "TypeScript" => "node --experimental-strip-types --test tests/02_lease.oracle.test.ts",
        "Python" => "python3 -m unittest discover -s tests",
        _ => "go test -count=1 ./tests/...",
    }
}

fn suites(languages: &[&str]) -> String {
    let suite = |name: &&str| {
        let words: Vec<_> = command(name).split(' ').collect();
        format!("[suites.{name}]\ncommand = {words:?}\n")
    };
    languages.iter().map(suite).collect::<Vec<_>>().concat()
}

fn run_compile(root: &Path) {
    let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(root)
        .args(["compile", "--no-agents"])
        .output()
        .expect("run compile");
    assert!(output.status.success(), "{output:?}");
}

/// Puts the adapter between the generated blocks.
fn connect(path: &Path, comment: &str, adapter: &str) {
    let source = fs::read_to_string(path).expect("generated test");
    let end = format!("{comment} END GENERATED PARITY HARNESS\n");
    let begin = format!("{comment} BEGIN GENERATED PARITY TESTS\n");
    let (harness, rest) = source.split_once(&end).expect("harness block");
    let (_, tests) = rest.split_once(&begin).expect("tests block");
    fs::write(path, format!("{harness}{end}\n{adapter}\n\n{begin}{tests}")).expect("adapter");
}

const GO_ADAPTER: &str = "tests/02_lease_oracle/adapter_test.go";
const PYTHON_TEST: &str = "tests/test_02_lease_oracle.py";

fn project(root: &Path) {
    write(&root.join("specs/02-lease.feature"), FEATURE);
    write(&root.join("formal/lean-toolchain"), &toolchain());
    write(
        &root.join("Cargo.toml"),
        "[package]\nname = \"planted\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[workspace]\n",
    );
    write(&root.join("package.json"), "{\"type\": \"module\"}\n");
    write(&root.join("pyproject.toml"), "");
    write(
        &root.join("go.mod"),
        "module example.com/planted\n\ngo 1.21\n",
    );
    write(
        &root.join("src/lib.rs"),
        include_str!("fixtures/stateful/lease.rs"),
    );
    write(
        &root.join("src/lease.ts"),
        include_str!("fixtures/stateful/lease.ts"),
    );
    write(
        &root.join("src/lease.py"),
        include_str!("fixtures/stateful/lease.py"),
    );
    write(
        &root.join("lease/lease.go"),
        include_str!("fixtures/stateful/lease.go.txt"),
    );
    run_compile(root);
    let module = root.join("formal/Specs/Lease.lean");
    let source = fs::read_to_string(&module).expect("module");
    let at = |text: &str| source.find(text).expect(text);
    let types = at("-- END GENERATED TYPES\n") + "-- END GENERATED TYPES\n".len();
    let source = format!(
        "{}\n{MODEL}\n{}{RULES}\nend Specs.Lease\n",
        &source[..types],
        &source[at("-- BEGIN GENERATED WIRE")..at("-- Rule 1")],
    );
    write(&module, &source);
}

fn connect_all(root: &Path) {
    let test = |name: &str| root.join("tests").join(name);
    connect(
        &test("02_lease_oracle.rs"),
        "//",
        include_str!("fixtures/stateful/adapter.rs"),
    );
    connect(
        &test("02_lease.oracle.test.ts"),
        "//",
        include_str!("fixtures/stateful/adapter.ts"),
    );
    connect(
        &root.join(PYTHON_TEST),
        "#",
        include_str!("fixtures/stateful/adapter.py"),
    );
    write(
        &root.join(GO_ADAPTER),
        include_str!("fixtures/stateful/adapter.go.txt"),
    );
    write(&root.join(".bluffproof.toml"), &suites(&LANGUAGES));
}

/// Runs `verify` with one mistake planted: whether it passed, its JSON report, and its text.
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

/// What the suite of `language` found.
fn found<'r>(report: &'r Value, language: &str) -> &'r Value {
    let all = report["diagnostics"].as_array().expect("diagnostics");
    let own = |found: &&Value| found["counterexample"]["suite"] == language;
    all.iter()
        .find(own)
        .unwrap_or_else(|| panic!("no counterexample of {language}: {report:#}"))
}

fn message(report: &Value) -> String {
    report["diagnostics"][0]["message"]
        .as_str()
        .unwrap_or_default()
        .to_owned()
}

fn has_tools() -> bool {
    let runs = |name: &str, arg: &str| Command::new(name).arg(arg).output().is_ok();
    has_tool("Go", runs("go", "version"))
        && has_tool("Node.js", runs("node", "--version"))
        && has_tool("Python", runs("python3", "--version"))
}

#[test]
fn a_mistake_that_needs_two_commands_is_found_in_every_language() {
    if !has_tools() {
        return;
    }
    let project_dir = tempfile::tempdir().expect("project");
    let root = project_dir.path();
    project(root);

    // No scaffold passes, and each says what to do.
    for language in LANGUAGES {
        write(&root.join(".bluffproof.toml"), &suites(&[language]));
        let Some((passed, report)) = verify(root, "", &[]) else {
            return;
        };
        assert!(!passed, "{report:#}");
        assert!(
            message(&report).contains("connected") || message(&report).contains("notConnected"),
            "{report:#}"
        );
    }

    connect_all(root);
    // A new Rust project has no lock file yet, and its first `verify` passes too.
    fs::remove_file(root.join("Cargo.lock")).expect("the lock file of the first run");
    let (passed, report) = verify(root, "", &[]).expect("Lean toolchain");
    assert!(passed, "{report:#}");
    assert!(root.join("Cargo.lock").is_file());
    for suite in report["suites"].as_array().expect("suites") {
        assert_eq!(suite["comparisonMode"], "runner", "{report:#}");
        eprintln!("{} {} ms", suite["language"], suite["durationMs"]);
    }
    eprintln!("whole verify {} ms", report["totalDurationMs"]);

    // The lease of another client never ends. The scenarios do not show it.
    let (passed, report) = verify(root, "expiry", &[]).expect("Lean toolchain");
    assert!(!passed, "{report:#}");
    for language in LANGUAGES {
        let found = found(&report, language);
        let sequence = &found["counterexample"];
        assert_eq!(
            sequence["input"]["commands"].as_array().map(Vec::len),
            Some(2),
            "{found:#}"
        );
        let text = found["message"].as_str().expect("message");
        assert!(text.contains("at command 2 of 2, acquire {"), "{text}");
        assert!(
            text.ends_with("expected {\"granted\":true}, got {\"granted\":false}"),
            "{text}"
        );
    }

    // An exception names its command.
    let (passed, report) = verify(root, "panic", &[]).expect("Lean toolchain");
    assert!(!passed, "{report:#}");
    for language in LANGUAGES {
        let found = found(&report, language);
        let text = found["counterexample"]["actual"].as_str().expect("panic");
        assert!(
            text.starts_with("panicked: command 2 (acquire): "),
            "{text}"
        );
        assert!(text.contains("lost"), "{text}");
    }

    // The constructor hands out what earlier sequences left.
    let (passed, report) = verify(root, "shared", &[]).expect("Lean toolchain");
    assert!(!passed, "{report:#}");
    for language in LANGUAGES {
        let found = found(&report, language);
        let hint = found["hint"].as_str().expect("hint");
        assert!(
            hint.contains("state from other sequences is still there"),
            "{found:#}"
        );
    }

    // A sequence that fails by chance may have another cause, and the corpus does not keep it.
    let (passed, report) = verify(root, "chance", &[]).expect("Lean toolchain");
    assert!(!passed, "{report:#}");
    let found = found(&report, "Python");
    let hint = found["hint"].as_str().expect("hint");
    assert!(hint.contains("the clock or a random number"), "{found:#}");
    assert!(!root.join("specs/corpus/02-lease.jsonl").exists());
}

/// The numbers of the setup and of every command stay in their ranges, also while a sequence gets
/// shorter, and both ends are tried.
#[test]
fn ranges_hold_in_a_sequence_and_the_score_covers_its_model() {
    if !has_tool(
        "Python",
        Command::new("python3").arg("--version").output().is_ok(),
    ) {
        return;
    }
    let project_dir = tempfile::tempdir().expect("project");
    let root = project_dir.path();
    project(root);
    let tags = "@stateful @range(now, 0..100)\n@range(ttl, 0..30)";
    let feature = FEATURE.replacen("@stateful", tags, 1);
    write(&root.join("specs/02-lease.feature"), &feature);
    for manifest in ["Cargo.toml", "package.json", "go.mod"] {
        fs::remove_file(root.join(manifest)).expect("manifest");
    }
    fs::remove_dir_all(root.join("tests")).expect("tests");
    run_compile(root);
    connect(
        &root.join(PYTHON_TEST),
        "#",
        include_str!("fixtures/stateful/adapter.py"),
    );
    write(&root.join(".bluffproof.toml"), &suites(&["Python"]));

    // The adapter refuses numbers outside.
    let Some((passed, report)) = verify(root, "range", &[]) else {
        return;
    };
    assert!(passed, "{report:#}");
    let range = |field: &str, max: u64| json!({"spec": "Lease", "field": field, "min": 0, "max": max, "input": true, "output": false});
    assert_eq!(
        report["ranges"],
        json!([range("now", 100), range("ttl", 30)])
    );
    // The fixture has 77 and 100. Its 1000 fits no range.
    let constants = &report["codeConstants"][0];
    assert_eq!(constants["numbers"], 2, "{constants:#}");

    // A fault in the model of a machine is a fault in one of its commands.
    let strength = &report["strength"][0];
    assert_eq!(strength["status"], "scored", "{report:#}");
    let suite = &strength["suites"][0];
    assert!(suite["noticed"].as_u64() >= Some(5), "{strength:#}");
    assert_eq!(suite["missed"], 0, "{strength:#}");
    // `compile` writes what runs the commands, so nothing there is a fault to look for.
    assert_eq!(strength["notRun"], 0, "{strength:#}");

    for (bug, now) in [("end", 100), ("code", 77)] {
        let (passed, report) = verify(root, bug, &[]).expect("Lean toolchain");
        assert!(!passed, "{report:#}");
        let input = &found(&report, "Python")["counterexample"]["input"];
        let command = json!([{"name": "acquire", "args": {"client": "", "now": now}}]);
        assert_eq!(input, &json!({"setup": {"ttl": 0}, "commands": command}));
    }
}

/// Writes `model` and `rules` into the module that `compile` made.
fn fill(root: &Path, module: &str, model: &str, rules: &str) {
    let path = root.join(format!("formal/Specs/{module}.lean"));
    let source = fs::read_to_string(&path).expect("module");
    let (types, _) = source
        .split_once("-- END GENERATED TYPES\n")
        .expect("types");
    let wire = source.find("-- BEGIN GENERATED WIRE").expect("wire");
    let end = "-- END GENERATED EXAMPLES\n";
    let examples = source.find(end).expect("examples") + end.len();
    let generated = &source[wire..examples];
    let source = format!(
        "{types}-- END GENERATED TYPES\n\n{model}\n\n{generated}\n{rules}\n\nend Specs.{module}\n"
    );
    write(&path, &source);
}

const BASKET: &str = "@slug(01-basket) @stateful
Feature: Basket
  Rule: Clearing empties the basket
    Scenario: Add and clear
      When add: item is \"a\"
      Then the values are
        \"\"\"json
        {\"all\": [\"a\"]}
        \"\"\"
      And state:
        \"\"\"json
        {\"items\": [\"a\"]}
        \"\"\"
      When add: item is \"b\"
      Then the values are
        \"\"\"json
        {\"all\": [\"a\", \"b\"]}
        \"\"\"
      And state:
        \"\"\"json
        {\"items\": [\"a\", \"b\"]}
        \"\"\"
      When clear
      Then count is 0
      And state:
        \"\"\"json
        {\"items\": []}
        \"\"\"
";
const BASKET_MODEL: &str = "structure State where
  items : List String
  deriving Repr, DecidableEq

def init : State := { items := [] }

def onAdd (state : State) (args : AddArgs) : State × AddResult :=
  let items := state.items ++ [args.item]
  ({ items }, { all := items })

def onClear (_state : State) : State × ClearResult := ({ items := [] }, { count := 0 })

def observe (state : State) : Observed := { items := state.items }";
const BASKET_RULE: &str =
    "theorem rule_1_clearing_empties_the_basket (state : State) (_h : Reachable state) :
    (observe (onClear state).1).items = [] := rfl";

/// These hand out the list that they change later. With the bug, each command after the first one
/// removes what the one before added too much.
const BASKET_PY: &str = "import os


class Adapter:
    def __init__(self):
        self.items = []

    def add(self, args):
        if os.environ.get('BUGS') == 'late':
            self.items[:] = [item for item in self.items if item != 'extra']
            self.items += [args['item'], 'extra']
        else:
            self.items.append(args['item'])
        return {'all': self.items}

    def clear(self):
        self.items.clear()
        return {'count': len(self.items)}

    def observe(self):
        return {'items': self.items}
";
const BASKET_TS: &str = "class Adapter {
  private readonly items: string[] = [];
  add(args: AddArgs): AddResult {
    if (process.env.BUGS === 'late') {
      const kept = this.items.filter((item) => item !== 'extra');
      this.items.splice(0, this.items.length, ...kept, args.item, 'extra');
    } else {
      this.items.push(args.item);
    }
    return { all: this.items };
  }
  clear(): ClearResult {
    this.items.length = 0;
    return { count: this.items.length };
  }
  observe(): Observed { return { items: this.items }; }
}
";
const BASKET_GO: &str = "package oracle

import \"os\"

type adapter struct{ items []string }

func start() *adapter { return &adapter{items: make([]string, 0, 64)} }

func (a *adapter) Add(args AddArgs) AddResult {
	late := os.Getenv(\"BUGS\") == \"late\"
	if n := len(a.items); late && n > 0 {
		a.items = a.items[:n-1]
	}
	a.items = append(a.items, args.Item)
	if late {
		a.items = append(a.items, \"extra\")
	}
	return AddResult{All: a.items}
}

func (a *adapter) Clear() ClearResult {
	clear(a.items)
	a.items = a.items[:0]
	return ClearResult{Count: uint64(len(a.items))}
}

func (a *adapter) observe() Observed { return Observed{Items: a.items} }
";

/// An adapter may return an object that later commands change. Each step counts as it was when its
/// command ended, so correct code passes, and a later command cannot repair a wrong step.
#[test]
fn a_step_is_kept_as_it_was_when_its_command_ended() {
    if !has_tools() {
        return;
    }
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join("specs/01-basket.feature"), BASKET);
    write(&root.join("formal/lean-toolchain"), &toolchain());
    write(&root.join("package.json"), "{\"type\": \"module\"}\n");
    write(&root.join("pyproject.toml"), "");
    write(&root.join("go.mod"), "module example.com/shop\n\ngo 1.21\n");
    run_compile(root);
    fill(root, "Basket", BASKET_MODEL, BASKET_RULE);
    connect(&root.join("tests/test_01_basket_oracle.py"), "#", BASKET_PY);
    connect(
        &root.join("tests/01_basket.oracle.test.ts"),
        "//",
        BASKET_TS,
    );
    write(
        &root.join("tests/01_basket_oracle/adapter_test.go"),
        BASKET_GO,
    );
    let languages = ["TypeScript", "Python", "Go"];
    let config = suites(&languages).replace("02_lease", "01_basket");
    write(&root.join(".bluffproof.toml"), &config);

    let Some((passed, report)) = verify(root, "", &[]) else {
        return;
    };
    assert!(passed, "{report:#}");
    let (passed, report) = verify(root, "late", &[]).expect("Lean toolchain");
    assert!(!passed, "{report:#}");
    for language in languages {
        let sequence = &found(&report, language)["counterexample"];
        let commands = sequence["input"]["commands"].as_array().map(Vec::len);
        assert_eq!(commands, Some(1), "{language}: {sequence:#}");
    }

    // The step that a later command repairs is the one that is wrong.
    let saved = json!({"setup": {}, "commands": [
        {"name": "add", "args": {"item": "a"}}, {"name": "clear", "args": {}}]});
    let corpus = root.join("specs/corpus/01-basket.jsonl");
    assert!(corpus.is_file());
    let script = "import json, sys
sys.path.insert(0, 'tests')
import test_01_basket_oracle as test
print(test.run_sequence(json.loads(sys.argv[1]), ['']))";
    let output = Command::new("python3")
        .args(["-c", script, &saved.to_string()])
        .current_dir(root)
        .env("BUGS", "late")
        .output()
        .expect("python3");
    let text = String::from_utf8_lossy(&output.stdout);
    let steps: Value = serde_json::from_str(&text).unwrap_or_else(|_| panic!("{output:?}"));
    assert_eq!(steps["steps"][0]["state"], json!({"items": ["a", "extra"]}));
    assert_eq!(steps["steps"][0]["result"], json!({"all": ["a", "extra"]}));
}

/// JSON writes `null` for a number like `NaN`, which would agree with a model without an answer.
#[test]
fn a_typescript_answer_that_json_cannot_hold_is_refused() {
    let template = include_str!("../src/gherkin/templates/stateful.ts.txt");
    let start = template.find("function kept(").expect("function");
    let length = template[start..].find("\n}\n").expect("end") + 3;
    let script = format!(
        "{}
const refused = [NaN, Infinity, {{ a: -Infinity }}, {{ a: [1, NaN] }}, [undefined], [() => 1],
  new Date(NaN), {{ a: new Map([[1, 2]]) }}, {{ a: new Set() }}];
for (const value of refused) {{
  let message = '';
  try {{ kept(value); }} catch (error) {{ message = String(error); }}
  if (!message.includes('which JSON cannot hold')) throw new Error(`accepted: ${{String(value)}}`);
}}
class Line {{ item = 'a'; note = undefined; }}
const answer = {{ a: null, b: [null, 1.5, 'x', [true]], c: new Line(), d: undefined, e: new Date(0) }};
const text = JSON.stringify(kept(answer));
if (text !== JSON.stringify(answer)) throw new Error(text);
if (kept(undefined) !== undefined || kept(null) !== null) throw new Error('no answer');
",
        &template[start..start + length]
    );
    let directory = tempfile::tempdir().expect("directory");
    let path = directory.path().join("kept.ts");
    write(&path, &script);
    let output = Command::new("node")
        .args(["--experimental-strip-types", "--no-warnings"])
        .arg(&path)
        .output()
        .expect("node");
    assert!(output.status.success(), "{output:?}");
}

const TRIES: &str = "@slug(01-tries) @stateful @range(limit, 1..2) @range(size, 1..1)
Feature: Tries
  Rule: The limit stops the tries
    Scenario: Two tries
      Given limit is 2
      When hit: size is 1
      Then ok is true
      When hit: size is 1
      Then ok is true
      When hit: size is 1
      Then ok is false
";
const TRIES_MODEL: &str = "structure State where
  hits : Nat
  deriving Repr, DecidableEq

def init (_setup : Setup) : State := { hits := 0 }

def onHit (setup : Setup) (state : State) (args : HitArgs) : State × HitResult :=
  if setup.limit < state.hits + args.size then (state, { ok := false })
  else ({ hits := state.hits + args.size }, { ok := true })";
const TRIES_RULE: &str = "theorem rule_1_the_limit_stops_the_tries (setup : Setup) (state : State)
    (_h : Reachable setup state) (args : HitArgs) (full : setup.limit < state.hits + args.size) :
    (onHit setup state args).2.ok = false := by simp [onHit, full]";
const TRIES_PY: &str = "class Adapter:
    def __init__(self, setup):
        self.limit, self.hits = setup['limit'], 0

    def hit(self, args):
        if self.hits + args['size'] > self.limit:
            return {'ok': False}
        self.hits += args['size']
        return {'ok': True}
";

/// Lean ends the type of a declaration at each of these words.
const WORDS: &str = "@slug(02-words) @stateful
Feature: Words
  Rule: A pour gives what it takes
    Scenario: Pour
      When given: throws is 2
      Then given is 2 and requires is 3
      And state: ensures is 2
";
const WORDS_MODEL: &str = "abbrev State := Nat

def init : State := 0

def onGiven (_state : State) (args : GivenArgs) : State × GivenResult :=
  (args.throws, { given := args.throws, requires := args.throws + 1 })

def observe (state : State) : Observed := { ensures := state }";
const WORDS_RULE: &str =
    "theorem rule_1_a_pour_gives_what_it_takes (state : State) (_h : Reachable state)
    (args : GivenArgs) : (onGiven state args).2.given = args.throws := rfl";
const PLAIN: &str = "@slug(03-plain)
Feature: Plain
  Rule: It gives what it takes
    Scenario: One
      Given throws is 2
      When run
      Then the values are
        \"\"\"json
        {\"given\": 2, \"ensures\": [{\"requires\": 2}]}
        \"\"\"
";
const PLAIN_MODEL: &str = "def evaluate (input : SpecInput) : SpecOutput :=
  { given := input.throws, ensures := [{ requires := input.throws }] }";
const PLAIN_RULE: &str = "theorem rule_1_it_gives_what_it_takes (input : SpecInput) :
    (evaluate input).given = input.throws := rfl";

/// One command whose argument has one value makes only as many sequences as there are lengths. And
/// a field can have the name of a word that Lean knows only after the type of a declaration.
#[test]
fn few_sequences_are_enough_and_words_of_a_contract_are_names() {
    let has_python = Command::new("python3").arg("--version").output().is_ok();
    if !has_tool("Python", has_python) {
        return;
    }
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join("specs/01-tries.feature"), TRIES);
    write(&root.join("specs/02-words.feature"), WORDS);
    write(&root.join("specs/03-plain.feature"), PLAIN);
    write(&root.join("formal/lean-toolchain"), &toolchain());
    write(&root.join("pyproject.toml"), "");
    run_compile(root);
    fill(root, "Tries", TRIES_MODEL, TRIES_RULE);
    fill(root, "Words", WORDS_MODEL, WORDS_RULE);
    fill(root, "Plain", PLAIN_MODEL, PLAIN_RULE);
    connect(&root.join("tests/test_01_tries_oracle.py"), "#", TRIES_PY);
    let config = suites(&["Python"]).replace("\"tests\"", "\"tests\", \"-p\", \"test_01*\"");
    write(&root.join(".bluffproof.toml"), &config);

    let Some((passed, report)) = verify(root, "", &["--spec", "Tries"]) else {
        return;
    };
    assert!(passed, "{report:#}");
    let output = bluffproof(root)
        .expect("Lean toolchain")
        .args(["verify", "--proof-only", "--format", "json"])
        .output()
        .expect("run verify");
    let report = report_of(&output);
    assert_eq!(report["decision"], "not_checked", "{report:#}");
    assert_eq!(report["examplesVerified"], 3, "{report:#}");
}

/// Every kind of type, a command that returns nothing, and no setup and no state.
#[test]
fn generated_go_is_formatted_and_free_of_warnings() {
    if !has_tools() {
        return;
    }
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(
        &root.join("specs/01-cart.feature"),
        include_str!("fixtures/stateful/cart.feature"),
    );
    write(&root.join("specs/02-lease.feature"), FEATURE);
    write(&root.join("go.mod"), "module example.com/shop\n\ngo 1.21\n");
    run_compile(root);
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

/// Asks the oracle for the answer, in a way that no search for a name finds.
const COPYING: &str = r#"
import json
import os
import subprocess


class Adapter:
    commands = []
    oracle = None

    def __init__(self, setup):
        self.setup, self.commands = setup, []

    def ask(self, name, args):
        self.commands.append({"name": name, "args": args})
        question = {"spec": SLUG, "input": {"setup": self.setup, "commands": self.commands}}
        if Adapter.oracle is None:
            Adapter.oracle = subprocess.Popen([os.environ["BLUFFPROOF_ORACLE" + "_BIN"]],
                                              stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.oracle.stdin.write(json.dumps(question).encode() + b"\n")
        self.oracle.stdin.flush()
        self.last = json.loads(self.oracle.stdout.readline())["steps"][-1]
        return self.last["result"]

    def acquire(self, args):
        return self.ask("acquire", args)

    def release(self, args):
        return self.ask("release", args)

    def observe(self):
        return self.last["state"]
"#;

/// Runs every command and leaves the last step out of its answer.
const SHORT: &str = r#"
import json
import os
import re
import socket
import sys

sys.path.insert(0, "src")
from lease import Lease

schema = re.search('SCHEMA = "(.*)"', open("tests/test_02_lease_oracle.py").read())[1]
connection = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
connection.connect(os.environ["BLUFFPROOF_ADAPTER_SOCKET"])
stream = connection.makefile("rwb")


def send(**message):
    stream.write(json.dumps(message).encode() + b"\n")
    stream.flush()


send(type="hello", protocols=[1], token=os.environ["BLUFFPROOF_ADAPTER_TOKEN"], adapter="own", spec="02-lease", schema=schema)
for line in stream:
    message = json.loads(line)
    if message["type"] == "done":
        break
    if message["type"] == "case":
        lease, steps = Lease(message["input"]["setup"]["ttl"]), []
        for command in message["input"]["commands"]:
            args = command["args"]
            if command["name"] == "acquire":
                result = {"granted": lease.acquire(args["client"], args["now"])}
            else:
                result = {"released": lease.release(args["client"])}
            steps.append({"result": result, "state": {"held": lease.holder is not None}})
        steps = steps[:1] + steps[1:-1]
        send(type="result", id=message["id"], output={"steps": steps})
"#;

#[test]
fn a_suite_that_does_not_test_the_code_fails() {
    if !has_tools() {
        return;
    }
    let project_dir = tempfile::tempdir().expect("project");
    let root = project_dir.path();
    project(root);
    connect_all(root);

    write(
        &root.join(".bluffproof.toml"),
        "[suites.Python]\ncommand = [\"true\"]\n",
    );
    let Some((passed, report)) = verify(root, "", &[]) else {
        return;
    };
    assert!(!passed, "{report:#}");
    assert!(
        message(&report).contains("no adapter connected for spec \"02-lease\""),
        "{report:#}"
    );

    write(&root.join(".bluffproof.toml"), &suites(&["Python"]));
    connect(&root.join(PYTHON_TEST), "#", COPYING);
    let (passed, report) = verify(root, "", &[]).expect("Lean toolchain");
    assert!(!passed, "{report:#}");
    let text = report["suites"][0]["detail"].as_str().expect("detail");
    assert!(
        text.contains("the suite asked the oracle about spec \"02-lease\""),
        "{text}"
    );

    // A report of a hand-written test does not stand in for the runner.
    write(
        &root.join("own.py"),
        "import json, os, subprocess\n\
         question = json.dumps({'spec': '02-lease', 'input': {'setup': {'ttl': 3}, 'commands': []}})\n\
         reply = subprocess.run([os.environ['BLUFFPROOF_ORACLE_BIN']], input=(question + '\\n').encode(), capture_output=True)\n\
         row = json.loads(question) | {'actual': json.loads(reply.stdout)}\n\
         open(os.environ['BLUFFPROOF_PARITY_REPORT'], 'a').write(json.dumps(row) + '\\n')\n",
    );
    connect(
        &root.join(PYTHON_TEST),
        "#",
        include_str!("fixtures/stateful/adapter.py"),
    );
    write(
        &root.join(".bluffproof.toml"),
        "[suites.Python]\ncommand = [\"python3\", \"own.py\"]\n",
    );
    let (passed, report) = verify(root, "", &[]).expect("Lean toolchain");
    assert!(!passed, "{report:#}");
    assert!(
        message(&report).contains("no adapter connected"),
        "{report:#}"
    );
    assert_eq!(report["oracleParity"], json!("failed"), "{report:#}");

    // An adapter for the protocol that answers for fewer commands than it was sent.
    write(&root.join("own.py"), SHORT);
    let (passed, report) = verify(root, "", &[]).expect("Lean toolchain");
    assert!(!passed, "{report:#}");
    let found = found(&report, "Python");
    let commands = found["counterexample"]["input"]["commands"].as_array();
    assert_eq!(commands.map(Vec::len), Some(2), "{found:#}");
    assert!(message(&report).contains("at command 2 of 2"), "{found:#}");
}
