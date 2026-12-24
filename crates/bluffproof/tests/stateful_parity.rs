//! Mistakes in Rust, TypeScript, Python and Go code that only a sequence of commands shows. One
//! project serves every case, because building its Lean files is slow.
#![cfg(unix)]

mod lean_support;

use std::fs;
use std::path::Path;
use std::process::Command;

use lean_support::{bluffproof, has_tool, report, toolchain, write};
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
