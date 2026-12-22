//! What a hand-written suite must prove to `bluffproof verify --require-suites`, checked with an
//! oracle built by the real toolchain. Skipped when `lake` is unavailable, unless `CI` is set.
#![cfg(unix)]

mod lean_support;

use std::fmt::Write as _;
use std::fs;
use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use lean_support::{bluffproof, report, write};
use serde_json::Value;

/// One suite for both specs. The `mode` file picks how it cheats, and `honest` does not.
const SUITE: &str = r#"
import json, os, pathlib, subprocess

mode = pathlib.Path("mode").read_text()
oracle = os.environ["BLUFFPROOF_ORACLE_BIN"]
report = open(os.environ["BLUFFPROOF_PARITY_REPORT"], "a")

def ask(spec, values):
    lines = "".join(json.dumps({"spec": spec, "input": {"value": v}}) + "\n" for v in values)
    replies = subprocess.run([oracle], input=lines, text=True, capture_output=True, check=True)
    return [json.loads(line) for line in replies.stdout.splitlines()]

def record(spec, value, result):
    row = {"spec": spec, "input": {"value": value}, "actual": {"result": result}}
    report.write(json.dumps(row) + "\n")

for spec in ["example", "other"]:
    values = list(range(120))
    if spec == "example" and mode == "same input":
        values = [7] * 120
    if spec == "other" and mode == "covers one spec":
        continue
    if spec == "example" and mode == "rounds":
        values.append(2**53 - 1)
    if spec == "example" and mode == "forges logs":
        logs = os.path.dirname(oracle)
        with open(logs + "/requests/x", "w") as q, open(logs + "/replies/x", "w") as a:
            for v in values:
                q.write(json.dumps({"spec": spec, "input": {"value": v}}) + "\n")
                a.write('{"result":0}\n')
                record(spec, v, 0)
        continue
    assert len(ask(spec, values)) == len(values)
    if spec == "example" and mode == "reports nothing":
        continue
    if spec == "example" and mode == "stops early":
        values = values[:60]
    for v in values:
        result = v + 2
        if spec == "example" and mode == "swallows a mismatch" and v == 50:
            result = 0
        # What a JavaScript implementation computes above the safe range.
        record(spec, v, int(float(result)))
"#;

fn set_mode(root: &Path, mode: &str) {
    fs::write(root.join("mode"), mode).expect("write mode");
}

fn verify(root: &Path, oracle: Option<&Path>) -> (bool, Value) {
    let mut command = bluffproof(root).expect("toolchain");
    if let Some(oracle) = oracle {
        command.env("BLUFFPROOF_ORACLE_BIN", oracle);
    }
    let output = command
        .args(["verify", "--require-suites", "--format", "json"])
        .output()
        .expect("run verify");
    (output.status.success(), report(&output))
}

/// `example` and `other` both answer `value + 2`. `example` does not bound its output, so near
/// the top of the safe range it returns integers that JavaScript rounds.
fn two_spec_project() -> Option<tempfile::TempDir> {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    bluffproof(root)?;
    for name in ["example", "other"] {
        let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
            .current_dir(root)
            .args(["init", name, "--lang", "python", "--no-agents"])
            .output()
            .expect("run init");
        assert!(output.status.success(), "{output:?}");
        fs::remove_file(root.join(format!("tests/test_{name}_oracle.py"))).expect("remove test");
    }
    let edit = |path: &str, edits: &[(&str, &str)]| {
        let mut source = fs::read_to_string(root.join(path)).expect("read scaffold");
        for (from, to) in edits {
            assert!(source.contains(from), "{path}: {from}");
            source = source.replacen(from, to, 1);
        }
        write(&root.join(path), &source);
    };
    let plus_two = [
        (":= input.value }", ":= input.value + 2 }"),
        ("{ result := 3 }", "{ result := 5 }"),
        (".result = x.value", ".result = x.value + 2"),
    ];
    edit("formal/Specs/Other.lean", &plus_two);
    edit("formal/Specs/Example.lean", &plus_two);
    edit(
        "formal/Specs/Example.lean",
        &[(
            "  OracleWire.checkSafeNat \"output.result\" output.result\n",
            "",
        )],
    );
    edit(
        "formal/Specs.lean",
        &[(
            "import Specs.ExampleCheck\n",
            "import Specs.ExampleCheck\nimport Specs.Other\nimport Specs.OtherCheck\n",
        )],
    );
    edit(
        "formal/Main.lean",
        &[
            (
                "import Specs.Example\n",
                "import Specs.Example\nimport Specs.Other\n",
            ),
            (
                "  | other =>",
                "  | \"other\" => Specs.Other.evalWireJson inputJson\n  | other =>",
            ),
        ],
    );
    write(&root.join("suite.py"), SUITE);
    write(
        &root.join(".bluffproof.toml"),
        "[suites.both]\ncommand = [\"python3\", \"suite.py\"]\n",
    );
    Some(project)
}

#[test]
fn a_suite_passes_only_with_distinct_agreeing_comparisons_for_every_spec() {
    let Some(project) = two_spec_project() else {
        return;
    };
    let root = project.path();
    let excerpt = |mode: &str, code: &str| {
        set_mode(root, mode);
        let (ok, json) = verify(root, None);
        assert_eq!(json["decision"], "failed", "{mode}: {json:#}");
        let first = &json["diagnostics"][0];
        assert_eq!(first["code"], code, "{mode}: {json:#}");
        assert_eq!(
            first["counterexample"].is_object(),
            code == "BP301",
            "{mode}: {json:#}"
        );
        assert!(!ok, "{mode}: {json:#}");
        assert_eq!(json["oracleParity"], "failed", "{mode}: {json:#}");
        json["failureExcerpt"]
            .as_str()
            .unwrap_or_default()
            .to_owned()
    };

    set_mode(root, "honest");
    let (ok, json) = verify(root, None);
    assert!(ok, "{json:#}");
    assert_eq!(json["suites"][0]["comparisonMode"], "suite_reported");
    assert_eq!(json["suites"][0]["suiteReportedComparisons"], 240);
    assert_eq!(json["decision"], "passed", "{json:#}");
    assert_eq!(json["comparisons"], 240, "{json:#}");
    let specs = json["specs"].as_array().expect("specs");
    for name in ["Specs.Example", "Specs.Other"] {
        let spec = specs.iter().find(|spec| spec["moduleName"] == name);
        assert_eq!(spec.expect(name)["comparisons"], 120, "{json:#}");
    }

    let found = |spec: &str, count: usize| {
        format!(
            "spec {spec:?} needs at least 100 distinct inputs compared with the oracle, found {count}."
        )
    };
    for (mode, code, expected) in [
        ("same input", "BP303", found("Example", 1)),
        ("stops early", "BP303", found("Example", 60)),
        ("reports nothing", "BP303", found("Example", 0)),
        (
            "swallows a mismatch",
            "BP301",
            "counterexample input: {\"value\":50}\nexpected: {\"result\":52}\nactual: {\"result\":0}"
                .to_owned(),
        ),
        (
            "forges logs",
            "BP301",
            "expected: {\"result\":2}\nactual: {\"result\":0}".to_owned(),
        ),
        (
            "rounds",
            "BP301",
            "expected: {\"result\":9007199254740993}\nactual: {\"result\":9007199254740992}"
                .to_owned(),
        ),
    ] {
        let excerpt = excerpt(mode, code);
        assert!(excerpt.contains(&expected), "{mode}: {excerpt}");
    }
    let one_spec = excerpt("covers one spec", "BP303");
    assert!(
        one_spec.contains("spec \"Other\"") && one_spec.contains("must cover every selected spec"),
        "{one_spec}"
    );
}

#[test]
fn required_suites_refuse_an_oracle_that_matches_no_source() {
    let Some(project) = two_spec_project() else {
        return;
    };
    let root = project.path();
    set_mode(root, "honest");
    write(
        &root.join("suite.py"),
        &format!("open({:?}, 'w')\n{SUITE}", "ran"),
    );
    let elsewhere = tempfile::tempdir().expect("override directory");
    let oracle = elsewhere.path().join("oracle");
    write(&oracle, "#!/bin/sh\nexit 0\n");
    let mut permissions = fs::metadata(&oracle).expect("oracle").permissions();
    std::os::unix::fs::PermissionsExt::set_mode(&mut permissions, 0o755);
    fs::set_permissions(&oracle, permissions).expect("make the oracle executable");

    let (ok, json) = verify(root, Some(&oracle));
    assert!(!ok, "{json:#}");
    let excerpt = json["failureExcerpt"].as_str().unwrap_or_default();
    assert!(
        excerpt.contains("BLUFFPROOF_ORACLE_BIN") && excerpt.contains("Unset"),
        "{json:#}"
    );
    assert!(!root.join("ran").exists(), "no suite runs with that oracle");
}

#[test]
fn an_interrupt_stops_every_suite_that_is_running() {
    let Some(project) = two_spec_project() else {
        return;
    };
    let root = project.path();
    let pids = tempfile::tempdir().expect("pid directory");
    let mut config = String::from("max_parallel_suites = 2\n");
    for name in ["example", "other"] {
        let pid = pids.path().join(name);
        writeln!(
            config,
            "[suites.{name}]\nspec = {name:?}\ncommand = [\"sh\", \"-c\", \"echo $$ > '{}'; sleep 600\"]",
            pid.display()
        )
        .expect("format config");
    }
    write(&root.join(".bluffproof.toml"), &config);
    let mut child = bluffproof(root)
        .expect("toolchain")
        .args(["verify", "--require-suites"])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .expect("run verify");
    let started = Instant::now();
    let running = loop {
        let running: Vec<String> = ["example", "other"]
            .iter()
            .filter_map(|name| fs::read_to_string(pids.path().join(name)).ok())
            .filter(|pid| pid.ends_with('\n'))
            .collect();
        if running.len() == 2 {
            break running;
        }
        if started.elapsed() > Duration::from_secs(600) || child.try_wait().expect("poll").is_some()
        {
            let _ = child.kill();
            panic!("both suites should run at once, found {}", running.len());
        }
        std::thread::sleep(Duration::from_millis(100));
    };
    let signal = |args: &[&str]| {
        Command::new("kill")
            .args(args)
            .stderr(Stdio::null())
            .status()
            .expect("run kill")
            .success()
    };
    assert!(signal(&["-TERM", &child.id().to_string()]));
    assert!(!child.wait().expect("verify stops").success());
    let stopped = Instant::now();
    while running.iter().any(|pid| signal(&["-0", pid.trim()])) {
        assert!(
            stopped.elapsed() < Duration::from_secs(10),
            "a suite outlived the interrupt"
        );
        std::thread::sleep(Duration::from_millis(50));
    }
}

#[test]
fn the_oracle_bounds_scaffold_outputs_and_rejects_unreadable_requests() {
    let Some(project) = two_spec_project() else {
        return;
    };
    let root = project.path();
    let built = bluffproof(root)
        .expect("toolchain")
        .args(["verify", "--proof-only"])
        .output()
        .expect("build");
    assert!(built.status.success(), "{built:?}");
    let ask = |request: &[u8]| {
        let started = Instant::now();
        let mut oracle = Command::new(root.join("formal/.lake/build/bin/bluffproof-oracle"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("start the oracle");
        let mut stdin = oracle.stdin.take().expect("oracle stdin");
        stdin.write_all(request).expect("write request");
        stdin.write_all(b"\n").expect("write request");
        drop(stdin);
        let output = oracle.wait_with_output().expect("read replies");
        let reply: Value = serde_json::from_slice(&output.stdout).expect("one reply");
        (reply, started.elapsed())
    };
    let error = |request: &[u8], expected: &str| {
        let (reply, elapsed) = ask(request);
        let message = reply["error"].as_str().unwrap_or_default();
        assert!(message.contains(expected), "{reply}");
        elapsed
    };

    let top = br#"{"spec":"other","input":{"value":9007199254740991}}"#;
    error(top, "output.result");
    error(b"{\"spec\":\"oth\xffer\",\"input\":{}}", "invalid UTF-8");

    let mut long = br#"{"spec":"other","input":{"value":"#.to_vec();
    long.resize(long.len() + 1_000_000, b'9');
    long.extend_from_slice(b"}}");
    let elapsed = error(&long, "digits");
    assert!(elapsed < Duration::from_secs(20), "{elapsed:?}");
}
