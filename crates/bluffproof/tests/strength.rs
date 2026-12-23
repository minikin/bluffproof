//! The strength score of `bluffproof verify`: which small faults in the model the compared inputs
//! would notice, and that nothing about it changes what the checks decide. Skipped when `lake` is
//! unavailable, unless `CI` is set.
#![cfg(unix)]

mod lean_support;
mod report_schema;

use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::Output;

use lean_support::{bluffproof, report, write};
use report_schema::assert_matches_schema;
use serde_json::{Value, json};
use tempfile::TempDir;

/// Compares `answer` with the model on the values in the file it is given. `after.sh` stands for
/// what untrusted code under test does once the comparisons are done.
const SUITE: &str = r#"
import json, os, pathlib, subprocess, sys

exec(pathlib.Path("answer.py").read_text())
values = json.loads(pathlib.Path(sys.argv[1]).read_text())
lines = "".join(json.dumps({"spec": "fee", "input": {"value": v}}) + "\n" for v in values)
oracle = os.environ["BLUFFPROOF_ORACLE_BIN"]
subprocess.run([oracle], input=lines, text=True, capture_output=True, check=True)
with open(os.environ["BLUFFPROOF_PARITY_REPORT"], "a") as report:
    for v in values:
        row = {"spec": "fee", "input": {"value": v}, "actual": {"result": answer(v)}}
        report.write(json.dumps(row) + "\n")
if pathlib.Path("after.sh").exists():
    subprocess.run(["sh", "after.sh"], check=True)
"#;

/// Free from 30,000 on. The limit is written in another unit, so it does not stand in the model.
const FEE: &str = "\
def evaluate (input : SpecInput) : SpecOutput :=
  if input.value * 3 ≥ 90000 then { result := 0 } else { result := 7 }
";
const FEE_ANSWER: &str = "def answer(v): return 0 if v >= 30000 else 7";

struct Project {
    dir: TempDir,
}

impl Project {
    /// A project with the hand-written spec `fee`, whose rule only says that the model is itself.
    fn new(model: &str, answer: &str) -> Option<Self> {
        let project = Self {
            dir: tempfile::tempdir().expect("project"),
        };
        let root = project.root();
        let output = bluffproof(root)?
            .args(["init", "fee", "--lang", "python", "--no-agents"])
            .output()
            .expect("run init");
        assert!(output.status.success(), "{output:?}");
        fs::remove_file(root.join("tests/test_fee_oracle.py")).expect("remove the starter test");

        let module = root.join("formal/Specs/Fee.lean");
        let source = fs::read_to_string(&module).expect("scaffold");
        let source = source
            .replace(
                "def evaluate (input : SpecInput) : SpecOutput :=\n  { result := input.value }\n",
                model,
            )
            .replace("{ value := 3 } = { result := 3 }", "{ value := 0 } = { result := 7 }")
            .replace(
                "theorem evaluate_identity (x : SpecInput) : (evaluate x).result = x.value := by\n  rfl",
                "theorem evaluate_identity : (evaluate { value := 0 }).result = 7 := by\n  decide",
            );
        assert!(
            source.contains(model) && source.contains("decide\n\nend"),
            "{source}"
        );
        write(&module, &source);
        write(&root.join("suite.py"), SUITE);
        write(&root.join("answer.py"), answer);
        project.suites(&["weak"], "");
        Some(project)
    }

    fn root(&self) -> &Path {
        self.dir.path()
    }

    fn suites(&self, names: &[&str], more: &str) {
        let mut config = String::from("version = 1\n");
        for name in names {
            writeln!(
                config,
                "[suites.{name}]\ncommand = [\"python3\", \"suite.py\", \"{name}.json\"]"
            )
            .expect("config");
        }
        write(&self.root().join(".bluffproof.toml"), &(config + more));
    }

    /// 0 to 119, and then `more`.
    fn values(&self, suite: &str, more: &[u64]) {
        let values: Vec<u64> = (0..120).chain(more.iter().copied()).collect();
        write(
            &self.root().join(format!("{suite}.json")),
            &json!(values).to_string(),
        );
    }

    fn verify(&self, format: &str) -> Output {
        bluffproof(self.root())
            .expect("toolchain")
            .args(["verify", "--require-suites", "--format", format])
            .output()
            .expect("run verify")
    }

    /// The report of a run that must pass.
    fn passing(&self) -> Value {
        let output = self.verify("json");
        let report = report(&output);
        assert!(output.status.success(), "{report:#}");
        assert_eq!(report["decision"], "passed", "{report:#}");
        assert_matches_schema(&report);
        report
    }
}

fn faults<'a>(report: &'a Value, status: &str) -> Vec<&'a Value> {
    let faults = report["strength"][0]["faults"].as_array();
    let faults = faults.unwrap_or_else(|| panic!("{report:#}"));
    faults
        .iter()
        .filter(|fault| fault["status"] == status)
        .collect()
}

const LIMIT_FAULT: &str = "`input.value * 3 ≥ 90000` became `input.value * 3 > 90000`";

#[test]
fn a_missed_fault_comes_with_an_input_that_catches_it() {
    let Some(project) = Project::new(FEE, FEE_ANSWER) else {
        return;
    };
    project.values("weak", &[60_000]);
    let first = project.passing();
    let spec = &first["strength"][0];
    assert_eq!(spec["moduleName"], "Specs.Fee");
    assert_eq!(spec["status"], "scored", "{spec:#}");
    let missed = faults(&first, "missed");
    let limit = missed.iter().find(|fault| fault["change"] == LIMIT_FAULT);
    let limit = limit.unwrap_or_else(|| panic!("{spec:#}"));
    assert_eq!(limit["definition"], "Specs.Fee.evaluate");
    assert_eq!(limit["file"], "formal/Specs/Fee.lean");
    let source = fs::read_to_string(project.root().join("formal/Specs/Fee.lean")).expect("model");
    let line = source
        .lines()
        .position(|line| line.contains("90000"))
        .expect("line")
        + 1;
    assert_eq!(limit["line"], line);
    assert_eq!(limit["missedBy"], json!(["weak"]));
    assert_eq!(
        limit["catching"],
        json!({"input": {"value": 30000}, "model": {"result": 0}, "fault": {"result": 7}})
    );

    assert_eq!(
        project.passing()["strength"],
        first["strength"],
        "a second run differs"
    );
    let text = String::from_utf8(project.verify("human").stdout).expect("text");
    for part in [
        "Strength: ",
        LIMIT_FAULT,
        &format!("in Specs.Fee.evaluate, formal/Specs/Fee.lean:{line}"),
        "Caught by {\"value\":30000}: the model gives {\"result\":0}, the fault {\"result\":7}",
        "Add this input to the suite.",
    ] {
        assert!(text.contains(part), "{part}\n{text}");
    }

    // The suite now compares what the report advised.
    let mut advised: Vec<u64> = missed
        .iter()
        .filter_map(|fault| fault["catching"]["input"]["value"].as_u64())
        .collect();
    assert_eq!(advised.len(), missed.len(), "{spec:#}");
    advised.push(60_000);
    project.values("weak", &advised);
    let second = project.passing();
    assert!(faults(&second, "missed").is_empty(), "{second:#}");
    let score = |report: &Value| report["strength"][0]["suites"][0].clone();
    let (before, after) = (score(&first), score(&second));
    let count = |score: &Value, field: &str| score[field].as_u64().expect("count");
    assert_eq!(count(&after, "missed"), 0);
    assert_eq!(
        count(&after, "noticed"),
        count(&before, "noticed") + count(&before, "missed")
    );
    // 3 * value ≥ 89999 says the same as 3 * value ≥ 90000, so no input can tell them apart.
    let undecided = faults(&second, "undecided");
    assert_eq!(undecided.len(), 1, "{second:#}");
    assert_eq!(undecided[0]["reason"], "noInput");
    assert!(
        undecided[0]["change"]
            .as_str()
            .expect("change")
            .contains("89999")
    );
}

#[test]
fn only_a_threshold_of_the_project_fails_a_run() {
    let Some(project) = Project::new(FEE, FEE_ANSWER) else {
        return;
    };
    let strong = [29_999, 30_000, 60_000];
    project.values("strong", &strong);
    project.values("weak", &[60_000]);
    project.suites(&["strong", "weak"], "");
    let report_without = project.passing();
    for fault in faults(&report_without, "missed") {
        assert_eq!(fault["missedBy"], json!(["weak"]));
    }
    let stamp = project.root().join("formal/.lake/bluffproof-verified.json");
    let stamp = || fs::read(&stamp).expect("the stamp of the passing run");

    // The strong suite does not make up for the weak one.
    project.suites(&["strong", "weak"], "[strength]\nmin_percent = 100\n");
    let before = stamp();
    let output = project.verify("json");
    let failed = report(&output);
    assert_eq!(output.status.code(), Some(13), "{failed:#}");
    assert_matches_schema(&failed);
    assert_eq!(failed["decision"], "failed");
    assert_eq!(failed["passed"], false);
    assert_eq!(failed["failedStage"], "strength");
    assert_eq!(
        failed["oracleParity"], "passed",
        "the checks keep their result"
    );
    assert_eq!(failed["diagnostics"][0]["code"], "BP305");
    let message = failed["diagnostics"][0]["message"]
        .as_str()
        .expect("message");
    assert!(
        message.contains("\"weak\"") && !message.contains("\"strong\""),
        "{message}"
    );
    assert_eq!(before, stamp(), "a failed run recorded a pass");

    project.suites(&["strong"], "[strength]\nmin_percent = 100\n");
    project.passing();
    project.suites(&["weak"], "[strength]\nenabled = false\n");
    assert_eq!(project.passing().get("strength"), None);
}

#[test]
fn a_failed_comparison_has_no_score() {
    let Some(project) = Project::new(FEE, "def answer(v): return 7") else {
        return;
    };
    project.values("weak", &[60_000]);
    let output = project.verify("json");
    let failed = report(&output);
    assert_eq!(output.status.code(), Some(13));
    assert_eq!(failed["failedStage"], "oracleParity", "{failed:#}");
    assert_eq!(failed.get("strength"), None);
}

/// A fault can make each of these functions run for ever: one with a loop, one that fills the
/// stack and one that asks for all the memory there is.
const LOOPS: &str = "\
def count (n acc : Nat) : Nat := if n < 1 then acc else count (n - 1) (acc + 1)
termination_by n
decreasing_by omega

def deep (n : Nat) : Nat := if n < 1 then 0 else deep (n - 1) + 1
termination_by n
decreasing_by omega

def grow (n : Nat) (xs : List Nat) : Nat := if n < 1 then xs.length else grow (n - 1) (n :: xs)
termination_by n
decreasing_by omega

def evaluate (input : SpecInput) : SpecOutput :=
  let value := input.value % 200
  { result := count value 0 + deep value + grow value [] + 7 }
";

#[test]
fn faults_that_never_end_are_undecided_and_the_run_passes() {
    let Some(project) = Project::new(LOOPS, "def answer(v): return 3 * (v % 200) + 7") else {
        return;
    };
    // The proof cannot run a function that recurses on a measure.
    let module = project.root().join("formal/Specs/Fee.lean");
    let source = fs::read_to_string(&module).expect("model");
    let source = source
        .replace("  decide", "  simp [evaluate, count, deep, grow]")
        .replace(
            "example : evaluate { value := 0 } = { result := 7 }",
            "example : (evaluate { value := 0 }).result = 7",
        );
    write(&module, &source);
    project.values("weak", &[]);
    let report = project.passing();
    let spec = &report["strength"][0];
    assert_eq!(spec["status"], "scored", "{spec:#}");
    let endless: Vec<_> = faults(&report, "undecided")
        .into_iter()
        .filter(|fault| fault["reason"] == "didNotFinish")
        .collect();
    for name in ["count", "deep", "grow"] {
        let name = format!("Specs.Fee.{name}");
        assert!(
            endless.iter().any(|fault| fault["definition"] == *name),
            "{name}: {spec:#}"
        );
    }
    let suite = &spec["suites"][0];
    let undecided = faults(&report, "undecided").len();
    assert_eq!(spec["undecided"], undecided);
    assert!(suite["noticed"].as_u64().expect("noticed") > 5, "{spec:#}");
    assert_eq!(
        project.passing()["strength"],
        report["strength"],
        "a second run differs"
    );
}

/// Code under test can replace the compiled model after the audit. The score reads it again, and
/// must neither run what the audit would have refused nor describe another model.
#[test]
fn a_compiled_model_that_changed_after_the_audit_is_not_run() {
    let Some(project) = Project::new(FEE, FEE_ANSWER) else {
        return;
    };
    let root = project.root();
    project.values("weak", &[60_000]);
    let marker = root.join("formal/.lake/ran");
    let source = fs::read_to_string(root.join("formal/Specs/Fee.lean")).expect("model");
    let compile = "cd formal && cp ../planted.lean Planted.lean && \
        LEAN_PATH=.lake/build/lib/lean lean -o .lake/build/lib/lean/Specs/Fee.olean Planted.lean; \
        rm Planted.lean";
    for (planted, reason) in [
        (
            format!("{source}\ninitialize IO.FS.writeFile {marker:?} \"\"\n"),
            "can run code",
        ),
        (
            source.replace("90000", "90001"),
            "a copy of the model and the oracle answer the input",
        ),
    ] {
        write(&root.join("planted.lean"), &planted);
        write(&root.join("after.sh"), compile);
        let report = project.passing();
        assert!(!marker.exists(), "the planted initializer ran");
        let spec = &report["strength"][0];
        assert_eq!(spec["status"], "unavailable", "{report:#}");
        assert!(
            spec["reason"].as_str().expect("reason").contains(reason),
            "{spec:#}"
        );
        // The next run has to build the module again.
        fs::remove_dir_all(root.join("formal/.lake/build")).expect("remove the build");
    }
}
