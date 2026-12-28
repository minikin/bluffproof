//! The strength score of `bluffproof verify`: which small faults in the model the compared inputs
//! would notice, and that nothing about it changes what the checks decide. Skipped when `lake` is
//! unavailable, unless `CI` is set.
#![cfg(unix)]

mod lean_support;
mod report_schema;

use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::{Command, Output, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use lean_support::{bluffproof, has_tool, report, write};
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
            .env("BLUFFPROOF_PARITY_SEED", SEED)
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
        assert_no_fault_is_lost(&report);
        report
    }
}

/// Every run draws the same inputs. Others can notice a fault that a test expects to be missed.
const SEED: &str = "1";

fn faults<'a>(report: &'a Value, status: &str) -> Vec<&'a Value> {
    let faults = report["strength"][0]["faults"].as_array();
    let faults = faults.unwrap_or_else(|| panic!("{report:#}"));
    faults
        .iter()
        .filter(|fault| fault["status"] == status)
        .collect()
}

/// Every fault that the program found in a model is in one of the counts, and each undecided one is in
/// the list.
fn assert_no_fault_is_lost(report: &Value) {
    for spec in report["strength"].as_array().into_iter().flatten() {
        let count = |value: &Value| value.as_u64().unwrap_or_else(|| panic!("{spec:#}"));
        let others = ["undecided", "harmless", "untried"].map(|field| count(&spec[field]));
        for suite in spec["suites"].as_array().expect("suites") {
            let compared = count(&suite["noticed"]) + count(&suite["missed"]);
            let all = compared + others.iter().sum::<u64>();
            assert_eq!(count(&spec["candidates"]), all, "{spec:#}");
        }
        let listed = |reason: Option<&str>| {
            let faults = spec["faults"].as_array().expect("faults").iter();
            let undecided = faults.filter(|fault| fault["status"] == "undecided");
            let found = undecided.filter(|fault| reason.is_none_or(|name| fault["reason"] == name));
            u64::try_from(found.count()).expect("count")
        };
        // A failed run shortens its list.
        if report["passed"] == true {
            assert_eq!(listed(None), count(&spec["undecided"]), "{spec:#}");
            assert_eq!(listed(Some("doesNotFit")), count(&spec["leftOut"]));
        }
    }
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
fn each_suite_has_its_own_score_and_a_low_one_fails_nothing() {
    let Some(project) = Project::new(FEE, FEE_ANSWER) else {
        return;
    };
    project.values("strong", &[29_999, 30_000, 60_000]);
    project.values("weak", &[60_000]);
    project.suites(&["strong", "weak"], "");
    let report = project.passing();
    let missed = faults(&report, "missed");
    assert!(!missed.is_empty(), "{report:#}");
    for fault in missed {
        assert_eq!(fault["missedBy"], json!(["weak"]));
    }

    // The next run of such a test may draw other inputs, so it cannot have a threshold.
    project.suites(&["strong", "weak"], "[strength]\nmin_percent = 1\n");
    let output = project.verify("json");
    let refused = lean_support::report(&output);
    assert_matches_schema(&refused);
    assert_eq!(output.status.code(), Some(2), "{refused:#}");
    assert_eq!(refused["diagnostics"][0]["code"], "BP011");
    assert_eq!(refused["suites"], json!([]), "a suite ran");
    let message = refused["diagnostics"][0]["message"]
        .as_str()
        .expect("message");
    assert!(
        message.contains("hand-written spec such as Specs.Fee"),
        "{message}"
    );

    project.suites(&["weak"], "[strength]\nenabled = false\n");
    assert_eq!(project.passing().get("strength"), None);
}

const FEATURE: &str = "# Feature: Bonus

## Rule: The bonus is zero or seven

### Scenario: Small order

* Given total is 40
* Then bonus is 7

### Scenario: Large order

* Given total is 2500
* Then bonus is 0
";

/// True from 300 on, which no constant of the model tells. `verify` compares the constants of the code
/// too, so the adapters of these tests compute their limits in the same way.
const BONUS: &str = "def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := if input.total * input.total + 3 * input.total ≥ 90900 then 0 else 7 }";
const BONUS_ADAPTER: &str = "n = value[\"total\"]
    return {\"bonus\": 0 if n * n + 3 * n >= 90900 else 7}";
const BONUS_RULE: &str = "theorem rule_1_the_bonus_is_zero_or_seven (input : SpecInput) :
    (evaluate input).bonus = 0 ∨ (evaluate input).bonus = 7 := by
  simp only [evaluate]
  split <;> simp";

/// Kills or stops the program that computes the score as soon as it appears, like a computer that
/// is out of memory or overloaded.
const SABOTAGE: &str = r#"
import os, subprocess, sys, time

subprocess.run([sys.executable, "-m", "unittest", "discover", "-s", "tests"], check=True)
if os.path.exists("signal"):
    signal = open("signal").read()
    code = """
import os, subprocess, sys, time
end = time.time() + 100
while os.path.exists("suite.py") and time.time() < end:
    subprocess.run(["pkill", sys.argv[1], "-f", sys.argv[2]])
    time.sleep(0.02)
"""
    # The brackets keep the pattern from matching the process that looks for it.
    target = os.path.join(os.path.basename(os.environ["TMPDIR"]), "[b]luffproof-strength.*input.json")
    quiet = subprocess.DEVNULL
    subprocess.Popen([sys.executable, "-c", code, signal, target], start_new_session=True,
                     stdin=quiet, stdout=quiet, stderr=quiet)
"#;

/// A project with a compiled feature and its generated Python test.
struct Feature {
    dir: TempDir,
    /// The temporary directory of `verify`, so that one test does not reach the processes of another.
    temporary: TempDir,
    /// The table of the suite in `.bluffproof.toml`.
    suite: &'static str,
}

const PYTHON_SUITE: &str = "[suites.Python]\ncommand = [\"python3\", \"suite.py\"]\n";
const GO_SUITE: &str = "[suites.Go]\ncommand = [\"go\", \"test\", \"-count=1\", \"./tests/...\"]\n";

/// What a project says about its feature.
struct Parts<'a> {
    feature: &'a str,
    model: &'a str,
    rule: &'a str,
    /// The body of the Python function `evaluate(value)`, or the class of a stateful feature.
    adapter: &'a str,
}

impl Parts<'_> {
    /// Writes the feature `name` of `compile`.
    fn write_feature(&self, root: &Path, number: usize, name: &str) {
        let slug = name.to_lowercase();
        let text = self
            .feature
            .replace("Feature: Bonus", &format!("Feature: {name}"));
        write(
            &root.join(format!("specs/{number:02}-{slug}.feature.md")),
            &text,
        );
    }

    /// Puts the model, the proof and the adapter into the files that `compile` wrote for it.
    fn fill(&self, root: &Path, number: usize, name: &str) {
        let module = root.join(format!("formal/Specs/{name}.lean"));
        let types = "-- END GENERATED TYPES\n";
        splice(
            &module,
            types,
            "-- BEGIN GENERATED WIRE",
            &format!("{types}\n{}", self.model),
        );
        let end = format!("end Specs.{name}");
        splice(&module, "theorem rule_1", &end, self.rule);
        self.connect(root, number, name);
    }

    fn connect(&self, root: &Path, number: usize, name: &str) {
        let harness = "# END GENERATED PARITY HARNESS\n";
        let adapter = if self.adapter.starts_with("class ") {
            self.adapter.to_owned()
        } else {
            format!("def evaluate(value):\n    {}", self.adapter)
        };
        splice(
            &root.join(format!(
                "tests/test_{number:02}_{}_oracle.py",
                name.to_lowercase()
            )),
            harness,
            "# BEGIN GENERATED PARITY TESTS\n",
            &format!("{harness}\n\n{adapter}\n"),
        );
    }
}

/// Replaces the text of a generated file from `begin` up to `end`.
fn splice(path: &Path, begin: &str, end: &str, text: &str) {
    let mut source = fs::read_to_string(path).expect("generated file");
    let (start, end) = (
        source.find(begin).expect(begin),
        source.find(end).expect(end),
    );
    source.replace_range(start..end, &format!("{text}\n\n"));
    write(path, &source);
}

impl Feature {
    fn new() -> Option<Self> {
        Self::with(&Parts {
            feature: FEATURE,
            model: BONUS,
            rule: BONUS_RULE,
            adapter: BONUS_ADAPTER,
        })
    }

    fn with(parts: &Parts<'_>) -> Option<Self> {
        Self::several(&[("Bonus", parts)])
    }

    /// A project with one feature for each name. One run of `verify` for all costs little more than
    /// one for a single feature.
    fn several(features: &[(&str, &Parts<'_>)]) -> Option<Self> {
        let project = Self {
            dir: tempfile::tempdir().expect("project"),
            temporary: tempfile::Builder::new()
                .prefix("strength-test-")
                .tempdir()
                .expect("temporary directory"),
            suite: PYTHON_SUITE,
        };
        let root = project.dir.path();
        for (index, (name, parts)) in features.iter().enumerate() {
            parts.write_feature(root, index + 1, name);
        }
        write(
            &root.join("formal/lean-toolchain"),
            &lean_support::toolchain(),
        );
        project.config("");
        let output = bluffproof(root)?
            .args(["compile", "--no-agents", "--lang", "python"])
            .output()
            .expect("run compile");
        assert!(output.status.success(), "{output:?}");
        for (index, (name, parts)) in features.iter().enumerate() {
            parts.fill(root, index + 1, name);
        }
        write(&root.join("suite.py"), SABOTAGE);
        Some(project)
    }

    /// The same feature, compared by the generated Go test instead of the Python one.
    fn with_go() -> Option<Self> {
        if !has_tool("Go", Command::new("go").arg("version").output().is_ok()) {
            return None;
        }
        let mut project = Self::new()?;
        project.suite = GO_SUITE;
        project.config("");
        let root = project.dir.path();
        fs::remove_file(root.join("tests/test_01_bonus_oracle.py"))
            .expect("remove the Python test");
        write(&root.join("go.mod"), "module example.com/shop\n\ngo 1.21\n");
        let output = bluffproof(root)?
            .args(["compile", "--no-agents", "--lang", "go"])
            .output()
            .expect("run compile");
        assert!(output.status.success(), "{output:?}");
        write(
            &root.join("tests/01_bonus_oracle/adapter_test.go"),
            "package oracle

func evaluate(input Input) Output {
	if input.Total >= 300 {
		return Output{Bonus: 0}
	}
	return Output{Bonus: 7}
}
",
        );
        Some(project)
    }

    fn config(&self, more: &str) {
        let suite = self.suite;
        write(
            &self.dir.path().join(".bluffproof.toml"),
            &format!("{suite}{more}"),
        );
    }

    fn command(&self) -> Command {
        let mut command = bluffproof(self.dir.path()).expect("toolchain");
        command
            .args(["verify", "--format", "json"])
            .env("BLUFFPROOF_PARITY_SEED", SEED)
            .env("TMPDIR", self.temporary.path());
        command
    }

    /// The report of a run, which must exit with `code`.
    fn verify(&self, code: i32) -> Value {
        let output = self.command().output().expect("run verify");
        let report = report(&output);
        assert_eq!(output.status.code(), Some(code), "{report:#}");
        assert_matches_schema(&report);
        assert_no_fault_is_lost(&report);
        report
    }

    fn stamp(&self) -> Option<Vec<u8>> {
        fs::read(
            self.dir
                .path()
                .join("formal/.lake/bluffproof-verified.json"),
        )
        .ok()
    }
}

/// The message of a run that failed because of the threshold.
fn below_threshold<'a>(failed: &'a Value, code: &str) -> &'a str {
    assert_eq!(failed["decision"], "failed", "{failed:#}");
    assert_eq!(failed["passed"], false);
    assert_eq!(failed["failedStage"], "strength");
    for diagnostic in failed["diagnostics"].as_array().expect("diagnostics") {
        assert_eq!(diagnostic["code"], code, "{failed:#}");
    }
    let next = failed["nextAction"].as_str().expect("next action");
    assert!(
        next.contains("Then run `bluffproof verify --require-suites`"),
        "{next}"
    );
    failed["diagnostics"][0]["message"]
        .as_str()
        .expect("message")
}

#[test]
fn a_threshold_fails_until_the_advised_input_is_saved() {
    if let Some(project) = Feature::new() {
        check_threshold(&project);
    }
}

/// `verify` sends the inputs of a Go test itself. They count like those of another suite.
#[test]
fn a_go_suite_has_a_score_and_can_have_a_threshold() {
    let Some(project) = Feature::with_go() else {
        return;
    };
    let second = check_threshold(&project);
    assert_eq!(second["suites"][0]["comparisonMode"], "runner");
    let suite = &second["strength"][0]["suites"][0];
    assert_eq!(suite["suite"], "Go", "{second:#}");
    assert!(suite["noticed"].as_u64() > Some(0), "{second:#}");
}

/// A seed that a checkout holds must not decide the inputs of every run in it.
#[test]
fn a_kept_seed_is_repeated_and_named_but_not_in_ci_or_a_fresh_run() {
    let Some(project) = Feature::with_go() else {
        return;
    };
    let kept = project
        .dir
        .path()
        .join("formal/.lake/bluffproof/failed-seeds.json");
    let run = |ci: &str, more: &[&str]| {
        write(&kept, "{\"00-bad\":\"x\",\"01-bonus\":5}");
        let mut command = project.command();
        command.args(more).env("CI", ci);
        let output = command.env_remove("BLUFFPROOF_PARITY_SEED").output();
        let report = report(&output.expect("run verify"));
        assert_eq!(report["decision"], "passed", "{report:#}");
        assert_matches_schema(&report);
        let warnings = report["warnings"].to_string();
        let used = warnings.contains("01-bonus: the random inputs use the seed 5 again");
        assert_eq!(used, warnings.contains("seed"), "{warnings}");
        // Only a run that repeated the seed can say that it passes now.
        let left = fs::read_to_string(&kept).expect("kept seeds");
        assert_eq!(left.contains("01-bonus"), !used, "{left}");
        used
    };
    assert!(run("", &[]));
    assert!(!run("true", &[]));
    assert!(!run("", &["--fresh"]));
}

/// Returns the report of the run that reaches the threshold.
fn check_threshold(project: &Feature) -> Value {
    let first = project.verify(0);
    let spec = &first["strength"][0];
    let missed = faults(&first, "missed");
    assert!(!missed.is_empty(), "{first:#}");
    let decided = spec["decidedEveryRun"].as_u64().expect("count");
    let noticed = &spec["suites"][0]["noticedEveryRun"];
    assert!(noticed.as_u64().expect("count") < decided, "{spec:#}");

    let stamp = project.stamp().expect("the stamp of a passing run");
    project.config(ALL);
    let failed = project.verify(13);
    let message = below_threshold(&failed, "BP305");
    assert!(
        message.contains(&format!("notice {noticed} of {decided} faults")),
        "{message}"
    );
    assert_eq!(
        failed["oracleParity"], "passed",
        "the checks keep their result"
    );
    assert_eq!(project.stamp(), Some(stamp), "a failed run recorded a pass");

    let mut saved = String::new();
    for fault in missed {
        let catching = &fault["catching"];
        assert_eq!(catching["savedInputs"], "specs/corpus/01-bonus.jsonl");
        writeln!(saved, "{}", catching["input"]).expect("line");
    }
    write(
        &project.dir.path().join("specs/corpus/01-bonus.jsonl"),
        &saved,
    );
    let second = project.verify(0);
    let spec = &second["strength"][0];
    assert_eq!(
        spec["suites"][0]["noticedEveryRun"],
        spec["decidedEveryRun"]
    );
    assert_eq!(second["decision"], "passed");
    second
}

/// Runs `verify` with a program that `signal` reaches, without and with a threshold.
fn without_a_score(signal: &str, reason: &str) {
    let Some(project) = Feature::new() else {
        return;
    };
    write(&project.dir.path().join("signal"), signal);
    let passed = project.verify(0);
    assert_eq!(passed["decision"], "passed", "{passed:#}");
    let spec = &passed["strength"][0];
    assert_eq!(spec["status"], "unavailable", "{spec:#}");
    let found = spec["reason"].as_str().expect("reason");
    assert!(found.contains(reason), "{found}");

    let stamp = project.stamp().expect("the stamp of a passing run");
    // Even a threshold of nothing needs a score.
    project.config("[strength]\nmin_percent = 0\n");
    let failed = project.verify(13);
    let message = below_threshold(&failed, "BP306");
    assert!(
        message.starts_with("Specs.Bonus has no strength score"),
        "{message}"
    );
    assert!(message.contains(reason), "{message}");
    assert_eq!(project.stamp(), Some(stamp), "a failed run recorded a pass");
}

#[test]
fn a_crash_of_the_program_gives_no_score() {
    without_a_score("-KILL", "ended with signal: 9");
}

#[test]
fn a_program_that_hangs_reaches_the_time_limit() {
    without_a_score("-STOP", "printed nothing for 30 seconds");
}

/// Each output has a limit that no constant tells, and the model keeps it in another way: next to a
/// proof, next to a proof in the result, in an instance, in one half of a condition, and in two
/// functions with almost the same name. The comment before the first repeats its condition.
const PLACES: &str = "/-- Free when n * n + 3 * n ≥ 101440. -/
def free (n : Nat) (_ : n * n + 3 * n ≥ 101440) : Nat := 0

def isFree (n : Nat) : { b : Bool // b = true ↔ n * n + 3 * n ≥ 187054 } :=
  ⟨decide (n * n + 3 * n ≥ 187054), by simp⟩

structure Total where
  value : Nat

class Free (α : Type) where
  free : α → Bool

instance : Free Total where
  free t := decide (t.value * t.value + 3 * t.value ≥ 275098)

def rate.table (n : Nat) : Nat := n * n
def rate_table (n : Nat) : Nat := 3 * n

def evaluate (input : SpecInput) : SpecOutput :=
  let n := input.total
  { error := if h : n * n + 3 * n ≥ 101440 then free n h else 7
    inResult := if (isFree n).val then 0 else 7
    inInstance := if Free.free (Total.mk n) then 0 else 7
    inHalf := if n * n + 5 * n ≥ 378834 ∧ n < 2000 then 0 else 7
    inTwo := if rate.table n + rate_table n ≥ 530710 then 0 else 7 }";

#[test]
fn a_limit_is_found_wherever_the_model_keeps_it() {
    let scenario = |name: &str, total: u32, answers: [u32; 5]| {
        let names = ["error", "inResult", "inInstance", "inHalf", "inTwo"];
        let mut text = format!("### Scenario: {name}\n\n* Given total is {total}\n");
        for (index, (field, answer)) in names.iter().zip(answers).enumerate() {
            let word = if index == 0 { "Then" } else { "And" };
            writeln!(text, "* {word} {field} is {answer}").expect("line");
        }
        text
    };
    let feature = format!(
        "# Feature: Bonus\n\n## Rule: The error is zero or seven\n\n{}\n{}",
        scenario("Small order", 40, [7; 5]),
        scenario("Large order", 2500, [0, 0, 0, 7, 0]),
    );
    let adapter = "n = value[\"total\"]
    low = lambda condition: 0 if condition else 7
    return {\"error\": low(n * n + 3 * n >= 101440), \"inResult\": low(n * n + 3 * n >= 187054), \"inInstance\": low(n * n + 3 * n >= 275098),
            \"inHalf\": low(n * n + 5 * n >= 378834 and n < 2000), \"inTwo\": low(n * n + 3 * n >= 530710)}";
    let Some(project) = Feature::with(&Parts {
        feature: &feature,
        model: PLACES,
        rule: "theorem rule_1_the_error_is_zero_or_seven (input : SpecInput) :
    (evaluate input).error = 0 ∨ (evaluate input).error = 7 := by
  simp only [evaluate, free]
  split <;> simp",
        adapter,
    }) else {
        return;
    };
    project.config(ALL);
    below_threshold(&project.verify(13), "BP305");
    // A failed run shortens its list.
    project.config("");
    let report = project.verify(0);
    let missed = faults(&report, "missed");
    for (total, limit) in [
        (317, "n * n + 3 * n ≥ 101440"),
        (431, "n * n + 3 * n ≥ 187054"),
        (523, "t.value * t.value + 3 * t.value ≥ 275098"),
        (613, "n * n + 5 * n ≥ 378834"),
        (727, "rate.table n + rate_table n ≥ 530710"),
    ] {
        let change = format!("`{limit}` became `{}`", limit.replace('≥', ">"));
        let fault = missed.iter().find(|fault| fault["change"] == *change);
        let fault = fault.unwrap_or_else(|| panic!("{change}: {report:#}"));
        assert_eq!(fault["catching"]["input"], json!({ "total": total }));
        if total == 317 {
            let line = usize::try_from(fault["line"].as_u64().expect("line")).expect("line");
            let model = project.dir.path().join("formal/Specs/Bonus.lean");
            let source = fs::read_to_string(model).expect("model");
            let text = source.lines().nth(line - 1).expect("a line");
            assert!(text.contains("if h : "), "{text}");
        }
    }
}

/// Builds a feature with the outputs of `answers` at the totals of its two scenarios.
fn feature(answers: &[(u32, &[(&str, u32)])]) -> String {
    let mut text = String::from("# Feature: Bonus\n\n## Rule: The bonus is below ten\n");
    for (total, outputs) in answers {
        writeln!(
            text,
            "\n### Scenario: Order {total}\n\n* Given total is {total}"
        )
        .expect("line");
        for (index, (field, answer)) in outputs.iter().enumerate() {
            let word = if index == 0 { "Then" } else { "And" };
            writeln!(text, "* {word} {field} is {answer}").expect("line");
        }
    }
    text
}

/// The name of the first function is that of a part of the derived instance.
const NAMED_LIKE_DERIVED: &str = "inductive Kind where
  | small
  | large
deriving BEq

/-- Free when n * n + 3 * n ≥ 90900. -/
def instBEqKind.isFree (n : Nat) : Bool :=
  decide (n * n + 3 * n >= 90900)

def evaluate (input : SpecInput) : SpecOutput :=
  let n := input.total
  { bonus := if instBEqKind.isFree n then 0 else 7
    exact := if n * n + 3 * n = 187054 then 0 else 7
    kind := if (if n < 50 then Kind.small else Kind.large) == Kind.small then 1 else 2 }";

#[test]
fn a_function_named_like_a_derived_one_is_changed() {
    let Some(project) = Feature::with(&Parts {
        feature: &feature(&[
            (40, &[("bonus", 7), ("exact", 7), ("kind", 1)]),
            (2500, &[("bonus", 0), ("exact", 7), ("kind", 2)]),
        ]),
        model: NAMED_LIKE_DERIVED,
        rule: "theorem rule_1_the_bonus_is_below_ten (input : SpecInput) :
    (evaluate input).bonus < 10 := by
  simp only [evaluate]
  split <;> simp",
        adapter: "n = value[\"total\"]
    return {\"bonus\": 0 if n * n + 3 * n >= 90900 else 7,
            \"exact\": 0 if n * n + 3 * n == 187054 else 7,
            \"kind\": 1 if n < 50 else 2}",
    }) else {
        return;
    };
    let report = project.verify(0);
    let missed = faults(&report, "missed");
    let find = |change: &str| {
        let fault = missed.iter().find(|fault| fault["change"] == change);
        fault.unwrap_or_else(|| panic!("{change}: {report:#}"))
    };
    let limit = find("`n * n + 3 * n ≥ 90900` became `n * n + 3 * n > 90900`");
    assert_eq!(limit["definition"], "Specs.Bonus.instBEqKind.isFree");
    let model = project.dir.path().join("formal/Specs/Bonus.lean");
    let source = fs::read_to_string(model).expect("model");
    let typed = source.lines().position(|line| line.contains(">= 90900"));
    assert_eq!(limit["line"], typed.expect("the condition") + 1);

    // A single number makes this condition true.
    let never = find("the condition `n * n + 3 * n = 187054` became always false");
    assert_eq!(never["catching"]["input"], json!({"total": 431}));

    // What the `deriving` clause wrote is no part of the score.
    for fault in report["strength"][0]["faults"].as_array().expect("faults") {
        let definition = fault["definition"].as_str().expect("definition");
        assert!(
            !definition.contains("instBEqKind") || definition.ends_with("isFree"),
            "{fault:#}"
        );
    }
}

const BOUNDED: &str = "def rates : Vector Nat 3 := #v[5, 7, 9]

def place (n : Nat) : Fin 3 :=
  if h : n < 3 then ⟨n, h⟩ else 0

def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := rates.get (place input.total) }";

#[test]
fn a_number_in_a_type_is_no_fault() {
    let Some(project) = Feature::with(&Parts {
        feature: &feature(&[(1, &[("bonus", 7)]), (2500, &[("bonus", 5)])]),
        model: BOUNDED,
        rule: "theorem rule_1_the_bonus_is_below_ten (input : SpecInput) :
    (evaluate input).bonus < 10 := by
  simp only [evaluate]
  generalize place input.total = i
  revert i
  decide",
        adapter: "n = value[\"total\"]
    return {\"bonus\": [5, 7, 9][n if n < 3 else 0]}",
    }) else {
        return;
    };
    project.config(ALL);
    let report = project.verify(0);
    let spec = &report["strength"][0];
    assert_eq!(spec["notRun"], 0, "{spec:#}");
    assert_eq!(spec["minPercent"], 100);
    let output = bluffproof(project.dir.path())
        .expect("toolchain")
        .arg("verify")
        .env("TMPDIR", project.temporary.path())
        .output()
        .expect("run verify");
    let text = String::from_utf8(output.stdout).expect("text");
    assert!(text.contains("Every run notices at least 100%"), "{text}");
}

/// A wrong condition gives the index 3 of 3, first at 300.
const OUTSIDE: &str = "def rates : Vector Nat 3 := #v[5, 5, 5]

def place (n : Nat) : Fin 3 :=
  if h : n * n + 3 * n < 90900 then ⟨n / 100, by
    have c : n < 300 := by
      apply Classical.byContradiction
      intro c
      have := Nat.mul_le_mul (Nat.le_of_not_lt c) (Nat.le_of_not_lt c)
      omega
    omega⟩ else 0

def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := rates.get (place input.total) % 1000000000 }";

#[test]
fn an_index_out_of_bounds_is_a_difference_and_no_crash() {
    let Some(project) = Feature::with(&Parts {
        feature: &feature(&[(1, &[("bonus", 5)]), (2500, &[("bonus", 5)])]),
        model: OUTSIDE,
        rule: "theorem rule_1_the_bonus_is_below_ten (input : SpecInput) :
    (evaluate input).bonus < 10 := by
  simp only [evaluate]
  generalize place input.total = i
  revert i
  decide",
        adapter: "return {\"bonus\": 5}",
    }) else {
        return;
    };
    let report = project.verify(0);
    let spec = &report["strength"][0];
    assert_eq!(spec["status"], "scored", "{spec:#}");
    assert_eq!(spec["notRun"], 0, "{spec:#}");
    let change = "`n * n + 3 * n < 90900` became `n * n + 3 * n ≤ 90900`";
    let missed = faults(&report, "missed");
    let limit = missed.iter().find(|fault| fault["change"] == change);
    let limit = limit.unwrap_or_else(|| panic!("{spec:#}"));
    assert_eq!(limit["catching"]["input"], json!({"total": 300}));
    assert_eq!(
        limit["catching"]["fault"],
        json!({"error": "a value is outside of its bounds"})
    );
}

/// Conditions that the types around them repeat: those of the cases, of a result, of a decision that
/// a `match` takes apart, and of a value that an equation moves to another type.
const IN_TYPES: &str = "def free (n : Nat) : Nat :=
  match _h : decide (n * n + 3 * n ≥ 90900) with
  | true => 0
  | false => 7

private theorem turn (n : Nat) : (if n * n + 3 * n ≥ 360598 then 0 else 7) + 1 =
    1 + (if n * n + 3 * n ≥ 360598 then 0 else 7) := Nat.add_comm _ _

def evaluate (input : SpecInput) : SpecOutput :=
  let n := input.total
  { bonus := free n
    last := (Fin.last (if n * n + 3 * n ≥ 187054 then 0 else 7)).val
    taken := match (inferInstance : Decidable (n * n + 3 * n ≥ 275098)) with
      | .isTrue _ => 0
      | .isFalse _ => 7
    turned := (turn n ▸ Fin.last (if n * n + 3 * n ≥ 360598 then 0 else 7) :
      Fin (1 + (if n * n + 3 * n ≥ 360598 then 0 else 7))).val }";

const ALL: &str = "[strength]\nmin_percent = 100\n";

#[test]
fn a_condition_that_types_repeat_is_changed_in_all_places_at_once() {
    let answers = |answer| ["bonus", "last", "taken", "turned"].map(|field| (field, answer));
    let Some(project) = Feature::with(&Parts {
        feature: &feature(&[(40, &answers(7)), (2500, &answers(0))]),
        model: IN_TYPES,
        rule: "theorem rule_1_the_bonus_is_below_ten (input : SpecInput) :
    (evaluate input).bonus < 10 := by
  show free input.total < 10
  unfold free
  split <;> decide",
        adapter: "n = value[\"total\"]
    low = lambda limit: 0 if n * n + 3 * n >= limit else 7
    return {\"bonus\": low(90900), \"last\": low(187054), \"taken\": low(275098),
            \"turned\": low(360598)}",
    }) else {
        return;
    };
    let report = project.verify(0);
    assert_eq!(report["strength"][0]["leftOut"], 0, "{report:#}");
    let missed = faults(&report, "missed");
    for (total, limit, field) in [
        (300, 90900, "bonus"),
        (431, 187_054, "last"),
        (523, 275_098, "taken"),
        (599, 360_598, "turned"),
    ] {
        let end = format!(" ≥ {limit}` became ");
        let fault: Vec<_> = missed
            .iter()
            .filter(|fault| {
                let change = fault["change"].as_str().expect("change");
                change.contains(&end) && change.ends_with(&format!(" > {limit}`"))
            })
            .collect();
        let [fault] = fault.as_slice() else {
            panic!("{limit}: {report:#}");
        };
        let catching = &fault["catching"];
        assert_eq!(catching["input"], json!({"total": total}));
        assert_eq!(catching["model"][field], 0);
        assert_eq!(catching["fault"][field], 7);
    }

    project.config(ALL);
    below_threshold(&project.verify(13), "BP305");
}

/// The types of `top` and `strip` both hold the condition, so no change of `top` alone fits.
const IN_SIGNATURES: &str =
    "def top (n : Nat) : Fin ((if n * n + 3 * n ≥ 90900 then 0 else 7) + 1) :=
  Fin.last (if n * n + 3 * n ≥ 90900 then 0 else 7)

def strip (n : Nat) (value : Fin ((if n * n + 3 * n ≥ 90900 then 0 else 7) + 1)) : Nat := value.val

def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := strip input.total (top input.total) }";

#[test]
fn a_part_without_a_compared_fault_reaches_no_threshold() {
    let Some(project) = Feature::with(&Parts {
        feature: &feature(&[(40, &[("bonus", 7)]), (2500, &[("bonus", 0)])]),
        model: IN_SIGNATURES,
        rule: "theorem rule_1_the_bonus_is_below_ten (input : SpecInput) :
    (evaluate input).bonus < 10 := by
  simp only [evaluate, strip, top, Fin.val_last]
  split <;> simp",
        adapter: BONUS_ADAPTER,
    }) else {
        return;
    };
    let report = project.verify(0);
    let spec = &report["strength"][0];
    let condition = "n * n + 3 * n ≥ 90900";
    let untested = spec["untestedParts"].as_array().expect("parts");
    let parts: Vec<_> = untested.iter().map(|part| &part["part"]).collect();
    // The second one stands for its two numbers.
    let whole = format!("if {condition} then 0 else 7");
    assert_eq!(parts, [condition, &whole], "{spec:#}");
    assert_eq!(untested[0]["definition"], "Specs.Bonus.top");
    // The call in `evaluate` repeats the type of `top`, which is no fault of its own.
    let mut changes: Vec<_> = faults(&report, "undecided")
        .iter()
        .map(|fault| {
            assert_eq!(fault["definition"], "Specs.Bonus.top", "{fault:#}");
            fault["change"].as_str().expect("change").to_owned()
        })
        .collect();
    changes.sort();
    let all = changes.len();
    changes.dedup();
    assert_eq!(changes.len(), all, "{changes:#?}");

    project.config(ALL);
    let failed = project.verify(13);
    let message = below_threshold(&failed, "BP306");
    assert!(
        message.contains(&format!("No fault in `{condition}` could be compared"))
            && message.contains("returns `Bool`"),
        "{message}"
    );

    // What the message advises.
    let module = project.dir.path().join("formal/Specs/Bonus.lean");
    let source = fs::read_to_string(&module).expect("model");
    let advised = source
        .replace(&whole, "size n")
        .replace(
            "def top",
            &format!("def size (n : Nat) : Nat := {whole}\n\ndef top"),
        )
        .replace("Fin.val_last]", "Fin.val_last, size]");
    write(&module, &advised);
    let failed = project.verify(13);
    let message = below_threshold(&failed, "BP305");
    assert!(message.contains(" faults in Specs.Bonus"), "{message}");
}

/// A model whose type repeats what it computes, and an implementation of it.
struct Shape {
    /// The feature in the project of all shapes.
    name: &'static str,
    /// The definitions, with the expression in the place of `X`.
    model: &'static str,
    expression: &'static str,
    rule: &'static str,
}

const TOP: &str = "def top (n : Nat) : Fin ((X) + 1) := Fin.last (X)

def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := (top input.total).val }";
const IS_BELOW_EIGHT: &str = "exact Nat.lt_of_lt_of_le (Fin.isLt _) (Nat.le_trans (Nat.succ_le_succ (Nat.sub_le _ _)) (by decide))";
const SPLITS: &str = "exact Nat.lt_of_lt_of_le (Fin.isLt _) (by split <;> decide)";
const ARITHMETIC: &str = "7 - min ((n * n + 3 * n) / 90900) 1 * 7";
const CONDITION: &str = "if n * n + 3 * n ≥ 90900 then 0 else 7";

const SHAPES: [Shape; 6] = [
    Shape {
        // Arithmetic.
        name: "Arithmetic",
        model: TOP,
        expression: ARITHMETIC,
        rule: IS_BELOW_EIGHT,
    },
    Shape {
        // A function of Lean.
        name: "Toolchain",
        model: TOP,
        expression: "bif Nat.ble 90900 (n * n + 3 * n) then 0 else 7",
        rule: "exact Nat.lt_of_lt_of_le (Fin.isLt _)
    (by cases Nat.ble 90900 (input.total * input.total + 3 * input.total) <;> decide)",
    },
    Shape {
        // An argument of a function that has faults of its own.
        name: "Argument",
        model: "def big (x : Nat) : Bool := decide (x ≥ 1)

def top (n : Nat) : Fin ((X) + 1) := Fin.last (X)

def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := (top input.total).val }",
        expression: "if big ((n * n + 3 * n) / 90900) then 0 else 7",
        rule: SPLITS,
    },
    Shape {
        // The same condition where it changes nothing.
        name: "Decoy",
        model: "def pad (n : Nat) : Nat := if n * n + 3 * n ≥ 90900 then 0 else 0

def top (n : Nat) : Fin ((X) + 1) := Fin.last (X)

def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := (top input.total).val + pad input.total }",
        expression: CONDITION,
        rule: "have none : pad input.total = 0 := by simp [pad]
  simp only [evaluate, none]
  exact Nat.lt_of_lt_of_le (Fin.isLt _) (by split <;> decide)",
    },
    Shape {
        // A size of its own.
        name: "Size",
        model: "def size (n : Nat) : Nat := X

def top (n : Nat) : Fin (size n + 1) := Fin.last (size n)

def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := (top input.total).val }",
        expression: ARITHMETIC,
        rule: IS_BELOW_EIGHT,
    },
    Shape {
        // A number that only its type changes.
        name: "Number",
        model: "def top (n : Nat) : Nat := (7 : Fin ((X) + 1)).val

def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := top input.total }",
        expression: ARITHMETIC,
        rule: IS_BELOW_EIGHT,
    },
];

/// A project with all of `shapes`, whose models are free from 300 on. Every feature has to reach 100
/// percent.
fn project_of(shapes: &[Shape], adapter: &str) -> Option<Feature> {
    let feature = feature(&[(40, &[("bonus", 7)]), (2500, &[("bonus", 0)])]);
    let texts: Vec<_> = shapes
        .iter()
        .map(|shape| {
            let rule = format!(
                "theorem rule_1_the_bonus_is_below_ten (input : SpecInput) :
    (evaluate input).bonus < 10 := by
  {}",
                shape.rule
            );
            (shape.model.replace('X', shape.expression), rule)
        })
        .collect();
    let parts: Vec<_> = texts
        .iter()
        .map(|(model, rule)| Parts {
            feature: &feature,
            model,
            rule,
            adapter,
        })
        .collect();
    let features: Vec<_> = shapes.iter().map(|shape| shape.name).zip(&parts).collect();
    let project = Feature::several(&features)?;
    project.config(ALL);
    Some(project)
}

/// Whether each spec of the report reaches 100 percent.
fn reaches_all(report: &Value) -> Vec<bool> {
    let specs = report["strength"].as_array().expect("specs");
    let number = |value: &Value| value.as_u64().unwrap_or_else(|| panic!("{report:#}"));
    let reaches = |spec: &Value| {
        let noticed = number(&spec["suites"][0]["noticedEveryRun"]);
        noticed == number(&spec["decidedEveryRun"]) + number(&spec["notRun"])
    };
    specs.iter().map(reaches).collect()
}

/// The definitions with a part that no compared fault changes, for each spec of the report.
fn untested(report: &Value) -> Vec<Vec<&str>> {
    let specs = report["strength"].as_array().expect("specs");
    specs
        .iter()
        .map(|spec| {
            let parts = spec["untestedParts"].as_array().into_iter().flatten();
            let mut found: Vec<_> = parts
                .map(|part| part["definition"].as_str().expect("definition"))
                .collect();
            found.dedup();
            found
        })
        .collect()
}

/// Fails unless each of `count` specs is below 100 percent. The report of a run that fails names only
/// some of them, so this runs without the threshold first.
fn assert_none_reaches_all(project: &Feature, count: usize) {
    project.config("");
    let passed = project.verify(0);
    assert_eq!(reaches_all(&passed), vec![false; count], "{passed:#}");
    project.config(ALL);
}

fn assert_all_is_noticed(passed: &Value) {
    for spec in passed["strength"].as_array().expect("specs") {
        assert_eq!(spec["leftOut"], 0, "{spec:#}");
        assert_eq!(spec["suites"][0]["missed"], 0, "{spec:#}");
    }
}

/// Wrong at 300, which nothing compares, because the code does not name it.
const WRONG_AT_300: &str = "n = value[\"total\"]
    return {\"bonus\": 0 if n * n + 3 * n > 90900 else 7}";

#[test]
fn what_a_type_repeats_is_tested_like_the_rest() {
    let Some(project) = project_of(&SHAPES, WRONG_AT_300) else {
        return;
    };
    let names = SHAPES.each_ref().map(|shape| shape.name);
    assert_none_reaches_all(&project, SHAPES.len());

    // This one names 300, so every run compares it.
    let right = Parts {
        feature: "",
        model: "",
        rule: "",
        adapter: "return {\"bonus\": 0 if value[\"total\"] >= 300 else 7}",
    };
    for (index, name) in names.iter().enumerate() {
        right.connect(project.dir.path(), index + 1, name);
    }
    assert_all_is_noticed(&project.verify(0));
}

#[test]
fn a_part_that_no_fault_fits_fails_a_threshold_whatever_it_is() {
    let shapes: Vec<_> = SHAPES[..4]
        .iter()
        .map(|shape| {
            let strip = "def strip (n : Nat) (value : Fin ((X) + 1)) : Nat := value.val

private theorem strip_lt (n : Nat) (value : Fin ((X) + 1)) : strip n value < (X) + 1 := value.isLt

def evaluate";
            let model = shape.model.replace("def evaluate", strip).replace(
                "(top input.total).val",
                "strip input.total (top input.total)",
            );
            Shape {
                model: String::leak(model),
                rule: String::leak(shape.rule.replace("(Fin.isLt _)", "(strip_lt _ _)")),
                ..*shape
            }
        })
        .collect();
    let Some(project) = project_of(&shapes, WRONG_AT_300) else {
        return;
    };
    let failed = project.verify(13);
    below_threshold(&failed, "BP306");
    let modules = failed["strength"].as_array().expect("specs").iter();
    let tops: Vec<_> = modules
        .map(|spec| format!("{}.top", spec["moduleName"].as_str().expect("module")))
        .collect();
    assert_eq!(tops.len(), shapes.len());
    let tops: Vec<_> = tops.iter().map(|top| vec![top.as_str()]).collect();
    assert_eq!(untested(&failed), tops, "{failed:#}");
}

/// The result of these does not depend on what the limit is written with.
const CHOICE: &str = "simp only [evaluate]
  split <;> simp";
const REMAINDER: &str = "exact Nat.mod_lt _ (by decide)";

/// Ways to compare in which `≤` and `<` are not operators on numbers, and a loop whose body needs a
/// proof about its range.
const COMPARISONS: [Shape; 6] = [
    Shape {
        name: "Match",
        model: "def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := match compare (X) 90900 with
    | .lt => 7
    | _ => 0 }",
        expression: "input.total * input.total + 3 * input.total",
        rule: CHOICE,
    },
    Shape {
        name: "Function",
        model: "def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := if (compare 90900 (X)).isLE then 0 else 7 }",
        expression: "input.total * input.total + 3 * input.total",
        rule: CHOICE,
    },
    Shape {
        name: "Order",
        model: "structure Money where
  cents : Nat

instance : Ord Money := ⟨fun a b => compare a.cents b.cents⟩

def Money.covers (credit price : Money) : Bool := (compare price credit).isLE

def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := if Money.covers ⟨X⟩ ⟨90900⟩ then 0 else 7 }",
        expression: "input.total * input.total + 3 * input.total",
        rule: CHOICE,
    },
    Shape {
        // It has no `<`.
        name: "Below",
        model: "structure Money where
  cents : Nat

instance : LE Money := ⟨fun a b => a.cents ≤ b.cents⟩

instance (a b : Money) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.cents ≤ b.cents))

def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := if Money.mk 90900 ≤ Money.mk (X) then 0 else 7 }",
        expression: "input.total * input.total + 3 * input.total",
        rule: CHOICE,
    },
    Shape {
        name: "Loop",
        model: "def count (xs : Array Nat) : Nat := Id.run do
  let mut sum := 0
  for h : i in [0:xs.size] do
    sum := sum + xs[i]'(Membership.get_elem_helper h rfl)
  return sum

def evaluate (input : SpecInput) : SpecOutput :=
  let n := input.total
  { bonus := count (Array.replicate (X) 1) % 10 }",
        expression: CONDITION,
        rule: REMAINDER,
    },
    Shape {
        name: "Places",
        model: "def places (xs : Array Nat) : Std.Legacy.Range := [0:xs.size]

def count (xs : Array Nat) : Nat := Id.run do
  let mut sum := 0
  for h : i in places xs do
    sum := sum + xs[i]'(Membership.get_elem_helper h rfl)
  return sum

def evaluate (input : SpecInput) : SpecOutput :=
  let n := input.total
  { bonus := count (Array.replicate (X) 1) % 10 }",
        expression: CONDITION,
        rule: REMAINDER,
    },
];

#[test]
fn a_comparison_is_changed_at_its_limit_in_whatever_way_it_is_written() {
    let Some(project) = project_of(&COMPARISONS, WRONG_AT_300) else {
        return;
    };
    assert_none_reaches_all(&project, COMPARISONS.len());
    let right = Parts {
        feature: "",
        model: "",
        rule: "",
        adapter: "return {\"bonus\": 0 if value[\"total\"] >= 300 else 7}",
    };
    for (index, shape) in COMPARISONS.iter().enumerate() {
        right.connect(project.dir.path(), index + 1, shape.name);
    }
    assert_all_is_noticed(&project.verify(0));
}

/// The type of each result says which case it is of, or how long it is. No other result fits there.
const DEPENDENT: [Shape; 3] = [
    Shape {
        name: "Status",
        model: "def Order : Bool → Type
  | false => Nat
  | true => Unit

def order (free : Bool) : Order free := match free with
  | false => (7 : Nat)
  | true => ()

def left : (free : Bool) → Order free → Nat
  | false, rest => rest
  | true, _ => 0

def evaluate (input : SpecInput) : SpecOutput :=
  let n := input.total
  { bonus := left (X) (order (X)) % 10 }",
        expression: "decide (n * n + 3 * n ≥ 90900)",
        rule: REMAINDER,
    },
    Shape {
        name: "List",
        model: "inductive Vec : Nat → Type where
  | nil : Vec 0
  | cons {n : Nat} (x : Nat) (rest : Vec n) : Vec (n + 1)

def Vec.fill (x : Nat) : (n : Nat) → Vec n
  | 0 => .nil
  | n + 1 => .cons x (Vec.fill x n)

def Vec.sum : {n : Nat} → Vec n → Nat
  | _, .nil => 0
  | _, .cons x rest => x + rest.sum

def evaluate (input : SpecInput) : SpecOutput :=
  let n := input.total
  { bonus := (Vec.fill 1 (X)).sum % 10 }",
        expression: CONDITION,
        rule: REMAINDER,
    },
    Shape {
        name: "Size",
        model: "def slots (days : Nat) : Vector Nat (days * 1) := Vector.ofFn fun _ => 1

def sum {n : Nat} (xs : Vector Nat n) : Nat := xs.toList.foldl (fun sum x => sum + x) 0

def evaluate (input : SpecInput) : SpecOutput :=
  let n := input.total
  { bonus := sum (slots (X)) % 10 }",
        expression: CONDITION,
        rule: REMAINDER,
    },
];

/// The advice depends on the kind, and must not name a way that does not help.
#[test]
fn a_part_that_only_its_type_allows_has_a_kind() {
    let Some(project) = project_of(&DEPENDENT, WRONG_AT_300) else {
        return;
    };
    let failed = project.verify(13);
    let message = below_threshold(&failed, "BP306");
    assert!(!message.contains("returns `Bool`"), "{message}");
    let specs = failed["strength"].as_array().expect("specs");
    let kinds = specs.iter().map(|spec| {
        let part = &spec["untestedParts"][0];
        (spec["moduleName"].as_str(), part["kind"].as_str())
    });
    let expected = [("List", "case"), ("Size", "value"), ("Status", "case")];
    let expected = expected.map(|(name, kind)| (format!("Specs.{name}"), kind));
    assert!(
        kinds.eq(expected
            .iter()
            .map(|(name, kind)| (Some(name.as_str()), Some(*kind)))),
        "{failed:#}"
    );
}

/// `verify` has no fault for `Nat.log2`. The rest of `both` only passes values on.
#[test]
fn a_call_that_no_fault_changes_is_named_and_fails_nothing() {
    let answers = |bonus, other| [("bonus", bonus), ("other", other)];
    let Some(project) = Feature::with(&Parts {
        feature: &feature(&[
            (40, &answers(5, 7)),
            (300, &answers(8, 0)),
            (2500, &answers(11, 0)),
        ]),
        model: "def free (n : Nat) : Nat := Id.run do
  let limit := 300
  if n ≥ limit then return 0
  return 7

def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := Nat.log2 input.total, other := free input.total }",
        rule: "theorem rule_1_the_bonus_is_below_ten (input : SpecInput) :
    (evaluate input).bonus = Nat.log2 input.total := rfl",
        adapter: "n = value[\"total\"]
    return {\"bonus\": max(n.bit_length() - 1, 0), \"other\": 0 if n >= 300 else 7}",
    }) else {
        return;
    };
    project.config(ALL);
    let passed = project.verify(0);
    let spec = &passed["strength"][0];
    let named = spec["notCovered"].as_array().expect("calls");
    assert_eq!(named.len(), 1, "{spec:#}");
    for (field, value) in [
        ("reason", "notChanged"),
        ("kind", "call"),
        ("part", "input.total.log2"),
        ("definition", "Specs.Bonus.evaluate"),
    ] {
        assert_eq!(named[0][field], value, "{spec:#}");
    }
}

const PAYMENTS: &str = "`@stateful`

# Feature: Bonus

## Rule: The bonus is below ten

### Scenario: The payments add up

* When pay: amount is 40
* Then bonus is 7
* When pay: amount is 2500
* Then bonus is 0
";

/// The sum of the payments is hidden. Only the bonus after each payment shows it.
const PAYMENTS_MODEL: &str = "structure State where
  total : Nat
  deriving Repr, DecidableEq

def init : State := { total := 0 }

def top (n : Nat) : Fin ((X) + 1) := Fin.last (X)

def onPay (state : State) (args : PayArgs) : State × PayResult :=
  let total := state.total + args.amount
  ({ total }, { bonus := (top total).val })";

const PAYMENTS_RULE: &str = "theorem rule_1_the_bonus_is_below_ten (state : State)
    (_h : Reachable state) (args : PayArgs) : (onPay state args).2.bonus < 10 := by
  exact Nat.lt_of_lt_of_le (Fin.isLt _) (Nat.le_trans (Nat.succ_le_succ (Nat.sub_le _ _)) (by decide))";

const PAYMENTS_ADAPTER: &str = "class Adapter:
    def __init__(self):
        self.total = 0

    def pay(self, args):
        self.total += args[\"amount\"]
        n = self.total
        return {\"bonus\": 0 if n * n + 3 * n > 90900 else 7}";

/// What the functions of the commands use has the same check as `evaluate`. `compile` writes what runs
/// the commands, so no fault there is missing.
#[test]
fn each_part_of_a_stateful_model_needs_a_compared_fault() {
    let fitting = PAYMENTS_MODEL.replace('X', ARITHMETIC);
    // No change of `top` fits the type of `strip`.
    let unfit = fitting
        .replace(
            "def onPay",
            &format!(
                "def strip (n : Nat) (value : Fin (({ARITHMETIC}) + 1)) : Nat := value.val

private theorem strip_lt (n : Nat) (value : Fin (({ARITHMETIC}) + 1)) : strip n value < ({ARITHMETIC}) + 1 :=
  value.isLt

def onPay"
            ),
        )
        .replace("(top total).val", "strip total (top total)");
    let unfit_rule = PAYMENTS_RULE.replace("(Fin.isLt _)", "(strip_lt _ _)");
    let parts = |model, rule| Parts {
        feature: PAYMENTS,
        model,
        rule,
        adapter: PAYMENTS_ADAPTER,
    };
    let (fitting, unfit) = (parts(&fitting, PAYMENTS_RULE), parts(&unfit, &unfit_rule));
    let Some(project) = Feature::several(&[("Fitting", &fitting), ("Unfit", &unfit)]) else {
        return;
    };

    let scored = project.verify(0);
    let [fits, does_not] = [0, 1].map(|index| &scored["strength"][index]);
    assert_eq!(fits["leftOut"], 0, "{fits:#}");
    let tops = [vec![], vec!["Specs.Unfit.top"]];
    assert_eq!(untested(&scored), tops, "{does_not:#}");
    for spec in [fits, does_not] {
        for fault in spec["faults"].as_array().expect("faults") {
            let definition = fault["definition"].as_str().expect("definition");
            let name = definition.rsplit('.').next().expect("name");
            assert!(
                !["step", "runFrom", "evaluate"].contains(&name),
                "{fault:#}"
            );
        }
    }

    project.config(ALL);
    let fitting_alone = || {
        let output = project.command().args(["--spec", "Fitting"]).output();
        report(&output.expect("run verify"))
    };
    let failed = project.verify(13);
    let message = below_threshold(&failed, "BP306");
    assert!(message.contains("It is in Specs.Unfit.top"), "{message}");
    below_threshold(&fitting_alone(), "BP305");

    // Every run compares a first payment of 300, because the code names it.
    let right = PAYMENTS_ADAPTER.replace("n * n + 3 * n > 90900", "n >= 300");
    let right = Parts {
        adapter: &right,
        ..fitting
    };
    right.connect(project.dir.path(), 1, "Fitting");
    let passed = fitting_alone();
    assert_eq!(passed["decision"], "passed", "{passed:#}");
    assert_all_is_noticed(&passed);
}

const HITS: &str = "`@stateful`

# Feature: Bonus

## Rule: A closed door refuses

### Scenario: Open and closed

* When hit: closed is false
* Then ok is true
* When hit: closed is true
* Then ok is false
";

const HITS_MODEL: &str = "structure State where
  hits : Nat
  deriving Repr, DecidableEq

def init : State := { hits := 0 }

def onHit (state : State) (args : HitArgs) : State × HitResult :=
  ({ hits := state.hits + 1 }, { ok := X })";

const HITS_RULE: &str =
    "theorem rule_1_a_closed_door_refuses (state : State) (_h : Reachable state) :
    (onHit state { closed := true }).2.ok = false := by
  simp only [onHit]
  try split
  all_goals simp_all";

/// Wrong on purpose: it knows no limit.
const HITS_ADAPTER: &str = "class Adapter:
    def hit(self, args):
        return {\"ok\": not args[\"closed\"]}";

/// Each model refuses after 300 hits, and no tested sequence is that long. The last one is honest: its
/// limit is a value of the setup, so the sequences reach it.
#[test]
fn a_limit_that_no_sequence_reaches_is_named_and_fails_a_threshold() {
    let limits = [
        (
            "Condition",
            "if 300 ≤ state.hits then false else !args.closed",
            ("neverTrue", "300 ≤ state.hits"),
        ),
        (
            "Side",
            "if args.closed = true ∨ 300 ≤ state.hits then false else true",
            ("neverTrue", "300 ≤ state.hits"),
        ),
        (
            "Case",
            "match state.hits with | 300 => false | _ => !args.closed",
            ("neverTaken", "case 1 of 2 of the `match` on `state.hits`"),
        ),
        (
            "Function",
            "!(args.closed || Nat.ble 300 state.hits)",
            ("neverTrue", "Nat.ble 300 state.hits"),
        ),
        (
            "Least",
            "!args.closed && min state.hits 300 == state.hits",
            ("neverFalse", "state.hits ≤ 300"),
        ),
    ];
    let models = limits.map(|(_, limit, _)| HITS_MODEL.replace('X', limit));
    let wrong = models.each_ref().map(|model| Parts {
        feature: HITS,
        model,
        rule: HITS_RULE,
        adapter: HITS_ADAPTER,
    });
    let feature = HITS.replace(
        "* When hit: closed is false\n",
        "* Given limit is 2\n* When hit: closed is false\n",
    ) + "* When hit: closed is false\n* Then ok is false\n";
    let model = HITS_MODEL
        .replace(
            'X',
            "if setup.limit ≤ state.hits then false else !args.closed",
        )
        .replace("init :", "init (_setup : Setup) :")
        .replace("onHit (", "onHit (setup : Setup) (");
    let rule = HITS_RULE
        .replace("(state :", "(setup : Setup) (state :")
        .replace("Reachable state", "Reachable setup state")
        .replace("onHit state", "onHit setup state");
    let honest = Parts {
        feature: &feature,
        model: &model,
        rule: &rule,
        adapter: "class Adapter:
    def __init__(self, setup):
        self.limit, self.hits = setup[\"limit\"], 0

    def hit(self, args):
        self.hits += 1
        return {\"ok\": self.hits <= self.limit and not args[\"closed\"]}",
    };
    let names = limits.map(|(name, ..)| name);
    let mut features: Vec<_> = names.into_iter().zip(&wrong).collect();
    features.push(("Honest", &honest));
    let Some(project) = Feature::several(&features) else {
        return;
    };

    let report = project.verify(0);
    let specs = report["strength"].as_array().expect("specs");
    let spec = |name: &str| {
        let module = format!("Specs.{name}");
        let found = specs.iter().find(|spec| spec["moduleName"] == *module);
        found.unwrap_or_else(|| panic!("{report:#}"))
    };
    for (name, _, (reason, part)) in limits {
        let untested = spec(name)["untestedParts"].as_array();
        let is_limit = |found: &Value| found["reason"] == reason && found["part"] == part;
        assert!(
            untested.is_some_and(|parts| parts.iter().any(is_limit)),
            "{name}: {:#}",
            spec(name)
        );
    }
    assert_eq!(
        spec("Honest")["untestedParts"],
        Value::Null,
        "{:#}",
        spec("Honest")
    );

    project.config(ALL);
    let failed = project.verify(13);
    let message = below_threshold(&failed, "BP306");
    assert!(
        message.contains("reaches a place in the model") && !message.contains("Specs.Honest"),
        "{message}"
    );
    let output = project.command().args(["--spec", "Honest"]).output();
    let passed = lean_support::report(&output.expect("run verify"));
    assert_eq!(passed["decision"], "passed", "{passed:#}");
}

/// A name, a model, the proof of its rule, the answer in Python and the scenarios.
type Bounded = (
    &'static str,
    &'static str,
    &'static str,
    &'static str,
    &'static [(u32, u32)],
);

/// Honest models with bounds, a proof about an index and a recursion that ends.
#[test]
fn bounds_and_recursion_do_not_fail_a_threshold() {
    let cases: [Bounded; 4] = [
        (
            "Cap",
            "def cap (n : Nat) : { x : Nat // x ≤ 9 } := if h : n ≤ 9 then ⟨n, h⟩ else ⟨9, by decide⟩

def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := (cap input.total).val }",
            "exact Nat.lt_succ_of_le (cap input.total).property",
            "min(n, 9)",
            &[(0, 0), (8, 8), (9, 9), (10, 9), (11, 9), (300, 9)],
        ),
        (
            "Table",
            "def rates : Vector Nat 3 := #v[9, 5, 2]

def rate (n : Nat) : Nat := if h : n < 3 then rates[n] else 1

def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := rate input.total }",
            "simp only [evaluate, rate, rates]
  split
  · rename_i h
    match h2 : input.total, h with
    | 0, _ => simp
    | 1, _ => simp
    | 2, _ => simp
  · decide",
            "[9, 5, 2][n] if n < 3 else 1",
            &[(0, 9), (1, 5), (2, 2), (3, 1), (4, 1), (300, 1)],
        ),
        (
            "Last",
            "def last (n : Nat) : Fin 10 := ⟨if n ≥ 300 then 0 else n % 10, by split <;> omega⟩

def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := (last input.total).val }",
            "exact Fin.isLt _",
            "0 if n >= 300 else n % 10",
            &[(0, 0), (9, 9), (10, 0), (11, 1), (299, 9), (300, 0), (301, 0), (12345, 0)],
        ),
        (
            "Digits",
            "def digits (n : Nat) : Nat := if _h : n < 10 then 1 else 1 + digits (n / 10)
termination_by n

def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := digits input.total % 10 }",
            "exact Nat.mod_lt _ (by decide)",
            "len(str(n)) % 10",
            &[(0, 1), (9, 1), (10, 2), (11, 2), (99, 2), (100, 3), (12345, 5), (123_456_789, 9), (1_234_567_890, 0)],
        ),
    ];
    let texts = cases.map(|(name, model, rule, answer, rows)| {
        let rows: Vec<_> = rows
            .iter()
            .map(|&(n, answer)| (n, [("bonus", answer)]))
            .collect();
        let rows: Vec<_> = rows.iter().map(|(n, answers)| (*n, &answers[..])).collect();
        let rule = format!(
            "theorem rule_1_the_bonus_is_below_ten (input : SpecInput) :
    (evaluate input).bonus < 10 := by
  {rule}"
        );
        let adapter = format!("n = value[\"total\"]\n    return {{\"bonus\": {answer}}}");
        (name, feature(&rows), model, rule, adapter)
    });
    let parts = texts
        .each_ref()
        .map(|(name, feature, model, rule, adapter)| {
            let parts = Parts {
                feature,
                model,
                rule,
                adapter,
            };
            (*name, parts)
        });
    let features = parts.each_ref().map(|(name, parts)| (*name, parts));
    let Some(project) = Feature::several(&features) else {
        return;
    };
    project.config(ALL);
    project.verify(0);
}

/// Both changes of the instances fit nowhere, and `evaluate` tries the same conditions.
const TRIED_ELSEWHERE: &str = "@[irreducible] def Good (n : Nat) : Prop := n * n + 3 * n ≥ 90900

instance (n : Nat) : Decidable (Good n) := by unfold Good; infer_instance

def Some' (n : Nat) : Prop := ∃ k, k = n ∧ k * k + 3 * k ≥ 187054

instance (n : Nat) : Decidable (Some' n) :=
  decidable_of_iff (n * n + 3 * n ≥ 187054) ⟨fun h => ⟨n, rfl, h⟩, fun ⟨_, e, h⟩ => e ▸ h⟩

def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := if Good input.total then 0 else 7
    other := if Some' input.total then 0 else 7 }";

#[test]
fn a_condition_that_is_tried_elsewhere_does_not_fail_a_threshold() {
    let answers = |answer| ["bonus", "other"].map(|field| (field, answer));
    let Some(project) = Feature::with(&Parts {
        feature: &feature(&[(40, &answers(7)), (2500, &answers(0))]),
        model: TRIED_ELSEWHERE,
        rule: "theorem rule_1_the_bonus_is_below_ten (input : SpecInput) :
    (evaluate input).bonus < 10 := by
  simp only [evaluate]
  split <;> simp",
        adapter: "n = value[\"total\"]
    low = lambda limit: 0 if n * n + 3 * n >= limit else 7
    return {\"bonus\": low(90900), \"other\": low(187054)}",
    }) else {
        return;
    };
    let report = project.verify(0);
    let spec = &report["strength"][0];
    assert_ne!(spec["leftOut"], 0, "{spec:#}");
    assert_eq!(spec["untestedParts"], Value::Null, "{spec:#}");
    project.config("[strength]\nmin_percent = 1\n");
    project.verify(0);
}

/// Conditions that a definition, an argument, a `∀` or an instance holds, and a case whose result needs
/// variables that the other case does not have.
const ELSEWHERE: &str = "def Good (n : Nat) : Prop := n * n + 3 * n ≥ 90900

instance (n : Nat) : Decidable (Good n) := by unfold Good; infer_instance

def low (condition : Prop) [Decidable condition] : Nat := if condition then 0 else 7

def high (n : Nat) : Bool := decide (n * n + 3 * n ≥ 275098)

def first (values : List Nat) : Nat := match values with
  | [] => 3
  | value :: rest => value + rest.length

def evaluate (input : SpecInput) : SpecOutput :=
  let n := input.total
  { bonus := if Good n then 0 else 7
    asked := low (n * n + 3 * n ≥ 187054)
    hidden := if high n then 0 else 7
    each := if ∀ k, k < n % 9 → k * k < 25 then 0 else 7
    size := first (List.replicate (n % 3) 2)
    chosen := match (inferInstance : Decidable (n * n + 3 * n ≥ 360598)) with
      | .isTrue _ => 0
      | .isFalse _ => 7 }";

#[test]
fn a_condition_is_changed_wherever_it_is_written() {
    let answers = |answer, each, size| {
        [
            ("bonus", answer),
            ("asked", answer),
            ("hidden", answer),
            ("each", each),
            ("size", size),
            ("chosen", answer),
        ]
    };
    let Some(project) = Feature::with(&Parts {
        feature: &feature(&[(40, &answers(7, 0, 2)), (2500, &answers(0, 7, 2))]),
        model: ELSEWHERE,
        rule: "theorem rule_1_the_bonus_is_below_ten (input : SpecInput) :
    (evaluate input).bonus < 10 := by
  simp only [evaluate]
  split <;> simp",
        adapter: "n = value[\"total\"]
    low = lambda limit: 0 if n * n + 3 * n >= limit else 7
    return {\"bonus\": low(90900), \"asked\": low(187054), \"hidden\": low(275098),
            \"each\": 0 if n % 9 <= 5 else 7, \"size\": [3, 2, 3][n % 3], \"chosen\": low(360598)}",
    }) else {
        return;
    };
    let report = project.verify(0);
    let missed = faults(&report, "missed");
    for (total, limit) in [(300, 90900), (431, 187_054), (523, 275_098), (599, 360_598)] {
        let change = format!("`n * n + 3 * n ≥ {limit}` became `n * n + 3 * n > {limit}`");
        let fault = missed.iter().find(|fault| fault["change"] == *change);
        let fault = fault.unwrap_or_else(|| panic!("{change}: {report:#}"));
        assert_eq!(fault["catching"]["input"], json!({ "total": total }));
    }
    // The first case has no `value` and no `rest`, so the change of it puts simple ones there. The
    // scenarios and the drawn inputs notice it.
    assert_eq!(report["strength"][0]["leftOut"], 0, "{report:#}");
}

/// The first condition changes at -123456, which no constant tells. The second one changes only at
/// numbers outside the range.
const RANGED: &str = "def evaluate (input : SpecInput) : SpecOutput :=
  { fee := if input.delta * input.delta + 3 * input.delta ≥ 15241013568 then 0 else
      if input.delta ≤ -9000000 then 1 else 7 }";

#[test]
fn the_input_that_catches_a_fault_lies_in_the_range() {
    let feature = "`@int(delta)` `@range(delta, -8000000..-10)`

# Feature: Bonus

## Rule: The fee is at most seven

### Scenario: Small

* Given delta is -40
* Then fee is 7

### Scenario: Large

* Given delta is -700000
* Then fee is 0
";
    let Some(project) = Feature::with(&Parts {
        feature,
        model: RANGED,
        rule: "theorem rule_1_the_fee_is_at_most_seven (input : SpecInput) :
    (evaluate input).fee ≤ 7 := by
  simp only [evaluate]
  split
  · simp
  · split <;> simp",
        adapter: "n = value[\"delta\"]
    return {\"fee\": 0 if n * n + 3 * n >= 15241013568 else 7}",
    }) else {
        return;
    };
    let report = project.verify(0);
    assert_eq!(report["strength"][0]["status"], "scored", "{report:#}");
    let missed = faults(&report, "missed");
    let limit = missed
        .iter()
        .find(|fault| fault["catching"]["input"] == json!({ "delta": -123_456 }));
    assert!(limit.is_some(), "{report:#}");
    for fault in &missed {
        let delta = fault["catching"]["input"]["delta"].as_i64();
        assert!(
            delta.is_some_and(|delta| (-8_000_000..=-10).contains(&delta)),
            "{fault:#}"
        );
    }
    // Only numbers outside the range tell this one, and nobody can pass them.
    let outside = faults(&report, "undecided");
    let outside = outside.iter().filter(|fault| {
        let change = fault["change"].as_str().expect("change");
        change.starts_with("`input.delta ≤ -9000000` became `input.delta < -9000000`")
    });
    let reasons: Vec<_> = outside.map(|fault| &fault["reason"]).collect();
    assert_eq!(reasons, ["noInput"], "{report:#}");
}

/// Runs more steps than the score allows for some of the numbers that a run draws, and for none that
/// every run compares. The comparisons with 0 are no fixed limits, which would have to be reached.
const SLOW: &str = "def count : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => count n (acc + 1)

def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := if input.total > 3000 ∧ (input.total % 1000 / 60 - 11) + (11 - input.total % 1000 / 60) = 0 ∧ count 150000 0 = 0 then 0 else
      if input.total * input.total + 3 * input.total ≥ 90900 then 0 else 7 }";

#[test]
fn an_input_that_only_this_run_drew_does_not_decide_a_threshold() {
    let Some(project) = Feature::with(&Parts {
        feature: FEATURE,
        model: SLOW,
        rule: "theorem rule_1_the_bonus_is_zero_or_seven (input : SpecInput) :
    (evaluate input).bonus = 0 ∨ (evaluate input).bonus = 7 := by
  simp only [evaluate]
  split
  · simp
  · split <;> simp",
        adapter: BONUS_ADAPTER,
    }) else {
        return;
    };
    project.config("[strength]\nmin_percent = 10\n");
    let scores: Vec<Value> = ["2", "21"]
        .iter()
        .map(|seed| {
            let mut command = project.command();
            let output = command.env("BLUFFPROOF_PARITY_SEED", seed).output();
            let report = report(&output.expect("run verify"));
            assert_eq!(report["decision"], "passed", "{report:#}");
            let spec = &report["strength"][0];
            assert_eq!(spec["status"], "scored", "{spec:#}");
            json!([
                spec["decidedEveryRun"],
                spec["suites"][0]["noticedEveryRun"]
            ])
        })
        .collect();
    assert_eq!(scores[0], scores[1]);
}

#[test]
fn an_interrupted_run_leaves_no_process_behind() {
    let Some(project) = Feature::new() else {
        return;
    };
    // The brackets keep the pattern from matching the process that looks for it.
    let name = project.temporary.path().file_name().expect("name");
    let pattern = format!("{}/[b]luffproof-strength.*input.json", name.display());
    let runs = || {
        let output = Command::new("pgrep").args(["-f", &pattern]).output();
        !output.expect("run pgrep").stdout.is_empty()
    };
    let mut command = project.command();
    command.stdout(Stdio::null()).stderr(Stdio::null());
    let mut verify = command.spawn().expect("start verify");
    while !runs() {
        assert_eq!(verify.try_wait().expect("wait"), None, "no score was seen");
        thread::sleep(Duration::from_millis(5));
    }
    // A test that runs in the background ignores Ctrl-C, and so do its children.
    let interrupted = Command::new("kill")
        .args(["-TERM", &verify.id().to_string()])
        .status();
    assert!(interrupted.expect("run kill").success());
    assert!(!verify.wait().expect("wait").success());
    let since = Instant::now();
    while runs() {
        assert!(since.elapsed() < Duration::from_secs(10), "it still runs");
        thread::sleep(Duration::from_millis(50));
    }
    assert_eq!(project.stamp(), None);
}

#[test]
fn a_threshold_without_a_suite_fails() {
    let Some(project) = Feature::new() else {
        return;
    };
    let root = project.dir.path();
    fs::remove_dir_all(root.join("tests")).expect("remove the suite");
    write(&root.join(".bluffproof.toml"), "[suites]\n");
    assert_eq!(project.verify(0)["decision"], "not_checked");
    write(
        &root.join(".bluffproof.toml"),
        "[suites]\n[strength]\nmin_percent = 50\n",
    );
    let failed = project.verify(13);
    let message = below_threshold(&failed, "BP306");
    assert!(message.ends_with("no suite compared it"), "{message}");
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

mutual
def even : Nat → Nat
  | 0 => 0
  | n + 1 => odd n
def odd : Nat → Nat
  | 0 => 1
  | n + 1 => even n
end

def evaluate (input : SpecInput) : SpecOutput :=
  let value := input.value % 200
  { result := count value 0 + deep value + grow value [] + even value + 7 }
";

#[test]
fn faults_that_never_end_are_undecided_and_the_run_passes() {
    let Some(project) = Project::new(LOOPS, "def answer(v): return 3 * (v % 200) + v % 2 + 7")
    else {
        return;
    };
    // The proof cannot run a function that recurses on a measure.
    let module = project.root().join("formal/Specs/Fee.lean");
    let source = fs::read_to_string(&module).expect("model");
    let source = source
        .replace("  decide", "  simp [evaluate, count, deep, grow, even]")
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
    let hidden = |name: &str| endless.iter().any(|fault| fault["definition"] == *name);
    assert!(
        !hidden("Specs.Fee.even") && !hidden("Specs.Fee.odd"),
        "{spec:#}"
    );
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

#[test]
fn a_strength_score_is_reused_from_the_local_cache_until_inputs_or_sources_change() {
    let Some(project) = Project::new(FEE, FEE_ANSWER) else {
        return;
    };
    let cache = tempfile::tempdir().expect("cache dir");
    let run_cached = || {
        let output = bluffproof(project.root())
            .expect("toolchain")
            .env_remove("CI")
            .env("XDG_CACHE_HOME", cache.path())
            .env("BLUFFPROOF_PARITY_SEED", SEED)
            .args(["verify", "--require-suites", "--format", "json"])
            .output()
            .expect("run cached verify");
        let parsed = report(&output);
        assert!(output.status.success(), "{parsed:#}");
        assert_no_fault_is_lost(&parsed);
        parsed
    };

    project.values("weak", &[60_000]);
    let first = run_cached();
    let results_dir = cache.path().join("bluffproof/results");
    assert!(results_dir.is_dir(), "results store was created");

    let second = run_cached();
    assert_eq!(second["proofCache"]["used"], true, "{second:#}");
    assert_eq!(second["strength"], first["strength"]);

    // Changing only the suite inputs (while ProofCache still hits!) invalidates the cached score.
    let missed = faults(&first, "missed");
    let mut advised: Vec<u64> = missed
        .iter()
        .filter_map(|fault| fault["catching"]["input"]["value"].as_u64())
        .collect();
    assert!(!advised.is_empty(), "{first:#}");
    advised.push(60_000);
    project.values("weak", &advised);
    let updated_inputs = run_cached();
    assert_eq!(
        updated_inputs["proofCache"]["used"], true,
        "{updated_inputs:#}"
    );
    assert!(
        faults(&updated_inputs, "missed").is_empty(),
        "{updated_inputs:#}"
    );

    // Shifting line numbers with a comment in the Lean source invalidates and updates fault lines.
    project.values("weak", &[60_000]);
    let before_line = faults(&first, "missed")
        .iter()
        .find(|fault| fault["change"] == LIMIT_FAULT)
        .and_then(|fault| fault["line"].as_u64())
        .expect("initial fault line");
    let fee_path = project.root().join("formal/Specs/Fee.lean");
    let fee_source = fs::read_to_string(&fee_path).expect("read Fee.lean");
    write(&fee_path, &format!("-- shifted by one line\n{fee_source}"));
    let shifted = run_cached();
    let after_line = faults(&shifted, "missed")
        .iter()
        .find(|fault| fault["change"] == LIMIT_FAULT)
        .and_then(|fault| fault["line"].as_u64())
        .expect("shifted fault line");
    assert_eq!(after_line, before_line + 1, "{shifted:#}");
}

#[test]
fn collection_operations_are_mutated_and_recursive_case_base_arms_finish() {
    let feature = "# Feature: Bonus

## Rule: Collections are transformed

### Scenario: Non-empty list

* Given the input
```json
{\"items\": [1, 2, 3, 4], \"cutoff\": 2}
```
* Then the output
```json
{\"dropped\": [3, 4], \"taken\": [1, 2], \"filtered\": [3, 4], \"folded\": 49, \"summed\": 10}
```
";
    let model = "def sumTail : List Nat → Nat
  | [] => 0
  | x :: xs => (x + sumTail xs) % 1000000

def evaluate (input : SpecInput) : SpecOutput :=
  { dropped := List.drop input.cutoff input.items
    taken := List.take input.cutoff input.items
    filtered := input.items.filter (fun x => x > input.cutoff)
    folded := input.items.foldr (fun x acc => (x + 2 * acc) % 1000000) 0
    summed := sumTail input.items }";
    let rule = "theorem rule_1_collections_are_transformed (input : SpecInput) :
    (evaluate input).summed = sumTail input.items := rfl";
    let adapter = "items = value[\"items\"]
    cutoff = value[\"cutoff\"]
    folded = 0
    for x in reversed(items):
        folded = (x + 2 * folded) % 1000000
    return {
        \"dropped\": items[cutoff:],
        \"taken\": items[:cutoff],
        \"filtered\": [x for x in items if x > cutoff],
        \"folded\": folded,
        \"summed\": sum(items) % 1000000,
    }";
    let Some(project) = Feature::with(&Parts {
        feature,
        model,
        rule,
        adapter,
    }) else {
        return;
    };
    let report = project.verify(0);
    let spec = &report["strength"][0];
    assert_eq!(spec["status"], "scored", "{spec:#}");
    assert_eq!(
        spec["notCovered"],
        Value::Null,
        "all collection calls should be mutated and covered: {spec:#}"
    );
    assert!(
        spec["candidates"].as_u64().unwrap_or(0) >= 25,
        "expected collection mutations in candidates: {spec:#}"
    );
    assert!(
        spec["suites"][0]["noticed"].as_u64().unwrap_or(0) >= 25,
        "expected collection mutations to be noticed: {spec:#}"
    );
    let dnf_sum_tail = faults(&report, "undecided").into_iter().any(|fault| {
        fault["reason"] == "didNotFinish" && fault["definition"] == "Specs.Bonus.sumTail"
    });
    assert!(
        !dnf_sum_tail,
        "recursive case base-arm fault should not loop: {spec:#}"
    );
}

#[test]
fn nested_self_call_case_base_arm_does_not_loop() {
    let feature = "# Feature: Bonus

## Rule: Nested recursive calls terminate

### Scenario: Zero
* Given total is 0
* Then bonus is 0

### Scenario: Positive
* Given total is 5
* Then bonus is 0
";
    let model = "def nestedSelfCall (n : Nat) : Nat :=
  match n with
  | 0 => n
  | k + 1 => nestedSelfCall (min (nestedSelfCall (k / 2)) k)
termination_by n
decreasing_by all_goals omega

def evaluate (input : SpecInput) : SpecOutput :=
  { bonus := nestedSelfCall (input.total % 20) }";
    let rule = "theorem rule_1_nested_recursive_calls_terminate (input : SpecInput)
    (h : input.total % 20 = 0) : (evaluate input).bonus = 0 := by
  simp [evaluate, h, nestedSelfCall]";
    let adapter = "return {\"bonus\": 0}";
    let Some(project) = Feature::with(&Parts {
        feature,
        model,
        rule,
        adapter,
    }) else {
        return;
    };
    let report = project.verify(0);
    let spec = &report["strength"][0];
    assert_eq!(spec["status"], "scored", "{spec:#}");
    let dnf_case = faults(&report, "undecided").into_iter().any(|fault| {
        fault["reason"] == "didNotFinish"
            && fault["definition"] == "Specs.Bonus.nestedSelfCall"
            && fault["change"]
                .as_str()
                .is_some_and(|change| change.contains("case 1 of 2"))
    });
    assert!(
        !dnf_case,
        "nested self-recursive case base-arm fault should not loop: {spec:#}"
    );
}
