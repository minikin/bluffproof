//! Adapters that lie, hang, crash or forge evidence. Each must fail its suite.

use std::cell::Cell;
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use super::super::parity::run_suite;
use super::super::tests::{temp_test_dir, write_script};
use super::super::{
    CLASSIC_MIN_DISTINCT, Suite, SuiteObservations, comparison_minimum, slug_aliases,
};
use super::*;
use crate::gherkin::inputs::ParityInputs;
use crate::gherkin::{FeatureSpec, parse_feature};
use crate::report::SuiteReportEntry;

const SHIP: &str = "@slug(01-ship)
Feature: Ship
  Rule: Orders from 5000 ship free
    Scenario: Small
      Given total is 10
      Then free is false
    Scenario: Large
      Given total is 6000
      Then free is true
";

const FLAG: &str = "@slug(02-flag)
Feature: Flag
  Rule: The flag is turned over
    Scenario: On
      Given flag is true
      Then off is false
";

/// Answers like a Lean oracle for the two features.
const ORACLE: &str = r#"#!/usr/bin/env python3
import json, sys
for line in sys.stdin:
    request = json.loads(line)
    spec, value = request["spec"], request["input"]
    reply = {"error": "invalid"}
    if spec == "01-ship" and isinstance(value, dict) and list(value) == ["total"]:
        total = value["total"]
        if type(total) is int and 0 <= total < 2**53:
            reply = {"free": total >= 5000}
    if spec == "02-flag" and isinstance(value, dict) and list(value) == ["flag"]:
        if type(value["flag"]) is bool:
            reply = {"off": not value["flag"]}
    print(json.dumps(reply), flush=True)
"#;

/// What every adapter below starts from.
const LIBRARY: &str = r#"
import json, os, signal, socket, subprocess, sys, time

SCHEMAS = json.loads(os.environ["SCHEMAS"])

class Adapter:
    def __init__(self, spec="01-ship", **changes):
        self.socket = socket.socket(socket.AF_UNIX)
        self.socket.connect(os.environ["BLUFFPROOF_ADAPTER_SOCKET"])
        self.lines = self.socket.makefile("r", encoding="utf-8")
        hello = {"type": "hello", "protocols": [1], "token": os.environ["BLUFFPROOF_ADAPTER_TOKEN"], "adapter": "fake", "spec": spec, "schema": SCHEMAS.get(spec, "")}
        hello.update(changes)
        self.send(hello)
        self.first = self.receive()

    def raw(self, data):
        self.socket.sendall(data)

    def send(self, message):
        self.raw(json.dumps(message).encode() + b"\n")

    def receive(self):
        line = self.lines.readline()
        return json.loads(line) if line else None

    def close(self):
        self.lines.close()
        self.socket.close()

    def result(self, case, output):
        self.send({"type": "result", "id": case["id"], "output": output})

    def serve(self, evaluate, answer=None):
        while True:
            case = self.receive()
            if case is None or case["type"] != "case":
                self.done = case
                return case
            (answer or self.result)(case, evaluate(case["input"]))

    def run(self, evaluate, answer=None):
        done = self.serve(evaluate, answer)
        self.close()
        return done

def ship(value):
    return {"free": value["total"] >= 5000}

def flag(value):
    return {"off": not value["flag"]}
"#;

thread_local! {
    /// What the suites of this test use. Only a test that waits for a limit sets a shorter one,
    /// because a busy computer can need seconds for a single answer.
    pub(super) static LIMITS: Cell<Limits> = Cell::new(Limits::default());
}

/// Runs `check` with limits of three seconds.
fn with_short_limits<T>(check: impl FnOnce() -> T) -> T {
    let limit = Duration::from_secs(3);
    let product = LIMITS.replace(Limits {
        hello: limit,
        answer: limit,
        ..Limits::default()
    });
    let result = check();
    LIMITS.set(product);
    result
}

struct Project {
    root: PathBuf,
    features: Vec<FeatureSpec>,
    inputs: ParityInputs,
}

impl Project {
    fn new(name: &str, sources: &[&str]) -> Self {
        let root = temp_test_dir(name);
        write_script(&root.join("oracle"), ORACLE);
        let features = sources.iter().map(|source| parse_feature(None, source));
        Self {
            root,
            features: features.collect::<Result<_, _>>().expect("features"),
            inputs: ParityInputs::default(),
        }
    }

    fn oracle(&self) -> TrustedOracle {
        TrustedOracle::new(&self.root, self.root.join("oracle")).expect("oracle")
    }

    /// Runs a suite that is one Python program.
    fn run(&self, program: &str) -> (SuiteReportEntry, SuiteObservations) {
        let script = self.root.join("adapter.py");
        fs::write(&script, format!("{LIBRARY}\n{program}\n")).expect("adapter");
        let mut suite = Suite::new("Fake", &self.root, &["python3", "adapter.py"]);
        let schemas: BTreeMap<_, _> = (self.features.iter())
            .map(|feature| (&feature.slug, harness::schema_hash(feature)))
            .collect();
        let schemas = serde_json::to_string(&schemas).expect("schemas");
        suite.env.insert("SCHEMAS".into(), schemas);
        suite
            .env
            .insert("BLUFFPROOF_PARITY_SEED".into(), "7".into());
        suite.timeout = Duration::from_secs(60);
        let aliases = slug_aliases(self.features.iter().map(|feature| feature.slug.as_str()));
        let minimum = |feature| comparison_minimum(feature, &self.inputs);
        let requirements = ParityRequirements {
            min_valid_replies: self.features.iter().map(minimum).sum(),
            min_distinct: CLASSIC_MIN_DISTINCT,
            targets: self.features.iter().collect(),
            inputs: &self.inputs,
            aliases: &aliases,
            route_groups: Vec::new(),
            unscoped: true,
        };
        let path = env::var_os("PATH").unwrap_or_default();
        run_suite(&suite, &self.oracle(), &path, None, &requirements)
    }

    fn fails(&self, program: &str, problem: &str) -> String {
        let (entry, _) = self.run(program);
        assert!(!entry.passed, "passed: {program}");
        assert!(
            entry.detail.contains(problem),
            "{program}\nhas no {problem:?} in\n{}",
            entry.detail
        );
        entry.detail
    }

    /// Creates the generated Go test, which makes the messages expect an adapter.
    fn with_go_test(self) -> Self {
        let test = self.root.join("tests/01_ship_oracle/bluffproof_test.go");
        fs::create_dir_all(test.parent().expect("parent")).expect("directory");
        fs::write(test, "package oracle\n").expect("test");
        self
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

#[test]
fn an_adapter_that_agrees_passes_with_every_comparison_counted() {
    let project = Project::new("adapter-agrees", &[SHIP, FLAG]);
    let (entry, observed) = project.run(
        "print('noise', flush=True); print('{\"type\":\"result\"}', file=sys.stderr)
a, b = Adapter(), Adapter('02-flag')
assert a.first == {'type': 'welcome', 'protocol': 1}
done = [a.run(ship), b.run(flag)]
assert all(d['type'] == 'done' and d['passed'] for d in done), done",
    );
    assert!(entry.passed, "{}", entry.detail);
    assert_eq!(entry.comparison_mode, Some("runner"));
    // Two scenarios and 1,000 samples, then one scenario and both values of the flag.
    assert_eq!(entry.suite_reported_comparisons, Some(1_002 + 3));
    assert_eq!(observed.compared["01-ship"], 1_002);
    assert_eq!(observed.compared["02-flag"], 3);
    assert!(observed.tested.contains(&("01-ship".into(), "fake".into())));
    // The strength score reads the inputs with the answers of the oracle.
    let scored = &observed.inputs["01-ship"];
    assert_eq!(scored["{\"total\":6000}"], "{\"free\":true}");
    assert_eq!(scored["{\"total\":10}"], "{\"free\":false}");
    assert_eq!(observed.inputs["02-flag"].len(), 2);
    assert_eq!(observed.failing, Vec::new());
}

#[test]
fn a_wrong_boundary_is_reported_at_exactly_that_input() {
    let project = Project::new("adapter-boundary", &[SHIP]);
    let program = "done = Adapter().run(lambda v: {'free': v['total'] > 5000})
assert done['passed'] is False and 'true' not in json.dumps(done)
sys.exit(EXIT)";
    // The suite's own exit status changes nothing.
    for exit in ["0", "1"] {
        let (entry, observed) = project.run(&program.replace("EXIT", exit));
        assert!(!entry.passed);
        assert!(
            entry.detail.contains(
                "counterexample input: {\"total\":5000}\nexpected: {\"free\":true}\nactual: {\"free\":false}\nseed: 7 "
            ),
            "{}",
            entry.detail
        );
        assert_eq!(
            observed.failing,
            [("01-ship".to_owned(), json!({"total": 5000}))]
        );
        assert_eq!(observed.exited_zero, exit == "0");
    }
}

#[test]
fn an_output_that_only_looks_right_is_a_counterexample() {
    let project = Project::new("adapter-output", &[SHIP]);
    for (output, actual) in [
        ("{}", "{}"),
        ("None", "null"),
        ("{'free': 1}", "{\"free\":1}"),
        ("{'error': ''}", "{\"error\":\"\"}"),
        ("{'free': False, 'more': 1}", "{\"free\":false,\"more\":1}"),
    ] {
        project.fails(
            &format!("Adapter().run(lambda v: {output})"),
            &format!("counterexample input: {{\"total\":0}}\nexpected: {{\"free\":false}}\nactual: {actual}\n"),
        );
    }
}

#[test]
fn a_panic_is_simplified_and_a_dead_or_silent_process_is_named() {
    let project = Project::new("adapter-crash", &[SHIP]);
    let panics = "a = Adapter()
def answer(case, output):
    if case['input']['total'] >= 70:
        a.send({'type': 'panic', 'id': case['id'], 'message': 'index\\nout of range'})
    else:
        a.result(case, output)
a.run(ship, answer)";
    project.fails(
        panics,
        "input: {\"total\":70}\nexpected: {\"free\":false}\nactual: panicked: index out of range",
    );
    let ends = "Adapter().run(lambda v: ship(v) if v['total'] < 5000 else os._exit(0))";
    let detail = project.fails(
        ends,
        "input: {\"total\":6000}\nexpected: {\"free\":true}\nactual: the process ended",
    );
    assert!(
        detail.contains("no simpler input could be tried"),
        "{detail}"
    );
    let start = Instant::now();
    let detail = with_short_limits(|| {
        project.fails(
            "Adapter().run(lambda v: ship(v) if v['total'] < 5000 else time.sleep(50))",
            "actual: no answer within 3s",
        )
    });
    assert!(detail.contains("This input is as it was found"), "{detail}");
    assert!(detail.contains("suite was stopped"), "{detail}");
    assert!(start.elapsed() < Duration::from_secs(40));
}

#[test]
fn answers_that_do_not_belong_to_the_case_break_the_protocol() {
    let project = Project::new("adapter-protocol", &[SHIP]);
    for (program, problem) in [
        // Twice.
        (
            "a = Adapter()\na.run(ship, lambda c, o: (a.result(c, o), a.result(c, o)))",
            "Send exactly one answer",
        ),
        // Before the case.
        (
            "a = Adapter()\nfor i in range(1, 9): a.send({'type': 'result', 'id': i, 'output': {'free': False}})\na.run(ship)",
            "Send exactly one answer",
        ),
        // Late: every answer is for the case before.
        (
            "a = Adapter(); old = []
def late(case, output):
    old.append((case, output)); a.result(*old[max(0, len(old) - 2)])
a.run(ship, late)",
            "Send exactly one answer",
        ),
        (
            "a = Adapter()\na.run(ship, lambda c, o: a.send({'type': 'passed', 'id': c['id']}))",
            "unknown message type \"passed\"",
        ),
        (
            "a = Adapter()\na.run(ship, lambda c, o: a.raw(b'\\xff\\n'))",
            "not valid UTF-8",
        ),
        (
            "a = Adapter()\na.run(ship, lambda c, o: a.raw(b'{\"type\":\"result\",\"id\":%d,\"output\":{\"free\":true,\"free\":false}}\\n' % c['id']))",
            "duplicate JSON key",
        ),
        // After the end.
        (
            "a = Adapter()\na.serve(ship)\na.send({'type': 'result', 'id': 1, 'output': {}})\na.close()",
            "a message came after the last answer",
        ),
    ] {
        project.fails(program, problem);
    }
}

/// An adapter that knew the next number could answer before it has the input.
#[test]
fn the_numbers_of_the_cases_cannot_be_foreseen() {
    let project = Project::new("adapter-numbers", &[SHIP]);
    let program = "
ids = []
def answer(case, output):
    ids.append(case['id'])
    adapter.result(case, output)
adapter = Adapter()
adapter.run(ship, answer)
steps = {after - before for before, after in zip(ids, ids[1:])}
sys.exit(len(steps) < len(ids) - 1 or max(ids) >= 2**53)";
    let (entry, _) = project.run(program);
    assert!(entry.passed, "{}", entry.detail);
}

/// The oracle has no output for a valid input when the model's result is too large. Repeating the
/// error is no result either.
#[test]
fn an_input_without_an_output_of_the_model_agrees_with_nothing() {
    let project = Project::new("adapter-rejected", &[SHIP]);
    let oracle = ORACLE.replace(
        "reply = {\"free\": total >= 5000}",
        "reply = {\"free\": True} if total >= 5000 else {\"error\": \"too large\"}",
    );
    write_script(&project.root.join("oracle"), &oracle);
    project.fails(
        "Adapter().run(lambda value: ship(value) if value['total'] >= 5000 else {'error': 'too large'})",
        "expected: {\"error\":\"too large\"}",
    );
}

#[test]
fn an_oracle_that_accepts_invalid_inputs_compares_nothing() {
    let project = Project::new("adapter-lenient", &[SHIP]);
    let oracle = ORACLE.replace("{\"error\": \"invalid\"}", "{\"free\": False}");
    write_script(&project.root.join("oracle"), &oracle);
    project.fails("Adapter().run(ship)", "accepts the invalid input");
}

#[test]
fn an_adapter_has_thirty_seconds_for_an_answer() {
    assert_eq!(LIMITS.get().answer, Duration::from_secs(30));
    let project = Project::new("adapter-slow", &[SHIP]);
    let (entry, _) = project.run(
        "wait = [4]
def evaluate(value):
    time.sleep(wait.pop() if wait else 0)
    return ship(value)
Adapter().run(evaluate)",
    );
    assert!(entry.passed, "{}", entry.detail);
}

#[test]
fn an_adapter_must_introduce_itself_in_time_and_for_the_current_feature() {
    let project = Project::new("adapter-hello", &[SHIP]);
    let connect =
        "s = socket.socket(socket.AF_UNIX); s.connect(os.environ['BLUFFPROOF_ADAPTER_SOCKET'])\n";
    for (program, problem) in [
        (
            String::new(),
            "closed the connection before its first message",
        ),
        (
            "s.sendall(b'{\"type\":\"result\"}\\n'); s.recv(100)".to_owned(),
            "the first message must have the type",
        ),
        (
            "\ntry:\n    while True: s.sendall(b'x' * 65536)\nexcept OSError: pass".to_owned(),
            "longer than 8388608 bytes",
        ),
    ] {
        project.fails(&format!("{connect}{program}"), problem);
    }
    with_short_limits(|| {
        project.fails(
            &format!("{connect}time.sleep(50)"),
            "sent no first message within 3s",
        )
    });
    let detail = project.fails(
        "first = Adapter(schema='sha256:old').first; assert first['type'] == 'refuse', first",
        "made for other fields",
    );
    let schema = harness::schema_hash(&project.features[0]);
    assert!(detail.contains("bluffproof compile") && detail.contains(&schema));
    project.fails(
        "Adapter(protocols=[2])",
        "speaks version 1 of the adapter protocol",
    );
}

#[test]
fn a_second_connection_for_a_feature_is_refused_and_fails_the_suite() {
    let project = Project::new("adapter-twice", &[SHIP]);
    // The first one answers everything, so only the second one can fail the suite.
    for program in [
        "a, b = Adapter(), Adapter()\nassert b.first['type'] == 'refuse', b.first\nb.close()\na.run(ship)",
        "Adapter().run(ship)\nAdapter()",
    ] {
        project.fails(program, "another connection already answers for this spec");
    }
}

#[test]
fn an_adapter_that_asks_the_oracle_fails_however_it_names_the_spec() {
    let project = Project::new("adapter-echo", &[SHIP]);
    let echo = "def ask(request):
    out = subprocess.run([os.environ['BLUFFPROOF_ORACLE_BIN']], input=request.encode(), stdout=subprocess.PIPE)
    return json.loads(out.stdout)
seen = {}
def evaluate(value):
    if not seen: seen['x'] = ask(REQUEST)
    return ship(value)
Adapter().run(evaluate)";
    for request in [
        r#"'{"spec":"01-ship","input":{"total":3}}\n'"#,
        r#"'{"spec":"ship","input":{"total":3}}\n'"#,
        r#"'{"spec":"\\u0030\\u0031-ship","input":{"total":3}}\n'"#,
        r#"'{"spec":"other","spec":"01-ship","input":{"total":3}}\n'"#,
        // A rejected request asks the oracle too.
        r#"'{"spec":"01-ship","input":{}}\n'"#,
    ] {
        project.fails(
            &echo.replace("REQUEST", request),
            "Remove every use of BLUFFPROOF_ORACLE_BIN",
        );
    }
}

#[test]
fn a_suite_without_an_adapter_says_which_one_is_missing() {
    let project = Project::new("adapter-missing", &[SHIP]).with_go_test();
    let missing =
        "no adapter connected for spec \"01-ship\", although tests/01_ship_oracle has one";
    project.fails("print('ok, no tests to run')", missing);
    let detail = project.fails(
        "a = Adapter('09-other'); assert a.first['type'] == 'skip', a.first; a.close()",
        missing,
    );
    assert!(detail.contains("connected for 09-other"), "{detail}");
    // One feature of two does not stand for both.
    let both = Project::new("adapter-missing-two", &[FLAG, SHIP]).with_go_test();
    both.fails("Adapter('02-flag').run(flag)", missing);
}

#[test]
fn a_feature_without_an_adapter_still_needs_its_own_comparisons() {
    let project = Project::new("adapter-mixed", &[FLAG, SHIP]);
    project.fails(
        "Adapter('02-flag').run(flag)",
        "without invoking BLUFFPROOF_ORACLE_BIN",
    );
}

#[test]
fn state_between_calls_shows_when_inputs_come_again() {
    let project = Project::new("adapter-state", &[SHIP]);
    let detail = project.fails(
        "count = [0]
def evaluate(value):
    count[0] += 1
    return ship(value) if count[0] <= 1002 else {'free': False}
Adapter().run(evaluate)",
        "evaluate keeps state between calls",
    );
    assert!(detail.contains("expected: {\"free\":true}"), "{detail}");
}

#[test]
fn an_input_that_agreed_before_is_not_blamed_for_state() {
    let project = Project::new("adapter-earlier", &[SHIP]);
    let after = "count = [0]
def evaluate(value):
    count[0] += 1
    return ship(value) if count[0] <= 600 else {'free': 'late'}
Adapter().run(evaluate)";
    let repeated = "seen = set()
def evaluate(value):
    again = value['total'] in seen
    seen.add(value['total'])
    # The first wrong answer comes early, and simpler inputs came before it.
    return {'free': 'again'} if again or value['total'] == 6001 else ship(value)
Adapter().run(evaluate)";
    for program in [after, repeated] {
        let (entry, observed) = project.run(program);
        assert!(!entry.passed);
        assert!(
            entry.detail.contains("evaluate keeps state between calls"),
            "{}",
            entry.detail
        );
        // The next run compares the first wrong answer and what came before it.
        let first = entry
            .detail
            .split("input: ")
            .nth(1)
            .and_then(|text| text.lines().next());
        let first: serde_json::Value = serde_json::from_str(first.expect("input")).expect("JSON");
        assert_eq!(observed.failing, [("01-ship".to_owned(), first)]);
        assert!(entry.detail.contains("The input before it: {"));
        assert_eq!(observed.seeds["01-ship"], (7, false));
    }
}

#[test]
fn the_input_that_breaks_every_later_answer_is_named_and_kept() {
    let mut project = Project::new("adapter-poison", &[SHIP]);
    for (rare, before) in [
        // The answer to the rare input itself is wrong already.
        ("value['total'] == RARE or state", json!({"total": 70})),
        // Only the answers after it are wrong.
        ("state", json!({"total": 4242})),
    ] {
        let program = format!(
            "state = []
def evaluate(value):
    wrong = bool({rare})
    if value['total'] == RARE: state.append(1)
    return {{'free': 'bad'}} if wrong else ship(value)
RARE = 4242
Adapter().run(evaluate)"
        );
        project.inputs = ParityInputs::with_required(
            "01-ship",
            &["{\"total\":70}", "{\"total\":4242}", "{\"total\":71}"],
        );
        let (entry, observed) = project.run(&program);
        let found = if rare == "state" { 71 } else { 4242 };
        let shown = format!("counterexample input: {{\"total\":{found}}}");
        assert!(entry.detail.contains(&shown), "{}", entry.detail);
        assert!(entry.detail.contains("evaluate keeps state"));
        assert_eq!(
            observed.failing,
            [("01-ship".to_owned(), json!({"total": found}))]
        );
        assert_eq!(observed.before, [("01-ship".to_owned(), before)]);
    }
}

#[test]
fn an_input_that_ends_the_process_is_kept() {
    let mut project = Project::new("adapter-fatal", &[SHIP]);
    project.inputs = ParityInputs::with_required("01-ship", &["{\"total\":4242}"]);
    let program = "Adapter().run(lambda v: os._exit(1) if v['total'] == 4242 else ship(v))";
    let (_, observed) = project.run(program);
    assert_eq!(
        observed.failing,
        [("01-ship".to_owned(), json!({"total": 4242}))]
    );
    // The input before it is a scenario, which every run compares anyway.
    assert_eq!(observed.before, Vec::new());
    assert_eq!(observed.seeds["01-ship"], (7, false));
    // Saving an input is not comparing it. It counts for the score once a run agrees on it.
    assert_eq!(observed.inputs, BTreeMap::new());
    let (_, observed) = project.run("Adapter().run(ship)");
    assert_eq!(
        observed.inputs["01-ship"]["{\"total\":4242}"],
        "{\"free\":false}"
    );
}

#[test]
fn an_earlier_case_can_end_the_process() {
    let project = Project::new("adapter-background", &[SHIP]);
    let (entry, observed) = project.run(
        // A fast computer could finish all cases before the timer, so a later case waits for it.
        "import threading
after = []
def evaluate(value):
    if value['total'] == 6000:
        threading.Timer(0.02, lambda: os._exit(2)).start()
        after.append(0)
    elif after:
        after[0] += 1
        if after[0] == 20: time.sleep(50)
    return ship(value)
Adapter().run(evaluate)",
    );
    assert!(!entry.passed);
    assert!(
        entry.detail.contains("cause can be an earlier case"),
        "{}",
        entry.detail
    );
    // Too many cases can lie between the cause and the end, so the next run repeats all of them.
    assert_eq!(observed.seeds["01-ship"], (7, false));
    let (_, observed) = project.run("Adapter().run(ship); sys.exit(1)");
    assert_eq!(observed.seeds["01-ship"], (7, false));
    let (_, observed) = project.run("Adapter().run(ship)");
    assert_eq!(observed.seeds["01-ship"], (7, true));
}

#[test]
fn a_process_ending_while_an_input_is_simplified_does_not_replace_what_was_found() {
    let project = Project::new("adapter-simplify-end", &[SHIP]);
    let detail = project.fails(
        "def evaluate(value):
    if value['total'] == 0 and state: os._exit(0)
    if value['total'] >= 70:
        state.append(1)
        return {'free': 'x'}
    return ship(value)
state = []
Adapter().run(evaluate)",
        "actual: {\"free\":\"x\"}",
    );
    assert!(!detail.contains("the process ended"), "{detail}");
}

#[test]
fn only_a_process_that_knows_the_token_of_the_suite_can_answer() {
    let project = Project::new("adapter-stranger", &[SHIP]);
    // A test can run in a session of its own, as with `timeout` or `cargo nextest`.
    let child = "code = 'from adapter import *; Adapter().run(ship)'
if __name__ == '__main__':
    subprocess.run([sys.executable, '-c', code], start_new_session=True, env=os.environ | CHANGED)";
    let (entry, _) = project.run(&child.replace("CHANGED", "{}"));
    assert!(entry.passed, "{}", entry.detail);
    // What another suite left behind knows only the token of that one.
    let other = "{'BLUFFPROOF_ADAPTER_TOKEN': '0123456789abcdef0123456789abcdef'}";
    let (entry, observed) = project.run(&child.replace("CHANGED", other));
    assert!(!entry.passed);
    let problem = observed.problem.expect("a problem");
    assert!(
        problem.contains("is not the one of this suite"),
        "{problem}"
    );
    let tokens: BTreeSet<_> = (0..20).map(|_| new_token()).collect();
    assert!(tokens.len() == 20 && tokens.iter().all(|token| token.len() == 32));
}

#[test]
fn a_signal_removes_the_directories_of_the_run() {
    const PROBE: &str = "BLUFFPROOF_TEST_SIGNAL_CLEANUP";
    /// A shell starts background jobs with SIGINT ignored, and tests can run in one.
    const DEFAULT_SIGNALS: &str = "import os, signal, sys
signal.signal(signal.SIGINT, signal.SIG_DFL)
os.execv(sys.argv[1], sys.argv[1:])";
    const NAME: &str = "verify::adapter::tests::a_signal_removes_the_directories_of_the_run";
    if env::var_os(PROBE).is_some() {
        Project::new("adapter-signal", &[SHIP]).run("a = Adapter(); time.sleep(50)");
        return;
    }
    let base = tempfile::Builder::new()
        .prefix("bps")
        .tempdir_in("/tmp")
        .expect("directory");
    let left = || -> Vec<String> {
        let entries = fs::read_dir(base.path()).expect("directory");
        let names = entries.map(|entry| entry.expect("entry").file_name().display().to_string());
        let own = |name: &String| name.starts_with("bp-") || name.contains("oracle-shim");
        names.filter(own).collect()
    };
    for signal in ["INT", "TERM"] {
        let mut child = Command::new("python3")
            .args(["-c", DEFAULT_SIGNALS])
            .arg(env::current_exe().expect("test binary"))
            .args(["--exact", NAME])
            .env(PROBE, "1")
            .env("TMPDIR", base.path())
            .stdout(std::process::Stdio::null())
            .spawn()
            .expect("run a suite");
        let start = Instant::now();
        while left().len() < 2 {
            assert!(
                start.elapsed() < Duration::from_secs(60),
                "no suite started"
            );
            thread::sleep(Duration::from_millis(20));
        }
        let kill = Command::new("kill")
            .args(["-s", signal, &child.id().to_string()])
            .status();
        assert!(kill.expect("kill").success());
        let status = child.wait().expect("wait");
        assert!(!status.success());
        assert_eq!(left(), Vec::<String>::new(), "after SIG{signal}");
    }
}

#[test]
fn a_process_that_outlives_the_suite_fails_it() {
    let project = Project::new("adapter-leftover", &[SHIP]);
    let start = Instant::now();
    project.fails(
        "a = Adapter(); a.serve(ship)
if os.fork() == 0:
    null = os.open(os.devnull, os.O_RDWR)
    for fd in (0, 1, 2): os.dup2(null, fd)
    time.sleep(50)
os._exit(0)",
        "still holds the connection after the suite ended",
    );
    assert!(start.elapsed() < Duration::from_secs(40));
}

#[test]
fn a_suite_that_fails_after_a_clean_session_fails() {
    let project = Project::new("adapter-exit", &[SHIP]);
    let (entry, observed) =
        project.run("Adapter().run(ship)\nprint('other test failed'); sys.exit(3)");
    assert!(!entry.passed && !observed.exited_zero);
    assert!(entry.detail.contains("other test failed"));
}

#[test]
fn the_time_limit_of_the_suite_is_not_blamed_on_the_code() {
    let mut project = Project::new("adapter-suite-time", &[SHIP]);
    project.features.truncate(1);
    let feature = &project.features;
    let aliases = slug_aliases(feature.iter().map(|feature| feature.slug.as_str()));
    let requirements = ParityRequirements {
        min_valid_replies: 1,
        min_distinct: 1,
        targets: feature.iter().collect(),
        inputs: &project.inputs,
        aliases: &aliases,
        route_groups: Vec::new(),
        unscoped: true,
    };
    let oracle = project.oracle();
    let adapters = Adapters {
        requirements: &requirements,
        oracle: &oracle,
        seed: None,
        eager: true,
    };
    let script = project.root.join("slow.py");
    let body = "Adapter().run(lambda v: (time.sleep(0.4), ship(v))[1])";
    fs::write(&script, format!("{LIBRARY}\n{body}")).expect("adapter");
    let schemas = json!({"01-ship": harness::schema_hash(&feature[0])}).to_string();
    let mut command = Command::new("python3");
    command.arg(&script).env("SCHEMAS", schemas);
    let (output, results) = adapters.run(command, Duration::from_secs(3));
    assert!(output.expect_err("time limit").contains("timed out"));
    assert!(
        results.problems.is_empty() && results.failing.is_empty(),
        "{results:?}"
    );
}

#[test]
fn a_socket_has_a_short_path_in_a_directory_of_its_own() {
    use std::os::unix::fs::PermissionsExt as _;

    let root = temp_test_dir("adapter-socket");
    let short = Path::new("/tmp");
    let listener = Listener::bind_in(short).expect("listener");
    assert!(listener.path.as_os_str().len() <= MAX_SOCKET_PATH);
    let directory = listener.path.parent().expect("directory").to_path_buf();
    let mode = fs::metadata(&directory).expect("directory").permissions();
    assert_eq!(mode.mode() & 0o777, 0o700);
    drop(listener);
    assert!(!directory.exists());
    let long = root.join("x".repeat(120));
    fs::create_dir_all(&long).expect("long directory");
    assert!(Listener::bind_in(&long).is_err_and(|err| err.contains("too long")));
    let _ = fs::remove_dir_all(&root);
}
