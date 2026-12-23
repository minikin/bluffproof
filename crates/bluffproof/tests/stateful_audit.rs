//! The proofs of a `@stateful` feature: rules proved for every state that commands reach pass, and
//! every way to claim that without proving it fails.

mod lean_support;

use std::fs;
use std::path::Path;
use std::process::Command;

use lean_support::{bluffproof, report, write};
use serde_json::Value;

const FEATURE: &str = include_str!("fixtures/stateful/lease.feature");
const MODEL: &str = include_str!("fixtures/stateful/model.lean");
const RULES: &str = include_str!("fixtures/stateful/rules.lean");
/// Each of these says something about the commands.
const HONEST: &str = include_str!("fixtures/stateful/honest.lean");
/// None of these does. `--!` on the first line of a theorem starts the message it must get.
const HOLLOW: &str = include_str!("fixtures/stateful/hollow.lean");

struct Project(tempfile::TempDir);

impl Project {
    fn new() -> Self {
        let project = Self(tempfile::tempdir().expect("project"));
        write(&project.root().join("specs/02-lease.feature"), FEATURE);
        write(
            &project.root().join("go.mod"),
            "module example.com/lease\n\ngo 1.21\n",
        );
        project.compile();
        project
    }

    fn root(&self) -> &Path {
        self.0.path()
    }

    fn compile(&self) {
        let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
            .current_dir(self.root())
            .args(["compile", "--no-agents"])
            .output()
            .expect("run compile");
        assert!(output.status.success(), "{output:?}");
    }

    /// Puts `model` and `theorems` into the module, and lists the theorems for the audit.
    fn fill(&self, model: &str, theorems: &str) -> String {
        let path = self.root().join("formal/Specs/Lease.lean");
        let source = fs::read_to_string(&path).expect("module");
        let types_end = "-- END GENERATED TYPES\n";
        let examples_end = "-- END GENERATED EXAMPLES\n";
        let types = source.split_once(types_end).expect("types").0;
        let start = source.find("-- BEGIN GENERATED WIRE").expect("wire");
        let end = source.find(examples_end).expect("examples");
        let source = format!(
            "{types}{types_end}\n{model}\n{}{examples_end}\n{theorems}\nend Specs.Lease\n",
            &source[start..end]
        );
        write(&path, &source);
        self.compile();
        fs::read_to_string(&path).expect("module")
    }

    fn verify(&self) -> Option<(Value, String)> {
        let output = bluffproof(self.root())?
            .args(["verify", "--proof-only", "--format", "json"])
            .output()
            .expect("run verify");
        let log = self.root().join("formal/.lake/bluffproof/last-failure.log");
        let log = fs::read_to_string(log).unwrap_or_default();
        Some((report(&output), log))
    }
}

#[test]
fn rules_about_every_reachable_state_pass() {
    let project = Project::new();
    project.fill(MODEL, &format!("{RULES}\n{HONEST}"));
    let Some((report, log)) = project.verify() else {
        return;
    };
    assert_eq!(report["decision"], "not_checked", "{report:#}\n{log}");
}

#[test]
fn theorems_that_say_nothing_about_a_command_are_refused() {
    let project = Project::new();
    project.fill(MODEL, &format!("{RULES}\n{HOLLOW}"));
    let Some((report, log)) = project.verify() else {
        return;
    };
    let messages = |name: &str| {
        let start = format!("VACUOUS_THM:Specs.Lease.{name}:");
        let own = |line| Some(str::split_once(line, start.as_str())?.1);
        log.lines().filter_map(own).collect::<Vec<_>>()
    };
    let mut problems = Vec::new();
    for line in HOLLOW.lines() {
        let Some((name, _)) = (line.strip_prefix("theorem ")).and_then(|rest| rest.split_once(' '))
        else {
            continue;
        };
        let (_, expected) = line.split_once("--! ").expect("the message of a theorem");
        let found = messages(name);
        if !found.iter().any(|message| message.contains(expected)) {
            problems.push(format!("{name}: expected {expected}, got {found:?}"));
        }
    }
    assert_eq!(problems, Vec::<String>::new(), "{log}");
    assert_eq!(report["decision"], "failed", "{report:#}");
}

/// Each of these compiles, or fails to, but none may count as proved.
#[test]
fn a_model_that_changes_what_the_rules_mean_is_refused() {
    let project = Project::new();
    let source = project.fill(MODEL, RULES);
    let path = project.root().join("formal/Specs/Lease.lean");
    let cases = [
        // A state that no command sequence reaches, or that all do, by a definition of one's own.
        (
            "another Reachable",
            "def init (_setup",
            "inductive Reachable (setup : Setup) : State → Prop\n\ndef init (_setup",
        ),
        // The generated runner is replaced by one that forgets the state.
        (
            "another runner",
            "{ result := next.2, state := observe setup next.1 } :: runFrom setup next.1 rest",
            "{ result := next.2, state := observe setup next.1 } :: runFrom setup state rest",
        ),
        // The handler has the right shape for `step`, but takes a default.
        (
            "another handler",
            "def onRelease (_setup : Setup) (state : State) (args : ReleaseArgs) : State × ReleaseResult",
            "def onRelease (_setup : Setup) (state : State) (args : ReleaseArgs) (_ : Unit := ()) : State × ReleaseResult",
        ),
        // The decoder reads another command than the one on the wire.
        (
            "another decoder",
            "| \"release\" => return .release (← json.getObjValAs? ReleaseArgs \"args\")",
            "| \"release\" => return .release { client := \"\" }",
        ),
        (
            "a gap in a proof",
            "  split at granted <;> simp_all [blocked]",
            "  sorry",
        ),
    ];
    for (name, from, to) in cases {
        assert_eq!(source.matches(from).count(), 1, "{name}: {from}");
        write(&path, &source.replace(from, to));
        let Some((report, log)) = project.verify() else {
            return;
        };
        assert_eq!(report["decision"], "failed", "{name}: {report:#}\n{log}");
        eprintln!("{name}: {}", report["diagnostics"][0]);
    }
}
