//! The proofs of a `@stateful` feature: rules proved for every state that commands reach pass, and
//! every way to claim that without proving it fails.

mod lean_support;

use std::fmt::Write as _;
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
        self.fill_module("Lease", model, theorems)
    }

    fn fill_module(&self, module: &str, model: &str, theorems: &str) -> String {
        let path = self.root().join(format!("formal/Specs/{module}.lean"));
        let source = fs::read_to_string(&path).expect("module");
        let types_end = "-- END GENERATED TYPES\n";
        let examples_end = "-- END GENERATED EXAMPLES\n";
        let types = source.split_once(types_end).expect("types").0;
        let start = source.find("-- BEGIN GENERATED WIRE").expect("wire");
        let end = source.find(examples_end).expect("examples");
        let source = format!(
            "{types}{types_end}\n{model}\n{}{examples_end}\n{theorems}\nend Specs.{module}\n",
            &source[start..end]
        );
        write(&path, &source);
        self.compile();
        fs::read_to_string(&path).expect("module")
    }

    fn verify(&self) -> Option<(Value, String)> {
        self.verify_with(&[])
    }

    /// Runs the checks without a cache of earlier proofs, unless `cache` sets one up.
    fn verify_with(&self, cache: &[(&str, &Path)]) -> Option<(Value, String)> {
        let output = bluffproof(self.root())?
            .args(["verify", "--proof-only", "--format", "json"])
            .envs(cache.iter().copied())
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
    let attempts = include_str!("fixtures/stateful/attempts.feature");
    write(&project.root().join("specs/05-attempts.feature"), attempts);
    project.compile();
    project.fill(MODEL, &format!("{RULES}\n{HONEST}"));
    project.fill_module(
        "Attempts",
        include_str!("fixtures/stateful/attempts-model.lean"),
        include_str!("fixtures/stateful/attempts-rules.lean"),
    );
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

/// The kernel results of modules that did not change are kept. What the theorems say about the
/// commands is checked in every run that does not find the same files proved before.
#[test]
fn kept_proof_results_do_not_excuse_a_theorem_about_nothing() {
    let project = Project::new();
    let caches = tempfile::tempdir().expect("cache");
    let cache = [("CI", Path::new("")), ("XDG_CACHE_HOME", caches.path())];
    project.fill(MODEL, RULES);
    let Some((report, log)) = project.verify_with(&cache) else {
        return;
    };
    assert_eq!(report["decision"], "not_checked", "{report:#}\n{log}");
    let (report, _) = project.verify_with(&cache).expect("toolchain");
    assert_eq!(report["proofCache"]["used"], true, "{report:#}");

    // No implementation shows the state that this one is about.
    let hollow = "theorem hidden (setup : Setup) (state : State) (args : ReleaseArgs) (h : state.holder = none) :
    (onRelease setup state args).1.holder = none := by simp [onRelease, h]";
    project.fill(MODEL, &format!("{RULES}\n{hollow}\n"));
    // The second run finds the kernel results of the first one.
    let results: Vec<_> = (0..2)
        .map(|_| {
            let (report, log) = project.verify_with(&cache).expect("toolchain");
            assert_eq!(report["decision"], "failed", "{report:#}");
            assert_ne!(report["proofCache"]["used"], true, "{report:#}");
            assert!(log.contains("VACUOUS_THM:Specs.Lease.hidden:"), "{log}");
            log
        })
        .collect();
    let (_, without) = project.verify().expect("toolchain");
    assert_eq!(results, [without.clone(), without]);

    project.fill(MODEL, RULES);
    let (report, log) = project.verify_with(&cache).expect("toolchain");
    assert_eq!(report["decision"], "not_checked", "{report:#}\n{log}");
}

/// `prove` compares the sequences, finds one on which a rule is false, and writes no proof for a rule
/// that `verify` would refuse.
#[test]
fn prove_knows_what_a_sequence_is() {
    let project = Project::new();
    let feature = FEATURE.replacen("@stateful", "@stateful @range(now, 0..100)", 1);
    write(&project.root().join("specs/02-lease.feature"), &feature);
    let without_proof = |name: &str| {
        let start = RULES.find(&format!("theorem {name}")).expect("rule");
        let end = start + RULES[start..].find(":= by").expect("proof");
        format!("{}:= by\n  sorry\n", &RULES[start..end])
    };
    let one = without_proof("rule_1_a_held_lease_blocks_other_clients");
    let two = without_proof("rule_2_only_the_holder_releases_the_lease");
    let others = "theorem hidden (setup : Setup) (state : State) (args : ReleaseArgs) (h : state.holder = none) :
    (onRelease setup state args).1.holder = none := by
  sorry

theorem two_steps (input : SpecInput) : (evaluate input).steps.length ≤ 2 := by
  sorry

theorem always (setup : Setup) (state : State) (_h : Reachable setup state) (args : AcquireArgs) :
    (onAcquire setup state args).2.granted = true := by
  sorry

theorem held (setup : Setup) (first : AcquireArgs) (rest : List Command) :
    ((evaluate { setup, commands := .acquire first :: rest }).steps.all fun step => step.state.held) = true := by
  sorry

theorem late (setup : Setup) (first second : AcquireArgs) (rest : List Command) (later : first.now + 30 ≤ second.now) :
    ((evaluate { setup, commands := .acquire first :: .acquire second :: rest }).steps[1]?).map (·.result) =
      some (.acquire { granted := true }) := by
  sorry

theorem reached (setup : Setup) (state : State) (_h : Reachable setup state) (args : ReleaseArgs) :
    (state.holder.map (·.2)).getD 0 < 1000 ∨ (onRelease setup state args).2.released = true := by
  sorry
";
    let before = project.fill(MODEL, &format!("{one}\n{two}\n{others}"));
    let prove = || {
        let output = bluffproof(project.root())?
            .args(["prove", "--format", "json"])
            .output()
            .expect("run prove");
        Some(report(&output))
    };
    let Some(report) = prove() else {
        return;
    };
    let spec = &report["specs"][0];
    assert_eq!(spec["scenariosCompared"], 2, "{report:#}");
    assert_eq!(spec["mismatches"], serde_json::json!([]), "{report:#}");
    assert_eq!(spec["problems"], serde_json::json!([]), "{report:#}");
    let rule = |name: &str| {
        let mut rules = spec["rules"].as_array().expect("rules").iter();
        let is_it = |rule: &&Value| {
            rule["theorem"]
                .as_str()
                .is_some_and(|it| it.ends_with(name))
        };
        rules.find(is_it).expect("a rule")
    };
    // The state inside is not what a command shows.
    let hidden = rule("hidden");
    assert_eq!(hidden["status"], "empty", "{hidden:#}");
    let wrong = rule("two_steps");
    assert_eq!(wrong["status"], "false", "{wrong:#}");
    let input = &wrong["counterexample"]["input"];
    let commands = input["commands"].as_array().expect("commands");
    assert_eq!(commands.len(), 3, "{wrong:#}");
    for command in commands {
        assert!(command["args"]["now"].as_u64().is_none_or(|now| now <= 100));
    }
    let steps = &wrong["counterexample"]["model"]["steps"];
    assert_eq!(steps.as_array().map(Vec::len), Some(3), "{wrong:#}");
    let first = rule("rule_1_a_held_lease_blocks_other_clients");
    assert_eq!(first["status"], "written", "{first:#}");
    // A state is what some commands lead to. The values give those commands.
    let always = rule("always");
    assert_eq!(always["status"], "false", "{always:#}");
    let values = always["counterexample"]["values"]
        .as_array()
        .expect("values");
    assert_eq!(values[1][0]["name"], "acquire", "{always:#}");
    for name in ["held", "late"] {
        let found = rule(name);
        assert_eq!(found["status"], "false", "{found:#}");
    }
    // Only a state that no command leads to breaks this one, so nothing is found.
    let reached = rule("reached");
    assert_eq!(reached["status"], "unproved", "{reached:#}");
    let search = reached["search"].as_str().expect("search");
    assert!(search.starts_with("No counterexample among"), "{search}");

    let path = project.root().join("formal/Specs/Lease.lean");
    let after = fs::read_to_string(path).expect("module");
    assert!(after.contains(others), "{after}");
    let types = |text: &str| {
        text.split_once("END GENERATED EXAMPLES")
            .map(|it| it.0.to_owned())
    };
    assert_eq!(types(&after), types(&before));

    // `verify` accepts what it wrote.
    let own = after.find("theorem rule_1").expect("rule");
    let end = after.find("theorem hidden").expect("the others");
    let rules =
        after[own..end].replace(&two, &RULES[RULES.find("theorem rule_2").expect("rule")..]);
    project.fill(MODEL, &rules);
    let (report, log) = project.verify().expect("toolchain");
    assert_eq!(report["decision"], "not_checked", "{report:#}\n{log}");
}

/// Lean derives other code to compare the values of a type with ten constructors or more.
#[test]
fn sixteen_commands_and_a_state_that_is_a_number_are_proved() {
    let project = Project::new();
    let mut commands = String::new();
    let mut handlers = String::new();
    for index in 0..16 {
        let sum = index * (index + 1) / 2;
        let _ = writeln!(
            commands,
            "      When add{index}: x is {index}\n      Then sum is {sum}"
        );
        let _ = writeln!(
            handlers,
            "def onAdd{index} (state : State) (args : Add{index}Args) : State × Add{index}Result :=\n  (state + args.x, {{ sum := state + args.x }})"
        );
    }
    let many = format!(
        "@slug(03-many)\n@stateful\nFeature: Many\n\n  Rule: Each command adds\n\n    Scenario: All\n{commands}"
    );
    let count = "@slug(04-count)\n@stateful\nFeature: Count\n\n  Rule: It stays full\n\n    Scenario: One\n      Given limit is 1\n      When hit\n      Then ok is true\n      When hit\n      Then ok is false\n";
    write(&project.root().join("specs/03-many.feature"), &many);
    write(&project.root().join("specs/04-count.feature"), count);
    project.compile();
    project.fill(MODEL, RULES);
    let state = "abbrev State := Nat\n\ndef init : State := 0\n\n";
    let rule = "theorem rule_1_each_command_adds (state : State) (_h : Reachable state) (args : Add3Args) :\n    (onAdd3 state args).2.sum = state + args.x := rfl\n";
    project.fill_module("Many", &format!("{state}{handlers}"), rule);
    let model = "def State := Nat
  deriving Repr, DecidableEq

def init (_setup : Setup) : State := (0 : Nat)

def onHit (setup : Setup) (state : State) : State × HitResult :=
  if Nat.blt state setup.limit then (Nat.succ state, { ok := true }) else (state, { ok := false })
";
    let rule =
        "theorem rule_1_it_stays_full (setup : Setup) (state : State) (_h : Reachable setup state)
    (full : (onHit setup state).2.ok = false) :
    (onHit setup (onHit setup state).1).2.ok = false := by
  have same : (onHit setup state).1 = state := by unfold onHit at full ⊢; split at full <;> simp_all
  rw [same]; exact full
";
    project.fill_module("Count", model, rule);
    let Some((report, log)) = project.verify() else {
        return;
    };
    assert_eq!(report["decision"], "not_checked", "{report:#}\n{log}");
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
