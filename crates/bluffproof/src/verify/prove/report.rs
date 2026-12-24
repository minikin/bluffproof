//! What `prove` tells people and programs.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::Path;

use serde::Serialize;
use serde_json::{Value, json};

use super::program::{Found, Help, Phase, Record, Standing, Theorem};
use super::progress::Progress;
use super::write::is_new;
use super::{Done, Target};
use crate::diagnostics::{self, Code, Diagnostic, Failure, SCHEMA_VERSION};
use crate::report::VerifyReport;

const NOT_VERIFIED: &str =
    "This is not a verification. Finish with `bluffproof verify --require-suites`.";
const NOT_EVIDENCE: &str = "That is not evidence that the rule holds.";
/// The longest text of Lean that a line shows, in bytes.
const MAX_TEXT: usize = 400;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
enum Status {
    /// The file holds a proof.
    Proved,
    /// `prove` wrote one.
    Written,
    /// `prove` found one and did not write it.
    Found,
    False,
    Unproved,
    /// The theorem says nothing yet.
    Unstated,
    /// It holds, but `verify` refuses it because it says nothing about the model.
    Empty,
    /// Lean stopped before it came to this theorem.
    NotExamined,
}

impl Status {
    fn word(self) -> &'static str {
        match self {
            Self::Proved | Self::Written => "proved",
            Self::Found => "provable",
            Self::False => "FALSE",
            Self::Unproved => "unproved",
            Self::Unstated => "unstated",
            Self::Empty => "empty",
            Self::NotExamined => "skipped",
        }
    }
}

/// An input on which a rule is false.
#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct Counterexample {
    /// The values of the variables of the theorem.
    values: Vec<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    input: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    model: Option<Value>,
    /// The part of the conclusion that is false, and the values of its two sides.
    #[serde(skip_serializing_if = "Option::is_none")]
    part: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    left: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    right: Option<String>,
    /// `kernel` when Lean proved that the statement is false for these values, otherwise
    /// `evaluation`.
    confirmed_by: &'static str,
    /// Whether a value is the commands that lead to a state.
    #[serde(skip)]
    reached: bool,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct Rule {
    theorem: String,
    /// The title of the rule in the feature.
    #[serde(rename = "rule", skip_serializing_if = "Option::is_none")]
    title: Option<String>,
    line: usize,
    status: Status,
    /// The proof that `prove` found. When the status is `unproved`, it would take the place of
    /// one that does not hold.
    #[serde(skip_serializing_if = "Option::is_none")]
    proof: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    counterexample: Option<Counterexample>,
    /// Why the rule has no proof.
    #[serde(skip_serializing_if = "Option::is_none")]
    reason: Option<String>,
    /// Whether an input that was tried meets the conditions of the rule.
    #[serde(skip_serializing_if = "Option::is_none")]
    conditions_met: Option<bool>,
    /// What the search for a counterexample covered.
    #[serde(skip_serializing_if = "Option::is_none")]
    search: Option<String>,
}

#[derive(Debug, Serialize)]
struct Mismatch {
    scenario: String,
    input: Value,
    expected: Value,
    actual: Value,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct Spec {
    module: String,
    file: String,
    /// How many scenarios the feature has, and how many the model was compared with.
    scenarios: usize,
    scenarios_compared: usize,
    mismatches: Vec<Mismatch>,
    rules: Vec<Rule>,
    /// What keeps Lean from reading the file to its end, or an example that does not build.
    problems: Vec<String>,
    /// What `verify` asks for besides the proofs.
    missing: Vec<String>,
    /// Whether the model is still the one `compile` wrote.
    placeholder_model: bool,
    #[serde(skip)]
    machine: bool,
}

impl Spec {
    /// What a person writes as the model.
    fn model(&self) -> &'static str {
        if self.machine {
            "the functions of the commands"
        } else {
            "`evaluate`"
        }
    }
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct Report {
    schema_version: u32,
    command: &'static str,
    /// Always false, for a reader that looks for a verdict.
    verification: bool,
    result: &'static str,
    written: Vec<String>,
    specs: Vec<Spec>,
    /// What the proof stages of `verify` said about the files as they are now.
    proof_stages: ProofStages,
    diagnostics: Vec<Diagnostic>,
    next_action: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
enum ProofStages {
    /// Something else is to do first.
    NotRun,
    Passed,
    Failed,
}

fn clip(text: &str) -> String {
    let line = text.split_whitespace().collect::<Vec<_>>().join(" ");
    if line.len() <= MAX_TEXT {
        return line;
    }
    let end = (0..=MAX_TEXT).rev().find(|&at| line.is_char_boundary(at));
    format!("{} ...", &line[..end.unwrap_or(0)])
}

/// Why a theorem has no proof.
fn reason(found: &Theorem) -> Option<String> {
    let message = clip(found.message.as_deref().unwrap_or_default());
    if let Some(judgement) = &found.judgement {
        return Some(format!("{judgement}."));
    }
    let place = (found.line.filter(|&line| line > 0))
        .map_or_else(String::new, |line| format!(" in line {line}"));
    Some(match found.standing {
        Standing::Proved => return None,
        Standing::Sorry => return Some(why_not_proved(found)),
        Standing::Incomplete => "The proof still holds a `sorry`.".into(),
        Standing::Depends => "It uses a lemma that has no proof.".into(),
        Standing::Warned => {
            format!("The proof holds, but `verify` refuses this warning{place}: {message}")
        }
        Standing::Broken => format!("Lean reports{place}: {message}"),
    })
}

/// Why `prove` did not replace a `sorry`.
fn why_not_proved(found: &Theorem) -> String {
    match (found.help, &found.proof, &found.warning) {
        (Help::Unmodeled, ..) => {
            "The model still only looks up the scenarios. Write the model first.".into()
        }
        (Help::Stopped, ..) => "Lean stopped while it tried to prove it.".into(),
        (Help::Warned, Some(proof), Some(warning)) => format!(
            "`{proof}` proves it, but `verify` refuses its warning: {}",
            clip(warning)
        ),
        (Help::Found, Some(proof), _) => {
            format!("`{proof}` proves it alone, but Lean refuses it in the whole file.")
        }
        _ => "No tactic of `prove` proves it.".into(),
    }
}

/// What the search covered. `is_proof` when the rule has a proof.
fn search(found: &Theorem, is_proof: bool) -> Option<String> {
    if found.help == Help::Unmodeled {
        return None;
    }
    if let Some(reason) = found.unsearched.as_ref().filter(|_| !is_proof) {
        return Some(format!(
            "Not searched for a counterexample: {}.",
            clip(reason)
        ));
    }
    let tried = found.tried?;
    if is_proof {
        let text = format!(
            "None of the {tried} inputs tried meets the conditions of the rule, so the proof may say nothing about real inputs."
        );
        return (found.matched == Some(0)).then_some(text);
    }
    Some(if found.matched == Some(0) {
        format!("None of the {tried} inputs tried meets the conditions of the rule. {NOT_EVIDENCE}")
    } else {
        format!("No counterexample among {tried} inputs. {NOT_EVIDENCE}")
    })
}

fn counterexample(found: &Theorem) -> Option<Counterexample> {
    let text = |text: &Option<String>| text.clone().filter(|text| !text.is_empty());
    (found.help == Help::False).then(|| Counterexample {
        values: found.values.clone().unwrap_or_default(),
        input: found.input.clone(),
        model: found.model.clone(),
        part: text(&found.part).map(|part| clip(&part)),
        left: text(&found.left).map(|left| clip(&left)),
        right: text(&found.right).map(|right| clip(&right)),
        confirmed_by: if found.kernel { "kernel" } else { "evaluation" },
        reached: found.reached,
    })
}

/// `kept` holds the found proofs that Lean accepts in the whole file, when that is known, and
/// `writes` says whether they go into the file.
fn status(found: &Theorem, kept: Option<&BTreeSet<String>>, writes: bool) -> Status {
    match (found.standing, found.help) {
        (_, Help::Empty) => return Status::Empty,
        (_, Help::Unjudged) => return Status::Unproved,
        (Standing::Proved, _) => return Status::Proved,
        _ => {}
    }
    let is_kept = is_new(found) && kept.is_none_or(|kept| kept.contains(&found.name));
    match found.help {
        Help::Unstated => Status::Unstated,
        Help::False => Status::False,
        _ if !is_kept => Status::Unproved,
        _ if writes => Status::Written,
        _ => Status::Found,
    }
}

fn rule(target: &Target, found: &Theorem, kept: Option<&BTreeSet<String>>, writes: bool) -> Rule {
    let status = status(found, kept, writes);
    let proof = found.proof.clone();
    Rule {
        theorem: found.name.clone(),
        title: target.titles.get(&found.name).cloned(),
        line: found.at,
        status,
        proof: proof.filter(|_| found.help == Help::Found),
        counterexample: counterexample(found),
        reason: match status {
            Status::Unproved | Status::Empty => reason(found),
            // The input says enough, except about a proof that is there and fails.
            Status::False if found.standing != Standing::Sorry => reason(found),
            Status::Unstated => Some("The theorem does not state the rule yet.".into()),
            _ => None,
        },
        conditions_met: found.matched.map(|matched| matched > 0),
        search: match status {
            Status::Unproved => search(found, false),
            Status::Proved | Status::Written | Status::Found => search(found, true),
            _ => None,
        },
    }
}

fn mismatches(target: &Target, results: &[Value]) -> Vec<Mismatch> {
    let Some(feature) = &target.feature else {
        return Vec::new();
    };
    (feature.scenarios.iter().zip(results))
        .filter(|(scenario, actual)| actual.as_object() != Some(&scenario.output))
        .map(|(scenario, actual)| Mismatch {
            scenario: scenario.title.clone(),
            input: json!(scenario.input),
            expected: json!(scenario.output),
            actual: actual.clone(),
        })
        .collect()
}

fn spec(target: &Target, found: &Found, kept: &BTreeSet<String>, wrote: bool) -> Spec {
    let mut spec = Spec {
        module: target.module.clone(),
        file: target.file.clone(),
        scenarios: (target.feature.as_ref()).map_or(0, |feature| feature.scenarios.len()),
        scenarios_compared: 0,
        mismatches: Vec::new(),
        rules: Vec::new(),
        problems: Vec::new(),
        missing: target.missing.clone(),
        placeholder_model: target.unmodeled,
        machine: target.is_machine(),
    };
    let mut examples = Vec::new();
    for record in &found.records {
        match record {
            Record::Scenarios { results, .. } => {
                spec.scenarios_compared = results.len();
                spec.mismatches = mismatches(target, results);
            }
            Record::Theorem(found) => spec.rules.push(rule(target, found, Some(kept), wrote)),
            Record::Example(at) => examples.push(at),
            Record::Broken(at) | Record::Warning(at) => {
                let text = clip(&at.text);
                (spec.problems).push(format!("{}:{}: {text}", target.file, at.line));
            }
            _ => {}
        }
    }
    if !found.is_complete() {
        spec.rules.extend(not_examined(target, &spec.rules));
    }
    // An example that a wrong model breaks is the mismatch itself.
    if let (true, Some(first)) = (spec.mismatches.is_empty(), examples.first()) {
        let message = clip(&first.text);
        (spec.problems).push(format!("{}:{}: {message}", target.file, first.line));
    }
    if let Some(stopped) = &found.stopped {
        let message = clip(stopped);
        (spec.problems).push(format!(
            "{}: Lean did not read it to its end: {message}",
            target.file
        ));
    }
    spec
}

/// The theorems that Lean did not come to.
fn not_examined(target: &Target, examined: &[Rule]) -> Vec<Rule> {
    (target.theorems.iter())
        .filter(|(name, _)| examined.iter().all(|rule| rule.theorem != *name))
        .map(|(name, line)| Rule {
            theorem: name.clone(),
            title: target.titles.get(name).cloned(),
            line: *line,
            status: Status::NotExamined,
            proof: None,
            counterexample: None,
            reason: Some("Not examined: Lean stopped before it came to this rule.".into()),
            conditions_met: None,
            search: None,
        })
        .collect()
}

/// Writes a line for each record when it comes. No proof is in a file yet.
pub(super) struct Live<'a> {
    targets: &'a [Target],
    json: bool,
    progress: &'a Progress,
    shown: BTreeSet<String>,
    current: Option<String>,
}

impl<'a> Live<'a> {
    pub(super) fn new(targets: &'a [Target], json: bool, progress: &'a Progress) -> Self {
        Self {
            targets,
            json,
            progress,
            shown: BTreeSet::new(),
            current: None,
        }
    }

    pub(super) fn show(&mut self, record: &Record) {
        self.announce(record);
        if self.json {
            return;
        }
        let (module, key) = match record {
            Record::Scenarios { module, .. } => (module, module.clone()),
            Record::Theorem(found) => (&found.module, found.name.clone()),
            Record::Empty(found) => (&found.module, format!("{} is empty", found.theorem)),
            _ => return,
        };
        let Some(target) = self.targets.iter().find(|target| target.module == *module) else {
            return;
        };
        // The program starts a spec again after it stopped in one of its theorems.
        if !self.shown.insert(key) {
            return;
        }
        let is_new = self.current.as_ref() != Some(module);
        self.current = Some(module.clone());
        let text = match record {
            Record::Scenarios { results, .. } => {
                scenario_lines(target, &mismatches(target, results))
            }
            Record::Theorem(found) => rule_lines(&rule(target, found, None, false)),
            Record::Empty(found) => {
                let name = short(&found.theorem);
                format!("  empty      {name}\n    {}.\n", clip(&found.message))
            }
            _ => String::new(),
        };
        if is_new {
            println!("{} ({})", target.module, target.file);
        }
        print!("{text}");
    }

    /// Says in the terminal what the program begins with.
    fn announce(&self, record: &Record) {
        let Record::Begin {
            module,
            theorem,
            phase,
        } = record
        else {
            return;
        };
        let at = (self.targets.iter()).position(|target| target.module == *module);
        let what = match phase {
            Phase::Scenarios => "comparing scenarios",
            Phase::Search => "searching an input for",
            Phase::Tactics => "trying proofs of",
            Phase::Meaning => "reading the statement of",
        };
        let name = theorem.as_deref().map(|name| format!(" {}", short(name)));
        let count = self.targets.len();
        (self.progress).step(format!(
            "{module} ({} of {count}): {what}{}",
            at.unwrap_or_default() + 1,
            name.unwrap_or_default()
        ));
    }
}

fn scenario_lines(target: &Target, mismatches: &[Mismatch]) -> String {
    let total = (target.feature.as_ref()).map_or(0, |feature| feature.scenarios.len());
    if target.unmodeled && target.is_machine() {
        return format!("  scenarios  {total}, and no model to compare them with yet\n");
    }
    if target.unmodeled {
        return format!(
            "  scenarios  {total} in the model that `compile` wrote, which only looks them up\n"
        );
    }
    if mismatches.is_empty() {
        return format!("  scenarios  the model matches all {total}\n");
    }
    let mut text = format!(
        "  scenarios  the model differs in {} of {total}\n",
        mismatches.len()
    );
    for found in mismatches {
        let _ = writeln!(
            text,
            "    {}\n      Input:     {}\n      Scenario:  {}\n      Model:     {}",
            found.scenario, found.input, found.expected, found.actual
        );
    }
    text
}

/// The last part of the name of a theorem.
fn short(theorem: &str) -> &str {
    theorem.rsplit('.').next().unwrap_or(theorem)
}

fn rule_lines(rule: &Rule) -> String {
    let name = short(&rule.theorem);
    let mut text = format!("  {:<9}  {name} (line {})", rule.status.word(), rule.line);
    let is_proof = matches!(rule.status, Status::Written | Status::Found);
    if let Some(proof) = rule.proof.as_ref().filter(|_| is_proof) {
        let _ = write!(text, " by `{proof}`");
    }
    text.push('\n');
    let mut line = |label: &str, value: &str| {
        let _ = writeln!(text, "    {label}{value}");
    };
    if let Some(found) = &rule.counterexample {
        match &found.input {
            Some(input) if found.values.len() == 1 => line("Input:  ", &input.to_string()),
            _ => line("Values: ", &json!(found.values).to_string()),
        }
        if found.reached {
            line("", "A state is given as the commands that lead to it.");
        }
        if let Some(model) = &found.model {
            line("Model:  ", &model.to_string());
        }
        if let Some(part) = &found.part {
            line("Rule:   ", part);
        }
        if let (Some(left), Some(right)) = (&found.left, &found.right) {
            line(
                "        ",
                &format!("left side: {left}, right side: {right}"),
            );
        }
    }
    for note in [&rule.reason, &rule.search].into_iter().flatten() {
        line("", note);
    }
    if let Some(proof) = rule.proof.as_ref().filter(|_| !is_proof) {
        line(
            "",
            &format!("`{proof}` proves it in place of the proof in the file."),
        );
    }
    text
}

/// What to do next, for the first of these that applies.
fn next_action(specs: &[Spec]) -> (i32, String) {
    let unproved = Code::RuleUnproved.exit_code();
    if let Some(spec) = specs.iter().find(|spec| spec.placeholder_model) {
        let text = format!(
            "Write {} in {}. Then state each rule.",
            spec.model(),
            spec.file
        );
        return (unproved, text);
    }
    if let Some(spec) = specs.iter().find(|spec| !spec.mismatches.is_empty()) {
        let text = format!(
            "Correct {} in {}, or ask the user about the scenario.",
            spec.model(),
            spec.file
        );
        return (Code::Scenario.exit_code(), text);
    }
    if let Some(problem) = specs.iter().find_map(|spec| spec.problems.first()) {
        return (unproved, format!("Fix {problem}"));
    }
    let open = [
        Status::False,
        Status::Unstated,
        Status::Empty,
        Status::Unproved,
        Status::NotExamined,
    ];
    if let Some(text) = open.into_iter().find_map(|status| next_rule(specs, status)) {
        return (unproved, text);
    }
    if let Some(missing) = specs.iter().find_map(|spec| spec.missing.first()) {
        return (unproved, format!("Complete what `verify` needs: {missing}"));
    }
    let mut rules = specs.iter().flat_map(|spec| &spec.rules);
    if rules.clone().any(|rule| rule.status == Status::Found) {
        let text = "Run `bluffproof prove` without --check to write the proofs. `verify` was not asked about them.";
        return (unproved, text.into());
    }
    let first = (rules.find(|rule| rule.conditions_met == Some(false))).map_or_else(
        || "Run".to_owned(),
        |rule| {
            format!(
                "Check that an input can meet the conditions of {}, or ask the user about the rule. Then run",
                short(&rule.theorem)
            )
        },
    );
    (0, format!("{first} `bluffproof verify --require-suites`."))
}

/// What to do about the first rule with this status.
fn next_rule(specs: &[Spec], status: Status) -> Option<String> {
    let (spec, rule) = (specs.iter())
        .flat_map(|spec| spec.rules.iter().map(move |rule| (spec, rule)))
        .find(|(_, rule)| rule.status == status)?;
    let name = format!("{} ({}:{})", short(&rule.theorem), spec.file, rule.line);
    Some(match status {
        Status::False => format!("Fix the model, or ask the user about the rule: {name} is false."),
        Status::Unstated => {
            let every = if spec.machine { "state" } else { "input" };
            format!("State the rule in {name} for every {every}.")
        }
        Status::Empty => {
            let helper = if rule.title.is_none() {
                " If it only helps another proof, write `private theorem`."
            } else {
                ""
            };
            format!(
                "Say in {name} what the rule promises about {}, or ask the user about the rule.{helper}",
                spec.model()
            )
        }
        Status::NotExamined => format!("Run `bluffproof prove` again for {name}."),
        _ => format!(
            "Prove {name} by hand. `bluffproof guide` shows proofs that work. If it does not hold, fix the model, or ask the user about the rule."
        ),
    })
}

/// Prints the end of the report and returns the exit code.
/// The result of a run, before it is shown.
pub(super) struct Outcome {
    report: Report,
    code: i32,
}

impl Outcome {
    pub(super) fn new(done: &Done) -> Self {
        let none = BTreeSet::new();
        let specs: Vec<Spec> = (done.targets.iter().zip(&done.found))
            .map(|(target, found)| {
                let kept = done.kept.get(&target.module).unwrap_or(&none);
                spec(target, found, kept, done.written.contains(&target.file))
            })
            .collect();
        let (code, next_action) = next_action(&specs);
        let report = Report {
            schema_version: SCHEMA_VERSION,
            command: "prove",
            verification: false,
            result: if code == 0 { "proved" } else { "incomplete" },
            written: done.written.clone(),
            specs,
            proof_stages: ProofStages::NotRun,
            diagnostics: Vec::new(),
            next_action,
        };
        Self { report, code }
    }

    /// Whether nothing is left to do that `prove` itself knows of.
    pub(super) fn looks_proved(&self) -> bool {
        self.code == 0
    }

    /// Adds what the proof stages of `verify` say.
    pub(super) fn judge(&mut self, code: i32, verified: VerifyReport) {
        if code == 0 {
            self.report.proof_stages = ProofStages::Passed;
            return;
        }
        self.code = code;
        self.report.proof_stages = ProofStages::Failed;
        self.report.result = "incomplete";
        self.report.diagnostics = verified.diagnostics;
        self.report.next_action = verified.next_action.unwrap_or_default();
    }

    pub(super) fn show(&self, json: bool) -> i32 {
        if json {
            println!("{}", diagnostics::to_json(&self.report));
        } else {
            self.report.show();
        }
        self.code
    }
}

impl Report {
    fn show(&self) {
        for spec in &self.specs {
            for problem in &spec.problems {
                println!("  error      {problem}");
            }
            for rule in &spec.rules {
                if rule.status == Status::NotExamined {
                    print!("{}", rule_lines(rule));
                }
            }
            for missing in &spec.missing {
                println!("  missing    {missing}");
            }
        }
        let count = |wanted: &[Status]| {
            let rules = self.specs.iter().flat_map(|spec| &spec.rules);
            rules.filter(|rule| wanted.contains(&rule.status)).count()
        };
        println!();
        let total: usize = self.specs.iter().map(|spec| spec.rules.len()).sum();
        println!(
            "{} of {total} theorems proved, {} false, {} open.",
            count(&[Status::Proved, Status::Written]),
            count(&[Status::False]),
            total - count(&[Status::Proved, Status::Written, Status::False]),
        );
        if !self.written.is_empty() {
            let proofs = count(&[Status::Written]);
            println!(
                "Wrote {proofs} new proof{} to {}. Read each statement against its rule.",
                if proofs == 1 { "" } else { "s" },
                self.written.join(", ")
            );
        }
        self.show_stages();
        println!("Next: {}", self.next_action);
        println!("{NOT_VERIFIED}");
    }

    fn show_stages(&self) {
        match self.proof_stages {
            ProofStages::NotRun => {}
            ProofStages::Passed => println!("The proof stages of `verify` pass."),
            ProofStages::Failed => {
                println!("The proof stages of `verify` fail:");
                for found in &self.diagnostics {
                    println!("{}", found.human());
                }
            }
        }
    }
}

/// Reports an error that left nothing to say about the specs.
pub(super) fn fail(root: &Path, failure: &Failure, json: bool) -> i32 {
    let diagnostics = failure.diagnostics(root);
    let next = (diagnostics.first()).map_or_else(String::new, |first| first.hint.clone());
    let next_action = format!("{next} Then run `bluffproof prove`.");
    for found in &diagnostics {
        eprintln!("{}", found.human());
    }
    eprintln!("\nNext: {next_action}");
    if json {
        let report = Report {
            schema_version: SCHEMA_VERSION,
            command: "prove",
            verification: false,
            result: "error",
            written: Vec::new(),
            specs: Vec::new(),
            proof_stages: ProofStages::NotRun,
            diagnostics,
            next_action,
        };
        println!("{}", diagnostics::to_json(&report));
    }
    failure.code.exit_code()
}
