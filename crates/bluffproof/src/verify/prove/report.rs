//! What `prove` tells people and programs.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;

use serde::Serialize;
use serde_json::{Value, json};

use super::Target;
use super::program::{Found, Help, Record, Standing, Theorem};
use super::write::is_new;
use crate::diagnostics::{self, Code, Diagnostic, Failure, SCHEMA_VERSION};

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
}

impl Status {
    fn word(self) -> &'static str {
        match self {
            Self::Proved | Self::Written => "proved",
            Self::Found => "provable",
            Self::False => "FALSE",
            Self::Unproved => "unproved",
            Self::Unstated => "unstated",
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
    /// Whether the model is still the one `compile` wrote.
    placeholder_model: bool,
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
    diagnostics: Vec<Diagnostic>,
    next_action: String,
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
        _ => "No tactic of `prove` proves it.".into(),
    }
}

fn search(found: &Theorem) -> Option<String> {
    if found.help == Help::Unmodeled {
        return None;
    }
    if let Some(reason) = &found.unsearched {
        return Some(format!(
            "Not searched for a counterexample: {}.",
            clip(reason)
        ));
    }
    let tried = found.tried?;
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
    })
}

/// `kept` holds the found proofs that Lean accepts in the whole file, when that is known, and
/// `writes` says whether they go into the file.
fn status(found: &Theorem, kept: Option<&BTreeSet<String>>, writes: bool) -> Status {
    if found.standing == Standing::Proved {
        return Status::Proved;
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
            Status::Unproved => reason(found),
            // The input says enough, except about a proof that is there and fails.
            Status::False if found.standing != Standing::Sorry => reason(found),
            Status::Unstated => Some("The theorem does not state the rule yet.".into()),
            _ => None,
        },
        search: (status == Status::Unproved)
            .then(|| search(found))
            .flatten(),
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
        placeholder_model: target.unmodeled,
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

/// Writes a line for each record when it comes.
pub(super) struct Live<'a> {
    targets: &'a [Target],
    json: bool,
    /// Whether the proofs it finds go into the files.
    writes: bool,
    shown: BTreeSet<String>,
    current: Option<String>,
}

impl<'a> Live<'a> {
    pub(super) fn new(targets: &'a [Target], json: bool, writes: bool) -> Self {
        Self {
            targets,
            json,
            writes,
            shown: BTreeSet::new(),
            current: None,
        }
    }

    pub(super) fn show(&mut self, record: &Record) {
        if self.json {
            return;
        }
        let (module, key) = match record {
            Record::Scenarios { module, .. } => (module, module.clone()),
            Record::Theorem(found) => (&found.module, found.name.clone()),
            _ => return,
        };
        let Some(target) = self.targets.iter().find(|target| target.module == *module) else {
            return;
        };
        // The program starts a spec again after it stopped in one of its theorems.
        if !self.shown.insert(key) {
            return;
        }
        if self.current.as_ref() != Some(module) {
            println!("{} ({})", target.module, target.file);
            self.current = Some(module.clone());
        }
        match record {
            Record::Scenarios { results, .. } => {
                print!("{}", scenario_lines(target, &mismatches(target, results)));
            }
            Record::Theorem(found) => {
                print!("{}", rule_lines(&rule(target, found, None, self.writes)));
            }
            _ => {}
        }
    }
}

fn scenario_lines(target: &Target, mismatches: &[Mismatch]) -> String {
    let total = (target.feature.as_ref()).map_or(0, |feature| feature.scenarios.len());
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

fn rule_lines(rule: &Rule) -> String {
    let name = rule.theorem.rsplit('.').next().unwrap_or(&rule.theorem);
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
    let first = |status: Status| {
        (specs.iter())
            .flat_map(|spec| spec.rules.iter().map(move |rule| (spec, rule)))
            .find(|(_, rule)| rule.status == status)
            .map(|(spec, rule)| {
                let name = rule.theorem.rsplit('.').next().unwrap_or(&rule.theorem);
                (format!("{}:{}", spec.file, rule.line), name.to_owned())
            })
    };
    let unproved = Code::RuleUnproved.exit_code();
    if let Some(spec) = specs.iter().find(|spec| spec.placeholder_model) {
        let text = format!("Write `evaluate` in {}. Then state each rule.", spec.file);
        return (unproved, text);
    }
    if let Some(spec) = specs.iter().find(|spec| !spec.mismatches.is_empty()) {
        let text = format!(
            "Correct `evaluate` in {}, or ask the user about the scenario.",
            spec.file
        );
        return (Code::Scenario.exit_code(), text);
    }
    if let Some(problem) = specs.iter().find_map(|spec| spec.problems.first()) {
        return (unproved, format!("Fix {problem}"));
    }
    if let Some((place, name)) = first(Status::False) {
        let text =
            format!("Fix the model, or ask the user about the rule: {name} ({place}) is false.");
        return (unproved, text);
    }
    if let Some((place, name)) = first(Status::Unstated) {
        let text = format!("State the rule in {name} ({place}) for every input.");
        return (unproved, text);
    }
    if let Some((place, name)) = first(Status::Unproved) {
        let text = format!(
            "Prove {name} ({place}) by hand. `bluffproof guide` shows proofs that work. If it does not hold, fix the model, or ask the user about the rule."
        );
        return (unproved, text);
    }
    if first(Status::Found).is_some() {
        let text = "Run `bluffproof prove` without --check to write the proofs.";
        return (unproved, text.into());
    }
    (0, "Run `bluffproof verify --require-suites`.".into())
}

/// Prints the end of the report and returns the exit code.
pub(super) fn finish(
    targets: &[Target],
    found: &[Found],
    kept: &BTreeMap<String, BTreeSet<String>>,
    written: Vec<String>,
    json: bool,
) -> i32 {
    let none = BTreeSet::new();
    let specs: Vec<Spec> = (targets.iter().zip(found))
        .map(|(target, found)| {
            let kept = kept.get(&target.module).unwrap_or(&none);
            spec(target, found, kept, written.contains(&target.file))
        })
        .collect();
    let (code, next_action) = next_action(&specs);
    if json {
        let report = Report {
            schema_version: SCHEMA_VERSION,
            command: "prove",
            verification: false,
            result: if code == 0 { "proved" } else { "incomplete" },
            written,
            specs,
            diagnostics: Vec::new(),
            next_action,
        };
        println!("{}", diagnostics::to_json(&report));
        return code;
    }
    for problem in specs.iter().flat_map(|spec| &spec.problems) {
        println!("  error      {problem}");
    }
    let count = |wanted: &[Status]| {
        let rules = specs.iter().flat_map(|spec| &spec.rules);
        rules.filter(|rule| wanted.contains(&rule.status)).count()
    };
    println!();
    let total: usize = specs.iter().map(|spec| spec.rules.len()).sum();
    println!(
        "{} of {total} theorems proved, {} false, {} open.",
        count(&[Status::Proved, Status::Written]),
        count(&[Status::False]),
        count(&[Status::Found, Status::Unproved, Status::Unstated]),
    );
    if !written.is_empty() {
        let proofs = count(&[Status::Written]);
        println!(
            "Wrote {proofs} new proof{} to {}. Read each statement against its rule.",
            if proofs == 1 { "" } else { "s" },
            written.join(", ")
        );
    }
    println!("Next: {next_action}");
    println!("{NOT_VERIFIED}");
    code
}

/// Reports an error that left nothing to say about the specs.
pub(super) fn fail(root: &Path, failure: &Failure, json: bool) -> i32 {
    eprintln!("error: {failure}");
    if json {
        let diagnostics = failure.diagnostics(root);
        let next = (diagnostics.first()).map_or_else(String::new, |first| first.hint.clone());
        let report = Report {
            schema_version: SCHEMA_VERSION,
            command: "prove",
            verification: false,
            result: "error",
            written: Vec::new(),
            specs: Vec::new(),
            diagnostics,
            next_action: format!("{next} Then run `bluffproof prove`."),
        };
        println!("{}", diagnostics::to_json(&report));
    }
    failure.code.exit_code()
}
