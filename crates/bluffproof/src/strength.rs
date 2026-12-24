//! The strength score in the reports: how many small faults in the model the inputs that the
//! suites compared would notice. `verify::strength` computes it.

pub(crate) mod rules;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::report::{clip_line, group_digits};
use crate::spec_diff::sanitize;

const LISTED: usize = 5;
const VALUE: usize = 300;
/// With fewer decided faults, a report says that the score of a spec means little.
const FEW: usize = 3;

/// The score of one spec.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct SpecStrength {
    pub(crate) module_name: String,
    pub(crate) status: StrengthStatus,
    /// Why there is no score.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) reason: Option<String>,
    /// Each suite that compared the spec.
    pub(crate) suites: Vec<SuiteStrength>,
    /// How many faults every run finds an input for, whichever inputs it draws. Not known for a
    /// hand-written spec.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) decided_every_run: Option<usize>,
    /// All faults that the program found in the model: those that a suite noticed or missed,
    /// `undecided`, `harmless` and `untried`.
    pub(crate) candidates: usize,
    /// The faults that no tried input tells from the model, or that `verify` could not run.
    pub(crate) undecided: usize,
    /// Those of them that do not fit the types around them, so that `verify` could not make them.
    pub(crate) left_out: usize,
    /// The faults that change no answer, because all inputs were compared.
    pub(crate) harmless: usize,
    /// Those of them that `verify` could not run. An input may well show them, so they count as not
    /// noticed for `min_percent`.
    pub(crate) not_run: usize,
    /// The faults that were not tried because there are so many.
    pub(crate) untried: usize,
    /// The percentage that the project asks for, when all specs of the run reach it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) min_percent: Option<u8>,
    /// The parts of the model with a fault that does not fit and without one that was compared, and
    /// the limits that no input reached. Nobody knows whether a suite would notice a mistake in
    /// them, so the spec does not reach any `min_percent`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(crate) untested_parts: Vec<UntestedPart>,
    /// What the score says nothing about, for information only: calls that no fault changes, and
    /// places that no input reached and that may be out of reach for all of them.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(crate) not_covered: Vec<UntestedPart>,
    /// The faults that a suite missed or that are undecided.
    pub(crate) faults: Vec<FaultReport>,
    /// Whether the rules and scenarios notice the faults.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) rules: Option<rules::RuleCheck>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct UntestedPart {
    pub(crate) reason: Untested,
    pub(crate) kind: PartKind,
    pub(crate) part: String,
    pub(crate) definition: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) file: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) line: Option<usize>,
}

/// What a part of the model is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) enum PartKind {
    Condition,
    /// The result of a case of a `match`.
    Case,
    Value,
    /// A call of a function of Lean.
    Call,
}

/// Why nothing tested a part.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) enum Untested {
    /// A fault of it does not fit or could not run, and no other one was compared.
    NoFault,
    /// The condition held for no tried input.
    NeverTrue,
    /// The condition held for every tried input.
    NeverFalse,
    /// No tried input came to this case of a `match`.
    NeverTaken,
    /// `verify` has no fault for a call of this function, and compared none inside or around it.
    NotChanged,
}

impl UntestedPart {
    fn place(&self) -> String {
        place(&self.definition, self.file.as_deref(), self.line)
    }

    /// What no tried input did, or `None` when the inputs are not the reason.
    fn unreached(&self) -> Option<String> {
        let part = clip_line(&self.part, VALUE);
        Some(match self.reason {
            Untested::NoFault | Untested::NotChanged => return None,
            Untested::NeverTrue => format!("`{part}` was never true"),
            Untested::NeverFalse => format!("`{part}` was never false"),
            Untested::NeverTaken => format!("{part} was never taken"),
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) enum StrengthStatus {
    Scored,
    /// The model has nothing that a fault can change, or no change matters.
    NoFaults,
    Unavailable,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct SuiteStrength {
    pub(crate) suite: String,
    pub(crate) noticed: usize,
    pub(crate) missed: usize,
    /// How many of the noticed faults an input notices that every run compares. Not known for a
    /// hand-written spec.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) noticed_every_run: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct FaultReport {
    pub(crate) status: FaultStatus,
    /// The suites whose inputs do not notice it.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(crate) missed_by: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) reason: Option<Undecided>,
    /// What was changed, in words.
    pub(crate) change: String,
    pub(crate) definition: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) file: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) line: Option<usize>,
    /// An input that notices a missed fault.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) catching: Option<Catching>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) enum FaultStatus {
    Missed,
    Undecided,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) enum Undecided {
    /// No tried input changes the answer. The fault may change nothing.
    NoInput,
    /// The model with the fault takes too many steps.
    DidNotFinish,
    /// The change does not fit the types around it.
    DoesNotFit,
    /// The model with the fault needs a proof that no longer holds, and it is not safe to run it
    /// without that proof.
    Rejected,
    /// Lean cannot compile the model with the fault.
    NotBuilt,
    /// The model with the fault crashed, or ran out of memory.
    Crashed,
}

impl Undecided {
    /// Whether the fault never ran to an end, for a reason that lies in `verify` and not in the
    /// fault. A fault that takes too many steps is mostly an endless loop, which would stop a suite.
    pub(crate) const fn is_not_run(self) -> bool {
        matches!(self, Self::Rejected | Self::NotBuilt | Self::Crashed)
    }

    const fn text(self) -> &'static str {
        match self {
            Self::NoInput => "without an input that shows a difference",
            Self::DidNotFinish => "did not finish",
            Self::DoesNotFit => "that do not fit the types around them",
            Self::Rejected => "rejected by Lean",
            Self::NotBuilt => "could not be compiled",
            Self::Crashed => "crashed or ran out of memory",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct Catching {
    pub(crate) input: Value,
    /// What the model gives.
    pub(crate) model: Value,
    /// What the model with the fault gives.
    pub(crate) fault: Value,
    /// Where a line with the input makes every later run compare it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) saved_inputs: Option<String>,
}

impl SpecStrength {
    /// Fails when a fault is missing in the counts, because a score without it would look complete.
    pub(crate) fn counted(self) -> Result<Self, String> {
        let compared = self.suites.iter().map(|suite| suite.noticed + suite.missed);
        let others = self.undecided + self.harmless + self.untried;
        for compared in compared {
            if compared + others != self.candidates {
                return Err(format!(
                    "the model has {} faults, but {} are in the counts",
                    self.candidates,
                    compared + others
                ));
            }
        }
        Ok(self)
    }

    pub(crate) fn unavailable(module_name: String, reason: &str) -> Self {
        let reason = reason.split_whitespace().collect::<Vec<_>>().join(" ");
        Self {
            module_name,
            status: StrengthStatus::Unavailable,
            reason: Some(reason),
            suites: Vec::new(),
            decided_every_run: None,
            candidates: 0,
            undecided: 0,
            left_out: 0,
            harmless: 0,
            not_run: 0,
            untried: 0,
            min_percent: None,
            untested_parts: Vec::new(),
            not_covered: Vec::new(),
            faults: Vec::new(),
            rules: None,
        }
    }

    pub(crate) fn shrink(&mut self, bytes: usize, items: usize) {
        self.module_name = clip_line(&self.module_name, bytes);
        if let Some(reason) = &mut self.reason {
            *reason = clip_line(reason, bytes);
        }
        self.suites.truncate(items);
        for parts in [&mut self.untested_parts, &mut self.not_covered] {
            parts.truncate(items);
            for untested in parts {
                untested.part = clip_line(&untested.part, bytes);
                untested.definition = clip_line(&untested.definition, bytes);
            }
        }
        self.faults.truncate(items);
        for fault in &mut self.faults {
            fault.shrink(bytes, items);
        }
        if let Some(rules) = &mut self.rules {
            rules.shrink(bytes, items);
        }
    }
}

impl FaultReport {
    fn shrink(&mut self, bytes: usize, items: usize) {
        self.missed_by.truncate(items);
        self.change = clip_line(&self.change, bytes);
        self.definition = clip_line(&self.definition, bytes);
        // Half an input would not catch anything.
        self.catching = self.catching.take().filter(|found| {
            let values = [&found.input, &found.model, &found.fault];
            values.iter().all(|value| value.to_string().len() <= bytes)
        });
    }

    fn place(&self) -> String {
        place(&self.definition, self.file.as_deref(), self.line)
    }
}

fn place(definition: &str, file: Option<&str>, line: Option<usize>) -> String {
    match (file, line) {
        (Some(file), Some(line)) => format!("{definition}, {file}:{line}"),
        (Some(file), None) => format!("{definition}, {file}"),
        _ => definition.to_owned(),
    }
}

/// The noticed faults and all decided ones of each suite, over all specs.
fn totals(specs: &[SpecStrength]) -> BTreeMap<&str, (usize, usize)> {
    let mut totals: BTreeMap<&str, (usize, usize)> = BTreeMap::new();
    for suite in specs.iter().flat_map(|spec| &spec.suites) {
        let total = totals.entry(&suite.suite).or_default();
        total.0 += suite.noticed;
        total.1 += suite.noticed + suite.missed;
    }
    totals
}

/// The score in a few words, such as `11 of 12 faults noticed, 2 undecided`, or `None` when no
/// spec has one.
pub(crate) fn summary(specs: &[SpecStrength]) -> Option<String> {
    let totals = totals(specs);
    let several = totals.len() > 1;
    let parts: Vec<_> = totals
        .iter()
        .map(|(suite, (noticed, all))| {
            let score = format!("{} of {}", group_digits(*noticed), group_digits(*all));
            if several {
                format!("{} {score}", clip_line(suite, 40))
            } else {
                score
            }
        })
        .collect();
    let mut text = match parts.as_slice() {
        [] => return None,
        parts => format!("{} faults noticed", parts.join(", ")),
    };
    text += &undecided_part(specs);
    let untried: usize = specs.iter().map(|spec| spec.untried).sum();
    if untried > 0 {
        let _ = write!(text, ", {} not tried", group_digits(untried));
    }
    text += &left_out_part(specs);
    Some(text)
}

/// Says how many of the tried faults are undecided.
fn undecided_part(specs: &[SpecStrength]) -> String {
    let undecided = specs
        .iter()
        .map(|spec| spec.undecided.saturating_sub(spec.left_out));
    match undecided.sum() {
        0 => String::new(),
        count => format!(", {} undecided", group_digits(count)),
    }
}

/// Says how many faults the percentages leave out because `verify` could not make them.
fn left_out_part(specs: &[SpecStrength]) -> String {
    match specs.iter().map(|spec| spec.left_out).sum() {
        0 => String::new(),
        1 => "; 1 more could not be tried and does not count".into(),
        count => format!(
            "; {} more could not be tried and do not count",
            group_digits(count)
        ),
    }
}

/// The score, the faults that a suite missed and the specs without a score, one line each.
pub(crate) fn lines(specs: &[SpecStrength]) -> Vec<String> {
    let mut lines = Vec::new();
    if let Some(summary) = summary(specs) {
        lines.push(format!("Strength: {summary}"));
        lines.extend(threshold_line(specs));
        missed_lines(specs, &mut lines);
        not_run_lines(specs, &mut lines);
        unreached_lines(specs, &mut lines);
        undecided_lines(specs, &mut lines);
        few_lines(specs, &mut lines);
        lines.extend(rules::lines(specs));
        not_covered_lines(specs, &mut lines);
    } else if specs
        .iter()
        .any(|spec| spec.status == StrengthStatus::NoFaults)
    {
        lines.push("Strength: the model has nothing that a small fault would change".into());
    }
    let missing: Vec<_> = specs
        .iter()
        .filter(|spec| spec.status == StrengthStatus::Unavailable)
        .collect();
    for spec in missing.iter().take(LISTED) {
        let reason = spec.reason.as_deref().unwrap_or("unknown reason");
        lines.push(format!(
            "No strength score for {}: {}",
            clip_line(&spec.module_name, 80),
            clip_line(reason, VALUE)
        ));
    }
    lines.extend(more(missing.len(), "specs without a score", ""));
    lines.iter().map(|line| sanitize(line)).collect()
}

fn more(count: usize, what: &str, indent: &str) -> Option<String> {
    (count > LISTED).then(|| format!("{indent}and {} more {what}", group_digits(count - LISTED)))
}

/// The specs whose score rests on few faults or on none. It is no warning, but without it a full
/// score would look like a good result.
fn few_lines(specs: &[SpecStrength], lines: &mut Vec<String>) {
    let decided = |spec: &SpecStrength| match (spec.status, spec.suites.first()) {
        (StrengthStatus::NoFaults, _) => Some(0),
        (StrengthStatus::Scored, Some(suite)) => Some(suite.noticed + suite.missed),
        _ => None,
    };
    let few: Vec<_> = specs
        .iter()
        .filter_map(|spec| Some((spec, decided(spec).filter(|&count| count < FEW)?)))
        .collect();
    for (spec, count) in few.iter().take(LISTED) {
        let module = clip_line(&spec.module_name, 80);
        let (changes, says) = match count {
            0 => ("0 faults change".to_owned(), "nothing"),
            1 => ("Only 1 fault changes".to_owned(), "little"),
            _ => (format!("Only {count} faults change"), "little"),
        };
        lines.push(format!(
            "  {changes} an answer of {module}: the score says {says} about this spec"
        ));
    }
    lines.extend(more(few.len(), "specs with few faults", "  "));
}

fn missed_lines(specs: &[SpecStrength], lines: &mut Vec<String>) {
    let several = totals(specs).len() > 1;
    let missed: Vec<_> = specs
        .iter()
        .flat_map(|spec| &spec.faults)
        .filter(|fault| fault.status == FaultStatus::Missed)
        .collect();
    for fault in missed.iter().take(LISTED) {
        let suites = if several {
            format!(" by {}", clip_line(&fault.missed_by.join(", "), 80))
        } else {
            String::new()
        };
        lines.push(format!(
            "  Not noticed{suites}: {}",
            clip_line(&fault.change, 2 * VALUE)
        ));
        lines.push(format!("    in {}", clip_line(&fault.place(), VALUE)));
        if let Some(found) = &fault.catching {
            let shown = |value: &Value| clip_line(&value.to_string(), VALUE);
            lines.push(format!(
                "    Caught by {}: the model gives {}, the fault {}",
                shown(&found.input),
                shown(&found.model),
                shown(&found.fault)
            ));
            lines.push(match &found.saved_inputs {
                Some(file) if longest_list(&found.input) > LONG_LIST => {
                    format!("    Add this input as a line of {file}. Its list is too long for a scenario with the usual limits of Lean.")
                }
                Some(file) => {
                    format!("    Add this input as a scenario, or as a line of {file}.")
                }
                None => "    Add this input to the suite.".into(),
            });
        }
    }
    lines.extend(more(missed.len(), "faults that were not noticed", "  "));
}

/// A scenario becomes a proof in Lean, and one with 150 items is already too deep for `maxRecDepth`
/// as Lean sets it.
const LONG_LIST: usize = 100;

fn longest_list(value: &Value) -> usize {
    match value {
        Value::Array(items) => items.iter().map(longest_list).fold(items.len(), usize::max),
        Value::Object(fields) => fields.values().map(longest_list).max().unwrap_or(0),
        _ => 0,
    }
}

/// The faults that `verify` could not run. Nobody knows whether an input would show them.
fn not_run_lines(specs: &[SpecStrength], lines: &mut Vec<String>) {
    let faults = specs.iter().flat_map(|spec| &spec.faults);
    let not_run: Vec<_> = faults
        .filter_map(|fault| Some((fault, fault.reason.filter(|reason| reason.is_not_run())?)))
        .collect();
    for (fault, reason) in not_run.iter().take(LISTED) {
        let change = clip_line(&fault.change, 2 * VALUE);
        lines.push(format!("  Not tested, {}: {change}", reason.text()));
        lines.push(format!("    in {}", clip_line(&fault.place(), VALUE)));
    }
    // The list leaves out the faults that nobody tried after too many had ended the program.
    let all: usize = specs.iter().map(|spec| spec.not_run).sum();
    lines.extend(more(
        all.max(not_run.len()),
        "faults that were not tested",
        "  ",
    ));
}

/// The limits that no tried input reached. Without them a full score could hide the most important rule.
fn unreached_lines(specs: &[SpecStrength], lines: &mut Vec<String>) {
    let parts = specs.iter().flat_map(|spec| &spec.untested_parts);
    let unreached: Vec<_> = parts
        .filter_map(|part| Some((part, part.unreached()?)))
        .collect();
    for (part, what) in unreached.iter().take(LISTED) {
        lines.push(format!("  Not tested by any input: {what}"));
        lines.push(format!("    in {}", clip_line(&part.place(), VALUE)));
    }
    lines.extend(more(unreached.len(), "places that no input reached", "  "));
}

/// What the score says nothing about. Not a failure, because nobody knows whether it matters.
fn not_covered_lines(specs: &[SpecStrength], lines: &mut Vec<String>) {
    let parts: Vec<_> = specs.iter().flat_map(|spec| &spec.not_covered).collect();
    for part in parts.iter().take(LISTED) {
        lines.push(match part.unreached() {
            Some(what) => format!("  Not reached, which can be right: {what}"),
            None => format!("  Not changed: `{}`", clip_line(&part.part, VALUE)),
        });
        lines.push(format!("    in {}", clip_line(&part.place(), VALUE)));
    }
    lines.extend(more(
        parts.len(),
        "calls and places that the score says nothing about",
        "  ",
    ));
}

/// Says that every spec reaches the threshold. A run that does not reach it fails with a message of
/// its own.
fn threshold_line(specs: &[SpecStrength]) -> Option<String> {
    let min_percent = specs.iter().find_map(|spec| spec.min_percent)?;
    let mut lowest = None;
    for spec in specs.iter().filter(|spec| spec.min_percent.is_some()) {
        let (_, all) = basis(spec).ok()?;
        let percents = spec.suites.iter().map(|suite| percent(suite, all));
        lowest = lowest.into_iter().chain(percents).min();
    }
    let lowest = lowest.filter(|&lowest| lowest >= usize::from(min_percent))?;
    Some(format!(
        "  Every run notices at least {lowest}% of the faults that count (`min_percent = {min_percent}`)"
    ))
}

/// The faults that no tried input shows. The first ones make a condition always true or always
/// false, because such a condition may never have been tried both ways.
fn undecided_lines(specs: &[SpecStrength], lines: &mut Vec<String>) {
    let faults = specs.iter().flat_map(|spec| &spec.faults);
    let mut undecided: Vec<_> = faults
        .filter_map(|fault| Some((fault, fault.reason.filter(|reason| !reason.is_not_run())?)))
        .collect();
    undecided.sort_by_key(|(fault, _)| {
        !["became always true", "became always false"]
            .iter()
            .any(|end| fault.change.ends_with(end))
    });
    for (fault, reason) in undecided.iter().take(LISTED) {
        let change = clip_line(&fault.change, 2 * VALUE);
        let why = match reason {
            Undecided::DoesNotFit => ", not tried because it does not fit the types around it",
            _ => "",
        };
        lines.push(format!("  Undecided{why}: {change}"));
        lines.push(format!("    in {}", clip_line(&fault.place(), VALUE)));
    }
    lines.extend(more(undecided.len(), "undecided faults", "  "));
    let mut reasons: BTreeMap<&str, usize> = BTreeMap::new();
    for (_, reason) in &undecided {
        *reasons.entry(reason.text()).or_default() += 1;
    }
    let parts: Vec<_> = reasons
        .iter()
        .map(|(reason, count)| format!("{} {reason}", group_digits(*count)))
        .collect();
    if !parts.is_empty() {
        lines.push(format!("  Undecided and left out: {}", parts.join(", ")));
    }
}

/// Why the scores do not reach `min_percent`, one line for each spec or suite.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct Shortfall {
    /// The specs without a percentage, and the parts of the model that it says nothing about.
    pub(crate) unscored: Vec<String>,
    pub(crate) below: Vec<String>,
}

/// Compares the score of each of `modules` with `min_percent`. The percentage counts only what
/// every run finds out, so that the inputs which this run drew cannot decide the result.
pub(crate) fn shortfall(
    specs: &[SpecStrength],
    modules: &BTreeSet<String>,
    min_percent: u8,
) -> Shortfall {
    let mut found = Shortfall::default();
    for module in modules {
        let spec = specs.iter().find(|spec| spec.module_name == *module);
        let untested = spec.map_or(&[][..], |spec| &spec.untested_parts);
        let untested = untested.iter().take(LISTED);
        found
            .unscored
            .extend(untested.map(|part| no_test(part, min_percent)));
        match spec.map_or(Err("no suite compared it"), basis) {
            Ok((spec, decided)) => found.below.extend(below(spec, decided, min_percent)),
            Err(reason) => found.unscored.push(format!(
                "{module} has no strength score to compare with `min_percent = {min_percent}`: {reason}"
            )),
        }
    }
    found
}

fn no_test(untested: &UntestedPart, min_percent: u8) -> String {
    let place = untested.place();
    if let Some(what) = untested.unreached() {
        let remove = match untested.kind {
            PartKind::Condition => " If no input can get there, remove the condition.",
            _ => "",
        };
        return format!(
            "No tested input reaches a place in the model: {what}. So nothing says whether a suite would notice a mistake there (`min_percent = {min_percent}`). It is in {place}. Add an input that gets there to specs/corpus/, or as a scenario. For a list of more than about {LONG_LIST} items only specs/corpus/ works with the usual limits of Lean.{remove} If it takes too many steps to get there, make the limit a value of the input, so that a test can choose a small one"
        );
    }
    let advice = match untested.kind {
        PartKind::Condition => {
            "A type or a proof there depends on it. Put it in a definition of its own that returns `Bool`, such as `def isFree (total : Nat) : Bool := decide (total ≥ 300)`, and call that instead"
        }
        PartKind::Case => {
            "A type or a proof depends on the case, so no other result fits there, and `verify` cannot test it. Write the `match` so that all cases give the same type, or leave out `min_percent`"
        }
        PartKind::Value | PartKind::Call => {
            "A type or a proof there depends on it. Give it a name, such as `def slotCount (days : Nat) : Nat := days * 2`, and use that name in the types too, as in `def slots (days : Nat) : Vector Nat (slotCount days)`. If a proof still needs the exact value, write that part without the proof, or leave out `min_percent`"
        }
    };
    format!(
        "No fault in `{}` could be compared, so nothing says whether a suite would notice a mistake in it (`min_percent = {min_percent}`). It is in {place}. {advice}",
        clip_line(&untested.part, VALUE)
    )
}

/// The number of faults that the percentages of `spec` are computed from. A fault that did not run
/// counts, because nothing says that it would be noticed.
fn basis(spec: &SpecStrength) -> Result<(&SpecStrength, usize), &str> {
    let reason = spec.reason.as_deref();
    match (spec.status, spec.decided_every_run) {
        (StrengthStatus::Unavailable, _) => Err(reason.unwrap_or("unknown reason")),
        (StrengthStatus::NoFaults, _) => Err("no small fault changes its model"),
        (StrengthStatus::Scored, None) => Err("it is written by hand"),
        (StrengthStatus::Scored, Some(0)) => {
            Err(reason
                .unwrap_or("only inputs that change from run to run tell a fault from the model"))
        }
        (StrengthStatus::Scored, Some(decided)) => Ok((spec, decided + spec.not_run)),
    }
}

/// What every run notices, without the fraction. `all` is not zero.
fn percent(suite: &SuiteStrength, all: usize) -> usize {
    suite.noticed_every_run.unwrap_or(0) * 100 / all
}

fn below(spec: &SpecStrength, all: usize, min_percent: u8) -> Vec<String> {
    let not_run = match spec.not_run {
        0 => String::new(),
        count => format!(", {count} of which could not be tested"),
    };
    let suites = spec.suites.iter().filter_map(|suite| {
        let noticed = suite.noticed_every_run.unwrap_or(0);
        let percent = percent(suite, all);
        (percent < usize::from(min_percent)).then(|| {
            format!(
                "The inputs that suite {:?} compares in every run notice {noticed} of {all} faults in {}{not_run} ({percent}%), below `min_percent = {min_percent}`",
                suite.suite, spec.module_name
            )
        })
    });
    suites.collect()
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    fn suite(name: &str, noticed: usize, missed: usize, every_run: usize) -> SuiteStrength {
        SuiteStrength {
            suite: name.into(),
            noticed,
            missed,
            noticed_every_run: Some(every_run),
        }
    }

    fn fault(missed_by: &[&str]) -> FaultReport {
        FaultReport {
            status: FaultStatus::Missed,
            missed_by: missed_by.iter().map(|&name| name.into()).collect(),
            reason: None,
            change: "`a ≤ 3` became `a < 3`".into(),
            definition: "Specs.Fee.evaluate".into(),
            file: Some("formal/Specs/Fee.lean".into()),
            line: Some(12),
            catching: Some(Catching {
                input: json!({"a": 3}),
                model: json!({"ok": true}),
                fault: json!({"ok": false}),
                saved_inputs: Some("specs/corpus/01-fee.jsonl".into()),
            }),
        }
    }

    fn scored(suites: Vec<SuiteStrength>, faults: Vec<FaultReport>) -> SpecStrength {
        SpecStrength {
            module_name: "Specs.Fee".into(),
            status: StrengthStatus::Scored,
            reason: None,
            decided_every_run: suites
                .iter()
                .filter_map(|suite| suite.noticed_every_run)
                .max(),
            suites,
            candidates: 0,
            undecided: 0,
            left_out: 0,
            harmless: 0,
            not_run: 0,
            untried: 0,
            min_percent: None,
            untested_parts: Vec::new(),
            not_covered: Vec::new(),
            faults,
            rules: None,
        }
    }

    #[test]
    fn a_spec_with_few_faults_says_how_little_its_score_means() {
        let none = scored(vec![suite("Rust", 0, 0, 0)], Vec::new());
        let one = scored(vec![suite("Rust", 1, 0, 1)], Vec::new());
        let enough = scored(vec![suite("Rust", 3, 0, 3)], Vec::new());
        assert_eq!(
            lines(&[none, one, enough]),
            [
                "Strength: 4 of 4 faults noticed",
                "  0 faults change an answer of Specs.Fee: the score says nothing about this spec",
                "  Only 1 fault changes an answer of Specs.Fee: the score says little about this spec",
            ]
        );
    }

    #[test]
    fn one_suite_needs_no_name_and_several_do() {
        let one = [scored(
            vec![suite("Rust", 11, 1, 11)],
            vec![fault(&["Rust"])],
        )];
        assert_eq!(
            lines(&one),
            [
                "Strength: 11 of 12 faults noticed",
                "  Not noticed: `a ≤ 3` became `a < 3`",
                "    in Specs.Fee.evaluate, formal/Specs/Fee.lean:12",
                "    Caught by {\"a\":3}: the model gives {\"ok\":true}, the fault {\"ok\":false}",
                "    Add this input as a scenario, or as a line of specs/corpus/01-fee.jsonl.",
            ]
        );
        let mut two = [scored(
            vec![suite("Python", 12, 0, 12), suite("Rust", 11, 1, 11)],
            vec![fault(&["Rust"])],
        )];
        two[0].undecided = 2;
        two[0].untried = 1_015;
        let text = lines(&two);
        assert_eq!(
            text[0],
            "Strength: Python 12 of 12, Rust 11 of 12 faults noticed, 2 undecided, 1,015 not tried"
        );
        assert!(text[1].starts_with("  Not noticed by Rust: "), "{text:?}");
    }

    #[test]
    fn a_missing_score_says_why_and_long_lists_are_cut() {
        assert_eq!(lines(&[]), [""; 0]);
        let missing: Vec<_> = (0..7)
            .map(|index| SpecStrength::unavailable(format!("Specs.S{index}"), "a\n  b\u{1b}[0m"))
            .collect();
        let text = lines(&missing);
        assert_eq!(text[0], "No strength score for Specs.S0: a b\\u{1b}[0m");
        assert_eq!(text.len(), 6);
        assert_eq!(text[5], "and 2 more specs without a score");
        let many = [scored(
            vec![suite("Rust", 0, 8, 0)],
            vec![fault(&["Rust"]); 8],
        )];
        let last = lines(&many).pop().expect("a line");
        assert_eq!(last, "  and 3 more faults that were not noticed");
    }

    #[test]
    fn a_fault_that_did_not_run_is_named() {
        let undecided = |reason| FaultReport {
            status: FaultStatus::Undecided,
            reason: Some(reason),
            ..fault(&[])
        };
        let more = "  and 1 more faults that were not tested".to_owned();
        let mut faults = vec![
            undecided(Undecided::Rejected),
            undecided(Undecided::NoInput),
        ];
        faults.extend(vec![undecided(Undecided::Crashed); LISTED]);
        let text = lines(&[scored(vec![suite("Rust", 3, 0, 3)], faults)]);
        assert_eq!(
            text[1],
            "  Not tested, rejected by Lean: `a ≤ 3` became `a < 3`"
        );
        assert_eq!(
            text[2],
            "    in Specs.Fee.evaluate, formal/Specs/Fee.lean:12"
        );
        assert!(text.contains(&more), "{text:?}");
        assert_eq!(
            text[text.len() - 2..],
            [
                "    in Specs.Fee.evaluate, formal/Specs/Fee.lean:12",
                "  Undecided and left out: 1 without an input that shows a difference"
            ]
        );
    }

    #[test]
    fn a_fault_that_is_in_no_count_leaves_no_score() {
        let spec = SpecStrength {
            candidates: 9,
            undecided: 2,
            left_out: 1,
            harmless: 1,
            untried: 1,
            ..scored(vec![suite("Rust", 3, 2, 3)], Vec::new())
        };
        assert_eq!(spec.clone().counted(), Ok(spec.clone()));
        let lost = SpecStrength {
            candidates: 10,
            ..spec
        };
        assert_eq!(
            lost.counted(),
            Err("the model has 10 faults, but 9 are in the counts".into())
        );
    }

    #[test]
    fn a_fault_that_does_not_fit_is_named_with_its_place() {
        let unfit = FaultReport {
            status: FaultStatus::Undecided,
            reason: Some(Undecided::DoesNotFit),
            ..fault(&[])
        };
        let specs = [SpecStrength {
            undecided: 1,
            left_out: 1,
            min_percent: Some(100),
            ..scored(vec![suite("Rust", 6, 0, 6)], vec![unfit])
        }];
        let text = lines(&specs);
        assert_eq!(
            text[0],
            "Strength: 6 of 6 faults noticed; 1 more could not be tried and does not count"
        );
        assert_eq!(
            text[1..],
            [
                "  Every run notices at least 100% of the faults that count (`min_percent = 100`)",
                "  Undecided, not tried because it does not fit the types around it: `a ≤ 3` became `a < 3`",
                "    in Specs.Fee.evaluate, formal/Specs/Fee.lean:12",
                "  Undecided and left out: 1 that do not fit the types around them"
            ]
        );
    }

    #[test]
    fn undecided_faults_are_named_with_the_conditions_first() {
        let undecided = |change: &str| FaultReport {
            status: FaultStatus::Undecided,
            reason: Some(Undecided::NoInput),
            change: change.into(),
            ..fault(&[])
        };
        let mut faults = vec![undecided("`1` became `2`"); LISTED + 3];
        faults.push(undecided("the condition `a ≤ 3` became always false"));
        let mut specs = [SpecStrength {
            undecided: faults.len(),
            min_percent: Some(90),
            ..scored(vec![suite("Rust", 4, 0, 4)], faults)
        }];
        let text = lines(&specs);
        assert_eq!(
            text[1],
            "  Every run notices at least 100% of the faults that count (`min_percent = 90`)"
        );
        assert_eq!(
            text[2],
            "  Undecided: the condition `a ≤ 3` became always false"
        );
        assert_eq!(text[4], "  Undecided: `1` became `2`");
        let named = text.iter().filter(|line| line.starts_with("  Undecided: "));
        assert_eq!(named.count(), LISTED);
        assert_eq!(text[12], "  and 4 more undecided faults");

        specs[0].not_run = 1;
        assert!(!lines(&specs)[1].contains("Every run"));
    }

    #[test]
    fn a_part_without_a_compared_fault_reaches_no_threshold() {
        let spec = SpecStrength {
            undecided: 15,
            left_out: 13,
            untested_parts: vec![UntestedPart {
                reason: Untested::NoFault,
                kind: PartKind::Condition,
                part: "n ≥ 300".into(),
                definition: "Specs.Fee.top".into(),
                file: Some("formal/Specs/Fee.lean".into()),
                line: Some(19),
            }],
            ..scored(vec![suite("Rust", 6, 0, 6)], Vec::new())
        };
        assert_eq!(
            summary(std::slice::from_ref(&spec)).as_deref(),
            Some("6 of 6 faults noticed, 2 undecided; 13 more could not be tried and do not count")
        );
        let found = check(spec, 1);
        assert_eq!(found.below, [""; 0]);
        let [message] = found.unscored.as_slice() else {
            panic!("{found:?}");
        };
        assert!(
            message.starts_with("No fault in `n ≥ 300` could be compared")
                && message.contains("Specs.Fee.top, formal/Specs/Fee.lean:19")
                && message.contains("that returns `Bool`"),
            "{message}"
        );
    }

    #[test]
    fn a_limit_that_no_input_reaches_is_named_with_and_without_a_threshold() {
        let part = |reason, kind, part: &str| UntestedPart {
            reason,
            kind,
            part: part.into(),
            definition: "Specs.Quota.onHit".into(),
            file: Some("formal/Specs/Quota.lean".into()),
            line: Some(52),
        };
        let spec = SpecStrength {
            untested_parts: vec![
                part(Untested::NeverTrue, PartKind::Condition, "300 ≤ state.hits"),
                part(Untested::NeverFalse, PartKind::Condition, "a"),
                part(
                    Untested::NeverTaken,
                    PartKind::Case,
                    "case 1 of 2 of the `match` on `n`",
                ),
            ],
            ..scored(vec![suite("Rust", 6, 0, 6)], Vec::new())
        };
        assert_eq!(
            lines(std::slice::from_ref(&spec))[1..],
            [
                "  Not tested by any input: `300 ≤ state.hits` was never true",
                "    in Specs.Quota.onHit, formal/Specs/Quota.lean:52",
                "  Not tested by any input: `a` was never false",
                "    in Specs.Quota.onHit, formal/Specs/Quota.lean:52",
                "  Not tested by any input: case 1 of 2 of the `match` on `n` was never taken",
                "    in Specs.Quota.onHit, formal/Specs/Quota.lean:52",
            ]
        );
        let found = check(spec, 1);
        assert_eq!(found.unscored.len(), 3);
        assert!(
            found.unscored[0].starts_with(
                "No tested input reaches a place in the model: `300 ≤ state.hits` was never true."
            ) && found.unscored[0]
                .contains("Quota.lean:52. Add an input that gets there to specs/corpus/"),
            "{found:?}"
        );
        // A case can be there only because Lean asks for it.
        let removes = found.unscored.iter();
        let removes: Vec<_> = removes
            .map(|text| text.contains("If no input can get there, remove the condition."))
            .collect();
        assert_eq!(removes, [true, true, false]);
    }

    #[test]
    fn an_input_with_a_long_list_goes_into_the_corpus() {
        let advice = |items: usize| {
            let mut long = fault(&["Rust"]);
            let found = long.catching.as_mut().expect("catching");
            found.input = json!({"order": {"items": vec![1; items]}});
            lines(&[scored(vec![suite("Rust", 11, 1, 11)], vec![long])]).pop()
        };
        let short = "    Add this input as a scenario, or as a line of specs/corpus/01-fee.jsonl.";
        assert_eq!(advice(LONG_LIST).as_deref(), Some(short));
        let long = advice(LONG_LIST + 1).expect("advice");
        assert!(
            long.starts_with(
                "    Add this input as a line of specs/corpus/01-fee.jsonl. Its list is too long"
            ),
            "{long}"
        );
    }

    #[test]
    fn what_the_score_says_nothing_about_is_named_and_fails_nothing() {
        let part = |reason, kind, part: &str| UntestedPart {
            reason,
            kind,
            part: part.into(),
            definition: "Specs.Fee.evaluate".into(),
            file: None,
            line: None,
        };
        let spec = SpecStrength {
            not_covered: vec![
                part(Untested::NotChanged, PartKind::Call, "Nat.gcd a b"),
                part(Untested::NeverTrue, PartKind::Condition, "xs.isEmpty"),
            ],
            ..scored(vec![suite("Rust", 6, 0, 6)], Vec::new())
        };
        assert_eq!(
            lines(std::slice::from_ref(&spec))[1..],
            [
                "  Not changed: `Nat.gcd a b`",
                "    in Specs.Fee.evaluate",
                "  Not reached, which can be right: `xs.isEmpty` was never true",
                "    in Specs.Fee.evaluate",
            ]
        );
        assert_eq!(check(spec, 100), Shortfall::default());
    }

    #[test]
    fn the_advice_fits_the_part() {
        let advice = |kind| {
            let part = UntestedPart {
                reason: Untested::NoFault,
                kind,
                part: "x".into(),
                definition: "Specs.Fee.evaluate".into(),
                file: None,
                line: None,
            };
            no_test(&part, 90)
        };
        for (kind, own, others) in [
            (
                PartKind::Condition,
                "returns `Bool`",
                ["leave out", "slotCount"],
            ),
            (PartKind::Case, "leave out", ["returns `Bool`", "slotCount"]),
            (
                PartKind::Value,
                "slotCount",
                ["returns `Bool`", "same type"],
            ),
        ] {
            let message = advice(kind);
            assert!(message.contains(own), "{message}");
            assert!(
                !others.iter().any(|other| message.contains(other)),
                "{message}"
            );
        }
    }

    fn check(mut spec: SpecStrength, min_percent: u8) -> Shortfall {
        let modules = BTreeSet::from(["Specs.Fee".to_owned()]);
        spec.untried = 7;
        shortfall(&[spec], &modules, min_percent)
    }

    #[test]
    fn the_weakest_suite_decides_with_what_every_run_notices() {
        let spec = scored(
            vec![suite("Python", 4, 0, 3), suite("Rust", 4, 0, 1)],
            Vec::new(),
        );
        let found = check(spec.clone(), 34);
        assert_eq!(found.unscored, [""; 0]);
        let [below] = found.below.as_slice() else {
            panic!("{found:?}");
        };
        assert!(
            below.contains("\"Rust\"") && below.contains("1 of 3"),
            "{below}"
        );
        assert_eq!(check(spec.clone(), 33), Shortfall::default());

        // Nobody knows whether an input notices a fault that did not run.
        let hidden = SpecStrength {
            not_run: 1,
            undecided: 1,
            ..spec
        };
        let found = check(hidden, 33);
        assert_eq!(found.below.len(), 1);
        assert!(found.below[0].contains("1 of 4"), "{found:?}");
        assert!(found.below[0].contains("1 of which"), "{found:?}");
    }

    #[test]
    fn a_spec_without_a_percentage_does_not_reach_any_threshold() {
        let decided = |count| SpecStrength {
            decided_every_run: count,
            undecided: 4,
            ..scored(vec![suite("Rust", 2, 0, 0)], Vec::new())
        };
        let no_faults = SpecStrength {
            status: StrengthStatus::NoFaults,
            ..scored(Vec::new(), Vec::new())
        };
        for (spec, reason) in [
            (
                SpecStrength::unavailable("Specs.Fee".into(), "it crashed"),
                "it crashed",
            ),
            (no_faults, "no small fault"),
            (decided(Some(0)), "change from run to run"),
            (decided(None), "by hand"),
            (
                SpecStrength::unavailable("Specs.Other".into(), ""),
                "no suite compared it",
            ),
        ] {
            let found = check(spec, 0);
            assert_eq!(found.below, [""; 0]);
            assert_eq!(found.unscored.len(), 1);
            assert!(found.unscored[0].contains(reason), "{found:?}");
        }
    }

    #[test]
    fn a_cut_report_never_shows_half_an_input() {
        let mut spec = scored(vec![suite("Rust", 0, 3, 0)], vec![fault(&["Rust"]); 3]);
        spec.shrink(8, 2);
        assert_eq!(spec.faults.len(), 2);
        assert_eq!(spec.faults[0].catching, None);
    }
}
