//! The strength score in the reports: how many small faults in the model the inputs that the
//! suites compared would notice. `verify::strength` computes it.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::report::{clip_line, group_digits};
use crate::spec_diff::sanitize;

const LISTED: usize = 5;
const VALUE: usize = 300;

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
    /// The faults that no tried input tells from the model.
    pub(crate) undecided: usize,
    /// The faults that were not tried because there are so many.
    pub(crate) untried: usize,
    /// The faults that a suite missed or that are undecided.
    pub(crate) faults: Vec<FaultReport>,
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

impl SuiteStrength {
    fn sure(&self) -> usize {
        self.noticed_every_run.unwrap_or(self.noticed)
    }

    /// The share of the faults that every run notices as far as that is known, rounded down.
    pub(crate) fn percent(&self) -> Option<usize> {
        (self.sure() * 100).checked_div(self.noticed + self.missed)
    }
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
    /// Lean cannot compile the model with the fault.
    NotBuilt,
    /// The model with the fault crashed, or ran out of memory.
    Crashed,
}

impl Undecided {
    const fn text(self) -> &'static str {
        match self {
            Self::NoInput => "without an input that shows a difference",
            Self::DidNotFinish => "did not finish",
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
    pub(crate) fn unavailable(module_name: String, reason: &str) -> Self {
        let reason = reason.split_whitespace().collect::<Vec<_>>().join(" ");
        Self {
            module_name,
            status: StrengthStatus::Unavailable,
            reason: Some(reason),
            suites: Vec::new(),
            undecided: 0,
            untried: 0,
            faults: Vec::new(),
        }
    }

    pub(crate) fn shrink(&mut self, bytes: usize, items: usize) {
        self.module_name = clip_line(&self.module_name, bytes);
        if let Some(reason) = &mut self.reason {
            *reason = clip_line(reason, bytes);
        }
        self.suites.truncate(items);
        self.faults.truncate(items);
        for fault in &mut self.faults {
            fault.shrink(bytes, items);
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
        match (&self.file, self.line) {
            (Some(file), Some(line)) => format!("{}, {file}:{line}", self.definition),
            (Some(file), None) => format!("{}, {file}", self.definition),
            _ => self.definition.clone(),
        }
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
    let undecided: usize = specs.iter().map(|spec| spec.undecided).sum();
    if undecided > 0 {
        let _ = write!(text, ", {} undecided", group_digits(undecided));
    }
    let untried: usize = specs.iter().map(|spec| spec.untried).sum();
    if untried > 0 {
        let _ = write!(text, ", {} not tried", group_digits(untried));
    }
    Some(text)
}

/// The score, the faults that a suite missed and the specs without a score, one line each.
pub(crate) fn lines(specs: &[SpecStrength]) -> Vec<String> {
    let mut lines = Vec::new();
    if let Some(summary) = summary(specs) {
        lines.push(format!("Strength: {summary}"));
        missed_lines(specs, &mut lines);
        lines.extend(undecided_line(specs));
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
                Some(file) => {
                    format!("    Add this input as a scenario, or as a line of {file}.")
                }
                None => "    Add this input to the suite.".into(),
            });
        }
    }
    lines.extend(more(missed.len(), "faults that were not noticed", "  "));
}

fn undecided_line(specs: &[SpecStrength]) -> Option<String> {
    let mut reasons: BTreeMap<&str, usize> = BTreeMap::new();
    for reason in specs
        .iter()
        .flat_map(|spec| &spec.faults)
        .filter_map(|fault| fault.reason)
    {
        *reasons.entry(reason.text()).or_default() += 1;
    }
    let parts: Vec<_> = reasons
        .iter()
        .map(|(reason, count)| format!("{} {reason}", group_digits(*count)))
        .collect();
    (!parts.is_empty()).then(|| format!("  Undecided: {}", parts.join(", ")))
}

/// The first line of each score below `min_percent`. A spec without a score or without faults
/// says nothing about the suites.
pub(crate) fn below(specs: &[SpecStrength], min_percent: u8) -> Vec<String> {
    let scores = specs
        .iter()
        .flat_map(|spec| spec.suites.iter().map(move |suite| (spec, suite)));
    scores
        .filter_map(|(spec, suite)| {
            let percent = suite.percent()?;
            (percent < usize::from(min_percent)).then(|| {
                let every_run = suite.noticed_every_run.map_or("", |_| " in every run");
                format!(
                    "The inputs that suite {:?} compares{every_run} notice {} of {} faults in {} ({percent}%), below `min_percent = {min_percent}`",
                    suite.suite,
                    suite.sure(),
                    suite.noticed + suite.missed,
                    spec.module_name
                )
            })
        })
        .collect()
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
            suites,
            undecided: 0,
            untried: 0,
            faults,
        }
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
    fn only_scores_count_toward_a_threshold_and_the_weakest_suite_decides() {
        let mut specs = vec![
            SpecStrength::unavailable("Specs.A".into(), "no"),
            scored(vec![suite("Rust", 0, 0, 0)], Vec::new()),
            scored(vec![suite("Python", 3, 0, 3)], Vec::new()),
        ];
        assert_eq!(below(&specs, 100), [""; 0]);
        // Two of the noticed faults were noticed by inputs that the next run may not have.
        specs.push(scored(
            vec![suite("Python", 3, 0, 3), suite("Rust", 3, 0, 1)],
            Vec::new(),
        ));
        let unknown = SuiteStrength {
            noticed_every_run: None,
            ..suite("Web", 3, 0, 0)
        };
        specs.push(scored(vec![unknown], Vec::new()));
        let found = below(&specs, 34);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(
            found[0].contains("\"Rust\"") && found[0].contains("1 of 3"),
            "{found:?}"
        );
        assert_eq!(below(&specs, 33), [""; 0]);
    }

    #[test]
    fn a_cut_report_never_shows_half_an_input() {
        let mut spec = scored(vec![suite("Rust", 0, 3, 0)], vec![fault(&["Rust"]); 3]);
        spec.shrink(8, 2);
        assert_eq!(spec.faults.len(), 2);
        assert_eq!(spec.faults[0].catching, None);
    }
}
