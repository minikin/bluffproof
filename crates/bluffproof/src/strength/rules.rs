//! The faults of the strength score that no rule and no scenario contradicts. Each one is an
//! answer that the rules leave open, which may be what the author wants.

use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};
use serde_json::Value;

use super::{SpecStrength, VALUE, place};
use crate::report::{clip_line, group_digits};

/// How many gaps the text shows, for one spec and for all.
const LISTED_PER_SPEC: usize = 2;
const LISTED: usize = 4;
const OUT_OF_TIME: &str = "the time ran out. Another run may check them.";

/// Whether the rules and scenarios of one spec notice the faults that every run shows.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct RuleCheck {
    /// Why nothing was checked.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) reason: Option<String>,
    /// How many inputs the statements were tried with.
    pub(crate) inputs: usize,
    /// The faults for which a theorem or a scenario is false.
    pub(crate) contradicted: usize,
    /// The faults that no tried values contradict.
    pub(crate) accepted: usize,
    /// The faults that only a statement which cannot be evaluated, or takes too many steps, may
    /// contradict.
    pub(crate) unclear: usize,
    /// The faults that were not checked: those without an input that every run compares or builds,
    /// those that the score left out, and those of `out_of_time`.
    pub(crate) untried: usize,
    /// The faults that a limit of time left out. Another run may check them.
    pub(crate) out_of_time: usize,
    /// One accepted fault for each set of changed fields.
    pub(crate) gaps: Vec<RuleGap>,
    /// The statements that were not evaluated, or only in part.
    pub(crate) unread: Vec<Unread>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct RuleGap {
    /// What was changed, in words.
    pub(crate) change: String,
    pub(crate) definition: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) file: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) line: Option<usize>,
    /// An input for which the fault changes the answer.
    pub(crate) input: Value,
    /// What the model gives.
    pub(crate) model: Value,
    /// What the model with the fault gives.
    pub(crate) fault: Value,
    /// The fields of the answer that differ, or none when the answer has no fields.
    pub(crate) fields: Vec<String>,
    /// The theorems that some other value of a field that differs makes false for the input.
    pub(crate) theorems: Vec<AppliedTheorem>,
    /// How many other accepted faults change the same fields.
    pub(crate) similar: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct AppliedTheorem {
    pub(crate) theorem: String,
    pub(crate) line: usize,
    /// The title of the rule that it states.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) rule: Option<String>,
}

/// A statement that Lean cannot evaluate. A scenario has no theorem.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct Unread {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) theorem: Option<String>,
    pub(crate) line: usize,
    pub(crate) reason: String,
}

impl RuleCheck {
    pub(crate) fn unavailable(reason: &str) -> Self {
        Self {
            reason: Some(reason.split_whitespace().collect::<Vec<_>>().join(" ")),
            ..Self::default()
        }
    }

    pub(super) fn shrink(&mut self, bytes: usize, items: usize) {
        if let Some(reason) = &mut self.reason {
            *reason = clip_line(reason, bytes);
        }
        self.unread.truncate(items);
        for unread in &mut self.unread {
            unread.reason = clip_line(&unread.reason, bytes);
        }
        // Half an input or answer would mislead.
        self.gaps.retain(|gap| {
            let values = [&gap.input, &gap.model, &gap.fault];
            values.iter().all(|value| value.to_string().len() <= bytes)
        });
        self.gaps.truncate(items);
        for gap in &mut self.gaps {
            gap.change = clip_line(&gap.change, bytes);
            gap.definition = clip_line(&gap.definition, bytes);
            gap.fields.truncate(items);
            gap.theorems.truncate(items);
        }
    }
}

/// The top-level fields whose values differ.
pub(crate) fn changed_fields(model: &Value, fault: &Value) -> Vec<String> {
    let (Some(model), Some(fault)) = (model.as_object(), fault.as_object()) else {
        return Vec::new();
    };
    let names: BTreeSet<_> = model.keys().chain(fault.keys()).collect();
    names
        .into_iter()
        .filter(|name| model.get(*name) != fault.get(*name))
        .cloned()
        .collect()
}

/// Keeps the fault with the shortest input for each set of changed fields. A gap that a theorem
/// talks about comes first, because its statement may say less than its rule.
pub(crate) fn grouped(mut gaps: Vec<RuleGap>) -> Vec<RuleGap> {
    // Stable, so that equal ones keep the order of the program.
    gaps.sort_by_cached_key(|gap| (gap.input.to_string().len(), gap.change.len()));
    let mut kept: Vec<RuleGap> = Vec::new();
    for gap in gaps {
        match kept.iter_mut().find(|known| known.fields == gap.fields) {
            Some(known) => known.similar += 1,
            None => kept.push(gap),
        }
    }
    kept.sort_by_key(|gap| (gap.theorems.is_empty(), std::cmp::Reverse(gap.similar)));
    kept
}

/// The gaps, best first, and what was not checked.
pub(super) fn lines(specs: &[SpecStrength]) -> Vec<String> {
    let mut lines = gaps_lines(specs);
    lines.extend(unknown_line(specs));
    let unchecked = |spec: &SpecStrength| {
        let rules = spec.rules.as_ref()?;
        let (faults, reason) = match (&rules.reason, rules.out_of_time) {
            (Some(reason), _) => ("the faults".into(), clip_line(reason, VALUE)),
            (None, 0) => return None,
            (None, 1) => ("1 fault".into(), OUT_OF_TIME.into()),
            (None, count) => (
                format!("{} faults", group_digits(count)),
                OUT_OF_TIME.into(),
            ),
        };
        Some(format!(
            "  Not checked whether the rules of {} exclude {faults}: {reason}",
            clip_line(&spec.module_name, 80)
        ))
    };
    let missing: Vec<_> = specs.iter().filter_map(unchecked).collect();
    lines.extend(missing.iter().take(LISTED).cloned());
    if missing.len() > LISTED {
        let more = group_digits(missing.len() - LISTED);
        lines.push(format!(
            "  and {more} more specs whose rules were not all checked"
        ));
    }
    lines
}

/// How many faults have no answer. Without this, no warning would look like a good result.
fn unknown_line(specs: &[SpecStrength]) -> Option<String> {
    let checks = || specs.iter().filter_map(|spec| spec.rules.as_ref());
    let unclear: usize = checks().map(|check| check.unclear).sum();
    let untried: usize = checks().map(|check| check.untried).sum();
    let all = unclear + untried;
    let faults = if all == 1 { "fault" } else { "faults" };
    (all > 0).then(|| {
        format!(
            "  Not known whether the rules exclude {} {faults}: {} unclear, {} untried. --format json has the causes.",
            group_digits(all),
            group_digits(unclear),
            group_digits(untried)
        )
    })
}

fn gaps_lines(specs: &[SpecStrength]) -> Vec<String> {
    let checks = || specs.iter().filter_map(|spec| spec.rules.as_ref());
    let all: usize = checks().map(|check| check.gaps.len()).sum();
    if all == 0 {
        return Vec::new();
    }
    let mut lines = vec![
        "  No rule or scenario excludes these faults. All were tried together, as far as the tried inputs show:".into(),
    ];
    let gaps = checks().flat_map(|check| check.gaps.iter().take(LISTED_PER_SPEC));
    let shown: Vec<_> = gaps.take(LISTED).collect();
    for gap in &shown {
        gap_lines(gap, &mut lines);
    }
    if all > shown.len() {
        let more = group_digits(all - shown.len());
        lines.push(format!("    and {more} more, listed by --format json"));
    }
    lines.push("    Is the second answer wrong? Then a rule or its proof is too weak: tell your agent which answer is right.".into());
    lines.push("    Is it fine? Then there is nothing to do. The owner of the feature decides this, not an agent.".into());
    lines
}

fn gap_lines(gap: &RuleGap, lines: &mut Vec<String>) {
    lines.push(format!("    {}", clip_line(&gap.change, 2 * VALUE)));
    let place = place(&gap.definition, gap.file.as_deref(), gap.line);
    lines.push(format!("      in {}", clip_line(&place, VALUE)));
    let shown = |value: &Value| clip_line(&value.to_string(), VALUE);
    lines.push(format!(
        "      For {}: the model gives {}, the fault {}",
        shown(&gap.input),
        shown(&gap.differing(&gap.model)),
        shown(&gap.differing(&gap.fault))
    ));
    lines.push(format!("      {}", clip_line(&gap.reading(), 2 * VALUE)));
}

impl RuleGap {
    /// The part of an answer that differs.
    fn differing(&self, answer: &Value) -> Value {
        let Some(answer) = answer.as_object().filter(|_| !self.fields.is_empty()) else {
            return answer.clone();
        };
        let fields = self.fields.iter();
        let fields = fields.filter_map(|name| Some((name.clone(), answer.get(name)?.clone())));
        Value::Object(fields.collect())
    }

    /// Which theorems allow both answers.
    fn reading(&self) -> String {
        let named = |found: &AppliedTheorem| match &found.rule {
            Some(rule) => format!("rule {rule:?} (line {})", found.line),
            None => format!("theorem {} (line {})", found.theorem, found.line),
        };
        // The theorem of a rule says more about the feature than a lemma.
        let rules = || self.theorems.iter().filter(|found| found.rule.is_some());
        let found: Vec<_> = if rules().next().is_some() {
            rules().map(named).collect()
        } else {
            self.theorems.iter().map(named).collect()
        };
        let fields: Vec<_> = self.fields.iter().map(|name| format!("`{name}`")).collect();
        match (found.as_slice(), fields.as_slice()) {
            ([], []) => {
                "No theorem about `evaluate` was found that limits the answer for this input."
                    .into()
            }
            ([], fields) => format!(
                "No theorem about `evaluate` was found that limits {} for this input.",
                fields.join(" or ")
            ),
            ([one], _) => {
                let mut one = one.clone();
                one[..1].make_ascii_uppercase();
                format!("{one} allows both answers.")
            }
            ([one, more @ ..], _) => {
                format!(
                    "Together, {one} and {} more allow both answers.",
                    more.len()
                )
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    fn gap(input: Value, model: Value, fault: Value, rules: &[&str]) -> RuleGap {
        RuleGap {
            change: "`a ≤ 3` became `a < 3`".into(),
            definition: "Specs.Fee.evaluate".into(),
            file: Some("formal/Specs/Fee.lean".into()),
            line: Some(12),
            fields: changed_fields(&model, &fault),
            input,
            model,
            fault,
            theorems: rules
                .iter()
                .map(|&rule| AppliedTheorem {
                    theorem: "Specs.Fee.rule".into(),
                    line: 40,
                    rule: Some(rule.into()),
                })
                .collect(),
            similar: 0,
        }
    }

    fn checked(gaps: Vec<RuleGap>) -> SpecStrength {
        let mut spec = SpecStrength::unavailable("Specs.Fee".into(), "");
        spec.rules = Some(RuleCheck {
            gaps: grouped(gaps),
            ..RuleCheck::default()
        });
        spec
    }

    #[test]
    fn a_gap_shows_what_differs_and_the_rule_that_allows_it() {
        let model = json!({"fee": 4, "ok": true});
        let fault = json!({"fee": 0, "ok": true});
        let gaps = vec![
            gap(
                json!({"a": 100}),
                model.clone(),
                fault.clone(),
                &["At most 20"],
            ),
            gap(json!({"a": 1}), model, fault, &["At most 20", "Never free"]),
        ];
        let text = lines(&[checked(gaps)]);
        assert_eq!(
            text[..5],
            [
                "  No rule or scenario excludes these faults. All were tried together, as far as the tried inputs show:",
                "    `a ≤ 3` became `a < 3`",
                "      in Specs.Fee.evaluate, formal/Specs/Fee.lean:12",
                "      For {\"a\":1}: the model gives {\"fee\":4}, the fault {\"fee\":0}",
                "      Together, rule \"At most 20\" (line 40) and 1 more allow both answers.",
            ]
        );
        assert_eq!(text.len(), 7, "{text:?}");
    }

    #[test]
    fn a_field_that_no_theorem_mentions_comes_after_one_that_a_rule_allows() {
        let gaps = vec![
            gap(json!(1), json!({"x": 1}), json!({"x": 2}), &[]),
            gap(json!(1), json!({"x": 1}), json!({"x": 3}), &[]),
            gap(json!(22), json!({"y": 1}), json!({"y": 2}), &["Y"]),
            gap(json!(333), json!(1), json!(2), &[]),
        ];
        let found = grouped(gaps);
        let order: Vec<_> = found
            .iter()
            .map(|gap| (gap.fields.join(","), gap.similar))
            .collect();
        let expected = [("y", 0), ("x", 1), ("", 0)].map(|(name, count)| (name.to_owned(), count));
        assert_eq!(order, expected);
        assert_eq!(
            found[1].reading(),
            "No theorem about `evaluate` was found that limits `x` for this input."
        );
        let text = lines(&[checked(found)]);
        assert!(text.contains(&"    and 1 more, listed by --format json".to_owned()));
    }

    #[test]
    fn nothing_found_says_nothing_and_an_unfinished_check_says_so() {
        assert_eq!(lines(&[checked(Vec::new())]), [""; 0]);
        let mut spec = checked(Vec::new());
        spec.rules = Some(RuleCheck::unavailable("it\n  crashed"));
        let mut late = checked(Vec::new());
        late.rules.as_mut().expect("rules").out_of_time = 3;
        assert_eq!(
            lines(&[spec, late]),
            [
                "  Not checked whether the rules of Specs.Fee exclude the faults: it crashed",
                "  Not checked whether the rules of Specs.Fee exclude 3 faults: the time ran out. Another run may check them.",
            ]
        );
    }

    #[test]
    fn faults_without_an_answer_are_counted_in_one_line() {
        let mut specs = [checked(Vec::new()), checked(Vec::new())];
        for spec in &mut specs {
            let rules = spec.rules.as_mut().expect("rules");
            (rules.unclear, rules.untried) = (2, 600);
        }
        assert_eq!(
            lines(&specs),
            [
                "  Not known whether the rules exclude 1,204 faults: 4 unclear, 1,200 untried. --format json has the causes."
            ]
        );
    }

    #[test]
    fn a_short_report_keeps_no_half_answer() {
        let long = json!({"text": "x".repeat(500)});
        let mut check = RuleCheck {
            gaps: vec![
                gap(long, json!(1), json!(2), &[]),
                gap(json!(1), json!(1), json!(2), &[]),
            ],
            ..RuleCheck::default()
        };
        check.shrink(200, 5);
        assert_eq!(check.gaps.len(), 1);
        assert_eq!(check.gaps[0].input, json!(1));
    }
}
