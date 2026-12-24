//! Reads what the check of the rules says about each fault. It runs after the score of a spec is
//! complete, so whatever goes wrong here costs only this check.

use std::collections::BTreeMap;

use serde::Deserialize;
use serde_json::{Value, json};

use super::{
    Context, Ending, FaultRecord, FoundRecord, Job, Verdict, canonical_json, confirm, describe,
    source,
};
use crate::lean_audit::{bdd_rules, check_bdd_theorems};
use crate::strength::rules::{AppliedTheorem, RuleCheck, RuleGap, Unread, changed_fields, grouped};

/// The records of one spec.
#[derive(Default)]
pub(super) struct Run {
    started: bool,
    /// The fault that the program checks.
    checking: Option<usize>,
    /// Whether this process has judged no other fault.
    is_first: bool,
    judged: BTreeMap<usize, Judgement>,
    naming: Naming,
    gaps: Vec<GapRecord>,
    outcome: Option<Result<Statements, String>>,
    /// Whether another process has to go on.
    resumes: bool,
}

/// The search for the theorems about an accepted fault. It tries answers that no fault gives.
#[derive(Default, PartialEq, Eq)]
enum Naming {
    #[default]
    Idle,
    Running,
    /// It has ended a process, so no other one does it for this spec.
    Failed,
}

/// What the statements say about a fault.
#[derive(Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "camelCase")]
enum Judgement {
    Contradicted,
    Accepted,
    Unclear,
    OutOfTime,
}

/// A fault that no statement contradicted.
#[derive(Clone, Deserialize)]
struct GapRecord {
    index: usize,
    input: Value,
    model: Value,
    fault: Value,
    #[serde(default)]
    applying: Vec<Applying>,
}

#[derive(Deserialize)]
struct NamedRecord {
    index: usize,
    /// None when the search did not end. The gap then keeps every theorem about its input.
    applying: Option<Vec<Applying>>,
}

/// A theorem that another answer for the input that shows the fault would make false.
#[derive(Clone, Deserialize)]
struct Applying {
    theorem: String,
    line: usize,
    /// The fields of the answer whose other values do that.
    fields: Vec<String>,
    /// The same for an answer without fields.
    whole: bool,
}

#[derive(Clone, Default, Deserialize)]
struct Statements {
    inputs: usize,
    unread: Vec<Unread>,
}

#[derive(Deserialize)]
struct JudgedRecord {
    index: usize,
    result: Judgement,
}

impl Run {
    pub(super) fn note(&mut self, kind: &str, record: Value) {
        if let Err(reason) = self.read(kind, record) {
            self.outcome = Some(Err(reason));
        }
    }

    fn read(&mut self, kind: &str, record: Value) -> Result<(), String> {
        match kind {
            "rules" => {
                self.started = true;
                self.is_first = true;
            }
            "checking" => self.checking = Some(super::number(&record, "index")?),
            "gap" => self.gaps.push(super::parse(record)?),
            "judged" | "naming" | "named" => self.read_fault(kind, record)?,
            "unruled" => return Err(record["reason"].as_str().unwrap_or_default().to_owned()),
            "ruled" if self.outcome.is_none() => {
                self.outcome = Some(Ok(super::parse(record)?));
                self.resumes = false;
            }
            _ => {}
        }
        Ok(())
    }

    fn read_fault(&mut self, kind: &str, record: Value) -> Result<(), String> {
        if kind == "naming" {
            self.naming = Naming::Running;
            return Ok(());
        }
        if kind == "judged" {
            let JudgedRecord { index, result } = super::parse(record)?;
            self.judged.insert(index, result);
            self.checking = None;
            self.is_first = false;
            return Ok(());
        }
        let NamedRecord { index, applying } = super::parse(record)?;
        self.naming = Naming::Idle;
        let gap = self.gaps.iter_mut().find(|gap| gap.index == index);
        if let (Some(gap), Some(applying)) = (gap, applying) {
            gap.applying = applying;
        }
        Ok(())
    }

    /// Whether the program still has to check faults of a spec whose score is complete.
    pub(super) fn resumes(&self) -> bool {
        self.resumes && self.outcome.is_none()
    }

    /// Whether the program should look for the theorems about an accepted fault.
    pub(super) fn names(&self) -> bool {
        self.naming != Naming::Failed
    }

    pub(super) fn fail(&mut self, reason: &str) {
        self.outcome = Some(Err(reason.to_owned()));
    }

    /// Notes that the process ended. Returns whether that was in the middle of this check. A fault
    /// that ends it costs only itself.
    pub(super) fn interrupted(&mut self, ending: &Ending, errors: &str) -> bool {
        let running = (self.started || self.resumes) && self.outcome.is_none();
        if !running {
            return false;
        }
        if self.naming == Naming::Running {
            self.naming = Naming::Failed;
            self.started = false;
            self.resumes = true;
            return true;
        }
        let Some(index) = self.checking.take() else {
            self.outcome = Some(Err(super::describe_ending(ending, errors)));
            return true;
        };
        self.started = false;
        self.resumes = true;
        self.gaps.retain(|gap| gap.index != index);
        match ending {
            Ending::Silent | Ending::UnitTooLong => {
                self.judged.insert(index, Judgement::OutOfTime);
            }
            _ if self.is_first => {
                self.judged.insert(index, Judgement::Unclear);
            }
            // What earlier faults left in memory may be the cause, so it gets a process of its own.
            _ => {}
        }
        true
    }

    /// The faults that still have to be checked.
    pub(super) fn pending(&self, faults: &[(FaultRecord, Verdict)]) -> Value {
        let faults = shown(faults).filter(|(fault, _)| !self.judged.contains_key(&fault.index));
        faults
            .map(|(fault, found)| json!({"index": fault.index, "input": found.input}))
            .collect()
    }
}

/// The faults for which every run finds the same input. A later process checks the rules with
/// those of an earlier one too.
fn shown(faults: &[(FaultRecord, Verdict)]) -> impl Iterator<Item = (&FaultRecord, &FoundRecord)> {
    faults.iter().filter_map(|(fault, verdict)| match verdict {
        Verdict::Found(found) if found.repeatable => Some((fault, &**found)),
        _ => None,
    })
}

/// What the check says about a spec, or `None` when it did not start.
pub(super) fn report(context: &Context<'_>, job: &Job, run: &super::Run) -> Option<RuleCheck> {
    let statements = match run.rules.outcome.clone()? {
        Ok(statements) => statements,
        Err(reason) => return Some(RuleCheck::unavailable(&reason)),
    };
    // The answers to the compared inputs are the oracle's already.
    let asked = run.rules.gaps.iter().map(|gap| (&gap.input, &gap.model));
    let mut asked = asked
        .filter(|(input, _)| !job.inputs.contains_key(&canonical_json(input)))
        .peekable();
    if asked.peek().is_some()
        && let Err(reason) = confirm(context, &job.route, asked)
    {
        return Some(RuleCheck::unavailable(&reason));
    }
    let titles = titles(context, job);
    let gaps = run.rules.gaps.iter().filter_map(|gap| {
        let (fault, _) = run.faults.iter().find(|(it, _)| it.index == gap.index)?;
        Some(describe_gap(context, fault, gap, &titles))
    });
    let count = |result| {
        let judged = run.rules.judged.values();
        judged.filter(|&&judged| judged == result).count()
    };
    let (contradicted, accepted, unclear) = (
        count(Judgement::Contradicted),
        count(Judgement::Accepted),
        count(Judgement::Unclear),
    );
    Some(RuleCheck {
        reason: None,
        inputs: statements.inputs,
        contradicted,
        accepted,
        unclear,
        untried: run
            .found
            .saturating_sub(run.harmless + contradicted + accepted + unclear),
        out_of_time: count(Judgement::OutOfTime),
        gaps: grouped(gaps.collect()),
        unread: statements.unread,
    })
}

/// The theorem and the title of each rule.
fn titles(context: &Context<'_>, job: &Job) -> Vec<(String, String)> {
    let Some(rules) = &job.rules else {
        return Vec::new();
    };
    let module = job.module.strip_prefix("Specs.").unwrap_or(&job.module);
    let theorems = source(context, &job.module)
        .and_then(|(_, text)| check_bdd_theorems(&text, module, rules).ok())
        .unwrap_or_default();
    let titles = bdd_rules(rules).map(|(_, title, _)| title.to_owned());
    theorems.into_iter().zip(titles).collect()
}

fn describe_gap(
    context: &Context<'_>,
    fault: &FaultRecord,
    gap: &GapRecord,
    titles: &[(String, String)],
) -> RuleGap {
    let place = describe(context, fault);
    let fields = changed_fields(&gap.model, &gap.fault);
    let about = |theorem: &&Applying| {
        theorem.whole || theorem.fields.iter().any(|field| fields.contains(field))
    };
    let theorems = gap.applying.iter().filter(about).map(|found| {
        let rule = titles.iter().find(|(name, _)| *name == found.theorem);
        AppliedTheorem {
            theorem: found.theorem.clone(),
            line: found.line,
            rule: rule.map(|(_, title)| title.clone()),
        }
    });
    RuleGap {
        theorems: theorems.collect(),
        change: place.change,
        definition: place.definition,
        file: place.file,
        line: place.line,
        input: gap.input.clone(),
        model: gap.model.clone(),
        fault: gap.fault.clone(),
        fields,
        similar: 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_process_that_ends_during_the_check_or_a_bad_record_costs_only_the_check() {
        let mut run = Run::default();
        assert!(!run.interrupted(&Ending::Silent, ""), "it had not started");
        run.note("rules", json!({}));
        assert!(run.interrupted(&Ending::Silent, "stuck"));
        let reason = run.outcome.clone().and_then(Result::err).expect("reason");
        assert_eq!(reason, "the program printed nothing for 30 seconds: stuck");
        assert!(!run.interrupted(&Ending::Silent, ""), "it has a result");

        let mut run = Run::default();
        run.note("rules", json!({}));
        run.note("gap", json!({"index": "no number"}));
        run.note("ruled", json!({"inputs": 1, "unread": []}));
        assert!(matches!(run.outcome, Some(Err(_))), "a gap was lost");
    }

    #[test]
    fn only_a_search_that_ended_says_that_no_theorem_limits_the_answer() {
        let mut run = Run::default();
        let applying = json!([{"theorem": "Specs.Fee.a", "line": 1, "fields": [], "whole": true}]);
        for index in [1, 2, 3] {
            let mut gap = json!({"index": index, "input": {}, "model": {}, "fault": {}});
            gap["applying"] = applying.clone();
            run.note("gap", gap);
            run.note("naming", json!({"index": index}));
            match index {
                1 => run.note("named", json!({"index": index, "applying": []})),
                2 => run.note("named", json!({"index": index, "applying": null})),
                _ => {}
            }
        }
        assert!(run.outcome.is_none(), "a record was not read");
        let named: Vec<_> = run.gaps.iter().map(|gap| gap.applying.len()).collect();
        assert_eq!(named, [0, 1, 1]);
    }

    #[test]
    fn a_fault_that_ends_the_process_twice_costs_only_itself() {
        let mut run = Run::default();
        run.note("rules", json!({}));
        for index in [3, 4] {
            run.note("checking", json!({"index": index}));
            if index == 3 {
                run.note("judged", json!({"index": 3, "result": "contradicted"}));
            }
        }
        assert!(run.interrupted(&Ending::Silent, "") && run.resumes());
        assert!(run.judged[&4] == Judgement::OutOfTime, "a limit of time");

        let crash = Ending::TooMuchMemory;
        run.note("rules", json!({}));
        run.note("checking", json!({"index": 5}));
        run.note("judged", json!({"index": 5, "result": "accepted"}));
        run.note("checking", json!({"index": 6}));
        assert!(run.interrupted(&crash, "") && run.resumes());
        assert!(!run.judged.contains_key(&6), "it gets a second try");
        run.note("rules", json!({}));
        run.note("checking", json!({"index": 6}));
        assert!(run.interrupted(&crash, "") && run.resumes());
        assert!(run.judged[&6] == Judgement::Unclear);

        run.note("rules", json!({}));
        run.note("checking", json!({"index": 7}));
        let gap = json!({"index": 7, "input": {}, "model": {}, "fault": {}});
        run.note("gap", gap);
        run.note("judged", json!({"index": 7, "result": "accepted"}));
        run.note("naming", json!({"index": 7}));
        assert!(run.names() && run.interrupted(&crash, "") && run.resumes());
        assert!(run.judged[&7] == Judgement::Accepted && run.gaps.len() == 1);
        assert!(!run.names(), "it does not try that again");

        // It ends before the check starts again.
        assert!(run.interrupted(&crash, "") && !run.resumes());
        assert!(matches!(run.outcome, Some(Err(_))));
    }
}
