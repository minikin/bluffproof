//! Compares one feature with one adapter: every planned input, some of them again, and on a
//! failure ever simpler inputs.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::hash::{BuildHasher as _, RandomState};
use std::sync::atomic::Ordering;
use std::time::{Duration, Instant};

use serde_json::{Value, json};

use super::super::parity::{TrustedOracle, VerifiedComparisons, canonical_json};
use super::plan::{Case, Expected, Plan};
use super::wire::{Answer, Connection, Lost, SuiteState};
use crate::diagnostics::{KEEPS_STATE, PROCESS_ENDED};
use crate::gherkin::machine::sequences;
use crate::gherkin::sampler::simpler_inputs;
use crate::sequence_text::LEAKED;

/// How many earlier inputs an adapter gets again, in the opposite order.
const REPEATED: usize = 50;
const MAX_SIMPLER: usize = 10_000;
const MAX_SIMPLIFYING: Duration = Duration::from_secs(20);
/// The oracle answers simpler inputs in groups, the first ones in a small one.
const FIRST_GROUP: usize = 16;
const LAST_GROUP: usize = 512;

/// How the comparison with one adapter ended.
pub(super) enum Verdict {
    Passed(VerifiedComparisons),
    Counterexample {
        /// The input, unless another run can pass it: then it is not worth keeping.
        input: Option<Value>,
        detail: String,
    },
    /// The adapter did not do its part, so nothing is known about the code.
    Broken(String),
    /// The suite was killed for another reason, which the suite's own error tells.
    Killed,
}

/// A comparison that ends the session at once.
enum Stop {
    /// The process ended, or did not answer, with this input. No other input can follow.
    Died(String, &'static str),
    Broken(String),
    Killed,
}

/// An input on which the adapter and the model differ.
#[derive(Clone)]
struct Difference {
    input: String,
    expected: Expected,
    actual: String,
    note: Option<&'static str>,
}

impl Difference {
    fn ended_the_session(&self) -> bool {
        matches!(self.note, Some(PROCESS_ENDED | NO_ANSWER))
    }
}

const NO_ANSWER: &str =
    "This input is as it was found, because no simpler one can be tried after the process is gone.";

/// How many sequences that agreed go to the adapter again when one differs.
const LEAK_CHECKS: usize = 10;
/// How many times the shortened sequence has to fail again.
const RECHECKS: usize = 20;

pub(super) struct Session<'a, 'c> {
    pub(super) connection: Connection<'c>,
    pub(super) state: &'c SuiteState,
    pub(super) oracle: &'c TrustedOracle,
    pub(super) plan: &'a Plan<'a>,
    pub(super) adapter: &'a str,
    ids: RandomState,
    asked: u64,
    /// The inputs that gave the expected output.
    agreed: BTreeSet<String>,
}

impl<'a, 'c> Session<'a, 'c> {
    pub(super) fn new(
        connection: Connection<'c>,
        state: &'c SuiteState,
        oracle: &'c TrustedOracle,
        plan: &'a Plan<'a>,
        adapter: &'a str,
    ) -> Self {
        Self {
            connection,
            state,
            oracle,
            plan,
            adapter,
            ids: RandomState::new(),
            asked: 0,
            agreed: BTreeSet::new(),
        }
    }

    pub(super) fn run(mut self) -> Verdict {
        let found = match self.first_difference() {
            Ok(None) => self.repeated_difference(),
            Ok(Some(found)) => self.simplify(found),
            Err(stop) => Err(stop),
        };
        match found {
            Ok(None) => self.finish(),
            Ok(Some(found)) => self.report(&found),
            Err(stop) => self.stopped(stop),
        }
    }

    fn first_difference(&mut self) -> Result<Option<Difference>, Stop> {
        let plan = self.plan;
        for case in &plan.cases {
            let found = self.compare(&case.input, &case.expected)?;
            if found.is_some() {
                return Ok(found);
            }
        }
        Ok(None)
    }

    /// Sends inputs from all over the run again. State that one call leaves behind for the next
    /// one shows here.
    fn repeated_difference(&mut self) -> Result<Option<Difference>, Stop> {
        let plan = self.plan;
        let step = plan.cases.len().div_ceil(REPEATED).max(1);
        let again: Vec<&Case> = plan.cases.iter().step_by(step).collect();
        for case in again.into_iter().rev() {
            let found = self.compare(&case.input, &case.expected)?;
            if found.is_some() {
                return Ok(found);
            }
        }
        Ok(None)
    }

    /// Sends one input and compares the answer.
    fn compare(&mut self, input: &str, expected: &Expected) -> Result<Option<Difference>, Stop> {
        let actual = match self.ask(input) {
            Ok(Answer::Output(output)) => canonical_json(&output),
            Ok(Answer::Panicked(message)) => format!("panicked: {message}"),
            Err(Stop::Died(how, note)) => {
                let found = Difference {
                    input: input.to_owned(),
                    expected: expected.clone(),
                    actual: how,
                    note: Some(note),
                };
                return Ok(Some(found));
            }
            Err(stop) => return Err(stop),
        };
        if !expected.rejected && actual == expected.json {
            self.agreed.insert(input.to_owned());
            return Ok(None);
        }
        Ok(Some(Difference {
            input: input.to_owned(),
            expected: expected.clone(),
            actual,
            note: self.agreed.contains(input).then_some(self.varies()),
        }))
    }

    /// A number that the adapter cannot guess, so an answer sent before its case never fits.
    fn next_id(&mut self) -> u64 {
        self.asked += 1;
        self.ids.hash_one(self.asked) >> 11
    }

    fn ask(&mut self, input: &str) -> Result<Answer, Stop> {
        let id = self.next_id();
        let limit = self.state.limits.answer;
        let message = format!("{{\"type\":\"case\",\"id\":{id},\"input\":{input}}}");
        self.connection
            .send(&message, limit)
            .map_err(|lost| self.lost(lost, false))?;
        let line = self
            .connection
            .read_line(limit)
            .map_err(|lost| self.lost(lost, true))?;
        Answer::parse(&line, id).map_err(Stop::Broken)
    }

    /// `waiting` says that the adapter had received the input.
    fn lost(&self, lost: Lost, waiting: bool) -> Stop {
        match lost {
            Lost::Killed => Stop::Killed,
            Lost::Closed if waiting => Stop::Died(
                "the process ended or closed the connection instead of answering".into(),
                PROCESS_ENDED,
            ),
            Lost::Closed => Stop::Broken(format!(
                "it closed the connection after {} of {} inputs. If its process ended, the cause can be an earlier case, for example a thread that it started and that failed later.",
                self.asked.saturating_sub(1),
                self.plan.cases.len()
            )),
            Lost::Silent if waiting => {
                // A process that hangs would use up the time of the whole suite.
                self.state.stop.store(true, Ordering::Relaxed);
                let limit = self.state.limits.answer;
                Stop::Died(format!("no answer within {limit:?}"), NO_ANSWER)
            }
            Lost::Silent => {
                self.state.stop.store(true, Ordering::Relaxed);
                Stop::Broken("it does not read its messages".into())
            }
            Lost::Outlived => Stop::Broken(OUTLIVED.into()),
            Lost::Invalid(problem) => Stop::Broken(problem),
        }
    }

    /// What to report without looking for simpler inputs: an input that gave the expected output at
    /// one time in this run and another output at another time, or `found` when the process ended.
    fn settled(&mut self, found: &Difference) -> Result<Option<Difference>, Stop> {
        if let Some(settled) = self.varying(found)? {
            return Ok(Some(settled));
        }
        // Code that has only now begun to fail also fails for the input that came first.
        let first = &self.plan.cases[0];
        if !self.agreed.contains(&first.input) {
            return Ok(None);
        }
        let changed = self.compare(&first.input, &first.expected)?;
        let changed = changed.map(|changed| {
            if changed.ended_the_session() {
                found.clone()
            } else {
                changed
            }
        });
        if changed.is_none() && self.plan.feature.machine.is_some() {
            return self.depends_on_others(found);
        }
        Ok(changed)
    }

    /// Whether another sequence changes the answer to `found`. What one sequence left behind would
    /// otherwise look like a mistake in a later one.
    fn depends_on_others(&mut self, found: &Difference) -> Result<Option<Difference>, Stop> {
        let mut cases = self.plan.cases.iter();
        let count = (cases.position(|case| case.input == found.input)).unwrap_or_default();
        let agreed = &self.plan.cases[..count];
        // The one just before is what left something behind for the one that differs.
        let Some(before) = agreed.last() else {
            return Ok(None);
        };
        let (first, last) = agreed.split_at(count.min(LEAK_CHECKS));
        let last = &last[last.len().saturating_sub(LEAK_CHECKS)..];
        for case in first.iter().chain(last) {
            for case in [before, case] {
                if let Some(changed) = self.compare(&case.input, &case.expected)? {
                    let ended = changed.ended_the_session();
                    return Ok(Some(if ended { found.clone() } else { changed }));
                }
            }
            if let Some(varying) = self.varying(found)? {
                return Ok(Some(varying));
            }
        }
        Ok(None)
    }

    /// `found` with a note, when its input now gives the expected output. It is final without one
    /// when the process has ended.
    fn varying(&mut self, found: &Difference) -> Result<Option<Difference>, Stop> {
        let note = match self.compare(&found.input, &found.expected)? {
            None => Some(self.varies()),
            Some(again) if again.ended_the_session() => None,
            Some(_) => return Ok(None),
        };
        Ok(Some(Difference {
            note,
            ..found.clone()
        }))
    }

    /// Why an input gives one output at one time and another at another time.
    fn varies(&self) -> &'static str {
        if self.plan.feature.machine.is_some() {
            LEAKED
        } else {
            KEEPS_STATE
        }
    }

    /// Looks for a simpler input that fails too, again and again until there is none.
    fn simplify(&mut self, found: Difference) -> Result<Option<Difference>, Stop> {
        if found.note.is_some() {
            return Ok(Some(found));
        }
        if let Some(settled) = self.settled(&found)? {
            return Ok(Some(settled));
        }
        let mut best = found;
        let start = Instant::now();
        let mut tried = BTreeSet::new();
        // Nothing after the first wrong step matters.
        if let Some(input) = cut(self.plan.feature.machine.is_some(), &best)
            && let Some(shorter) = self.first_of(vec![input])?
        {
            if shorter.ended_the_session() {
                return Ok(Some(best));
            }
            best = shorter;
        }
        while best.note.is_none() {
            let Some(next) = self.simpler(&best.input, &mut tried, start)? else {
                break;
            };
            if next.ended_the_session() {
                // What ended the process is not sure. The last difference is.
                return Ok(Some(best));
            }
            best = next;
        }
        self.confirm(best).map(Some)
    }

    /// Runs a shortened sequence again. Code that uses the clock or a random number can have failed
    /// by chance each time so far.
    fn confirm(&mut self, best: Difference) -> Result<Difference, Stop> {
        if self.plan.feature.machine.is_none() || best.note.is_some() {
            return Ok(best);
        }
        for _ in 0..RECHECKS {
            if let Some(varying) = self.varying(&best)? {
                return Ok(varying);
            }
        }
        Ok(best)
    }

    /// The first input one step simpler than `input` that fails.
    fn simpler(
        &mut self,
        input: &str,
        tried: &mut BTreeSet<String>,
        start: Instant,
    ) -> Result<Option<Difference>, Stop> {
        let value: Value = serde_json::from_str(input).unwrap_or_default();
        let mut candidates = simpler_inputs(self.plan.feature, &value);
        let mut size = FIRST_GROUP;
        loop {
            let mut group = Vec::new();
            for candidate in candidates.by_ref() {
                let candidate = canonical_json(&candidate);
                if tried.len() < MAX_SIMPLER && tried.insert(candidate.clone()) {
                    group.push(candidate);
                }
                if group.len() == size || tried.len() == MAX_SIMPLER {
                    break;
                }
            }
            if group.is_empty() || start.elapsed() > MAX_SIMPLIFYING {
                return Ok(None);
            }
            let found = self.first_of(group)?;
            if found.is_some() {
                return Ok(found);
            }
            size = (size * 2).min(LAST_GROUP);
        }
    }

    fn first_of(&mut self, group: Vec<String>) -> Result<Option<Difference>, Stop> {
        let slug = &self.plan.feature.slug;
        let questions = group.iter().map(|input| (slug.clone(), input.clone()));
        let answers: BTreeMap<_, _> = self
            .oracle
            .answers(questions.collect())
            .map_err(Stop::Broken)?;
        for input in group {
            let reply = &answers[&(slug.clone(), input.clone())];
            let expected = Expected {
                json: reply.json.clone(),
                rejected: reply.rejected,
            };
            let found = self.compare(&input, &expected)?;
            if found.is_some() {
                return Ok(found);
            }
        }
        Ok(None)
    }

    fn done(&mut self, passed: bool, message: &str) {
        let message = json!({"type": "done", "passed": passed, "message": message}).to_string();
        // The verdict is known already, and the adapter may be gone.
        let _ = self.connection.send(&message, self.state.limits.answer);
    }

    fn finish(mut self) -> Verdict {
        let count = self.plan.cases.len();
        self.done(true, &format!("{count} comparisons agree with the model"));
        if let Err(lost) = self.connection.read_end() {
            let stop = self.lost(lost, false);
            return self.stopped(stop);
        }
        let mut evidence = VerifiedComparisons::default();
        for case in &self.plan.cases {
            evidence.add(&case.input, Some(self.adapter));
        }
        Verdict::Passed(evidence)
    }

    fn report(mut self, found: &Difference) -> Verdict {
        self.done(
            false,
            "the implementation and the model differ. The report of bluffproof verify has the input.",
        );
        let seed = self.plan.seed;
        let mut detail = format!(
            "the {} adapter of spec {:?} disagrees with the model\ncounterexample input: {}\nexpected: {}\nactual: {}\n",
            self.adapter, self.plan.feature.slug, found.input, found.expected.json, found.actual
        );
        if let Some(note) = found.note {
            detail.push_str(note);
            detail.push('\n');
        }
        let _ = write!(
            detail,
            "seed: {seed} (set BLUFFPROOF_PARITY_SEED={seed} to repeat this run)"
        );
        let repeatable = !matches!(found.note, Some(KEEPS_STATE | LEAKED | PROCESS_ENDED));
        Verdict::Counterexample {
            input: repeatable.then(|| serde_json::from_str(&found.input).unwrap_or_default()),
            detail,
        }
    }

    fn stopped(&mut self, stop: Stop) -> Verdict {
        match stop {
            Stop::Killed => Verdict::Killed,
            Stop::Broken(problem) | Stop::Died(problem, _) => {
                self.done(false, &problem);
                Verdict::Broken(format!(
                    "the {} adapter of spec {:?} failed: {problem}",
                    self.adapter, self.plan.feature.slug
                ))
            }
        }
    }
}

/// The input of `found` without the commands after the first one that differs.
fn cut(stateful: bool, found: &Difference) -> Option<String> {
    let parse = |text: &str| serde_json::from_str::<Value>(text).ok();
    if !stateful {
        return None;
    }
    let (input, expected) = (parse(&found.input)?, parse(&found.expected.json)?);
    let input = sequences::cut(&input, &expected, &parse(&found.actual)?)?;
    Some(canonical_json(&input))
}

pub(super) const OUTLIVED: &str = "a process that the suite started still holds the connection after the suite ended. End every process that the test starts, and close the connection after the message \"done\".";
