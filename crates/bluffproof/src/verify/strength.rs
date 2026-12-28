//! Computes the strength score: gives the proven model one small fault at a time and counts how
//! many of them the inputs that the suites compared would notice.
//!
//! This runs after every check of `verify` has passed, in processes of its own that write nothing
//! to the project. Whatever goes wrong here ends as "no score" with a reason. The Lean program,
//! `lean_audit/strength.lean`, prints one record per step, so that a fault which ends or stalls
//! the process costs only itself.

mod rules;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::thread;
use std::time::Duration;

use serde::Deserialize;
use serde_json::{Value, json};

use super::lean_tools::LeanTools;
use super::native::STRENGTH;
use super::parity::{TrustedOracle, canonical_json};
use super::results::StrengthResults;
use super::suite_process::{Ending, Limits, available_memory, watched};
use super::{ParityFeatures, TempDirGuard, lake_name, route_module, run_in_order};
use crate::digest::{Algorithm, Digest};
use crate::gherkin::FeatureSpec;
use crate::gherkin::harness::exhaustive_inputs;
use crate::gherkin::inputs::corpus_file;
use crate::lean_audit::strip_lean_comments;
use crate::report::VerifyReport;
use crate::strength::{
    Catching, FaultReport, FaultStatus, PartKind, SpecStrength, StrengthStatus, SuiteStrength,
    Undecided, Untested, UntestedPart,
};

/// Lean itself needs about 700 MB of the memory. It maps its library and its modules, up to 1.6 GB.
const LIMITS: Limits = Limits {
    silence: Duration::from_secs(30),
    unit: Duration::from_secs(120),
    memory: 3 << 30,
    mapped: 2 << 30,
};
/// Each process holds a copy of the environment in memory.
const MAX_WORKERS: usize = 8;
/// How often faults of one spec, or the search for their limits, may end the process, during the
/// score and the check of the rules together. The faults after that count as not tested.
const MAX_CRASHES: usize = 10;
const TOO_MANY_CRASHES: &str = "too many faults ended the program";
/// Ends of the process because of inputs that only this run compared, before it goes on without them.
const MAX_DRAWN_ENDINGS: usize = 3;
/// One bit per suite.
const MAX_SUITES: usize = 63;
const MAX_CHANGE: usize = 160;

/// The answers of the oracle to the inputs that a suite compared, by route and canonical input.
pub(crate) type RouteInputs = BTreeMap<String, BTreeMap<String, String>>;

/// One spec to score.
pub(super) struct Job {
    pub(super) module: String,
    /// A route of the oracle that evaluates the spec.
    pub(super) route: String,
    /// The suites that compared it. An input names them by position.
    pub(super) suites: Vec<String>,
    /// Whether the inputs are all that exist.
    pub(super) complete: bool,
    /// The definitions of the model that `compile` writes.
    pub(super) generated: Vec<String>,
    pub(super) inputs: BTreeMap<String, Compared>,
    /// The inputs that every run compares, or `None` when that is not known or all of them.
    fixed: Option<BTreeSet<String>>,
    /// Where a line with an input makes every later run compare it.
    pub(super) saved_inputs: Option<String>,
    /// The titles of the rules of a feature.
    rules: Option<Vec<String>>,
}

pub(super) struct Compared {
    pub(super) answer: String,
    pub(super) suites: u64,
    pub(super) every_run: bool,
}

/// What the score reads besides the jobs.
pub(super) struct Context<'a> {
    pub(super) root: &'a Path,
    /// The directory that holds `Specs`, for the places of the faults.
    pub(super) sources: Option<PathBuf>,
    pub(super) tools: &'a LeanTools,
    pub(super) oracle: Result<TrustedOracle, String>,
    pub(super) results: Option<StrengthResults>,
}

/// The score of each job, in order.
pub(super) fn score(context: &Context<'_>, jobs: &[Job]) -> Vec<SpecStrength> {
    if jobs.is_empty() {
        return Vec::new();
    }
    if let Err(reason) = &context.oracle {
        return jobs
            .iter()
            .map(|job| SpecStrength::unavailable(job.module.clone(), reason))
            .collect();
    }
    let keys: Vec<Option<String>> = jobs
        .iter()
        .map(|job| context.results.as_ref().map(|_| job.cache_key()))
        .collect();
    let mut resolved: Vec<Option<SpecStrength>> = jobs
        .iter()
        .zip(&keys)
        .map(|(job, key)| {
            let cached = context
                .results
                .as_ref()
                .zip(key.as_deref())
                .and_then(|(results, key)| results.get_for(&job.module, key))?;
            Some(confirm_cached(context, job, cached))
        })
        .collect();
    let pending: Vec<usize> = resolved
        .iter()
        .enumerate()
        .filter_map(|(id, cached)| cached.is_none().then_some(id))
        .collect();
    if !pending.is_empty() {
        score_pending(context, jobs, &pending, &keys, &mut resolved);
    }
    resolved
        .into_iter()
        .map(|spec| spec.expect("every job has a score"))
        .collect()
}

fn confirm_cached(context: &Context<'_>, job: &Job, spec: SpecStrength) -> SpecStrength {
    let fault_inputs = spec
        .faults
        .iter()
        .filter_map(|fault| fault.catching.as_ref())
        .map(|catching| (&catching.input, &catching.model));
    let gap_inputs = spec
        .rules
        .iter()
        .flat_map(|rules| &rules.gaps)
        .filter(|gap| !job.inputs.contains_key(&canonical_json(&gap.input)))
        .map(|gap| (&gap.input, &gap.model));
    match confirm(context, &job.route, fault_inputs.chain(gap_inputs)) {
        Ok(()) => spec,
        Err(reason) => SpecStrength::unavailable(job.module.clone(), &reason),
    }
}

fn job_cost(job: &Job) -> usize {
    job.inputs
        .iter()
        .map(|(input, compared)| input.len() + compared.answer.len() + 1)
        .sum()
}

fn score_pending(
    context: &Context<'_>,
    jobs: &[Job],
    pending: &[usize],
    keys: &[Option<String>],
    resolved: &mut [Option<SpecStrength>],
) {
    let mut ordered = pending.to_vec();
    ordered.sort_by_key(|&id| (std::cmp::Reverse(job_cost(&jobs[id])), id));
    let mut runs = run_in_order(&ordered, workers(available_memory()), |&id| {
        let mut single = [Run::new(id, &jobs[id])];
        run_batch(context, jobs, &mut single);
        single.into_iter().next().expect("single job run")
    });
    runs.sort_by_key(|run| run.id);
    for run in runs {
        let id = run.id;
        let job = &jobs[id];
        let spec = finish(context, job, run)
            .unwrap_or_else(|reason| SpecStrength::unavailable(job.module.clone(), &reason));
        resolved[id] = Some(spec);
    }
    if let Some(results) = &context.results {
        let fresh: Vec<(String, &SpecStrength)> = pending
            .iter()
            .filter_map(|&id| Some((keys[id].clone()?, resolved[id].as_ref()?)))
            .collect();
        results.keep(context.root, context.sources.as_deref(), &fresh);
    }
}

/// The suites are done, so the score can use all cores, as long as every process may reach its
/// memory limit. On macOS `available_memory()` reports total physical RAM, so budget at 3/4.
fn workers(memory: Option<u64>) -> usize {
    let cores = thread::available_parallelism().map_or(1, usize::from);
    let fitting = memory.map_or(2, |memory| (memory / 4).saturating_mul(3) / LIMITS.memory);
    let fitting = usize::try_from(fitting).unwrap_or(MAX_WORKERS);
    cores.min(fitting).clamp(1, MAX_WORKERS)
}

#[cfg(test)]
fn batches(jobs: &[Job], workers: usize) -> Vec<Vec<usize>> {
    let all: Vec<usize> = (0..jobs.len()).collect();
    batches_of(jobs, &all, workers)
}

/// Splits `pending` jobs among at most `workers` processes with about as much input for each. How
/// they are split changes no score.
#[cfg(test)]
fn batches_of(jobs: &[Job], pending: &[usize], workers: usize) -> Vec<Vec<usize>> {
    let mut order: Vec<_> = pending
        .iter()
        .map(|&id| (id, job_cost(&jobs[id])))
        .collect();
    order.sort_by_key(|&(id, size)| (std::cmp::Reverse(size), id));
    let mut batches = vec![(0, Vec::new()); workers.min(pending.len()).max(1)];
    for (id, size) in order {
        if let Some((total, ids)) = batches.iter_mut().min_by_key(|(total, _)| *total) {
            *total += size;
            ids.push(id);
        }
    }
    batches.into_iter().map(|(_, ids)| ids).collect()
}

/// The specs that the suites compared, with every input and the oracle's answer to it. Takes the
/// inputs out of the report, because they can be large.
pub(super) fn jobs(specs: ParityFeatures<'_>, report: &mut VerifyReport) -> Vec<Job> {
    let mut jobs: BTreeMap<String, Job> = BTreeMap::new();
    let inputs = std::mem::take(&mut report.suite_inputs);
    for (suite, routes) in report.suites.iter().zip(inputs) {
        for (route, inputs) in routes.into_iter().filter(|(_, inputs)| !inputs.is_empty()) {
            let Some(module) = route_module(specs, &route) else {
                continue;
            };
            let job = jobs
                .entry(module.clone())
                .or_insert_with(|| Job::new(specs, module, &route));
            job.add(&suite.language, inputs);
        }
    }
    jobs.into_values().collect()
}

impl Job {
    fn new(specs: ParityFeatures<'_>, module: String, route: &str) -> Self {
        let feature = specs.selected.iter().find(|feature| feature.slug == route);
        let complete = feature.is_some_and(|feature| exhaustive_inputs(feature).is_some());
        let sampled = feature.filter(|_| !complete);
        let generated = feature.map_or(&[][..], FeatureSpec::generated_definitions);
        let generated = generated.iter().map(|name| format!("{module}.{name}"));
        let generated = generated.collect();
        Self {
            module,
            route: route.to_owned(),
            suites: Vec::new(),
            complete,
            generated,
            inputs: BTreeMap::new(),
            // A generated test draws a part of its inputs anew in each run.
            fixed: sampled.map(|feature| {
                let scenarios = feature.scenarios.iter();
                let scenarios = scenarios
                    .map(|scenario| canonical_json(&Value::Object(scenario.input.clone())));
                let required = specs.inputs.required(&feature.slug).iter().cloned();
                scenarios.chain(required).collect()
            }),
            saved_inputs: sampled.map(|feature| corpus_file(&feature.slug)),
            rules: feature.map(|feature| feature.rules.clone()),
        }
    }

    /// Whether `verify` knows which inputs every run compares. The test of a hand-written spec draws
    /// them in its own way.
    fn knows_fixed(&self) -> bool {
        self.complete || self.fixed.is_some()
    }

    fn add(&mut self, suite: &str, inputs: BTreeMap<String, String>) {
        let index = self.suites.iter().position(|known| known == suite);
        let index = index.unwrap_or_else(|| {
            self.suites.push(suite.to_owned());
            self.suites.len() - 1
        });
        for (input, answer) in inputs {
            let every_run = self
                .fixed
                .as_ref()
                .is_none_or(|fixed| fixed.contains(&input));
            let compared = self.inputs.entry(input).or_insert(Compared {
                answer,
                suites: 0,
                every_run,
            });
            compared.suites |= 1_u64
                .checked_shl(u32::try_from(index).unwrap_or(64))
                .unwrap_or(0);
        }
    }

    fn cache_key(&self) -> String {
        let mut digest = Digest::new(Algorithm::Sha256);
        let mut feed = |value: &str| {
            digest.update(&(value.len() as u64).to_be_bytes());
            digest.update(value.as_bytes());
        };
        feed("bluffproof strength job 1");
        for field in [
            self.module.as_str(),
            self.route.as_str(),
            if self.complete { "1" } else { "0" },
            if self.knows_fixed() { "1" } else { "0" },
        ] {
            feed(field);
        }
        feed_strings(&mut feed, &self.suites);
        feed_strings(&mut feed, &self.generated);
        feed_option_set(&mut feed, self.fixed.as_ref());
        feed_option_str(&mut feed, self.saved_inputs.as_deref());
        feed_option_list(&mut feed, self.rules.as_deref());
        feed(&self.inputs.len().to_string());
        for (input, compared) in &self.inputs {
            feed(input);
            feed(&compared.answer);
            feed(&compared.suites.to_string());
            feed(if compared.every_run { "1" } else { "0" });
        }
        digest.hex()
    }
}

fn feed_strings(feed: &mut impl FnMut(&str), items: &[String]) {
    feed(&items.len().to_string());
    for item in items {
        feed(item);
    }
}

fn feed_option_str(feed: &mut impl FnMut(&str), item: Option<&str>) {
    match item {
        Some(value) => {
            feed("1");
            feed(value);
        }
        None => feed("0"),
    }
}

fn feed_option_list(feed: &mut impl FnMut(&str), items: Option<&[String]>) {
    match items {
        Some(values) => {
            feed("1");
            feed_strings(feed, values);
        }
        None => feed("0"),
    }
}

fn feed_option_set(feed: &mut impl FnMut(&str), items: Option<&BTreeSet<String>>) {
    match items {
        Some(values) => {
            feed("1");
            feed(&values.len().to_string());
            for value in values {
                feed(value);
            }
        }
        None => feed("0"),
    }
}

/// How far the program is with one job.
struct Run {
    id: usize,
    next_fault: usize,
    next_limit: usize,
    crashes: usize,
    step: Step,
    /// What every run finds out about the current fault, when the program got that far.
    partly: Option<Verdict>,
    /// Whether the program still gets the inputs that only this run compared.
    uses_drawn: bool,
    /// How often one of those inputs ended the process.
    drawn_endings: usize,
    /// The condition whose limit the program looks for.
    searching: Option<usize>,
    /// The conditions whose search ended the process.
    skip: Vec<usize>,
    found: usize,
    kept: usize,
    /// The faults that change no answer.
    harmless: usize,
    harmless_parts: Vec<usize>,
    /// The faults of `faults` that an input showed, and those that change no answer.
    compared: BTreeSet<usize>,
    parts: Parts,
    /// The places of the model that no input reached.
    unreached: Vec<Unreached>,
    faults: Vec<(FaultRecord, Verdict)>,
    outcome: Option<Result<(), String>>,
    /// What the check of the rules said, which starts after the score has its outcome.
    rules: rules::Run,
}

/// What the program was doing at its last record.
enum Step {
    Waiting,
    Preparing,
    /// Runs the model on the inputs that only this run compared.
    Drawn,
    Limit,
    Fault(Box<FaultRecord>),
}

/// Where a definition is.
#[derive(Deserialize)]
struct Site {
    module: String,
    definition: String,
    /// The first and the last line of the definition, with its comment, and the line of its name.
    lines: Option<(usize, usize, usize)>,
}

#[derive(Deserialize)]
struct FaultRecord {
    index: usize,
    #[serde(flatten)]
    site: Site,
    #[serde(default)]
    change: String,
    #[serde(default)]
    before: String,
    #[serde(default)]
    after: String,
    #[serde(default)]
    subject: String,
    case: Option<usize>,
    cases: Option<usize>,
    /// The parts of the model that the change is in, by position in the list of the spec, its own
    /// first.
    #[serde(default)]
    parts: Vec<usize>,
}

/// The expressions of a model that faults change, and where faults do not fit the types around them.
#[derive(Default, Deserialize)]
struct Parts {
    #[serde(default, rename = "parts")]
    all: Vec<Part>,
    #[serde(default)]
    unfit: Vec<Unfit>,
    #[serde(default)]
    calls: Vec<Call>,
}

/// A call of a function of Lean that has no fault of its own.
#[derive(Deserialize)]
struct Call {
    function: String,
    before: String,
    /// The faults inside of it and around it.
    faults: Vec<usize>,
    /// The other calls around it, by position in the list.
    inside: Vec<usize>,
    #[serde(flatten)]
    site: Site,
}

#[derive(Deserialize)]
struct Part {
    kind: PartKind,
    text: String,
    /// The parts that say the same, here or in another definition.
    same: Vec<usize>,
}

#[derive(Deserialize)]
struct Unfit {
    parts: Vec<usize>,
    #[serde(flatten)]
    site: Site,
}

#[derive(Deserialize)]
struct Unreached {
    /// Whether it is at a fixed limit, which a longer test could reach.
    #[serde(rename = "isLimit")]
    is_limit: bool,
    change: Untested,
    before: String,
    #[serde(default)]
    subject: Option<String>,
    case: Option<usize>,
    cases: Option<usize>,
    #[serde(flatten)]
    site: Site,
}

impl Unreached {
    /// The reason, and the condition or the case.
    fn describe(&self) -> (Untested, PartKind, String) {
        let reason = self.change;
        match (self.case, self.cases) {
            (Some(case), Some(cases)) => {
                let subject = one_line(self.subject.as_deref().unwrap_or_default());
                let part = format!("case {case} of {cases} of the `match` on `{subject}`");
                (reason, PartKind::Case, part)
            }
            _ => (reason, PartKind::Condition, one_line(&self.before)),
        }
    }
}

fn one_line(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

#[derive(Deserialize)]
struct FoundRecord {
    noticed: u64,
    #[serde(rename = "everyRun")]
    every_run: u64,
    /// Whether every run finds an input that shows the fault.
    repeatable: bool,
    input: Value,
    model: Value,
    fault: Value,
}

enum Verdict {
    Found(Box<FoundRecord>),
    Undecided(Undecided),
}

impl Run {
    fn new(id: usize, job: &Job) -> Self {
        let too_many = job.suites.len() > MAX_SUITES;
        Self {
            id,
            next_fault: 0,
            next_limit: 0,
            crashes: 0,
            step: Step::Waiting,
            partly: None,
            uses_drawn: job.inputs.values().any(|compared| !compared.every_run),
            drawn_endings: 0,
            searching: None,
            skip: Vec::new(),
            found: 0,
            kept: 0,
            harmless: 0,
            harmless_parts: Vec::new(),
            compared: BTreeSet::new(),
            parts: Parts::default(),
            unreached: Vec::new(),
            faults: Vec::new(),
            outcome: too_many.then(|| Err(format!("more than {MAX_SUITES} suites compare it"))),
            rules: rules::Run::default(),
        }
    }

    /// Whether the program has more to do for this job.
    fn is_pending(&self) -> bool {
        self.outcome.is_none() || self.rules.resumes()
    }

    /// Notes one record of the program. A record that does not fit is an error in the program.
    fn note(&mut self, kind: &str, record: Value) -> Result<(), String> {
        self.searching = None;
        if self.outcome.is_some() {
            self.rules.note(kind, record);
            return Ok(());
        }
        match kind {
            "searched" => {}
            "search" | "start" | "drawn" | "limit" | "spec" => self.prepare(kind, record)?,
            "fault" | "partly" | "result" => self.note_fault(kind, record)?,
            "unreached" => self.unreached.push(parse(record)?),
            _ => self.outcome = outcome(kind, &record),
        }
        Ok(())
    }

    fn note_fault(&mut self, kind: &str, record: Value) -> Result<(), String> {
        match kind {
            "fault" => {
                self.partly = None;
                self.step = Step::Fault(Box::new(parse(record)?));
            }
            "partly" => self.partly = verdict(record)?,
            _ => self.result(record)?,
        }
        Ok(())
    }

    fn prepare(&mut self, kind: &str, record: Value) -> Result<(), String> {
        match kind {
            "search" => self.searching = Some(number(&record, "condition")?),
            "drawn" => self.step = Step::Drawn,
            "limit" => {
                self.next_limit = number(&record, "index")?;
                self.step = Step::Limit;
            }
            "spec" => {
                self.found = number(&record, "found")?;
                self.kept = number(&record, "kept")?;
                self.parts = parse(record)?;
                self.step = Step::Preparing;
            }
            _ => self.step = Step::Preparing,
        }
        Ok(())
    }

    fn result(&mut self, record: Value) -> Result<(), String> {
        let Step::Fault(fault) = std::mem::replace(&mut self.step, Step::Preparing) else {
            return Err("the program sent a result without a fault".into());
        };
        self.next_fault = fault.index + 1;
        let verdict = verdict(record)?;
        if verdict.is_none() {
            self.harmless += 1;
            self.harmless_parts.extend(&fault.parts);
        }
        if matches!(verdict, None | Some(Verdict::Found(_))) {
            self.compared.insert(fault.index);
        }
        self.faults.extend(verdict.map(|verdict| (*fault, verdict)));
        Ok(())
    }

    /// Decides where to go on after the process ended without finishing this job. `started_at` is
    /// the first fault of that process, which cannot have failed because of an earlier one.
    fn interrupted(&mut self, ending: &Ending, errors: &str, started_at: Option<usize>) {
        let step = std::mem::replace(&mut self.step, Step::Waiting);
        let too_long = matches!(ending, Ending::UnitTooLong);
        let Some(step) = self.without_drawn(step, too_long) else {
            return;
        };
        if too_long {
            let limit = LIMITS.unit.as_secs();
            self.outcome = Some(Err(format!("it took more than {limit} seconds")));
            return;
        }
        self.crashes += 1;
        self.go_on_after(step, ending, errors, started_at);
        if self.crashes > MAX_CRASHES && self.outcome.is_none() {
            self.rules.fail(TOO_MANY_CRASHES);
            self.outcome = Some(if self.faults.is_empty() {
                Err(TOO_MANY_CRASHES.into())
            } else {
                Ok(())
            });
        }
    }

    /// The same for the check of the rules. Returns whether the process ended in the middle of it.
    fn check_interrupted(&mut self, ending: &Ending, errors: &str) -> bool {
        let running = self.rules.interrupted(ending, errors);
        self.crashes += usize::from(running);
        if self.crashes > MAX_CRASHES && self.rules.resumes() {
            self.rules.fail(TOO_MANY_CRASHES);
        }
        running
    }

    fn go_on_after(
        &mut self,
        step: Step,
        ending: &Ending,
        errors: &str,
        started_at: Option<usize>,
    ) {
        match (step, self.searching.take()) {
            // The search runs the model with other changes than this fault, for all faults.
            (Step::Fault(fault), Some(condition)) => {
                self.next_fault = fault.index;
                self.skip.push(condition);
            }
            // It looks for the places that no input reaches, after all faults.
            (Step::Preparing, Some(condition)) => self.skip.push(condition),
            (step, _) => self.after_step(step, ending, errors, started_at),
        }
    }

    fn after_step(&mut self, step: Step, ending: &Ending, errors: &str, started_at: Option<usize>) {
        match step {
            Step::Waiting | Step::Preparing | Step::Drawn => {
                self.outcome = Some(Err(describe_ending(ending, errors)));
            }
            Step::Limit => self.next_limit += 1,
            Step::Fault(fault) if started_at == Some(fault.index) => {
                self.next_fault = fault.index + 1;
                let reason = match ending {
                    Ending::Silent => Undecided::DidNotFinish,
                    _ => Undecided::Crashed,
                };
                self.faults.push((*fault, Verdict::Undecided(reason)));
            }
            // What earlier faults left in memory may be the cause, so it gets a process of its own.
            Step::Fault(fault) => self.next_fault = fault.index,
        }
    }

    /// Goes on when an input that only this run compared may be the cause of the end. The result of
    /// each fault then stays as every run finds it. Returns the step when such an input is not the
    /// cause.
    fn without_drawn(&mut self, step: Step, too_long: bool) -> Option<Step> {
        if !self.uses_drawn {
            return Some(step);
        }
        match (step, self.partly.take()) {
            (Step::Fault(fault), Some(verdict)) => {
                self.next_fault = fault.index + 1;
                if matches!(verdict, Verdict::Found(_)) {
                    self.compared.insert(fault.index);
                }
                self.faults.push((*fault, verdict));
                self.drawn_endings += 1;
                self.uses_drawn = !too_long && self.drawn_endings < MAX_DRAWN_ENDINGS;
            }
            (Step::Drawn, _) => self.uses_drawn = false,
            (step, _) if too_long => {
                if let Step::Fault(fault) = step {
                    self.next_fault = fault.index;
                }
                self.uses_drawn = false;
            }
            (step, _) => return Some(step),
        }
        None
    }
}

/// `None` for a change that is no fault, because every input there is has the same answer.
fn verdict(record: Value) -> Result<Option<Verdict>, String> {
    Ok(match record["status"].as_str() {
        Some("found") => Some(Verdict::Found(Box::new(parse(record)?))),
        Some("undecided") => Some(Verdict::Undecided(parse(record["reason"].clone())?)),
        Some("harmless") => None,
        _ => return Err("the program sent a result without a known status".into()),
    })
}

/// What the last record of a job says.
fn outcome(kind: &str, record: &Value) -> Option<Result<(), String>> {
    match kind {
        "done" => Some(Ok(())),
        "unavailable" => Some(Err(record["reason"].as_str().unwrap_or_default().into())),
        _ => None,
    }
}

fn number(record: &Value, field: &str) -> Result<usize, String> {
    let value = record[field].as_u64().and_then(|n| usize::try_from(n).ok());
    value.ok_or_else(|| format!("the program sent a record without {field}"))
}

fn parse<T: serde::de::DeserializeOwned>(record: Value) -> Result<T, String> {
    serde_json::from_value(record).map_err(|err| format!("the program sent a bad record: {err}"))
}

fn describe_ending(ending: &Ending, errors: &str) -> String {
    let ending = match ending {
        Ending::Silent => format!("printed nothing for {} seconds", LIMITS.silence.as_secs()),
        Ending::TooMuchMemory => format!("used more than {} GB of memory", LIMITS.memory >> 30),
        Ending::Exited(status) => format!("ended with {status}"),
        Ending::UnitTooLong => "took too long".into(),
    };
    let errors = errors.split_whitespace().collect::<Vec<_>>().join(" ");
    let separator = if errors.is_empty() { "" } else { ": " };
    format!("the program {ending}{separator}{errors}")
}

/// Runs the program until every job has an outcome.
fn run_batch(context: &Context<'_>, jobs: &[Job], runs: &mut [Run]) {
    let fail = |runs: &mut [Run], reason: &str| {
        for run in runs.iter_mut().filter(|run| run.is_pending()) {
            if run.outcome.is_some() {
                run.rules.fail(reason);
            }
            run.outcome.get_or_insert_with(|| Err(reason.to_owned()));
        }
    };
    while let Some(first) = runs.iter().position(Run::is_pending) {
        if let Err(reason) = run_once(context, jobs, runs, first) {
            fail(runs, &reason);
        }
    }
}

/// Runs the program once on the jobs without an outcome. The first of them is `first`.
fn run_once(
    context: &Context<'_>,
    jobs: &[Job],
    runs: &mut [Run],
    first: usize,
) -> Result<(), String> {
    let dir = TempDirGuard::new("bluffproof-strength-input")?;
    let path = dir.path().join("input.json");
    let pending: Vec<_> = runs.iter().filter(|run| run.is_pending()).collect();
    write_input(&path, context, jobs, &pending)
        .map_err(|err| format!("cannot write {}: {err}", path.display()))?;
    let (mut command, _private) = context.tools.program(&STRENGTH)?;
    command.arg(&path);

    let started_at = runs[first].next_fault;
    let mut current = None;
    let mut restart = false;
    let mut broken = None;
    let (ending, errors) = watched(command, &LIMITS, |line| {
        // Only the program itself writes here, so other lines cannot be records.
        let Ok(record) = serde_json::from_str::<Value>(line) else {
            return false;
        };
        let kind = record["kind"].as_str().unwrap_or_default().to_owned();
        restart |= kind == "restart";
        let id = record["spec"]
            .as_u64()
            .and_then(|id| usize::try_from(id).ok());
        let Some(at) = id.and_then(|id| runs.iter().position(|run| run.id == id)) else {
            return false;
        };
        let begins = current != Some(at) || kind == "rules";
        current = Some(at);
        if let Err(reason) = runs[at].note(&kind, record) {
            broken = Some(reason);
        }
        begins
    })?;
    if let Some(reason) = broken {
        return Err(reason);
    }
    let unfinished = current.filter(|&at| runs[at].outcome.is_none());
    match (unfinished, current) {
        _ if restart => Ok(()),
        (Some(at), _) => {
            let started_at = (at == first).then_some(started_at);
            runs[at].interrupted(&ending, &errors, started_at);
            Ok(())
        }
        // The score is complete, so this ends only the check of the rules.
        (None, Some(at)) if runs[at].check_interrupted(&ending, &errors) => Ok(()),
        // It ended between two jobs, or finished.
        (None, Some(_)) if !runs.iter().any(Run::is_pending) => Ok(()),
        (None, _) => Err(describe_ending(&ending, &errors)),
    }
}

/// Writes what the program reads. The inputs of a large project take hundreds of megabytes as
/// parsed values, so their text is copied as it is.
fn write_input(
    path: &Path,
    context: &Context<'_>,
    jobs: &[Job],
    pending: &[&Run],
) -> std::io::Result<()> {
    let mut file = BufWriter::new(fs::File::create(path)?);
    let modules: Vec<_> = pending.iter().map(|run| &jobs[run.id].module).collect();
    let header = json!({
        "toolchainLib": context.tools.toolchain_lib(),
        "projectLibs": context.tools.project_libs(),
        "modules": modules,
    });
    writeln!(file, "{header}")?;
    for run in pending {
        let job = &jobs[run.id];
        let source = source(context, &job.module).map_or_else(String::new, |(_, text)| text);
        write_spec(&mut file, run, job, &source)?;
    }
    file.flush()
}

fn write_spec(file: &mut impl Write, run: &Run, job: &Job, source: &str) -> std::io::Result<()> {
    write!(
        file,
        "{{\"id\":{},\"module\":{},\"suites\":{},\"generated\":{},\"complete\":{},\"known\":{},\"nextFault\":{},\"nextLimit\":{},\"skip\":{},\"source\":{},\"shown\":{},\"names\":{},\"compared\":[",
        run.id,
        json!(job.module),
        job.suites.len(),
        json!(job.generated),
        job.complete,
        job.knows_fixed(),
        run.next_fault,
        run.next_limit,
        json!(run.skip),
        json!(source),
        run.rules.pending(&run.faults),
        run.rules.names(),
    )?;
    let mut inputs: Vec<_> = job
        .inputs
        .iter()
        .filter(|(_, compared)| compared.every_run || run.uses_drawn)
        .collect();
    inputs.sort_by_key(|(input, _)| (input.len(), *input));
    for (index, (input, compared)) in inputs.into_iter().enumerate() {
        let comma = if index > 0 { "," } else { "" };
        write!(
            file,
            "{comma}{{\"input\":{input},\"answer\":{},\"suites\":{},\"everyRun\":{}}}",
            compared.answer, compared.suites, compared.every_run,
        )?;
    }
    file.write_all(b"]}\n")
}

/// Turns the records of a job into its score.
fn finish(context: &Context<'_>, job: &Job, run: Run) -> Result<SpecStrength, String> {
    let untested_parts = untested(context, &run);
    let not_covered = not_covered(context, &run);
    run.outcome.clone().unwrap_or(Ok(()))?;
    let rules = rules::report(context, job, &run);
    let all = (1_u64 << job.suites.len()) - 1;
    let missed = |found: &FoundRecord| found.noticed & all != all;
    let inputs = run.faults.iter().filter_map(|(_, verdict)| match verdict {
        Verdict::Found(found) if missed(found) => Some((&found.input, &found.model)),
        _ => None,
    });
    confirm(context, &job.route, inputs)?;

    let known = job.knows_fixed();
    let mut suites: Vec<SuiteStrength> = job
        .suites
        .iter()
        .map(|suite| SuiteStrength {
            suite: suite.clone(),
            noticed: 0,
            missed: 0,
            noticed_every_run: known.then_some(0),
        })
        .collect();
    let mut faults = Vec::new();
    let mut undecided = 0;
    let mut not_run = 0;
    let mut left_out = 0;
    let mut repeatable = 0;
    let given_up = if run.crashes > MAX_CRASHES {
        run.kept.saturating_sub(run.next_fault)
    } else {
        0
    };
    let decided = run
        .faults
        .iter()
        .any(|(_, verdict)| matches!(verdict, Verdict::Found(_)));
    let status = if run.faults.is_empty() {
        StrengthStatus::NoFaults
    } else {
        StrengthStatus::Scored
    };
    for (fault, verdict) in run.faults {
        let mut report = describe(context, &fault);
        match verdict {
            Verdict::Undecided(reason) => {
                undecided += 1;
                not_run += usize::from(reason.is_not_run());
                left_out += usize::from(reason == Undecided::DoesNotFit);
                report.reason = Some(reason);
                faults.push(report);
            }
            Verdict::Found(found) => {
                report.missed_by = count(&found, &mut suites);
                repeatable += usize::from(found.repeatable);
                if !report.missed_by.is_empty() {
                    report.status = FaultStatus::Missed;
                    report.catching = Some(Catching {
                        input: found.input,
                        model: found.model,
                        fault: found.fault,
                        saved_inputs: job.saved_inputs.clone(),
                    });
                    faults.push(report);
                }
            }
        }
    }
    SpecStrength {
        module_name: job.module.clone(),
        status,
        reason: (status == StrengthStatus::Scored && !decided)
            .then(|| "no tried input tells a fault from the model".to_owned()),
        suites,
        decided_every_run: known.then_some(repeatable),
        candidates: run.found,
        undecided: undecided + given_up,
        left_out,
        harmless: run.harmless,
        not_run: not_run + given_up,
        untried: run.found - run.kept.min(run.found),
        min_percent: None,
        untested_parts,
        not_covered,
        faults,
        rules,
    }
    .counted()
}

/// The parts of the model with a fault that `verify` could not run, and with none that it compared.
/// So are the fixed limits that no input reached.
fn untested(context: &Context<'_>, run: &Run) -> Vec<UntestedPart> {
    let open = open_parts(run).into_iter().map(|(part, site)| {
        let what = (Untested::NoFault, part.kind, part.text.clone());
        report_part(context, what, &part.text, site)
    });
    let limits = run.unreached.iter().filter(|place| place.is_limit);
    let limits =
        limits.map(|place| report_part(context, place.describe(), &place.before, &place.site));
    each_once(open.chain(limits))
}

/// What the score says nothing about, although nothing went wrong.
fn not_covered(context: &Context<'_>, run: &Run) -> Vec<UntestedPart> {
    let open = open_calls(run).into_iter().map(|call| {
        let part = one_line(&call.before);
        let what = (Untested::NotChanged, PartKind::Call, part);
        report_part(context, what, &call.before, &call.site)
    });
    let places = run.unreached.iter().filter(|place| !place.is_limit);
    let places =
        places.map(|place| report_part(context, place.describe(), &place.before, &place.site));
    each_once(open.chain(places))
}

/// The calls without a compared fault inside of them or around them. One stands for all calls of the
/// same function in a definition.
fn open_calls(run: &Run) -> Vec<&Call> {
    let calls = &run.parts.calls;
    let is_open = |call: &Call| !call.faults.iter().any(|fault| run.compared.contains(fault));
    // The text of a call shows those inside of it.
    let is_shown = |&outer: &usize| calls.get(outer).is_some_and(is_open);
    let mut functions = BTreeSet::new();
    calls
        .iter()
        .filter(|call| is_open(call) && !call.inside.iter().any(is_shown))
        .filter(|call| functions.insert((&call.site.definition, &call.function)))
        .collect()
}

/// `text` is what the source has of the part.
fn report_part(
    context: &Context<'_>,
    (reason, kind, part): (Untested, PartKind, String),
    text: &str,
    site: &Site,
) -> UntestedPart {
    let (file, line) = place(context, site, text).unzip();
    UntestedPart {
        reason,
        kind,
        part,
        definition: site.definition.clone(),
        file,
        line: line.flatten(),
    }
}

fn each_once(parts: impl Iterator<Item = UntestedPart>) -> Vec<UntestedPart> {
    let mut named = BTreeSet::new();
    parts
        .filter(|part| named.insert((part.definition.clone(), part.reason, part.part.clone())))
        .collect()
}

/// The part of each fault that did not run, unless another fault of the same part was compared. The
/// program states the rule, under "Parts without a test".
fn open_parts(run: &Run) -> Vec<(&Part, &Site)> {
    let list = &run.parts;
    let mut compared: BTreeSet<usize> = run.harmless_parts.iter().copied().collect();
    let unfit = list.unfit.iter();
    let mut open: Vec<_> = unfit.map(|unfit| (&unfit.parts, &unfit.site)).collect();
    for (fault, verdict) in &run.faults {
        match verdict {
            Verdict::Found(_) => compared.extend(&fault.parts),
            Verdict::Undecided(reason) if reason.is_not_run() => {
                open.push((&fault.parts, &fault.site));
            }
            Verdict::Undecided(_) => {}
        }
    }
    let parts = open
        .into_iter()
        .filter_map(|(parts, site)| Some((list.all.get(*parts.first()?)?, site)));
    parts
        .filter(|(part, _)| !part.same.iter().any(|same| compared.contains(same)))
        .collect()
}

/// Adds a fault to the score of each suite and returns those that miss it.
fn count(found: &FoundRecord, suites: &mut [SuiteStrength]) -> Vec<String> {
    let mut missed_by = Vec::new();
    for (index, suite) in suites.iter_mut().enumerate() {
        let bit = 1 << index;
        if found.noticed & bit == 0 {
            suite.missed += 1;
            missed_by.push(suite.suite.clone());
        } else {
            suite.noticed += 1;
        }
        if let Some(count) = &mut suite.noticed_every_run {
            *count += usize::from(found.every_run & bit != 0);
        }
    }
    missed_by
}

/// Asks the oracle for each input that a suite should add. The program computed the answers with
/// copies of the model, and advice that is wrong would be worse than none.
fn confirm<'a>(
    context: &Context<'_>,
    route: &str,
    inputs: impl Iterator<Item = (&'a Value, &'a Value)>,
) -> Result<(), String> {
    let oracle = context.oracle.as_ref().map_err(Clone::clone)?;
    let expected: BTreeMap<_, _> = inputs
        .map(|(input, model)| {
            let question = (route.to_owned(), canonical_json(input));
            (question, canonical_json(model))
        })
        .collect();
    let answers = oracle.answers(expected.keys().cloned().collect())?;
    match expected
        .iter()
        .find(|(question, model)| answers[*question].json != **model)
    {
        Some(((_, input), _)) => Err(format!(
            "a copy of the model and the oracle answer the input {input} differently"
        )),
        None => Ok(()),
    }
}

fn describe(context: &Context<'_>, fault: &FaultRecord) -> FaultReport {
    let (file, line) = place(context, &fault.site, &fault.before).unzip();
    FaultReport {
        status: FaultStatus::Undecided,
        missed_by: Vec::new(),
        reason: None,
        change: change(fault),
        definition: fault.site.definition.clone(),
        file,
        line: line.flatten(),
        catching: None,
    }
}

/// Both texts on one line. Long ones start shortly before the place where they differ, so that a cut
/// does not make them equal.
fn differing(before: &str, after: &str) -> (String, String) {
    let line = |text: &str| text.split_whitespace().collect::<Vec<_>>().join(" ");
    let (before, after) = (line(before), line(after));
    let pairs = before.chars().zip(after.chars());
    let same = pairs.take_while(|(a, b)| a == b).count();
    if same < MAX_CHANGE / 2 {
        return (before, after);
    }
    let from = |text: &str| -> String {
        let rest = text.chars().skip(same - MAX_CHANGE / 4);
        std::iter::once('…').chain(rest).collect()
    };
    (from(&before), from(&after))
}

/// The change in one sentence.
fn change(fault: &FaultRecord) -> String {
    let short = |text: &str| format!("`{}`", crate::report::clip_line(text, MAX_CHANGE));
    let (before, after) = differing(&fault.before, &fault.after);
    let (before, after) = (short(&before), short(&after));
    match fault.change.as_str() {
        "alwaysTrue" => format!("the condition {before} became always true"),
        "alwaysFalse" => format!("the condition {before} became always false"),
        "noUpdate" => format!(
            "the field `{}` kept its old value in {before}",
            fault.subject
        ),
        "wrongCase" => {
            let (case, cases) = (fault.case.unwrap_or(0), fault.cases.unwrap_or(0));
            format!(
                "case {case} of {cases} of the `match` on {} became {after} instead of {before}",
                short(
                    &fault
                        .subject
                        .split_whitespace()
                        .collect::<Vec<_>>()
                        .join(" ")
                )
            )
        }
        "" => "a change that Lean cannot print".into(),
        _ => {
            let equal = equal_values(&fault.before, &fault.after);
            format!("{before} became {after}{equal}")
        }
    }
}

/// What a comparison says about equal values after a change that adds `.then Ordering.lt` or `.gt`.
fn equal_values(before: &str, after: &str) -> &'static str {
    let adds = |end: &str| {
        let count = |text: &str| one_line(text).matches(end).count();
        count(after) > count(before)
    };
    if adds(").then Ordering.lt") {
        ", so equal values count as less"
    } else if adds(").then Ordering.gt") {
        ", so equal values count as greater"
    } else {
        ""
    }
}

/// The file of the changed definition and the line of the change. Lean keeps the place of a
/// definition, but not of the terms in it. So the line is that of the name when the changed text is
/// not in the code exactly once.
fn place(context: &Context<'_>, site: &Site, before: &str) -> Option<(String, Option<usize>)> {
    let (file, text) = source(context, &site.module)?;
    let line = site
        .lines
        .map(|(first, last, name)| changed_line(&text, first, last, before).unwrap_or(name));
    Some((file, line))
}

/// The file of a module from the project root, and its text.
fn source(context: &Context<'_>, module: &str) -> Option<(String, String)> {
    let relative: PathBuf = lake_name(module)?.iter().collect();
    let path = context
        .sources
        .as_ref()?
        .join(relative)
        .with_extension("lean");
    let text = fs::read_to_string(&path).ok()?;
    let name = path.strip_prefix(context.root).unwrap_or(&path);
    Some((name.display().to_string(), text))
}

/// `text` without spaces, and with the signs that Lean prints for what one can type in two ways.
fn printed(text: &str) -> String {
    let packed: String = text.split_whitespace().collect();
    [
        (">=", "≥"),
        ("<=", "≤"),
        ("/\\", "∧"),
        ("\\/", "∨"),
        ("->", "→"),
    ]
    .iter()
    .fold(packed, |text, (typed, sign)| text.replace(typed, sign))
}

/// Lean prints the changed term with other spaces, line breaks and signs than the source.
fn changed_line(text: &str, first: usize, last: usize, before: &str) -> Option<usize> {
    let code = strip_lean_comments(text);
    let text = code.as_deref().unwrap_or(text);
    let mut packed = String::new();
    let mut starts = Vec::new();
    let lines = text.lines().enumerate().take(last);
    for (index, line) in lines.skip(first.checked_sub(1)?) {
        starts.push((packed.len(), index + 1));
        packed.push_str(&printed(line));
    }
    let before = printed(before);
    let mut found = packed.match_indices(&before);
    let (at, _) = found.next().filter(|_| !before.is_empty())?;
    if found.next().is_some() {
        return None;
    }
    let line = starts.iter().rev().find(|(start, _)| *start <= at);
    line.map(|&(_, line)| line)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn job() -> Job {
        Job {
            module: "Specs.Fee".into(),
            route: "fee".into(),
            suites: vec!["Rust".into()],
            complete: false,
            generated: Vec::new(),
            inputs: BTreeMap::new(),
            fixed: None,
            saved_inputs: None,
            rules: None,
        }
    }

    fn record(fault: usize) -> Value {
        json!({"index": fault, "module": "Specs.Fee", "definition": "f", "lines": [1, 2, 1]})
    }

    fn run_at(fault: usize) -> Run {
        let mut run = Run::new(0, &job());
        run.note("start", json!({})).expect("start");
        let found = json!({"found": 9, "kept": 9});
        run.note("spec", found).expect("spec");
        run.note("fault", record(fault)).expect("fault");
        run
    }

    fn drawing(mut run: Run) -> Run {
        run.uses_drawn = true;
        run
    }

    #[test]
    fn a_fault_is_blamed_for_the_end_of_a_process_only_when_it_came_first() {
        let mut run = run_at(4);
        run.interrupted(&Ending::TooMuchMemory, "", Some(2));
        assert_eq!((run.next_fault, run.faults.len()), (4, 0));
        run.note("fault", record(4)).expect("fault");
        run.interrupted(&Ending::TooMuchMemory, "", Some(4));
        assert_eq!((run.next_fault, run.faults.len()), (5, 1));
        assert!(matches!(
            run.faults[0].1,
            Verdict::Undecided(Undecided::Crashed)
        ));
        assert!(run.outcome.is_none());

        let mut silent = run_at(0);
        silent.interrupted(&Ending::Silent, "", Some(0));
        assert!(matches!(
            silent.faults[0].1,
            Verdict::Undecided(Undecided::DidNotFinish)
        ));
    }

    #[test]
    fn a_fault_that_ends_the_process_late_keeps_what_every_run_finds() {
        let mut run = drawing(run_at(0));
        let found = json!({"status": "found", "noticed": 0, "everyRun": 0, "repeatable": true,
            "input": {}, "model": 1, "fault": 2});
        run.note("partly", found).expect("partly");
        run.interrupted(&Ending::TooMuchMemory, "", Some(0));
        assert!(matches!(&run.faults[0].1, Verdict::Found(found) if found.repeatable));

        // The limit of time leaves only the inputs that every run compares.
        run.note("fault", record(1)).expect("fault");
        let undecided = json!({"status": "undecided", "reason": "noInput"});
        run.note("partly", undecided).expect("partly");
        run.interrupted(&Ending::UnitTooLong, "", None);
        assert!(matches!(
            run.faults[1].1,
            Verdict::Undecided(Undecided::NoInput)
        ));
        assert!(!run.uses_drawn && run.outcome.is_none());
        assert_eq!((run.next_fault, run.crashes), (2, 0));
    }

    #[test]
    fn an_input_of_this_run_only_costs_no_score() {
        let mut run = drawing(run_at(3));
        run.note("drawn", json!({})).expect("drawn");
        run.interrupted(&Ending::Silent, "", None);
        assert!(!run.uses_drawn && run.outcome.is_none());

        let mut slow = drawing(run_at(3));
        slow.interrupted(&Ending::UnitTooLong, "", None);
        assert!(!slow.uses_drawn && slow.outcome.is_none());
        assert_eq!((slow.next_fault, slow.faults.len()), (3, 0));
        slow.note("fault", record(3)).expect("fault");
        slow.interrupted(&Ending::UnitTooLong, "", None);
        assert!(matches!(slow.outcome, Some(Err(_))));

        let mut often = drawing(run_at(0));
        for fault in 0..MAX_DRAWN_ENDINGS {
            assert!(often.uses_drawn);
            often.note("fault", record(fault)).expect("fault");
            let undecided = json!({"status": "undecided", "reason": "noInput"});
            often.note("partly", undecided).expect("partly");
            often.interrupted(&Ending::TooMuchMemory, "", None);
        }
        assert!(!often.uses_drawn);
        assert_eq!(often.faults.len(), MAX_DRAWN_ENDINGS);
    }

    #[test]
    fn every_job_gets_one_process_and_the_load_is_even() {
        let jobs: Vec<Job> = [5, 900, 10, 800, 20, 30]
            .map(|size| {
                let mut job = job();
                job.add("Rust", BTreeMap::from([("x".repeat(size), String::new())]));
                job
            })
            .into();
        let split = batches(&jobs, 2);
        assert_eq!(split, [vec![1], vec![3, 5, 4, 2, 0]]);
        assert_eq!(batches(&jobs[..1], 4), [[0]]);
        assert_eq!(workers(Some(1)), 1);
        assert!(workers(Some(u64::MAX)) <= MAX_WORKERS);
        assert!(workers(None) <= 2);
        let cores = thread::available_parallelism().map_or(1, usize::from);
        assert_eq!(workers(Some(32 << 30)), cores.min(MAX_WORKERS));
        assert_eq!(workers(Some(16 << 30)), cores.min(4));
    }

    #[test]
    fn confirm_cached_rejects_mismatched_oracle_witnesses() {
        let dir = tempfile::tempdir().expect("tempdir");
        let oracle_bin = dir.path().join("oracle");
        fs::write(
            &oracle_bin,
            "#!/bin/sh\nwhile IFS= read -r _; do printf '{\"ok\":false}\\n'; done\n",
        )
        .expect("write");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            fs::set_permissions(&oracle_bin, fs::Permissions::from_mode(0o755)).expect("chmod");
        }
        let programs = super::super::native::Programs::new(
            &crate::proof_cache::CacheOptions::default(),
            true,
            dir.path(),
        );
        let tools = LeanTools::of(dir.path().join("lean"), dir.path(), programs);
        let context = Context {
            root: dir.path(),
            sources: None,
            tools: &tools,
            oracle: TrustedOracle::new(dir.path(), oracle_bin),
            results: None,
        };
        let job = job();
        let cached = SpecStrength {
            module_name: "Specs.Fee".into(),
            status: StrengthStatus::Scored,
            reason: None,
            suites: vec![SuiteStrength {
                suite: "Rust".into(),
                noticed: 0,
                missed: 1,
                noticed_every_run: Some(0),
            }],
            decided_every_run: Some(0),
            candidates: 1,
            undecided: 0,
            left_out: 0,
            harmless: 0,
            not_run: 0,
            untried: 0,
            min_percent: None,
            untested_parts: Vec::new(),
            not_covered: Vec::new(),
            faults: vec![FaultReport {
                status: FaultStatus::Missed,
                missed_by: vec!["Rust".into()],
                reason: None,
                change: "changed".into(),
                definition: "Specs.Fee.evaluate".into(),
                file: None,
                line: None,
                catching: Some(Catching {
                    input: json!({"x": 1}),
                    model: json!({"ok": true}),
                    fault: json!({"ok": false}),
                    saved_inputs: None,
                }),
            }],
            rules: None,
        };
        let confirmed = confirm_cached(&context, &job, cached);
        assert_eq!(confirmed.status, StrengthStatus::Unavailable);
        assert!(
            confirmed
                .reason
                .as_deref()
                .is_some_and(|r| r.contains("oracle answer")),
            "{confirmed:?}"
        );
    }

    #[test]
    fn a_program_that_keeps_ending_gives_no_score() {
        let mut run = run_at(0);
        for _ in 0..=MAX_CRASHES {
            assert!(run.outcome.is_none());
            run.note("fault", record(4)).expect("fault");
            run.interrupted(&Ending::Silent, "", None);
        }
        assert!(matches!(run.outcome, Some(Err(_))));

        let mut slow = run_at(0);
        slow.interrupted(&Ending::UnitTooLong, "", Some(0));
        let reason = slow.outcome.expect("an outcome").expect_err("no score");
        assert!(reason.contains("120 seconds"), "{reason}");

        // Without a model there is nothing to go on with.
        let mut early = Run::new(0, &job());
        early.note("start", json!({})).expect("start");
        early.interrupted(&Ending::Silent, "Stack overflow\n detected", None);
        let reason = early.outcome.expect("an outcome").expect_err("no score");
        assert!(reason.ends_with(": Stack overflow detected"), "{reason}");
    }

    #[test]
    fn a_number_that_stalls_the_model_is_followed_by_a_smaller_one() {
        let mut run = Run::new(0, &job());
        run.note("limit", json!({"index": 2})).expect("limit");
        run.interrupted(&Ending::TooMuchMemory, "", None);
        assert_eq!(run.next_limit, 3);
        assert!(run.outcome.is_none());
    }

    #[test]
    fn records_that_do_not_fit_are_errors() {
        let mut run = Run::new(0, &job());
        assert!(run.note("result", json!({"status": "found"})).is_err());
        assert!(run.note("spec", json!({"found": -1})).is_err());
        assert!(run.note("fault", json!({"index": "one"})).is_err());
        let mut run = run_at(0);
        assert!(
            run.note("result", json!({"status": "undecided", "reason": "new"}))
                .is_err()
        );
        let mut run = run_at(0);
        assert!(run.note("result", json!({"status": "new"})).is_err());
        let mut run = run_at(0);
        run.note("result", json!({"status": "harmless"}))
            .expect("harmless");
        assert_eq!(run.faults.len(), 0);
        assert_eq!(run.harmless, 1);
        assert_eq!(run.next_fault, 1);
    }

    #[test]
    fn a_change_reads_as_a_sentence() {
        let fault = |change: &str| FaultRecord {
            index: 0,
            site: Site {
                module: "Specs.Fee".into(),
                definition: "Specs.Fee.evaluate".into(),
                lines: None,
            },
            parts: Vec::new(),
            change: change.into(),
            before: "a\n  ≤ b".into(),
            after: "c".into(),
            subject: "x".into(),
            case: Some(2),
            cases: Some(3),
        };
        for (kind, text) in [
            ("replaced", "`a ≤ b` became `c`"),
            ("alwaysTrue", "the condition `a ≤ b` became always true"),
            ("alwaysFalse", "the condition `a ≤ b` became always false"),
            ("noUpdate", "the field `x` kept its old value in `a ≤ b`"),
            (
                "wrongCase",
                "case 2 of 3 of the `match` on `x` became `c` instead of `a ≤ b`",
            ),
            ("", "a change that Lean cannot print"),
        ] {
            assert_eq!(change(&fault(kind)), text);
        }
    }

    #[test]
    fn a_changed_comparison_says_what_happens_to_equal_values() {
        let text = |order: &str| {
            equal_values(
                "compare a b",
                &format!("(compare a b).then\n  Ordering.{order}"),
            )
        };
        assert_eq!(text("lt"), ", so equal values count as less");
        assert_eq!(text("gt"), ", so equal values count as greater");
        let own = "(compare a b).then Ordering.lt";
        assert_eq!(equal_values(own, "compare a b"), "");
        assert_eq!(equal_values(own, &format!("{own} == x")), "");
    }

    #[test]
    fn a_cut_does_not_make_two_texts_equal() {
        let long = "x + ".repeat(200);
        let (before, after) = differing(&format!("{long}1"), &format!("{long}2"));
        assert!(
            before.starts_with('…') && before.ends_with("+ 1"),
            "{before}"
        );
        assert!(after.ends_with("+ 2") && after.chars().count() < MAX_CHANGE);
        assert_eq!(differing("a\n b", "a c"), ("a b".into(), "a c".into()));
    }

    #[test]
    fn a_crash_in_the_search_costs_one_condition_and_no_fault() {
        let mut run = run_at(0);
        run.note("search", json!({"condition": 3})).expect("search");
        run.interrupted(&Ending::TooMuchMemory, "", Some(0));
        assert_eq!((run.next_fault, run.faults.len()), (0, 0));
        assert_eq!(run.skip, [3]);
        run.note("fault", record(0)).expect("fault");
        run.note("search", json!({"condition": 4})).expect("search");
        run.note("searched", json!({})).expect("searched");
        run.interrupted(&Ending::TooMuchMemory, "", Some(0));
        assert_eq!((run.next_fault, run.faults.len()), (1, 1));
        assert_eq!(run.skip, [3]);
    }

    #[test]
    fn only_a_compared_fault_of_the_same_part_is_a_test_of_it() {
        let site = json!({"module": "Specs.A", "definition": "Specs.A.top", "lines": null});
        let with = |mut value: Value| {
            let fields = value.as_object_mut().expect("record");
            fields.extend(site.as_object().expect("site").clone());
            value
        };
        let run = |status: Value, parts: &[usize]| {
            let mut run = Run::new(0, &job());
            let list = json!({"found": 2, "kept": 2, "unfit": [with(json!({"parts": [0]}))], "parts": [
                {"kind": "value", "text": "n + 1", "same": [0, 2]},
                {"kind": "value", "text": "n", "same": [1]},
                {"kind": "value", "text": "x + 1", "same": [2]},
            ]});
            run.note("spec", list).expect("spec");
            let fault = with(json!({"index": 0, "parts": parts}));
            run.note("fault", fault).expect("fault");
            run.note("result", status).expect("result");
            let open = open_parts(&run)
                .into_iter()
                .map(|(part, _)| part.text.clone());
            open.collect::<Vec<_>>()
        };
        let found = json!({"status": "found", "noticed": 0, "everyRun": 0, "repeatable": true,
                           "input": 1, "model": 1, "fault": 2});
        let undecided = |reason: &str| json!({"status": "undecided", "reason": reason});

        assert_eq!(run(found.clone(), &[1, 0]), Vec::<String>::new());
        assert_eq!(run(found.clone(), &[2]), Vec::<String>::new());
        assert_eq!(
            run(json!({"status": "harmless"}), &[0]),
            Vec::<String>::new()
        );
        assert_eq!(run(found, &[1]), ["n + 1"]);
        for reason in ["noInput", "didNotFinish", "doesNotFit"] {
            assert_eq!(run(undecided(reason), &[0]), ["n + 1"], "{reason}");
        }
        assert_eq!(run(undecided("crashed"), &[1]), ["n + 1", "n"]);
    }

    #[test]
    fn only_a_call_without_a_compared_fault_is_named() {
        let site = json!({"module": "Specs.A", "definition": "Specs.A.top", "lines": null});
        let with = |mut value: Value| {
            let fields = value.as_object_mut().expect("record");
            fields.extend(site.as_object().expect("site").clone());
            value
        };
        let call = |name: &str, faults: &[usize], inside: &[usize]| {
            with(
                json!({"function": name, "before": format!("{name} a\n  b"), "faults": faults, "inside": inside}),
            )
        };
        let mut run = Run::new(0, &job());
        let calls = [
            call("compared", &[0], &[]),
            call("undecided", &[1], &[]),
            call("inner", &[], &[1]),
            call("in_compared", &[], &[0]),
            call("in_compared", &[1], &[]),
        ];
        run.note("spec", json!({"found": 2, "kept": 2, "calls": calls}))
            .expect("spec");
        let found = json!({"status": "found", "noticed": 0, "everyRun": 0, "repeatable": true,
                           "input": 1, "model": 1, "fault": 2});
        let undecided = json!({"status": "undecided", "reason": "noInput"});
        for (index, status) in [(0, found), (1, undecided)] {
            run.note("fault", with(json!({"index": index})))
                .expect("fault");
            run.note("result", status).expect("result");
        }
        let open = open_calls(&run)
            .into_iter()
            .map(|call| call.function.as_str());
        assert_eq!(open.collect::<Vec<_>>(), ["undecided", "in_compared"]);
    }

    #[test]
    fn many_crashes_keep_the_score_of_the_other_faults() {
        let mut run = run_at(0);
        run.kept = MAX_CRASHES + 5;
        let undecided = json!({"status": "undecided", "reason": "noInput"});
        run.note("result", undecided).expect("result");
        for fault in 1..=MAX_CRASHES + 1 {
            assert!(run.outcome.is_none());
            run.note("fault", record(fault)).expect("fault");
            run.interrupted(&Ending::TooMuchMemory, "", Some(fault));
        }
        assert!(matches!(run.outcome, Some(Ok(()))));
        assert_eq!(run.faults.len(), MAX_CRASHES + 2);
        assert_eq!(run.kept - run.next_fault, 3);
    }

    #[test]
    fn the_score_and_the_check_of_the_rules_share_one_limit_of_crashes() {
        let crash = Ending::TooMuchMemory;
        let mut run = run_at(0);
        run.crashes = MAX_CRASHES - 1;
        run.note("done", json!({})).expect("done");
        for index in [0, 1] {
            assert_eq!(run.rules.resumes(), index == 1);
            run.note("rules", json!({})).expect("rules");
            run.note("checking", json!({"index": index}))
                .expect("checking");
            assert!(run.check_interrupted(&crash, ""));
        }
        assert!(!run.is_pending());
        assert_eq!(run.crashes, MAX_CRASHES + 1);
        assert!(matches!(run.outcome, Some(Ok(()))), "the score stays");
    }

    #[test]
    fn a_change_is_placed_only_where_its_text_stands_once() {
        let text = "def f :=\n  if a ≤\n     3 then 1 else 1\ndef g := a ≤ 3\n";
        assert_eq!(changed_line(text, 1, 3, "a ≤ 3"), Some(2));
        assert_eq!(changed_line(text, 1, 4, "a ≤ 3"), None);
        assert_eq!(changed_line(text, 1, 3, "1"), None);
        assert_eq!(changed_line(text, 4, 4, "3"), Some(4));
        assert_eq!(changed_line(text, 1, 3, ""), None);
        let quoted = "/-- Free when a ≤ 3,\n/- or -/ so. -/\ndef f := -- a ≤ 3\n  a≤3\n";
        assert_eq!(changed_line(quoted, 1, 4, "a ≤ 3"), Some(4));
        let typed = quoted.replace("a≤3", "a <= 3 /\\ b >= 4");
        assert_eq!(changed_line(&typed, 1, 4, "a ≤ 3 ∧ b ≥ 4"), Some(4));
        assert_eq!(changed_line(text, 0, 3, "3"), None);
    }

    #[test]
    fn every_part_of_a_job_changes_its_cache_key() {
        let base = || {
            let mut item = job();
            item.fixed = Some(BTreeSet::from(["{\"x\":1}".into()]));
            item.saved_inputs = Some("specs/corpus/fee.jsonl".into());
            item.rules = Some(vec!["Rule 1".into()]);
            item.generated = vec!["Specs.Fee.SpecInput".into()];
            item.add("Rust", BTreeMap::from([("{\"x\":1}".into(), "7".into())]));
            item
        };
        let baseline = base().cache_key();
        assert_eq!(base().cache_key(), baseline);

        let mut variants = Vec::new();
        let mut v = base();
        v.module = "Specs.Other".into();
        variants.push(v);

        let mut v = base();
        v.route = "other".into();
        variants.push(v);

        let mut v = base();
        v.complete = true;
        variants.push(v);

        let mut v = base();
        v.suites.push("Python".into());
        variants.push(v);

        let mut v = base();
        v.generated.push("Specs.Fee.SpecOutput".into());
        variants.push(v);

        let mut v = base();
        v.fixed = None;
        variants.push(v);

        let mut v = base();
        v.saved_inputs = None;
        variants.push(v);

        let mut v = base();
        v.rules = Some(vec!["Rule 2".into()]);
        variants.push(v);

        let mut v = base();
        v.add("Rust", BTreeMap::from([("{\"x\":2}".into(), "0".into())]));
        variants.push(v);

        for variant in variants {
            assert_ne!(variant.cache_key(), baseline);
        }
    }
}
