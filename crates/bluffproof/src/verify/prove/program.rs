//! Runs the Lean program of `prove` and reads its records while it works.
//!
//! The program ends itself when a model does not finish or the memory runs out, and Lean may crash
//! on a model that recurses too deeply. Then it is started again for the specs that are left, with
//! less to do for the one it stopped in.

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::Output;
use std::thread;
use std::time::Duration;

use serde::Deserialize;
use serde_json::{Map, Value, json};

use super::super::TempDirGuard;
use super::super::lean_tools::LeanTools;
use super::super::source_check::{library_modules, one_library_each};
use super::Target;
use crate::lake_policy::LakePackage;
use crate::lean_audit::AuditedModule;

/// One line of the program's output.
#[derive(Clone, Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase")]
pub(super) enum Record {
    /// What the program is about to do, for when it does not come back.
    Begin {
        module: String,
        theorem: Option<String>,
        phase: Phase,
    },
    Scenarios {
        module: String,
        results: Vec<Value>,
    },
    Theorem(Box<Theorem>),
    /// `verify` refuses what a theorem says, which only the whole file shows.
    Empty(Refusal),
    /// A command other than a theorem or an example that Lean refuses. The program reads no further.
    Broken(Message),
    /// The spec imports a module, itself or through another one, that no library holds. The program
    /// reads no further.
    Stray {
        module: String,
        import: String,
    },
    Example(Message),
    Warning(Message),
    Done {
        module: String,
    },
    Stopped {
        reason: String,
    },
    Complete,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub(super) enum Phase {
    Scenarios,
    Search,
    Tactics,
    /// Checks whether a theorem says anything about the model.
    Meaning,
}

#[derive(Clone, Debug, Deserialize)]
pub(super) struct Refusal {
    pub(super) module: String,
    pub(super) theorem: String,
    pub(super) message: String,
}

#[derive(Clone, Debug, Deserialize)]
pub(super) struct Message {
    pub(super) module: String,
    pub(super) line: usize,
    #[serde(rename = "message")]
    pub(super) text: String,
}

/// What a theorem holds in its file.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub(super) enum Standing {
    Proved,
    /// The proof is `sorry` and nothing else.
    Sorry,
    /// A `sorry` stands inside the proof.
    Incomplete,
    Broken,
    /// It is proved from something that is not.
    Depends,
    /// The proof holds with a warning, which fails the build.
    Warned,
}

/// What the program could do for a theorem without a proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub(super) enum Help {
    None,
    Unstated,
    Unmodeled,
    False,
    Stopped,
    Found,
    Warned,
    /// It has a proof, but says nothing about the model, so `verify` refuses it.
    Empty,
    /// It has a proof, and what it says could not be checked.
    Unjudged,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct Theorem {
    pub(super) module: String,
    #[serde(rename = "theorem")]
    pub(super) name: String,
    pub(super) at: usize,
    pub(super) standing: Standing,
    pub(super) help: Help,
    /// The line and text of the error or warning in the file.
    pub(super) line: Option<usize>,
    pub(super) message: Option<String>,
    pub(super) proof: Option<String>,
    pub(super) proof_line: Option<usize>,
    /// Why it is `Empty` or `Unjudged`.
    pub(super) judgement: Option<String>,
    /// The bytes that the proof replaces in the source that the program got, and whether `by`
    /// stands before them.
    pub(super) start: Option<usize>,
    pub(super) stop: Option<usize>,
    #[serde(default)]
    pub(super) by: bool,
    pub(super) tried: Option<u64>,
    pub(super) matched: Option<u64>,
    pub(super) unsearched: Option<String>,
    /// The input, when a variable of the statement is one, and what the model gives for it.
    pub(super) input: Option<Value>,
    pub(super) model: Option<Value>,
    /// The values of all variables.
    pub(super) values: Option<Vec<Value>>,
    /// Whether one of them is a state, given as the commands that lead to it.
    #[serde(default)]
    pub(super) reached: bool,
    pub(super) part: Option<String>,
    pub(super) left: Option<String>,
    pub(super) right: Option<String>,
    #[serde(default)]
    pub(super) kernel: bool,
    pub(super) warning: Option<String>,
}

impl Record {
    fn module(&self) -> Option<&str> {
        match self {
            Self::Begin { module, .. }
            | Self::Scenarios { module, .. }
            | Self::Stray { module, .. }
            | Self::Done { module } => Some(module),
            Self::Theorem(theorem) => Some(&theorem.module),
            Self::Empty(refusal) => Some(&refusal.module),
            Self::Broken(found) | Self::Example(found) | Self::Warning(found) => {
                Some(&found.module)
            }
            Self::Stopped { .. } | Self::Complete => None,
        }
    }

    /// Gives an import that no library holds the message that `verify` has for it.
    fn explain(self, packages: &[LakePackage]) -> Self {
        let Self::Stray { module, import } = self else {
            return self;
        };
        let stray = AuditedModule {
            name: import,
            proves: true,
            declarations: 0,
            imports: Vec::new(),
        };
        let refused = one_library_each(std::slice::from_ref(&stray), packages, None);
        let text = refused.err().unwrap_or_else(|| {
            format!(
                "Lake did not build the imported module {} from a library. Run `prove` again.",
                stray.name
            )
        });
        let line = 1;
        Self::Broken(Message { module, line, text })
    }

    fn ends_module(&self) -> bool {
        matches!(self, Self::Done { .. } | Self::Broken(_))
    }
}

/// What the program found out about one spec.
#[derive(Debug, Default)]
pub(super) struct Found {
    pub(super) records: Vec<Record>,
    /// Why the program did not read the spec to its end.
    pub(super) stopped: Option<String>,
}

impl Found {
    /// Whether the program looked at every theorem.
    pub(super) fn is_complete(&self) -> bool {
        (self.records.iter()).any(|record| matches!(record, Record::Done { .. }))
    }

    /// Takes the proofs away from the theorems that the end of the run refused.
    fn refuse_empty(&mut self) {
        let refused: BTreeMap<String, String> = (self.records.iter())
            .filter_map(|record| match record {
                Record::Empty(refusal) => Some((refusal.theorem.clone(), refusal.message.clone())),
                _ => None,
            })
            .collect();
        for record in &mut self.records {
            if let Record::Theorem(theorem) = record
                && let Some(reason) = refused.get(&theorem.name)
                && theorem.help != Help::False
            {
                theorem.help = Help::Empty;
                theorem.judgement = Some(reason.clone());
            }
        }
    }
}

/// Which inputs the search may use, for a model that did not finish on the larger ones.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Search {
    All,
    Small,
    None,
}

impl Search {
    fn less(self) -> Self {
        match self {
            Self::All => Self::Small,
            Self::Small | Self::None => Self::None,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::All => "all",
            Self::Small => "small",
            Self::None => "none",
        }
    }
}

struct Job<'a> {
    target: &'a Target,
    /// For the scenarios, and for theorems that are not in `limited`.
    search: Search,
    limited: BTreeMap<String, Search>,
    skip: Vec<String>,
    unjudged: Vec<String>,
    /// What earlier runs said about theorems they finished.
    known: Vec<Theorem>,
}

impl<'a> Job<'a> {
    fn new(target: &'a Target) -> Self {
        Self {
            target,
            search: Search::All,
            limited: BTreeMap::new(),
            skip: Vec::new(),
            unjudged: Vec::new(),
            known: Vec::new(),
        }
    }

    /// Takes away what the program did not come back from. `false` when nothing is left to take.
    fn ease(&mut self, phase: Phase, theorem: Option<String>) -> bool {
        match (phase, theorem) {
            (Phase::Tactics, Some(theorem)) => {
                let is_new = !self.skip.contains(&theorem);
                self.skip.push(theorem);
                is_new
            }
            (Phase::Meaning, Some(theorem)) => {
                let is_new = !self.unjudged.contains(&theorem);
                self.unjudged.push(theorem);
                is_new
            }
            (Phase::Search, Some(theorem)) => {
                let search = self.limited.entry(theorem).or_insert(self.search);
                let less = search.less();
                let was = std::mem::replace(search, less);
                was != Search::None
            }
            _ => {
                let less = self.search.less();
                let was = std::mem::replace(&mut self.search, less);
                was != Search::None
            }
        }
    }

    /// Adds the theorems that a run finished, so that the next one does not start over with them.
    /// A run that only repeats a proof does not search again.
    fn learn(&mut self, records: &[Record]) {
        for record in records {
            let Record::Theorem(theorem) = record else {
                continue;
            };
            let mut theorem = Theorem::clone(theorem);
            if let Some(at) = (self.known.iter()).position(|known| known.name == theorem.name) {
                let known = self.known.remove(at);
                theorem.tried = theorem.tried.or(known.tried);
                theorem.matched = theorem.matched.or(known.matched);
            }
            self.known.push(theorem);
        }
    }

    /// The records of the last run, with what each run said about the theorems and `earlier` said
    /// about the scenarios.
    fn complete(&self, records: Vec<Record>, earlier: Vec<Record>) -> Vec<Record> {
        let is_scenarios = |record: &Record| matches!(record, Record::Scenarios { .. });
        let repeated = records.iter().any(is_scenarios);
        let others = (earlier.into_iter())
            .filter(|record| !repeated && is_scenarios(record))
            .chain(records)
            .filter(|record| !matches!(record, Record::Theorem(_)));
        let mut known: Vec<&Theorem> = self.known.iter().collect();
        known.sort_by_key(|theorem| theorem.at);
        let theorems = known
            .into_iter()
            .map(|known| Record::Theorem(Box::new(known.clone())));
        others.chain(theorems).collect()
    }

    fn input(&self) -> Value {
        let target = self.target;
        let scenarios = target.feature.iter().flat_map(|feature| &feature.scenarios);
        let ranges = target.feature.iter().flat_map(|feature| &feature.ranges);
        json!({
            "module": target.module,
            "file": target.file,
            // Lean counts a line end as one byte. `write` finds the place in the file again.
            "source": target.source.replace("\r\n", "\n"),
            "scenarios": scenarios.map(|scenario| &scenario.input).collect::<Vec<_>>(),
            "inputs": target.samples.inputs,
            "nats": target.samples.nats,
            "strings": target.samples.strings,
            "ranges": ranges
                .map(|(field, declared)| json!([field, declared.range.min, declared.range.max]))
                .collect::<Vec<_>>(),
            "unstated": target.unstated,
            "unmodeled": target.unmodeled,
            "compiled": target.blocks.is_some(),
            "machine": target.is_machine(),
            "rules": (target.blocks.as_ref()).map_or(&[][..], |blocks| blocks.rules()),
            "unjudged": self.unjudged,
            "search": self.search.name(),
            "skip": self.skip,
            "limited": (self.limited.iter())
                .map(|(theorem, search)| json!([theorem, search.name()]))
                .collect::<Vec<_>>(),
            "known": (self.known.iter())
                .map(|known| {
                    let proof = known.proof.as_ref().filter(|_| super::write::is_new(known));
                    json!([known.name, proof])
                })
                .collect::<Vec<_>>(),
        })
    }
}

/// How one run of the program ended.
struct Ended {
    records: Vec<Record>,
    /// What Lean printed, when the program did not reach its end.
    failure: Option<String>,
    /// Whether it took all the time that one Lean process has. Another run would do the same.
    out_of_time: bool,
}

/// Runs the program until it has read every target. Calls `show` for each record when it comes.
pub(super) fn run(
    (tools, packages): (&LeanTools, &[LakePackage]),
    options: &Map<String, Value>,
    targets: &[&Target],
    show: &mut impl FnMut(&Record),
) -> Result<Vec<Found>, String> {
    let mut found: Vec<Found> = targets.iter().map(|_| Found::default()).collect();
    let mut left: Vec<(usize, Job<'_>)> = (targets.iter().enumerate())
        .map(|(at, &target)| (at, Job::new(target)))
        .collect();
    let libraries = library_modules(packages)?;
    while !left.is_empty() {
        let specs: Vec<Value> = left.iter().map(|(_, job)| job.input()).collect();
        let input = tools.prover_input(&specs, &libraries, options);
        let ended = run_once(tools, &input, show)?;
        let mut progress = false;
        left.retain_mut(|(at, job)| {
            let own: Vec<Record> = (ended.records.iter())
                .filter(|record| record.module() == Some(&job.target.module))
                .map(|record| record.clone().explain(packages))
                .collect();
            let done = own.last().is_some_and(Record::ends_module);
            if !own.is_empty() {
                job.learn(&own);
                let earlier = std::mem::take(&mut found[*at].records);
                found[*at].records = job.complete(own, earlier);
            }
            progress |= done;
            !done
        });
        let Some(failure) = ended.failure else { break };
        if ended.out_of_time {
            for (at, _) in left {
                found[at].stopped = Some(failure.clone());
            }
            break;
        }
        let eased = ease_open(&mut left, &ended.records);
        if !eased && !progress {
            // Nothing says where it stopped, so the first spec that is left gets the blame.
            let (at, _) = left.remove(0);
            found[at].stopped = Some(failure);
        }
    }
    found.iter_mut().for_each(Found::refuse_empty);
    Ok(found)
}

/// Gives the spec that the program did not come back from less to do.
fn ease_open(left: &mut [(usize, Job<'_>)], records: &[Record]) -> bool {
    let last = records
        .iter()
        .rev()
        .find(|record| record.module().is_some());
    let Some(Record::Begin {
        module,
        theorem,
        phase,
    }) = last
    else {
        return false;
    };
    left.iter_mut()
        .find(|(_, job)| job.target.module == *module)
        .is_some_and(|(_, job)| job.ease(*phase, theorem.clone()))
}

fn run_once(
    tools: &LeanTools,
    input: &Value,
    show: &mut impl FnMut(&Record),
) -> Result<Ended, String> {
    let dir = TempDirGuard::new("bluffproof-prove")?;
    let write = |name: &str, text: &str| -> Result<PathBuf, String> {
        let path = dir.path().join(name);
        fs::write(&path, text)
            .map_err(|err| format!("failed writing {}: {err}", path.display()))?;
        Ok(path)
    };
    let input = write("input.json", &input.to_string())?;
    let output = write("records.jsonl", "")?;
    let mut tail = Tail::open(&output)?;
    let mut records = Vec::new();
    let ended = thread::scope(|scope| {
        let program = scope.spawn(|| tools.run_prover(&input, &output));
        while !program.is_finished() {
            tail.read(&mut records, show)?;
            thread::sleep(Duration::from_millis(50));
        }
        (program.join()).map_err(|_| "the prover thread panicked".to_owned())
    })?;
    // What it wrote before the time was up stays.
    tail.read(&mut records, show)?;
    let failure = match &ended {
        Ok(ended) => failure(&records, ended),
        Err(err) => Some(err.clone()),
    };
    Ok(Ended {
        records,
        failure,
        out_of_time: ended.is_err(),
    })
}

/// Why the program did not reach its end, if it did not.
fn failure(records: &[Record], ended: &Output) -> Option<String> {
    match records.last() {
        Some(Record::Complete) => None,
        Some(Record::Stopped { reason }) if reason == "time" => {
            Some("the model did not finish in time".into())
        }
        Some(Record::Stopped { .. }) => Some("the memory limit was reached".into()),
        _ => Some(super::super::lean_tools::failure_text(ended)),
    }
}

/// Reads the lines of a file that another program still writes.
struct Tail {
    reader: BufReader<File>,
    line: String,
}

impl Tail {
    fn open(path: &Path) -> Result<Self, String> {
        let file =
            File::open(path).map_err(|err| format!("cannot read {}: {err}", path.display()))?;
        Ok(Self {
            reader: BufReader::new(file),
            line: String::new(),
        })
    }

    fn read(
        &mut self,
        records: &mut Vec<Record>,
        show: &mut impl FnMut(&Record),
    ) -> Result<(), String> {
        loop {
            let size = self
                .reader
                .read_line(&mut self.line)
                .map_err(|err| format!("cannot read the records of the prover: {err}"))?;
            if size == 0 || !self.line.ends_with('\n') {
                return Ok(());
            }
            let record = serde_json::from_str(&self.line)
                .map_err(|err| format!("unexpected record of the prover: {err}: {}", self.line))?;
            self.line.clear();
            show(&record);
            records.push(record);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_record_that_is_still_being_written_waits_for_its_end() {
        use std::io::Write as _;

        let dir = TempDirGuard::new("bluffproof-tail-test").expect("temp dir");
        let path = dir.path().join("records");
        let mut file = File::create(&path).expect("create");
        let mut tail = Tail::open(&path).expect("open");
        let mut records = Vec::new();
        file.write_all(b"{\"kind\":\"done\",\"mod").expect("write");
        tail.read(&mut records, &mut |_| {}).expect("read");
        assert!(records.is_empty());
        file.write_all(b"ule\":\"Specs.A\"}\n{\"kind\":\"complete\"}\n")
            .expect("write");
        tail.read(&mut records, &mut |_| {}).expect("read");
        assert!(
            matches!(&records[..], [Record::Done { module }, Record::Complete] if module == "Specs.A")
        );
        file.write_all(b"{}\n").expect("write");
        assert!(tail.read(&mut records, &mut |_| {}).is_err());
    }

    #[test]
    fn a_job_gives_up_step_by_step() {
        let target = Target::default();
        let mut job = Job::new(&target);
        let theorem = || Some("a".to_owned());
        assert!(job.ease(Phase::Search, theorem()) && job.limited["a"] == Search::Small);
        assert!(job.search == Search::All);
        assert!(job.ease(Phase::Search, theorem()) && !job.ease(Phase::Search, theorem()));
        assert!(job.ease(Phase::Scenarios, None) && job.search == Search::Small);
        assert!(job.ease(Phase::Scenarios, None) && !job.ease(Phase::Scenarios, None));
        assert!(job.ease(Phase::Tactics, theorem()) && !job.ease(Phase::Tactics, theorem()));
    }
}
