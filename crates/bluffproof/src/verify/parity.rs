//! Runs the parity suites against the oracle and checks what they compared.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::fs;
use std::hash::{BuildHasher as _, Hasher as _, RandomState};
use std::io::ErrorKind;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::{Mutex, PoisonError};
use std::time::Instant;

use serde_json::Value;

use super::strength::RouteInputs;
use super::{
    CLASSIC_MIN_REPLIES, REASK_TIMEOUT, Suite, TempDirGuard, elapsed_ms, normalize_env_path,
    oracle_request, query_oracle, shown,
};
use crate::diagnostics::DISTRUSTED_REPLY;
use crate::gherkin::inputs::ParityInputs;
use crate::gherkin::machine::sequences;
use crate::gherkin::{self, FeatureSpec};
use crate::report::{SuiteReportEntry, VerifyReport};

/// The oracle binary parity runs, and the variable that named it when it was not built here.
#[derive(Clone, Debug)]
pub(super) struct ParityOracle {
    pub(super) path: PathBuf,
    pub(super) override_var: Option<&'static str>,
}

impl ParityOracle {
    pub(super) fn override_note(&self) -> Option<String> {
        self.override_var.map(|var| {
            format!(
                "{var}={}, source not checked: Bluffproof did not build this binary and cannot tell which source built it",
                self.path.display()
            )
        })
    }
}

pub(super) fn oracle_env_override(
    bluffproof_bin: Option<&OsStr>,
    legacy_bin: Option<&OsStr>,
) -> Option<Result<ParityOracle, String>> {
    for (env_name, candidate) in [
        ("BLUFFPROOF_ORACLE_BIN", bluffproof_bin),
        ("LEAN_ORACLE_BIN", legacy_bin),
    ] {
        if let Some(raw) = candidate
            && let Some(path) = normalize_env_path(raw)
        {
            let abs = std::path::absolute(&path).unwrap_or(path);
            if abs.is_file() {
                return Some(Ok(ParityOracle {
                    path: abs,
                    override_var: Some(env_name),
                }));
            }
            return Some(Err(format!("{env_name} does not exist: {}", abs.display())));
        }
    }
    None
}

/// Records that parity replies came from an override binary, on stderr and in the report, since
/// stdout may carry the JSON or Markdown report.
pub(super) fn mark_oracle_override(report: &mut VerifyReport, oracle: &ParityOracle) {
    if let Some(mut note) = oracle.override_note() {
        if report.oracle_override_unmatched {
            note.push_str(
                ". Its bytes differ from the oracle this run built, so the run is not recorded as complete verification",
            );
        }
        eprintln!("warning: Oracle Parity used {note}");
        report.oracle_override = Some(note);
    }
}

fn escape_sh_single_quote(path: &Path) -> Vec<u8> {
    let mut quoted = vec![b'\''];
    for &byte in path.as_os_str().as_encoded_bytes() {
        if byte == b'\'' {
            quoted.extend_from_slice(br#"'"'"'"#);
        } else {
            quoted.push(byte);
        }
    }
    quoted.push(b'\'');
    quoted
}

/// The scenario rows, the saved and guided inputs, and the inputs the test generates itself. Each
/// part counts on its own, so a long guide does not make up for generated inputs that are missing.
pub(super) fn comparison_minimum(feature: &FeatureSpec, inputs: &ParityInputs) -> usize {
    gherkin::harness::generated_case_count(feature)
        + feature.scenarios.len()
        + inputs.required(&feature.slug).len()
}

pub(super) struct ParityRequirements<'a> {
    pub(super) min_valid_replies: usize,
    /// Distinct reported inputs each hand-written spec needs.
    pub(super) min_distinct: usize,
    pub(super) targets: Vec<&'a FeatureSpec>,
    pub(super) inputs: &'a ParityInputs,
    pub(super) aliases: &'a BTreeMap<&'a str, &'a str>,
    /// Labelled route sets that each need their own minimum of non-error replies.
    pub(super) route_groups: Vec<(String, BTreeSet<String>)>,
    /// The suite has no `spec` key, so it has to cover every selected spec.
    pub(super) unscoped: bool,
}

impl<'a> ParityRequirements<'a> {
    /// The same for some of the features, when adapters answer for the others.
    fn only(&self, targets: Vec<&'a FeatureSpec>) -> Self {
        let minimum = |feature: &&FeatureSpec| comparison_minimum(feature, self.inputs);
        Self {
            min_valid_replies: if targets.is_empty() {
                CLASSIC_MIN_REPLIES
            } else {
                targets.iter().map(minimum).sum()
            },
            targets,
            route_groups: self.route_groups.clone(),
            ..*self
        }
    }
}

impl ParityRequirements<'_> {
    fn normalize<'a>(&'a self, slug: &'a str) -> &'a str {
        self.aliases.get(slug).copied().unwrap_or(slug)
    }

    fn is_target(&self, slug: &str) -> bool {
        self.targets.iter().any(|feature| feature.slug == slug)
    }

    /// Whether evidence on `route`, a normalized slug, can count for this suite.
    fn credits(&self, route: &str) -> bool {
        self.is_target(route)
            || self
                .route_groups
                .iter()
                .any(|(_, routes)| routes.contains(route))
    }

    /// Advice for a suite that must cover several hand-written specs and missed one.
    fn scope_hint(&self) -> &'static str {
        if self.unscoped && self.route_groups.len() + self.targets.len() > 1 {
            ". A suite without a `spec` key must cover every selected spec; give each spec its own [suites.<name>] entry with a `spec` key to split them"
        } else {
            ""
        }
    }
}

/// The oracle binary as it was before the suites ran.
pub(super) struct TrustedOracle {
    binary: PathBuf,
    pub(super) cwd: PathBuf,
    identity: OracleIdentity,
    cache: Mutex<BTreeMap<(String, String), Reply>>,
}

#[cfg(unix)]
type OracleIdentity = (u64, u64, u64, i64, i64, i64, i64);

#[cfg(not(unix))]
type OracleIdentity = (u64, Option<std::time::SystemTime>);

fn oracle_identity(binary: &Path) -> std::io::Result<OracleIdentity> {
    let metadata = fs::metadata(binary)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        // A write or a replacement always moves the change time, which a program cannot set.
        Ok((
            metadata.dev(),
            metadata.ino(),
            metadata.len(),
            metadata.mtime(),
            metadata.mtime_nsec(),
            metadata.ctime(),
            metadata.ctime_nsec(),
        ))
    }
    #[cfg(not(unix))]
    Ok((metadata.len(), metadata.modified().ok()))
}

impl TrustedOracle {
    pub(super) fn new(root: &Path, binary: PathBuf) -> Result<Self, String> {
        let identity = oracle_identity(&binary)
            .map_err(|err| format!("cannot read the oracle {}: {err}", binary.display()))?;
        Ok(Self {
            binary,
            cwd: root.to_path_buf(),
            identity,
            cache: Mutex::new(BTreeMap::new()),
        })
    }

    pub(super) fn binary(&self) -> &Path {
        &self.binary
    }

    pub(super) fn check_unchanged(&self) -> Result<(), String> {
        if oracle_identity(&self.binary).ok() == Some(self.identity) {
            return Ok(());
        }
        Err(format!(
            "the oracle {} changed while the suites ran, so its answers cannot be trusted; keep suites from writing to formal/.lake and run verify again",
            self.binary.display()
        ))
    }

    fn query_missing(&self, missing: &[(String, String)]) -> Result<Vec<Value>, String> {
        const PARALLEL_ORACLE_THRESHOLD: usize = 2000;
        const MAX_ORACLE_WORKERS: usize = 4;

        let workers = std::thread::available_parallelism()
            .map_or(1, usize::from)
            .min(MAX_ORACLE_WORKERS);
        if missing.len() <= PARALLEL_ORACLE_THRESHOLD || workers <= 1 {
            return self.query_chunk(missing);
        }
        let chunk_size = missing.len().div_ceil(workers);
        let chunks: Vec<&[(String, String)]> = missing.chunks(chunk_size).collect();
        let results = super::run_in_order(&chunks, workers, |chunk| self.query_chunk(chunk));
        let mut all = Vec::with_capacity(missing.len());
        for chunk_replies in results {
            all.extend(chunk_replies?);
        }
        Ok(all)
    }

    fn query_chunk(&self, chunk: &[(String, String)]) -> Result<Vec<Value>, String> {
        let temp = TempDirGuard::new("bluffproof-evidence")?;
        let requests: Vec<String> = chunk
            .iter()
            .map(|(route, input)| oracle_request(route, input))
            .collect();
        let replies = query_oracle(
            &self.cwd,
            &self.binary,
            temp.path(),
            &requests,
            REASK_TIMEOUT,
        )
        .map_err(|err| {
            format!("asking the oracle again for the inputs the suite reported: {err}")
        })?;
        self.check_unchanged()?;
        Ok(replies)
    }

    /// Asks the oracle directly, without the shim, for each route and canonical input.
    pub(super) fn answers(
        &self,
        questions: BTreeSet<(String, String)>,
    ) -> Result<BTreeMap<(String, String), Reply>, String> {
        self.check_unchanged()?;
        if questions.is_empty() {
            return Ok(BTreeMap::new());
        }
        let mut cache = self.cache.lock().unwrap_or_else(PoisonError::into_inner);
        let missing: Vec<(String, String)> = questions
            .iter()
            .filter(|question| !cache.contains_key(*question))
            .cloned()
            .collect();
        if !missing.is_empty() {
            let replies = self.query_missing(&missing)?;
            for (question, reply) in missing.into_iter().zip(&replies) {
                cache.insert(question, Reply::new(reply));
            }
        }
        Ok(questions
            .into_iter()
            .map(|question| {
                let reply = cache[&question].clone();
                (question, reply)
            })
            .collect())
    }
}

/// An output in canonical form. Two wire errors agree whatever their messages say.
#[derive(Clone, Debug)]
pub(super) struct Reply {
    pub(super) json: String,
    pub(super) rejected: bool,
}

impl Reply {
    pub(super) fn new(value: &Value) -> Self {
        Self {
            json: canonical_json(value),
            rejected: is_wire_error(value),
        }
    }

    fn agrees(&self, other: &Self) -> bool {
        self.json == other.json || (self.rejected && other.rejected)
    }
}

struct ParityLogs {
    requests: PathBuf,
    replies: PathBuf,
    report: PathBuf,
    /// What each parity test must compare, for the suite to read.
    inputs: PathBuf,
    /// Where the suite writes the shrunk inputs that failed.
    failures: PathBuf,
    /// Names this run of the suite. Each generated parity test repeats it in its records.
    run: String,
}

#[derive(Default)]
pub(super) struct OracleObservations {
    pub(super) counts: BTreeMap<String, usize>,
    pub(super) by_input: BTreeMap<(String, String), OracleAnswer>,
}

pub(super) struct OracleAnswer {
    reply: String,
    remaining: usize,
}

struct Comparison {
    spec: String,
    /// The language of the generated parity test that wrote the row.
    harness: Option<String>,
    input: Value,
    actual: Value,
}

/// What a generated parity test writes before its first comparison and as its last step.
struct HarnessRecord {
    spec: String,
    harness: String,
    run: String,
    event: HarnessEvent,
    /// How many comparisons the test wrote, in its last record.
    comparisons: Option<usize>,
}

#[derive(Clone, Copy, PartialEq, Eq, serde::Deserialize)]
#[serde(rename_all = "lowercase")]
enum HarnessEvent {
    Started,
    Finished,
}

enum ReportLine {
    Record(HarnessRecord),
    Comparison(Comparison),
}

#[derive(Clone, Copy, serde::Deserialize)]
#[serde(field_identifier, rename_all = "lowercase")]
enum ReportField {
    Spec,
    Harness,
    Input,
    Actual,
    Run,
    Event,
    Comparisons,
}

#[derive(Default)]
enum OptionalField<T> {
    #[default]
    Missing,
    Null,
    Value(T),
}

impl<T> OptionalField<T> {
    fn is_present(&self) -> bool {
        !matches!(self, Self::Missing)
    }

    fn into_option(self) -> Option<T> {
        match self {
            Self::Value(value) => Some(value),
            Self::Missing | Self::Null => None,
        }
    }
}

#[derive(Default)]
struct ReportLineFields {
    spec: Option<String>,
    harness: OptionalField<String>,
    input: Option<Value>,
    actual: Option<Value>,
    run: Option<String>,
    event: Option<HarnessEvent>,
    comparisons: OptionalField<usize>,
}

fn take_once<'de, T: serde::Deserialize<'de>, A: serde::de::MapAccess<'de>>(
    slot: &mut Option<T>,
    map: &mut A,
    name: &'static str,
) -> Result<(), A::Error> {
    if slot.is_some() {
        return Err(serde::de::Error::duplicate_field(name));
    }
    *slot = Some(map.next_value()?);
    Ok(())
}

fn take_optional<'de, T: serde::Deserialize<'de>, A: serde::de::MapAccess<'de>>(
    slot: &mut OptionalField<T>,
    map: &mut A,
    name: &'static str,
) -> Result<(), A::Error> {
    if slot.is_present() {
        return Err(serde::de::Error::duplicate_field(name));
    }
    *slot = match map.next_value::<Option<T>>()? {
        Some(value) => OptionalField::Value(value),
        None => OptionalField::Null,
    };
    Ok(())
}

impl ReportLineFields {
    fn take_field<'de, A: serde::de::MapAccess<'de>>(
        &mut self,
        field: ReportField,
        map: &mut A,
    ) -> Result<(), A::Error> {
        match field {
            ReportField::Spec => take_once(&mut self.spec, map, "spec"),
            ReportField::Harness => take_optional(&mut self.harness, map, "harness"),
            ReportField::Input => take_once(&mut self.input, map, "input"),
            ReportField::Actual => take_once(&mut self.actual, map, "actual"),
            ReportField::Run => take_once(&mut self.run, map, "run"),
            ReportField::Event => take_once(&mut self.event, map, "event"),
            ReportField::Comparisons => take_optional(&mut self.comparisons, map, "comparisons"),
        }
    }

    fn finish<E: serde::de::Error>(self) -> Result<ReportLine, E> {
        if self.event.is_some() || self.run.is_some() || self.comparisons.is_present() {
            self.finish_record()
        } else {
            self.finish_comparison()
        }
    }

    fn finish_record<E: serde::de::Error>(self) -> Result<ReportLine, E> {
        const RECORD_FIELDS: &[&str] = &["spec", "harness", "run", "event", "comparisons"];
        if self.input.is_some() {
            return Err(E::unknown_field("input", RECORD_FIELDS));
        }
        if self.actual.is_some() {
            return Err(E::unknown_field("actual", RECORD_FIELDS));
        }
        Ok(ReportLine::Record(HarnessRecord {
            spec: self.spec.ok_or_else(|| E::missing_field("spec"))?,
            harness: self
                .harness
                .into_option()
                .ok_or_else(|| E::missing_field("harness"))?,
            run: self.run.ok_or_else(|| E::missing_field("run"))?,
            event: self.event.ok_or_else(|| E::missing_field("event"))?,
            comparisons: self.comparisons.into_option(),
        }))
    }

    fn finish_comparison<E: serde::de::Error>(self) -> Result<ReportLine, E> {
        Ok(ReportLine::Comparison(Comparison {
            spec: self.spec.ok_or_else(|| E::missing_field("spec"))?,
            harness: self.harness.into_option(),
            input: self.input.ok_or_else(|| E::missing_field("input"))?,
            actual: self.actual.ok_or_else(|| E::missing_field("actual"))?,
        }))
    }
}

impl<'de> serde::Deserialize<'de> for ReportLine {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct ReportLineVisitor;

        impl<'de> serde::de::Visitor<'de> for ReportLineVisitor {
            type Value = ReportLine;

            fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                formatter.write_str("a parity comparison or harness lifecycle JSON object")
            }

            fn visit_map<A: serde::de::MapAccess<'de>>(
                self,
                mut map: A,
            ) -> Result<Self::Value, A::Error> {
                let mut fields = ReportLineFields::default();
                while let Some(key) = map.next_key::<ReportField>()? {
                    fields.take_field(key, &mut map)?;
                }
                fields.finish()
            }
        }

        deserializer.deserialize_map(ReportLineVisitor)
    }
}

/// Everything the suite wrote to `BLUFFPROOF_PARITY_REPORT`.
#[derive(Default)]
struct SuiteRows {
    comparisons: Vec<ReportedRow>,
    records: Vec<HarnessRecord>,
}

struct ReportedRow {
    /// The normalized spec and the canonical input.
    key: (String, String),
    harness: Option<String>,
    actual: Reply,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct FailingInput {
    spec: String,
    input: Value,
}

/// What a suite run showed beyond pass or fail.
#[derive(Default)]
pub(super) struct SuiteObservations {
    /// The slug and shrunk input of each counterexample.
    pub(super) failing: Vec<(String, Value)>,
    /// The input before a failing one that may not fail by itself, with its slug.
    pub(super) before: Vec<(String, Value)>,
    /// The seed of each feature that an adapter answered for, and whether all its answers agreed.
    pub(super) seeds: BTreeMap<String, (u32, bool)>,
    /// The slug and language of each generated parity test with enough comparisons.
    pub(super) tested: BTreeSet<(String, String)>,
    /// How often a passing suite compared each oracle route.
    pub(super) compared: BTreeMap<String, usize>,
    /// The accepted inputs behind `compared`, with the oracle's answers.
    pub(super) inputs: RouteInputs,
    pub(super) exited_zero: bool,
    /// Why `verify` rejected an adapter, or what an adapter got wrong.
    pub(super) problem: Option<String>,
}

impl SuiteObservations {
    /// `passed` says that the suite ended by itself and with success.
    fn take_from(&mut self, adapters: &mut AdapterResults, passed: bool) {
        self.failing.append(&mut adapters.failing);
        self.before = std::mem::take(&mut adapters.before);
        self.seeds = std::mem::take(&mut adapters.seeds);
        // The inputs can also end a suite after its last answer.
        for (_, agreed) in self.seeds.values_mut() {
            *agreed &= passed;
        }
        self.problem = adapters.problems.first().cloned();
    }
}

#[derive(Debug, Default)]
pub(super) struct VerifiedComparisons {
    count: usize,
    inputs: BTreeMap<String, usize>,
    /// What the oracle answers to each of `inputs`.
    answers: BTreeMap<String, String>,
    harnesses: BTreeMap<String, usize>,
}

impl VerifiedComparisons {
    /// Counts one input on which the implementation and the oracle agree on `answer`.
    pub(super) fn add(&mut self, input: &str, answer: &str, harness: Option<&str>) {
        self.count += 1;
        if !self.answers.contains_key(input) {
            self.answers.insert(input.to_owned(), answer.to_owned());
        }
        *self.inputs.entry(input.to_owned()).or_default() += 1;
        if let Some(harness) = harness {
            *self.harnesses.entry(harness.to_owned()).or_default() += 1;
        }
    }
}

/// What the adapters that connected during a suite showed.
#[derive(Debug, Default)]
pub(super) struct AdapterResults {
    /// The features whose adapter gave the oracle's answer to every input.
    pub(super) passed: BTreeMap<String, VerifiedComparisons>,
    /// The slug and simplest input of each counterexample.
    pub(super) failing: Vec<(String, Value)>,
    /// The input before a failing one that may not fail by itself, with its slug.
    pub(super) before: Vec<(String, Value)>,
    /// The seed of each feature, and whether all answers agreed.
    pub(super) seeds: BTreeMap<String, (u32, bool)>,
    /// Why the suite fails, whatever its exit status says.
    pub(super) problems: Vec<String>,
    /// The features that adapters named and this suite does not cover.
    pub(super) skipped: Vec<String>,
    /// Why no adapter could connect.
    pub(super) unavailable: Option<String>,
}

fn keys_are_sorted(value: &Value) -> bool {
    match value {
        Value::Object(object) => object.keys().is_sorted() && object.values().all(keys_are_sorted),
        Value::Array(values) => values.iter().all(keys_are_sorted),
        _ => true,
    }
}

fn sort_keys(value: &Value) -> Value {
    match value {
        Value::Object(object) => {
            let ordered: BTreeMap<_, _> = object.iter().collect();
            Value::Object(
                ordered
                    .into_iter()
                    .map(|(key, val)| (key.clone(), sort_keys(val)))
                    .collect(),
            )
        }
        Value::Array(values) => Value::Array(values.iter().map(sort_keys).collect()),
        other => other.clone(),
    }
}

/// `value` with sorted keys. Numbers keep the digits they were written with, so integers that a
/// 64-bit float cannot tell apart stay different.
pub(crate) fn canonical_json(value: &Value) -> String {
    if keys_are_sorted(value) {
        return serde_json::to_string(value).expect("JSON value serializes");
    }
    serde_json::to_string(&sort_keys(value)).expect("JSON value serializes")
}

/// What the report says about one generated parity test.
#[derive(Default)]
struct Tally {
    started: usize,
    finished: usize,
    announced: usize,
    comparisons: usize,
}

impl ParityLogs {
    pub(super) fn new(root: &Path) -> Result<Self, String> {
        let logs = Self {
            requests: root.join("requests"),
            replies: root.join("replies"),
            report: root.join("comparisons.ndjson"),
            inputs: root.join("inputs.json"),
            failures: root.join("failures.ndjson"),
            run: run_token(),
        };
        for path in [&logs.requests, &logs.replies] {
            fs::create_dir(path)
                .map_err(|err| format!("failed creating {}: {err}", path.display()))?;
        }
        Ok(logs)
    }

    /// Whether the suite started the oracle.
    fn has_replies(&self) -> bool {
        fs::read_dir(&self.replies).is_ok_and(|mut entries| entries.next().is_some())
    }

    /// The counterexamples the suite reported, whether or not it then failed.
    fn failing_inputs(&self) -> Result<Vec<(String, Value)>, String> {
        let rows = match fs::read_to_string(&self.failures) {
            Ok(rows) => rows,
            Err(err) if err.kind() == ErrorKind::NotFound => return Ok(Vec::new()),
            Err(err) => return Err(format!("reading BLUFFPROOF_PARITY_FAILURES: {err}")),
        };
        rows.lines()
            .enumerate()
            .map(|(index, line)| {
                let row: FailingInput = serde_json::from_str(line).map_err(|err| {
                    format!(
                        "invalid BLUFFPROOF_PARITY_FAILURES line {}: {err}",
                        index + 1
                    )
                })?;
                Ok((row.spec, row.input))
            })
            .collect()
    }

    /// Reads the shim's logs line by line. A request the oracle rejected may be any bytes, but an
    /// accepted request and every finished reply must parse, or the suite fails with the line.
    fn observe(&self, requirements: &ParityRequirements<'_>) -> Result<OracleObservations, String> {
        let mut observed = OracleObservations::default();
        for entry in
            fs::read_dir(&self.requests).map_err(|err| format!("reading oracle requests: {err}"))?
        {
            let entry = entry.map_err(|err| format!("reading oracle requests: {err}"))?;
            let name = entry.file_name();
            let name = name.to_string_lossy();
            let read = |path: &Path, kind: &str| match fs::read(path) {
                Ok(bytes) => Ok(Some(bytes)),
                Err(err) if err.kind() == ErrorKind::NotFound => Ok(None),
                Err(err) => Err(format!("reading the {kind} log {name}: {err}")),
            };
            let (Some(requests), Some(replies)) = (
                read(&entry.path(), "oracle request")?,
                read(&self.replies.join(entry.file_name()), "oracle reply")?,
            ) else {
                continue;
            };
            let mut replies: Vec<&[u8]> = replies.split(|&byte| byte == b'\n').collect();
            // An unfinished last reply belongs to an oracle that was stopped. It is not evidence.
            replies.pop();
            for (index, (request, reply)) in requests
                .strip_suffix(b"\n")
                .unwrap_or(&requests)
                .split(|&byte| byte == b'\n')
                .zip(replies)
                .enumerate()
            {
                let line = index + 1;
                let reply: Value = serde_json::from_slice(reply)
                    .map_err(|err| format!("oracle reply log {name}, line {line}: {err}"))?;
                if reply.is_null() || is_wire_error(&reply) {
                    continue;
                }
                let request: Value = serde_json::from_slice(request).map_err(|err| {
                    format!("oracle request log {name}, line {line}: the oracle accepted a request that is not valid JSON: {err}")
                })?;
                let (Some(slug), Some(input)) = (request["spec"].as_str(), request.get("input"))
                else {
                    continue;
                };
                // Suites must exercise the canonical route. Aliases share comparison evidence.
                *observed.counts.entry(slug.to_owned()).or_default() += 1;
                let slug = requirements.normalize(slug);
                if !requirements.credits(slug) {
                    continue;
                }
                let input = canonical_json(input);
                let reply = canonical_json(&reply);
                let answer = observed
                    .by_input
                    .entry((slug.to_owned(), input.clone()))
                    .or_insert_with(|| OracleAnswer {
                        reply: reply.clone(),
                        remaining: 0,
                    });
                if answer.reply != reply {
                    return Err(format!(
                        "oracle returned inconsistent replies for spec {slug:?}, input {input}"
                    ));
                }
                answer.remaining += 1;
            }
        }
        Ok(observed)
    }

    /// The rows the suite appended to `BLUFFPROOF_PARITY_REPORT`.
    fn reported_rows(&self, requirements: &ParityRequirements<'_>) -> Result<SuiteRows, String> {
        let mut found = SuiteRows::default();
        let report = match fs::read(&self.report) {
            Ok(report) => report,
            Err(err) if err.kind() == ErrorKind::NotFound => return Ok(found),
            Err(err) => return Err(format!("reading BLUFFPROOF_PARITY_REPORT: {err}")),
        };
        let body = report.strip_suffix(b"\n").unwrap_or(&report);
        if body.is_empty() {
            return Ok(found);
        }
        for (index, line) in body.split(|&byte| byte == b'\n').enumerate() {
            let row: ReportLine = serde_json::from_slice(line).map_err(|err| {
                format!("invalid BLUFFPROOF_PARITY_REPORT line {}: {err}", index + 1)
            })?;
            match row {
                ReportLine::Record(record) => {
                    let spec = requirements.normalize(&record.spec).to_owned();
                    found.records.push(HarnessRecord { spec, ..record });
                }
                ReportLine::Comparison(row) => {
                    found.comparisons.push(ReportedRow {
                        key: (
                            requirements.normalize(&row.spec).to_owned(),
                            canonical_json(&row.input),
                        ),
                        harness: row.harness,
                        actual: Reply::new(&row.actual),
                    });
                }
            }
        }
        Ok(found)
    }

    /// Counts the records of each generated parity test, by its slug and language.
    fn tally<'r>(
        &self,
        rows: &'r SuiteRows,
    ) -> Result<BTreeMap<(&'r str, &'r str), Tally>, String> {
        let mut tests: BTreeMap<(&str, &str), Tally> = BTreeMap::new();
        for record in &rows.records {
            if record.run != self.run {
                return Err(format!(
                    "BLUFFPROOF_PARITY_REPORT has a record of the {} parity test of spec {:?} from another run",
                    record.harness, record.spec
                ));
            }
            let tally = tests.entry((&record.spec, &record.harness)).or_default();
            match record.event {
                HarnessEvent::Started => tally.started += 1,
                HarnessEvent::Finished => {
                    tally.finished += 1;
                    tally.announced += record.comparisons.unwrap_or(0);
                }
            }
        }
        Ok(tests)
    }

    /// Checks that every generated parity test ran to its last step. Code under test that ends the
    /// process with status 0 would otherwise hide the inputs that were still to come.
    fn check_finished(
        &self,
        rows: &SuiteRows,
        observed: &OracleObservations,
    ) -> Result<(), String> {
        let mut tests = self.tally(rows)?;
        let mut compared: BTreeMap<&(String, String), usize> = BTreeMap::new();
        for row in &rows.comparisons {
            *compared.entry(&row.key).or_default() += 1;
            if let Some(harness) = &row.harness {
                let tally = tests.entry((&row.key.0, harness)).or_default();
                tally.comparisons += 1;
            }
        }
        for ((slug, harness), tally) in tests {
            let name = format!("the {harness} parity test of spec {slug:?}");
            // Its lines would make a feature count as tested in Go when no Go code ran.
            if harness == gherkin::harness::report_tag(super::InitLanguage::Go) {
                return Err(format!(
                    "{name} wrote to BLUFFPROOF_PARITY_REPORT, but a generated Go test answers over BLUFFPROOF_ADAPTER_SOCKET. Leave `harness` out of the lines of a hand-written test."
                ));
            }
            if tally.finished < tally.started {
                // The oracle answered for the input the code was given last, but no row has it.
                let last = observed
                    .by_input
                    .iter()
                    .find(|(key, answer)| {
                        let rows = compared.get(key).copied().unwrap_or(0);
                        key.0 == slug && answer.remaining > rows
                    })
                    .map_or_else(String::new, |((_, input), _)| {
                        format!(" It stopped at the input {}.", shown(input))
                    });
                return Err(format!(
                    "{name} did not finish, although the suite exited 0: it wrote {} comparisons and no final record.{last} Look for code that ends the process, such as `exit(0)`, in the implementation or in the suite's command.",
                    tally.comparisons
                ));
            }
            if tally.started == 0 || tally.finished > tally.started {
                return Err(format!(
                    "{name} wrote no start record for its final record or its comparisons. Run `bluffproof compile` to update a generated parity test, and leave `harness` out of the lines of a hand-written one."
                ));
            }
            if tally.announced != tally.comparisons {
                return Err(format!(
                    "{name} counted {} comparisons, but BLUFFPROOF_PARITY_REPORT has {} of its lines",
                    tally.announced, tally.comparisons
                ));
            }
        }
        Ok(())
    }

    /// Compares every reported output, and every logged oracle reply that could count, with the
    /// answer Bluffproof gets by asking the oracle itself. Nothing the suite wrote is taken as
    /// the oracle's word.
    fn verify_comparisons(
        rows: Vec<ReportedRow>,
        requirements: &ParityRequirements<'_>,
        observed: &mut OracleObservations,
        oracle: &TrustedOracle,
    ) -> Result<BTreeMap<String, VerifiedComparisons>, String> {
        let questions = observed
            .by_input
            .keys()
            .chain(rows.iter().map(|row| &row.key))
            .cloned()
            .collect();
        let answers = oracle.answers(questions)?;
        let mut verified = BTreeMap::<_, VerifiedComparisons>::new();
        for row in rows {
            let (slug, input) = &row.key;
            let answer = &answers[&row.key];
            if requirements.is_target(slug) {
                let logged = observed
                    .by_input
                    .get_mut(&row.key)
                    .filter(|logged| logged.remaining > 0)
                    .ok_or_else(|| format!("BLUFFPROOF_PARITY_REPORT has no matching oracle reply for spec {slug:?}, input {input}"))?;
                logged.remaining -= 1;
            }
            if !answer.agrees(&row.actual) {
                return Err(format!(
                    "spec {slug:?} disagrees with the compiled oracle\ncounterexample input: {input}\nexpected: {}\nactual: {}",
                    answer.json, row.actual.json
                ));
            }
            // A rejection both sides agree on is checked but is not evidence of the rules.
            if !answer.rejected {
                let evidence = verified.entry(row.key.0).or_default();
                evidence.add(&row.key.1, &answer.json, row.harness.as_deref());
            }
        }
        for (key, logged) in &observed.by_input {
            let answer = &answers[key];
            if answer.json != logged.reply {
                return Err(format!(
                    "{DISTRUSTED_REPLY} {:?} is not what the oracle answers\ncounterexample input: {}\nexpected: {}\nactual: {}",
                    key.0, key.1, answer.json, logged.reply
                ));
            }
        }
        Ok(verified)
    }
}

/// A name no earlier run had, so a record copied from one does not count.
fn run_token() -> String {
    let part = || RandomState::new().build_hasher().finish();
    format!("{:016x}{:016x}", part(), part())
}

pub(super) fn is_wire_error(reply: &Value) -> bool {
    reply.as_object().is_some_and(|fields| {
        fields.len() == 1 && fields.get("error").is_some_and(Value::is_string)
    })
}

fn create_oracle_shim(
    guard: &TempDirGuard,
    oracle_bin: &Path,
    logs: &ParityLogs,
) -> Result<PathBuf, String> {
    let shim_path = guard.path().join("bluffproof-oracle");
    // The shell stays the oracle's parent and exits only after the reply copy is complete, so a
    // suite that reads its output file once the oracle exits sees every reply. Signals reach the
    // oracle through the traps, and a watchdog stops it when the shell itself is killed.
    // Asynchronous commands ignore SIGINT in a shell without job control, so INT is forwarded
    // as TERM. Request and reply logs share a name per process. A status above 128 is the shell's
    // report of a death by signal, so the shim ends by that signal, or by the one it received
    // when it forwarded INT as TERM, and a harness sees the signal, not exit code 128+N. A
    // signal that cannot end the shell, and a status `kill -l` cannot name, exits with the code.
    // A signal can end the oracle just before `wait` starts. That `wait` then returns the real
    // status, and dash answers 127 when it is asked again, so the earlier status counts.
    let oracle = escape_sh_single_quote(oracle_bin);
    let replies = escape_sh_single_quote(&logs.replies);
    let requests = escape_sh_single_quote(&logs.requests);
    let script = [
        br#"#!/bin/sh
PATH="/usr/bin:/bin${PATH:+:$PATH}"
export PATH
reply_file=$(mktemp "#
            .as_slice(),
        &replies,
        br"/oracle.XXXXXX) || exit 1
request_file=",
        &requests,
        br#"/${reply_file##*/}
in_fifo="${reply_file}.in"
out_fifo="${reply_file}.out"
mkfifo "$in_fifo" "$out_fifo" || exit 1
exec 3<&0
tee "$request_file" <&3 3<&- > "$in_fifo" &
tee "$reply_file" 3<&- < "$out_fifo" &
reply_copy=$!
"#,
        &oracle,
        br#" "$@" 3<&- < "$in_fifo" > "$out_fifo" &
oracle=$!
exec 3<&-
shim=$$
(
  while kill -0 "$shim" 2>/dev/null; do sleep 0.1 2>/dev/null || sleep 1; done
  kill -KILL "$oracle" 2>/dev/null
) </dev/null >/dev/null 2>&1 &
watchdog=$!
received=
interrupted=
trap 'received=HUP interrupted=1; kill -HUP "$oracle" 2>/dev/null' HUP
trap 'received=INT interrupted=1; kill -TERM "$oracle" 2>/dev/null' INT
trap 'received=TERM interrupted=1; kill -TERM "$oracle" 2>/dev/null' TERM
status=
collected=
while [ -z "$status" ]; do
  interrupted=
  wait "$oracle"
  code=$?
  if [ "$code" -eq 127 ] && [ -n "$collected" ]; then
    status=$collected
  elif [ -n "$interrupted" ]; then
    collected=$code
  else
    status=$code
  fi
done
kill "$watchdog" 2>/dev/null
wait "$reply_copy"
if [ "$status" -gt 128 ] && sig=$(kill -l "$status" 2>/dev/null); then
  [ -z "$received" ] || sig=$received
  case $sig in
    STOP|TSTP|TTIN|TTOU|CHLD|CLD|CONT|URG|WINCH|INFO) ;;
    *)
      trap - "$sig" 2>/dev/null
      ulimit -c 0 2>/dev/null
      kill -s "$sig" "$shim" 2>/dev/null
      ;;
  esac
fi
exit "$status"
"#,
    ]
    .concat();
    fs::write(&shim_path, script)
        .map_err(|err| format!("failed writing {}: {err}", shim_path.display()))?;
    #[cfg(unix)]
    {
        let mut perms = fs::metadata(&shim_path)
            .map_err(|err| format!("failed stating {}: {err}", shim_path.display()))?
            .permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&shim_path, perms)
            .map_err(|err| format!("failed chmod {}: {err}", shim_path.display()))?;
    }
    Ok(shim_path)
}

pub(super) fn run_suite(
    suite: &Suite,
    oracle: &TrustedOracle,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    requirements: &ParityRequirements<'_>,
) -> (SuiteReportEntry, SuiteObservations) {
    let start = Instant::now();
    let mut observations = SuiteObservations::default();
    let result = compare_suite(
        suite,
        oracle,
        path_env,
        elan_home,
        requirements,
        &mut observations,
    );
    let (evidence, detail) = match result {
        Ok(mut evidence) => {
            observations.tested = std::mem::take(&mut evidence.tested);
            observations.compared = std::mem::take(&mut evidence.compared);
            observations.inputs = std::mem::take(&mut evidence.inputs);
            (Some(evidence), String::new())
        }
        Err(err) => (None, err),
    };
    let entry = SuiteReportEntry {
        language: suite.name.clone(),
        command: suite.argv.join(" "),
        passed: evidence.is_some(),
        duration_ms: elapsed_ms(start),
        detail,
        oracle_replies: evidence.as_ref().map(|evidence| evidence.oracle_replies),
        suite_reported_comparisons: evidence.as_ref().map(|evidence| evidence.comparisons),
        comparison_mode: evidence.map(|evidence| evidence.mode),
    };
    (entry, observations)
}

/// Runs the suite and returns what it compared, or why that is not enough.
fn compare_suite(
    suite: &Suite,
    oracle: &TrustedOracle,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    requirements: &ParityRequirements<'_>,
    observations: &mut SuiteObservations,
) -> Result<SuiteEvidence, String> {
    suite.check(path_env)?;
    // First, so that a signal removes the directories from the moment they exist.
    super::suite_process::handle_termination()?;
    let shim_dir = TempDirGuard::new("bluffproof-oracle-shim")?;
    let (logs, shim_bin) = prepare_shim(&shim_dir, oracle, requirements)?;
    let cmd = suite_command(suite, path_env, elan_home, &logs, &shim_bin);
    let (out, mut adapters) = run_with_adapters(cmd, suite, requirements, oracle);
    let failing = logs.failing_inputs();
    if let Ok(failing) = &failing {
        observations.failing.clone_from(failing);
    }
    let passed = out.as_ref().is_ok_and(|out| out.status.success());
    observations.take_from(&mut adapters, passed);
    let out = out.map_err(|err| {
        let err = format!("{}: {err}", suite.program().display());
        adapters.explain(&err).unwrap_or(err)
    })?;
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    observations.exited_zero = out.status.success();
    if let Some(detail) = adapters.explain(&combined) {
        return Err(detail);
    }
    if !out.status.success() {
        return Err(combined);
    }
    let checked = match failing?.first() {
        None => check_evidence(&logs, requirements, oracle, adapters),
        Some((slug, input)) => Err(format!(
            "the suite exited 0 after its parity test for {slug:?} failed\ncounterexample input: {}",
            canonical_json(input)
        )),
    };
    checked.map_err(|detail| with_output(detail, &combined))
}

/// Writes everything into `directory` that the suite reads or writes there.
fn prepare_shim(
    directory: &TempDirGuard,
    oracle: &TrustedOracle,
    requirements: &ParityRequirements<'_>,
) -> Result<(ParityLogs, PathBuf), String> {
    let logs = ParityLogs::new(directory.path())?;
    fs::write(&logs.inputs, requirements.inputs.file())
        .map_err(|err| format!("writing {}: {err}", logs.inputs.display()))?;
    let shim_bin = create_oracle_shim(directory, &oracle.binary, &logs)?;
    Ok((logs, shim_bin))
}

fn suite_command(
    suite: &Suite,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    logs: &ParityLogs,
    shim_bin: &Path,
) -> Command {
    let mut cmd = Command::new(suite.program());
    cmd.args(&suite.argv[1..])
        .current_dir(&suite.cwd)
        .envs(&suite.env)
        .env_remove("__BLUFFPROOF_REAL_ORACLE")
        .env_remove("__BLUFFPROOF_ORACLE_REPLIES")
        .env("PATH", suite.path_env(path_env))
        .env("BLUFFPROOF_ORACLE_BIN", shim_bin)
        .env("LEAN_ORACLE_BIN", shim_bin)
        .env("BLUFFPROOF_PARITY_REPORT", &logs.report)
        .env("BLUFFPROOF_PARITY_INPUTS", &logs.inputs)
        .env("BLUFFPROOF_PARITY_FAILURES", &logs.failures)
        .env("BLUFFPROOF_PARITY_RUN", &logs.run);
    if let Some(eh) = elan_home.filter(|_| !suite.env.contains_key("ELAN_HOME")) {
        cmd.env("ELAN_HOME", eh);
    }
    if let Some(spec) = &suite.spec {
        cmd.env("BLUFFPROOF_SPEC", spec);
    }
    cmd
}

/// `detail`, followed by what the suite printed.
fn with_output(mut detail: String, output: &str) -> String {
    if !output.trim().is_empty() {
        detail.push_str("\n\n");
        detail.push_str(output.trim_end());
    }
    detail
}

/// Runs the suite with a socket for adapters.
fn run_with_adapters(
    cmd: Command,
    suite: &Suite,
    requirements: &ParityRequirements<'_>,
    oracle: &TrustedOracle,
) -> (Result<Output, String>, AdapterResults) {
    #[cfg(unix)]
    {
        const SEED: &str = "BLUFFPROOF_PARITY_SEED";
        let seed = suite.env.get(SEED).cloned();
        let seed = seed.or_else(|| std::env::var(SEED).ok());
        // `go test` and a stateful feature are sure to start an adapter. Elsewhere the inputs wait
        // for one.
        let stateful = (requirements.targets.iter()).any(|feature| feature.machine.is_some());
        let eager = stateful || suite.program().file_name() == Some(OsStr::new("go"));
        super::adapter::Adapters {
            requirements,
            oracle,
            seed: seed.as_deref(),
            eager,
        }
        .run(cmd, suite.timeout)
    }
    #[cfg(not(unix))]
    {
        let _ = (requirements, oracle);
        (
            super::suite_process::output(cmd, suite.timeout),
            AdapterResults::default(),
        )
    }
}

impl AdapterResults {
    /// The problems of the adapters, followed by what the suite printed.
    fn explain(&self, output: &str) -> Option<String> {
        if self.problems.is_empty() {
            return None;
        }
        Some(with_output(self.problems.join("\n\n"), output))
    }

    fn missing(&self, feature: &FeatureSpec, tests: &str) -> String {
        let mut message = format!(
            "no adapter connected for spec {:?}, although {tests} has one. The command of the suite has to run that test: check that it selects the package and does not leave the test out",
            feature.slug
        );
        if let Some(problem) = &self.unavailable {
            let _ = write!(
                message,
                ". No adapter could connect, because Bluffproof {problem}"
            );
        }
        if !self.skipped.is_empty() {
            let _ = write!(
                message,
                ". Adapters connected for {}, which this suite does not cover",
                self.skipped.join(", ")
            );
        }
        message
    }
}

/// Fails when the oracle got a request for a feature that an adapter answers for. An adapter has
/// no reason to ask it, except to copy the answer.
fn check_no_queries(
    logs: &ParityLogs,
    requirements: &ParityRequirements<'_>,
    adapters: &AdapterResults,
) -> Result<(), String> {
    let requests = fs::read_dir(&logs.requests);
    for entry in requests.map_err(|err| format!("reading oracle requests: {err}"))? {
        let entry = entry.map_err(|err| format!("reading oracle requests: {err}"))?;
        let bytes =
            fs::read(entry.path()).map_err(|err| format!("reading oracle requests: {err}"))?;
        let replies = fs::read(logs.replies.join(entry.file_name())).unwrap_or_default();
        let mut replies = replies.split(|&byte| byte == b'\n');
        for line in bytes
            .split(|&byte| byte == b'\n')
            .filter(|line| !line.is_empty())
        {
            let reply = replies
                .next()
                .and_then(|reply| serde_json::from_slice(reply).ok());
            let refused = reply.is_some_and(|reply| is_wire_error(&reply));
            let request = std::str::from_utf8(line).ok();
            let request = request.and_then(|line| gherkin::parse_unique_json(line).ok());
            match request
                .as_ref()
                .and_then(|request| request["spec"].as_str())
            {
                Some(slug) if !adapters.passed.contains_key(requirements.normalize(slug)) => {}
                None if refused => {}
                named => {
                    return Err(format!(
                        "the suite asked the oracle about {}, but an adapter answers for that spec. An adapter must return what your code computes. Remove every use of BLUFFPROOF_ORACLE_BIN from the adapter and the code it calls.",
                        named.map_or_else(
                            || "a spec it did not name clearly".into(),
                            |slug| format!("spec {slug:?}")
                        )
                    ));
                }
            }
        }
    }
    Ok(())
}

/// Joins what the adapters showed with what the tests in the suite reported themselves.
fn check_evidence(
    logs: &ParityLogs,
    requirements: &ParityRequirements<'_>,
    oracle: &TrustedOracle,
    adapters: AdapterResults,
) -> Result<SuiteEvidence, String> {
    let (driven, rest): (Vec<_>, Vec<_>) = (requirements.targets.iter().copied())
        .partition(|feature| adapters.passed.contains_key(&feature.slug));
    if !driven.is_empty() {
        check_no_queries(logs, requirements, &adapters)?;
    }
    for feature in &rest {
        let tests = gherkin::harness::adapter_directory(&oracle.cwd, feature);
        // Only an adapter can compare sequences, so nothing else that the suite wrote counts.
        if feature.machine.is_some() && tests.is_none() {
            return Err(format!(
                "no adapter connected for spec {:?}, and a @stateful feature is compared only through one. Run `bluffproof compile` to write the test, connect its adapter, and let the command of the suite run it.",
                feature.slug
            ));
        }
        let stateful = feature.machine.is_some();
        let tests = tests.filter(|_| stateful || !driven.is_empty() || !logs.has_replies());
        if let Some(tests) = tests {
            return Err(adapters.missing(feature, &tests));
        }
    }
    if driven.is_empty() {
        return check_parity_logs(logs, requirements, oracle);
    }
    let mut evidence = if rest.is_empty() && requirements.route_groups.is_empty() {
        SuiteEvidence::none()
    } else {
        check_parity_logs(logs, &requirements.only(rest), oracle)?
    };
    evidence.add_adapters(&driven, adapters.passed, requirements)?;
    Ok(evidence)
}

struct SuiteEvidence {
    /// `runner` when Bluffproof made every comparison itself.
    mode: &'static str,
    oracle_replies: usize,
    comparisons: usize,
    pub(super) tested: BTreeSet<(String, String)>,
    pub(super) compared: BTreeMap<String, usize>,
    inputs: RouteInputs,
}

impl SuiteEvidence {
    fn none() -> Self {
        Self {
            mode: "runner",
            oracle_replies: 0,
            comparisons: 0,
            tested: BTreeSet::new(),
            compared: BTreeMap::new(),
            inputs: RouteInputs::new(),
        }
    }

    fn add_adapters(
        &mut self,
        driven: &[&FeatureSpec],
        mut passed: BTreeMap<String, VerifiedComparisons>,
        requirements: &ParityRequirements<'_>,
    ) -> Result<(), String> {
        for &feature in driven {
            let found = passed.remove(&feature.slug).unwrap_or_default();
            // The runner sends every required input. This keeps it to the same minimum as a suite.
            check_feature_comparisons(feature, &found, requirements.inputs)?;
            self.oracle_replies += found.count;
            self.comparisons += found.count;
            self.compared.insert(feature.slug.clone(), found.count);
            self.inputs.insert(feature.slug.clone(), found.answers);
            let names = found.harnesses.into_keys();
            self.tested
                .extend(names.map(|name| (feature.slug.clone(), name)));
        }
        Ok(())
    }
}

/// Checks each route group's minimum and returns the replies counted across all groups.
pub(super) fn check_route_groups(
    observed: &OracleObservations,
    requirements: &ParityRequirements<'_>,
) -> Result<usize, String> {
    let required = if requirements.targets.is_empty() {
        requirements.min_valid_replies
    } else {
        CLASSIC_MIN_REPLIES
    };
    let mut counted = BTreeSet::new();
    for (label, routes) in &requirements.route_groups {
        let scoped: usize = observed
            .counts
            .iter()
            .filter(|(route, _)| routes.contains(route.as_str()))
            .map(|(route, &count)| {
                counted.insert(route.as_str());
                count
            })
            .sum();
        if scoped == 0 && required > 0 {
            return Err(format!(
                "test runner exited 0 without any non-error reply for spec {label:?} from BLUFFPROOF_ORACLE_BIN{}",
                requirements.scope_hint()
            ));
        }
        if scoped < required {
            return Err(format!(
                "spec {label:?} needs at least {required} non-error oracle replies, found {scoped}{}",
                requirements.scope_hint()
            ));
        }
    }
    Ok(observed
        .counts
        .iter()
        .filter(|(route, _)| counted.contains(route.as_str()))
        .map(|(_, &count)| count)
        .sum())
}

/// Checks that each hand-written spec has its own minimum of distinct reported inputs.
fn check_classic_comparisons(
    comparisons: &BTreeMap<String, VerifiedComparisons>,
    requirements: &ParityRequirements<'_>,
) -> Result<(), String> {
    for (label, routes) in &requirements.route_groups {
        // Aliases of one spec share evidence, so an input sent on two routes counts once.
        let inputs: BTreeSet<&str> = comparisons
            .iter()
            .filter(|(route, _)| routes.contains(route.as_str()))
            .flat_map(|(_, evidence)| evidence.inputs.keys().map(String::as_str))
            .collect();
        if inputs.len() < requirements.min_distinct {
            let route = routes.first().map_or(label.as_str(), String::as_str);
            return Err(format!(
                "spec {label:?} needs at least {} distinct inputs compared with the oracle, found {}. For each input the suite tests, append one JSON line to the file named by BLUFFPROOF_PARITY_REPORT, with the output of your implementation as `actual`: {{\"spec\":{route:?},\"input\":...,\"actual\":...}}{}",
                requirements.min_distinct,
                inputs.len(),
                requirements.scope_hint()
            ));
        }
    }
    if requirements.targets.is_empty() && requirements.route_groups.is_empty() {
        let found: usize = comparisons.values().map(|found| found.inputs.len()).sum();
        if found < requirements.min_distinct {
            return Err(format!(
                "suite needs at least {} distinct inputs compared with the oracle in BLUFFPROOF_PARITY_REPORT, found {found}",
                requirements.min_distinct
            ));
        }
    }
    Ok(())
}

/// Every exhaustive cell must be compared, and each scenario needs one more
/// comparison than the cell pass already supplied.
fn check_exhaustive_coverage(
    feature: &FeatureSpec,
    evidence: &VerifiedComparisons,
) -> Result<(), String> {
    let Some(cells) = gherkin::harness::exhaustive_inputs(feature) else {
        return Ok(());
    };
    let cell_inputs: BTreeSet<String> = cells.iter().map(canonical_json).collect();
    for cell in &cell_inputs {
        if evidence.inputs.get(cell).copied().unwrap_or(0) == 0 {
            return Err(format!(
                "spec {:?} is missing exhaustive parity input {cell}",
                feature.slug
            ));
        }
    }
    for scenario in &feature.scenarios {
        let input = canonical_json(&Value::Object(scenario.input.clone()));
        let need = 1 + usize::from(cell_inputs.contains(&input));
        let got = evidence.inputs.get(&input).copied().unwrap_or(0);
        if got < need {
            return Err(format!(
                "spec {:?} needs {need} comparisons for scenario {:?}, found {got}",
                feature.slug, scenario.title
            ));
        }
    }
    Ok(())
}

fn check_parity_logs(
    logs: &ParityLogs,
    requirements: &ParityRequirements<'_>,
    oracle: &TrustedOracle,
) -> Result<SuiteEvidence, String> {
    if !logs.has_replies() {
        return Err("test runner exited 0 without invoking BLUFFPROOF_ORACLE_BIN; ordinary unit tests do not establish Oracle Parity".into());
    }
    let mut observed = logs.observe(requirements)?;
    let rows = logs.reported_rows(requirements)?;
    logs.check_finished(&rows, &observed)?;
    let oracle_replies = check_reply_counts(&observed, requirements)?;
    let comparisons =
        ParityLogs::verify_comparisons(rows.comparisons, requirements, &mut observed, oracle)?;
    check_classic_comparisons(&comparisons, requirements)?;
    let none = VerifiedComparisons::default();
    let mut tested = BTreeSet::new();
    for feature in &requirements.targets {
        let evidence = comparisons.get(&feature.slug).unwrap_or(&none);
        check_feature_comparisons(feature, evidence, requirements.inputs)?;
        let minimum = comparison_minimum(feature, requirements.inputs);
        let enough = evidence
            .harnesses
            .iter()
            .filter(|&(_, &count)| count >= minimum);
        tested.extend(enough.map(|(harness, _)| (feature.slug.clone(), harness.clone())));
    }
    Ok(SuiteEvidence {
        mode: "suite_reported",
        oracle_replies,
        comparisons: comparisons.values().map(|evidence| evidence.count).sum(),
        tested,
        compared: comparisons
            .iter()
            .map(|(route, found)| (route.clone(), found.count))
            .collect(),
        inputs: comparisons
            .into_iter()
            .map(|(route, found)| (route, found.answers))
            .collect(),
    })
}

/// Checks that the oracle answered enough requests of each spec, and returns how many count.
fn check_reply_counts(
    observed: &OracleObservations,
    requirements: &ParityRequirements<'_>,
) -> Result<usize, String> {
    for feature in &requirements.targets {
        let slug = &feature.slug;
        let minimum = comparison_minimum(feature, requirements.inputs);
        let count = observed.counts.get(slug).copied().unwrap_or_default();
        if count < minimum {
            return Err(format!(
                "spec {slug:?} needs at least {minimum} non-error oracle replies, found {count}"
            ));
        }
    }
    let total: usize = observed.counts.values().sum();
    let required = requirements.min_valid_replies;
    let scoped_total = check_route_groups(observed, requirements)?;
    if total == 0 && required > 0 {
        return Err("test runner exited 0 without any non-error reply from BLUFFPROOF_ORACLE_BIN; wire-rejection checks or idle oracle processes do not establish Oracle Parity".into());
    }
    if total < required {
        return Err(format!(
            "suite needs at least {required} non-error oracle replies, found {total}"
        ));
    }
    Ok(if requirements.targets.is_empty() {
        scoped_total
    } else {
        total
    })
}

/// Checks that a suite compared enough inputs of `feature`: every scenario, every input the guide
/// lists, and as many others as a generated test would.
fn check_feature_comparisons(
    feature: &FeatureSpec,
    evidence: &VerifiedComparisons,
    inputs: &ParityInputs,
) -> Result<(), String> {
    let slug = &feature.slug;
    let minimum = comparison_minimum(feature, inputs);
    if evidence.count < minimum {
        return Err(format!(
            "spec {slug:?} needs at least {minimum} suite-reported comparisons matching the oracle in BLUFFPROOF_PARITY_REPORT, found {}",
            evidence.count
        ));
    }
    for scenario in &feature.scenarios {
        let input = canonical_json(&Value::Object(scenario.input.clone()));
        if !evidence.inputs.contains_key(&input) {
            return Err(format!(
                "spec {slug:?} is missing the implementation comparison for scenario {:?}",
                scenario.title
            ));
        }
    }
    check_exhaustive_coverage(feature, evidence)?;
    let mut guided = inputs.required(slug).iter();
    if let Some(missing) = guided.find(|input| !evidence.inputs.contains_key(*input)) {
        return Err(format!(
            "spec {slug:?} has no comparison for the guided input {missing}. A suite must compare every input listed for its spec in the file BLUFFPROOF_PARITY_INPUTS names. Run `bluffproof compile` to update a generated parity test."
        ));
    }
    if let Some(machine) = &feature.machine {
        let inputs = evidence.inputs.keys().map(String::as_str);
        if let Some(gap) = sequences::gap(machine, inputs) {
            return Err(format!("the comparison of spec {slug:?} has a gap: {gap}"));
        }
    }
    let minimum = gherkin::harness::min_distinct_bdd_inputs(feature);
    if evidence.inputs.len() < minimum {
        return Err(format!(
            "spec {slug:?} needs at least {minimum} distinct parity inputs, found {}",
            evidence.inputs.len()
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::tests::{classic_only, scope_with, temp_test_dir, write_script};
    use super::super::*;
    use super::*;
    use crate::report::render_human;

    fn run_suite_cmd(
        suite: &Suite,
        oracle: &TrustedOracle,
        path_env: &OsStr,
        elan_home: Option<&Path>,
        requirements: &ParityRequirements<'_>,
    ) -> SuiteReportEntry {
        run_suite(suite, oracle, path_env, elan_home, requirements).0
    }

    fn single_reply() -> ParityRequirements<'static> {
        ParityRequirements {
            min_valid_replies: 1,
            min_distinct: 0,
            targets: Vec::new(),
            inputs: ParityFeatures::slice(&[]).inputs,
            aliases: &EMPTY_ALIASES,
            route_groups: Vec::new(),
            unscoped: true,
        }
    }

    fn trusted(binary: &Path) -> TrustedOracle {
        TrustedOracle::new(Path::new("/"), binary.to_path_buf()).expect("stat oracle")
    }

    static EMPTY_ALIASES: BTreeMap<&str, &str> = BTreeMap::new();

    const ONE_ORACLE_REQUEST: &str =
        r#"printf '%s\n' '{"spec":"example","input":{}}' | "$BLUFFPROOF_ORACLE_BIN""#;

    #[test]
    fn suite_runner_rejects_passing_ordinary_tests_that_skip_the_oracle() {
        let root = temp_test_dir("oracle-shim");
        let fake_oracle = root.join("formal/.lake/build/bin/bluffproof-oracle");
        let idle_oracle = root.join("formal/.lake/build/bin/idle-oracle");
        let error_only_oracle = root.join("formal/.lake/build/bin/error-only-oracle");
        write_script(
            &fake_oracle,
            "#!/bin/sh\nIFS= read -r request\nprintf '{\"result\":0}\\n'\n",
        );
        write_script(&idle_oracle, "#!/bin/sh\nexit 0\n");
        write_script(
            &error_only_oracle,
            "#!/bin/sh\nprintf '{\"error\":\"bad\"}\\n'\n",
        );
        let path_env = env::var_os("PATH").unwrap_or_default();

        let no_oracle_call = run_suite_cmd(
            &Suite::new("Rust", &root, &["sh", "-c", "echo ordinary unit tests ok"]),
            &trusted(&fake_oracle),
            &path_env,
            None,
            &single_reply(),
        );
        assert!(!no_oracle_call.passed);
        assert!(
            no_oracle_call
                .detail
                .contains("without invoking BLUFFPROOF_ORACLE_BIN"),
            "unexpected detail: {}",
            no_oracle_call.detail
        );

        for silent_bin in [&idle_oracle, &error_only_oracle] {
            let no_valid_reply = run_suite_cmd(
                &Suite::new("Rust", &root, &["sh", "-c", ONE_ORACLE_REQUEST]),
                &trusted(silent_bin),
                &path_env,
                None,
                &single_reply(),
            );
            assert!(!no_valid_reply.passed);
            assert!(
                no_valid_reply
                    .detail
                    .contains("without any non-error reply from BLUFFPROOF_ORACLE_BIN"),
                "unexpected detail: {}",
                no_valid_reply.detail
            );
        }

        let with_oracle_call = run_suite_cmd(
            &Suite::new("Rust", &root, &["sh", "-c", ONE_ORACLE_REQUEST]),
            &trusted(&fake_oracle),
            &path_env,
            None,
            &single_reply(),
        );
        assert!(
            with_oracle_call.passed,
            "detail: {}",
            with_oracle_call.detail
        );

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn oracle_replies_are_written_before_the_oracle_exit_is_observed() {
        let root = temp_test_dir("oracle-shim-flush");
        let chatty_oracle = root.join("formal/.lake/build/bin/bluffproof-oracle");
        let replies = root.join("replies.ndjson");
        write_script(
            &chatty_oracle,
            &format!(
                "#!/bin/sh\nIFS= read -r request\nexec cat '{}'\n",
                replies.display()
            ),
        );
        // The replies fill the suite's pipe and spill into the shim's own reply pipe, so an oracle
        // writing straight to an unread pipe blocks, while a background copy lets it exit with
        // replies still unwritten. On Linux the suite's pipe is raised to the system maximum first,
        // because uutils coreutils enlarge the pipes they write.
        let probe = r#"
import os
import subprocess
import sys
import time

read_end, write_end = os.pipe()
capacity = 65536
if sys.platform == "linux":
    import fcntl
    with open("/proc/sys/fs/pipe-max-size") as limit:
        fcntl.fcntl(write_end, fcntl.F_SETPIPE_SZ, int(limit.read()))
    capacity = fcntl.fcntl(write_end, fcntl.F_GETPIPE_SZ)
count = (capacity + 32768) // len(b'{"result":0}\n') + 1
with open("REPLIES", "wb") as replies:
    replies.write(b'{"result":0}\n' * count)
child = subprocess.Popen([os.environ["BLUFFPROOF_ORACLE_BIN"]],
                         stdin=subprocess.PIPE, stdout=write_end)
os.close(write_end)
child.stdin.write(b'{"spec":"example","input":{}}\n')
child.stdin.close()
time.sleep(0.5)
exited = child.poll() is not None
with os.fdopen(read_end, "rb") as out:
    lines = out.read().count(b"\n")
assert child.wait(timeout=5) == 0
assert lines == count, (lines, count)
assert not exited, "the oracle exit was observed before its replies were written"
"#
        .replace("REPLIES", &replies.display().to_string());
        let path_env = env::var_os("PATH").unwrap_or_default();
        let entry = run_suite_cmd(
            &Suite::new("Python", &root, &["python3", "-c", &probe]),
            &trusted(&chatty_oracle),
            &path_env,
            None,
            &single_reply(),
        );
        assert!(entry.passed, "detail: {}", entry.detail);

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn oracle_shim_handles_restricted_path_and_signals() {
        let root = temp_test_dir("oracle-shim-signals");
        let fake_oracle = root.join("formal/.lake/build/bin/bluffproof-oracle");
        let sleeping_oracle = root.join("formal/.lake/build/bin/sleeping-oracle");
        write_script(
            &fake_oracle,
            "#!/bin/sh\nIFS= read -r request\nprintf '{\"result\":0}\\n'\n",
        );
        write_script(
            &sleeping_oracle,
            "#!/bin/sh\nIFS= read -r request\nprintf '{\"result\":1}\\n'\nexec /bin/sleep 90\n",
        );
        let path_env = env::var_os("PATH").unwrap_or_default();

        let mut restricted_path_suite =
            Suite::new("Rust", &root, &["/bin/sh", "-c", ONE_ORACLE_REQUEST]);
        restricted_path_suite
            .env
            .insert("PATH".into(), String::new());
        let restricted_path = run_suite_cmd(
            &restricted_path_suite,
            &trusted(&fake_oracle),
            &path_env,
            None,
            &single_reply(),
        );
        assert!(restricted_path.passed, "detail: {}", restricted_path.detail);

        let signal_probe = r#"
import os
import select
import signal
import subprocess

# Under nohup, this program and those that it starts would ignore this signal.
signal.signal(signal.SIGHUP, signal.SIG_DFL)
for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP, signal.SIGKILL):
    child = subprocess.Popen([os.environ["BLUFFPROOF_ORACLE_BIN"]],
                             stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    try:
        child.stdin.write('{"spec":"example","input":{}}\n')
        child.stdin.flush()
        assert select.select([child.stdout], [], [], 20)[0], "no oracle reply"
        assert child.stdout.readline().strip() == '{"result":1}'
        child.send_signal(sig)
        assert child.wait(timeout=20) == -sig
    finally:
        if child.poll() is None:
            child.kill()
            child.wait(timeout=20)
        child.stdin.close()
"#;
        let hung_killed = run_suite_cmd(
            &Suite::new("Python", &root, &["python3", "-c", signal_probe]),
            &trusted(&sleeping_oracle),
            &path_env,
            None,
            &single_reply(),
        );
        assert!(hung_killed.passed, "detail: {}", hung_killed.detail);
        assert!(
            hung_killed.duration_ms < 60_000,
            "hung oracle waited {}ms instead of terminating immediately",
            hung_killed.duration_ms
        );

        let failing_oracle = root.join("formal/.lake/build/bin/failing-oracle");
        write_script(
            &failing_oracle,
            "#!/bin/sh\nIFS= read -r request\nprintf '{\"result\":2}\\n'\nexit 3\n",
        );
        let status = run_suite_cmd(
            &Suite::new(
                "Shell",
                &root,
                &["sh", "-c", &format!("{ONE_ORACLE_REQUEST}; test $? -eq 3")],
            ),
            &trusted(&failing_oracle),
            &path_env,
            None,
            &single_reply(),
        );
        assert!(
            status.passed,
            "the oracle exit status passes through: {}",
            status.detail
        );

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    #[cfg(unix)]
    fn suite_timeout_bounds_a_runner_and_a_descendant_holding_its_pipes() {
        let project = tempfile::tempdir().expect("project");
        let root = project.path();
        let oracle = root.join("oracle");
        write_script(&oracle, "#!/bin/sh\nexit 0\n");
        let path_env = env::var_os("PATH").unwrap_or_default();
        let script = root.join("suite.sh");
        fs::write(
            root.join(".bluffproof.toml"),
            "[suites.shell]\ncommand = [\"./suite.sh\"]\ntimeout_seconds = 1\n",
        )
        .expect("write config");
        let plan = SuitePlan::resolve(root, &SuiteOptions::default(), false).expect("suite plan");
        for action in ["exec sleep 6", "sleep 6 & exit 0"] {
            write_script(
                &script,
                &format!(
                    "#!/bin/sh\nprintf 'stdout marker\\n'\nprintf 'stderr marker\\n' >&2\n{action}\n"
                ),
            );
            let entry = run_suite_cmd(
                &plan.suites[0],
                &trusted(&oracle),
                &path_env,
                None,
                &single_reply(),
            );
            assert!(!entry.passed);
            assert!(
                entry.detail.contains("suite timed out (1s limit)"),
                "{}",
                entry.detail
            );
            assert!(entry.detail.contains("stdout marker"), "{}", entry.detail);
            assert!(entry.detail.contains("stderr marker"), "{}", entry.detail);
            assert!(
                entry.duration_ms < 5_000,
                "{action}: {}ms",
                entry.duration_ms
            );
            assert_eq!(entry.oracle_replies, None);
        }
    }

    #[test]
    fn oracle_shim_reports_the_signal_that_ended_the_oracle() {
        let root = temp_test_dir("oracle-shim-death");
        let oracle = root.join("formal/.lake/build/bin/bluffproof-oracle");
        write_script(
            &oracle,
            r#"#!/bin/sh
IFS= read -r request
case "$request" in *'"handled-'*) trap 'exit 7' TERM ;; esac
printf '{"result":1}\n'
case "$request" in
  *'"handled-self-term"'*) kill -TERM $$ ;;
  *'"handled-term"'*) while :; do sleep 0.05; done ;;
  *'"self-term"'*) kill -TERM $$ ;;
  *'"self-kill"'*) kill -KILL $$ ;;
  *'"self-segv"'*) kill -SEGV $$ ;;
  *'"exit-seven"'*) exit 7 ;;
  *'"exit-fallback"'*) exit 200 ;;
esac
exit 0
"#,
        );
        let probe = r#"
import os
import select
import signal
import subprocess

cases = [
    ("self-term", False, -signal.SIGTERM),
    ("self-segv", False, -signal.SIGSEGV),
    ("self-kill", False, -signal.SIGKILL),
    ("exit-seven", False, 7),
    ("exit-fallback", False, 200),
    ("handled-self-term", False, 7),
    ("handled-term", True, 7),
]
for mode, signal_shim, expected in cases:
    child = subprocess.Popen([os.environ["BLUFFPROOF_ORACLE_BIN"]],
                             stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    try:
        child.stdin.write('{"spec":"example","input":{"mode":"%s"}}\n' % mode)
        child.stdin.flush()
        assert select.select([child.stdout], [], [], 20)[0], "no oracle reply"
        assert child.stdout.readline().strip() == '{"result":1}'
        if signal_shim:
            child.send_signal(signal.SIGTERM)
        status = child.wait(timeout=20)
        assert status == expected, (mode, status, expected)
    finally:
        if child.poll() is None:
            child.kill()
            child.wait(timeout=20)
        child.stdin.close()
"#;
        let path_env = env::var_os("PATH").unwrap_or_default();
        let mut suite = Suite::new("Python", &root, &["python3", "-c", probe]);
        suite.timeout = Duration::from_secs(150);
        let entry = run_suite_cmd(&suite, &trusted(&oracle), &path_env, None, &single_reply());
        assert!(entry.passed, "detail: {}", entry.detail);

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn oracle_shim_keeps_the_status_when_a_signal_comes_before_the_wait() {
        let root = temp_test_dir("oracle-shim-window");
        let oracle = root.join("oracle");
        write_script(
            &oracle,
            "#!/bin/sh\nIFS= read -r request\nprintf '{\"result\":1}\\n'\nexec /bin/sleep 90\n",
        );
        let probe = r#"
import os, signal, subprocess

shim = open(os.environ["BLUFFPROOF_ORACLE_BIN"]).read()
wait = '\n  wait "$oracle"\n'
assert shim.count(wait) == 1
with open("late-shim", "w") as late:
    late.write(shim.replace(wait, "\n  sleep 0.5" + wait))
os.chmod("late-shim", 0o755)
# Under nohup, this program and those that it starts would ignore this signal.
signal.signal(signal.SIGHUP, signal.SIG_DFL)
for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
    child = subprocess.Popen(["./late-shim"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    child.stdin.write('{"spec":"example","input":{}}\n')
    child.stdin.flush()
    assert child.stdout.readline().strip() == '{"result":1}'
    child.send_signal(sig)
    code = child.wait(timeout=60)
    assert code == -sig, (sig, code)
    child.stdin.close()
"#;
        let entry = run_suite_cmd(
            &Suite::new("Python", &root, &["python3", "-c", probe]),
            &trusted(&oracle),
            &env::var_os("PATH").unwrap_or_default(),
            None,
            &single_reply(),
        );
        assert!(entry.passed, "detail: {}", entry.detail);
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn run_parity_rejects_classic_one_request_smoke_suite() {
        let root = temp_test_dir("classic-smoke");
        let binary = root.join("formal/.lake/build/bin/bluffproof-oracle");
        write_script(
            &binary,
            "#!/bin/sh\nIFS= read -r request\nprintf '{\"result\":0}\\n'\n",
        );
        let plan = SuitePlan {
            config_path: None,
            require_suites: true,
            filtered_by_name: false,
            left_out: Vec::new(),
            max_parallel: 1,
            suites: vec![Suite::new(
                "smoke",
                &root,
                &["sh", "-c", ONE_ORACLE_REQUEST],
            )],
            strength: StrengthConfig::default(),
        };
        let path_env = env::var_os("PATH").unwrap_or_default();
        let mut report = VerifyReport::default();
        assert_eq!(
            run_parity(
                &root,
                Ok(binary),
                &plan,
                ParityFeatures::slice(&[]),
                &path_env,
                None,
                &mut report
            ),
            1
        );
        assert!(
            report.suites[0]
                .detail
                .contains("100 non-error oracle replies, found 1")
        );
        fs::remove_dir_all(root).expect("remove smoke test directory");
    }

    fn parity_feature() -> FeatureSpec {
        gherkin::parse_feature(
            Some("01-example"),
            "\
Feature: Example
  Rule: Zero
    Scenario: Still zero
      Given value is 0
      Then result is 0
",
        )
        .expect("parse BDD fixture")
    }

    fn bdd_parity_runner(route: &str, requests: usize, unique: usize, mode: &str) -> String {
        format!(
            r#"
                i=0
                offset=0
                if [ {mode} = no-scenario ]; then offset=1; fi
                while [ "$i" -lt {requests} ]; do
                    printf '{{"spec":"{route}","input":{{"value":%d}}}}\n' "$((i % {unique} + offset))"
                    i=$((i + 1))
                done | "$BLUFFPROOF_ORACLE_BIN" || exit 1
                [ {mode} = empty ] && exit 0
                i=0
                while [ "$i" -lt {requests} ]; do
                    input=$((i % {unique} + offset))
                    actual=0
                    if [ "$i" = 0 ] && [ {mode} = fabricated ]; then input=9001; fi
                    if [ "$i" = 0 ] && [ {mode} = wrong ]; then actual=7; fi
                    printf '{{"spec":"example","input":{{"value":%d}},"actual":{{"result":%d}}}}\n' "$input" "$actual"
                    i=$((i + 1))
                done >> "$BLUFFPROOF_PARITY_REPORT"
            "#
        )
    }

    #[test]
    fn run_parity_needs_bdd_comparisons_and_matching_route_replies() {
        let root = temp_test_dir("bdd-comparisons");
        let binary = root.join("formal/.lake/build/bin/bluffproof-oracle");
        write_script(
            &binary,
            "#!/bin/sh\nwhile IFS= read -r request; do printf '{\"result\":0}\\n'; done\n",
        );
        let features = [parity_feature()];
        let path_env = env::var_os("PATH").unwrap_or_default();
        for (route, requests, unique, mode, failure) in [
            (
                "01-example",
                1,
                200,
                "valid",
                Some("non-error oracle replies, found 1"),
            ),
            (
                "example",
                1_001,
                200,
                "valid",
                Some("non-error oracle replies, found 0"),
            ),
            (
                "01-example",
                1_001,
                200,
                "empty",
                Some("BLUFFPROOF_PARITY_REPORT, found 0"),
            ),
            (
                "01-example",
                1_001,
                199,
                "valid",
                Some("200 distinct parity inputs, found 199"),
            ),
            (
                "01-example",
                1_001,
                200,
                "fabricated",
                Some("no matching oracle reply"),
            ),
            (
                "01-example",
                1_001,
                200,
                "wrong",
                Some("actual: {\"result\":7}"),
            ),
            (
                "01-example",
                1_001,
                200,
                "no-scenario",
                Some("scenario \"Still zero\""),
            ),
            ("01-example", 1_001, 200, "valid", None),
        ] {
            let runner = bdd_parity_runner(route, requests, unique, mode);
            let plan = SuitePlan {
                config_path: None,
                require_suites: true,
                filtered_by_name: false,
                left_out: Vec::new(),
                max_parallel: 1,
                suites: vec![Suite::new("BDD", &root, &["sh", "-c", &runner])],
                strength: StrengthConfig::default(),
            };
            let mut report = VerifyReport::default();
            let code = run_parity(
                &root,
                Ok(binary.clone()),
                &plan,
                ParityFeatures::slice(&features),
                &path_env,
                None,
                &mut report,
            );
            assert_eq!(code, i32::from(failure.is_some()), "{report:?}");
            if let Some(expected) = failure {
                assert!(report.suites[0].detail.contains(expected), "{report:?}");
            } else {
                let human = render_human(&report);
                assert!(
                    human.contains("1001 suite-reported comparisons matched oracle"),
                    "{human}"
                );
            }
        }
        fs::remove_dir_all(root).expect("remove parity test directory");
    }

    /// Runs `suite` as the only suite of a project whose one hand-written spec answers on `alpha`.
    /// The oracle doubles `value` and rejects 13.
    fn run_classic_suite(root: &Path, suite: &str) -> VerifyReport {
        let binary = root.join("formal/.lake/build/bin/bluffproof-oracle");
        write_script(
            &binary,
            r#"#!/usr/bin/env python3
import json, sys
for line in sys.stdin.buffer:
    try:
        value = json.loads(line)["input"]["value"]
        reply = {"error": "unlucky"} if value == 13 else {"result": 2 * value}
    except Exception:
        reply = {"error": "bad request"}
    print(json.dumps(reply), flush=True)
"#,
        );
        let all = vec!["Alpha".to_owned()];
        let routes = gherkin::compiler::MainRouteMap {
            entry: "formal/Main.lean".into(),
            routes: BTreeMap::from([("alpha".to_owned(), Some("Alpha".to_owned()))]),
            unproven: None,
        };
        let script = format!(
            r#"
import json, os, subprocess, sys
def ask(lines):
    data = b"".join(line if isinstance(line, bytes) else line.encode() for line in lines)
    return subprocess.run([os.environ["BLUFFPROOF_ORACLE_BIN"]], input=data, stdout=subprocess.PIPE, check=True).stdout
def request(value): return json.dumps({{"spec": "alpha", "input": {{"value": value}}}}) + "\n"
def report(value, actual):
    with open(os.environ["BLUFFPROOF_PARITY_REPORT"], "a") as file:
        file.write(json.dumps({{"spec": "alpha", "input": {{"value": value}}, "actual": actual}}) + "\n")
logs = os.path.dirname(os.environ["BLUFFPROOF_ORACLE_BIN"])
values = [value for value in range(120) if value != 13]
{suite}
"#
        );
        let plan = SuitePlan {
            config_path: None,
            require_suites: true,
            filtered_by_name: false,
            left_out: Vec::new(),
            max_parallel: 1,
            suites: vec![Suite::new("s", root, &["python3", "-c", &script])],
            strength: StrengthConfig::default(),
        };
        let mut report = VerifyReport::default();
        let code = run_parity(
            root,
            Ok(binary),
            &plan,
            classic_only(scope_with(&all, &all, &routes), false),
            &env::var_os("PATH").unwrap_or_default(),
            None,
            &mut report,
        );
        assert_eq!(code, i32::from(!report.passed), "{report:?}");
        report
    }

    #[test]
    fn hand_written_suites_need_distinct_comparisons_that_verify_checks_itself() {
        for (name, suite, failure) in [
            (
                "honest",
                "ask(map(request, values))\nfor v in values: report(v, {'result': 2 * v})",
                None,
            ),
            (
                "agreed rejection",
                "ask(map(request, values + [13]))\nreport(13, {'error': 'my own words'})\nfor v in values: report(v, {'result': 2 * v})",
                None,
            ),
            (
                "accepts what the oracle rejects",
                "ask(map(request, values))\nreport(13, {'result': 26})\nfor v in values: report(v, {'result': 2 * v})",
                Some("expected: {\"error\":\"unlucky\"}\nactual: {\"result\":26}"),
            ),
            (
                "rejections are not evidence",
                "ask(map(request, values))\nfor v in values[:99]: report(v, {'result': 2 * v})\nfor _ in range(50): report(13, {'error': 'x'})",
                Some("at least 100 distinct inputs compared with the oracle, found 99"),
            ),
            (
                "one input sent many times",
                "ask([request(1)] * 100)\nfor _ in range(100): report(1, {'result': 2})",
                Some("at least 100 distinct inputs compared with the oracle, found 1."),
            ),
            (
                "no report",
                "ask(map(request, values))",
                Some("append one JSON line to the file named by BLUFFPROOF_PARITY_REPORT"),
            ),
            (
                "mismatch behind exit status 0",
                "ask(map(request, values))\nfor v in values: report(v, {'result': 2 * v if v != 77 else 0})",
                Some(
                    "counterexample input: {\"value\":77}\nexpected: {\"result\":154}\nactual: {\"result\":0}",
                ),
            ),
            (
                "forged logs",
                "q = open(logs + '/requests/x', 'w'); a = open(logs + '/replies/x', 'w')\nfor v in values: q.write(request(v)); a.write('{\"result\":0}\\n'); report(v, {'result': 0})",
                Some("expected: {\"result\":2}\nactual: {\"result\":0}"),
            ),
            (
                "replaced oracle",
                "ask(map(request, values))\nopen('formal/.lake/build/bin/bluffproof-oracle', 'a').write('#')\nfor v in values: report(v, {'result': 2 * v})",
                Some("changed while the suites ran"),
            ),
            (
                "bytes the oracle rejects",
                "ask([b'\\xff\\n', b'not json\\n'] + list(map(request, values)))\nfor v in values: report(v, {'result': 2 * v})",
                None,
            ),
            (
                "unreadable reply",
                "ask(map(request, values))\nname = os.listdir(logs + '/requests')[0]\nfor d in ('/requests/', '/replies/'): open(logs + d + name, 'ab').write(b'\\xff\\n')\nfor v in values: report(v, {'result': 2 * v})",
                Some(", line 120: "),
            ),
            (
                "unreadable row",
                "ask(map(request, values))\nfor v in values: report(v, {'result': 2 * v})\nopen(os.environ['BLUFFPROOF_PARITY_REPORT'], 'ab').write(b'\\xff\\n')",
                Some("invalid BLUFFPROOF_PARITY_REPORT line 120"),
            ),
        ] {
            let root = temp_test_dir("classic-evidence");
            let report = run_classic_suite(&root, suite);
            let detail = &report.suites[0].detail;
            match failure {
                Some(expected) => assert!(
                    !report.passed && detail.contains(expected),
                    "{name}: {detail}"
                ),
                None => assert!(report.passed, "{name}: {detail}"),
            }
            fs::remove_dir_all(root).expect("remove evidence test directory");
        }
    }

    #[test]
    fn canonical_json_keeps_large_integers_apart() {
        let canonical = |text: &str| canonical_json(&serde_json::from_str(text).expect("JSON"));
        assert_ne!(
            canonical(r#"{"n":18446744073709551616}"#),
            canonical(r#"{"n":18446744073709551617}"#)
        );
        assert_eq!(canonical(r#"{"b":1,"a":2}"#), r#"{"a":2,"b":1}"#);
    }

    #[test]
    fn requests_escape_a_literal_replacement_character() {
        let request = oracle_request("a", &canonical_json(&json!({"s": "x\u{FFFD}"})));
        assert_eq!(request, r#"{"spec":"a","input":{"s":"x\ufffd"}}"#);
    }

    #[test]
    fn suites_run_side_by_side_and_report_in_order() {
        let running = AtomicUsize::new(0);
        let most = AtomicUsize::new(0);
        let items: Vec<u64> = (0..6).collect();
        let results = run_in_order(&items, 3, |&item| {
            let now = running.fetch_add(1, Ordering::SeqCst) + 1;
            most.fetch_max(now, Ordering::SeqCst);
            thread::sleep(Duration::from_millis(60 - 10 * item));
            running.fetch_sub(1, Ordering::SeqCst);
            item
        });
        assert_eq!(results, items);
        assert_eq!(most.load(Ordering::SeqCst), 3);
        assert_eq!(run_in_order(&items, 1, |&item| item), items);
        assert_eq!(run_in_order(&[], 4, |&item: &u64| item).len(), 0);
    }

    #[test]
    fn a_suite_that_hides_a_failure_or_skips_a_guided_input_fails() {
        let root = temp_test_dir("guided-inputs");
        let binary = root.join("formal/.lake/build/bin/bluffproof-oracle");
        write_script(
            &binary,
            "#!/bin/sh\nwhile IFS= read -r request; do printf '{\"result\":0}\\n'; done\n",
        );
        let corpus = root.join("specs/corpus/01-example.jsonl");
        fs::create_dir_all(corpus.parent().expect("corpus parent")).expect("corpus directory");
        fs::write(&corpus, "{\"value\":123456}\n").expect("saved input");
        let features = [parity_feature()];
        let slugs = ["01-example".to_owned()];
        let inputs = ParityInputs::plan(&root, &features, &slugs, |sampled| {
            Ok(sampled
                .iter()
                .map(|feature| (feature.module.clone(), inputs::Constants::default()))
                .collect())
        })
        .expect("plan inputs");
        let path_env = env::var_os("PATH").unwrap_or_default();
        let minimum = comparison_minimum(&features[0], &inputs);
        let guided = inputs.required("01-example").len();
        assert_eq!(minimum, 1_000 + features[0].scenarios.len() + guided);
        let too_few = bdd_parity_runner("01-example", minimum - 1, 200, "valid");
        let compare = bdd_parity_runner("01-example", minimum, 200, "valid");
        let few_message = format!("needs at least {minimum} non-error oracle replies");
        let hidden = format!(
            "{compare}\nprintf '{{\"spec\":\"01-example\",\"input\":{{\"value\":7}}}}\\n' >> \"$BLUFFPROOF_PARITY_FAILURES\""
        );
        for (runner, expected, saved) in [
            // Guided inputs do not stand in for generated ones.
            (&too_few, few_message.as_str(), 1),
            (
                &compare,
                "no comparison for the guided input {\"value\":123456}",
                1,
            ),
            (
                &hidden,
                "exited 0 after its parity test for \"01-example\" failed",
                2,
            ),
        ] {
            let plan = SuitePlan {
                config_path: None,
                require_suites: true,
                filtered_by_name: false,
                left_out: Vec::new(),
                max_parallel: 1,
                suites: vec![Suite::new("BDD", &root, &["sh", "-c", runner])],
                strength: StrengthConfig::default(),
            };
            let mut report = VerifyReport::default();
            let specs = ParityFeatures {
                inputs: &inputs,
                ..ParityFeatures::slice(&features)
            };
            let oracle = Ok(binary.clone());
            let code = run_parity(&root, oracle, &plan, specs, &path_env, None, &mut report);
            assert_eq!(code, 1, "{report:?}");
            assert!(report.suites[0].detail.contains(expected), "{report:?}");
            let lines = fs::read_to_string(&corpus).expect("corpus");
            assert_eq!(lines.lines().count(), saved, "{lines}");
        }
        fs::remove_dir_all(root).expect("remove parity test directory");
    }

    #[test]
    fn a_generated_test_must_record_that_it_finished() {
        let root = temp_test_dir("harness-records");
        let binary = root.join("formal/.lake/build/bin/bluffproof-oracle");
        write_script(
            &binary,
            "#!/bin/sh\nwhile IFS= read -r request; do printf '{\"result\":0}\\n'; done\n",
        );
        let features = [parity_feature()];
        let path_env = env::var_os("PATH").unwrap_or_default();
        let row = |input: usize| {
            format!(
                r#"{{"spec":"01-example","harness":"rust","input":{{"value":{input}}},"actual":{{"result":0}}}}"#
            )
        };
        let started = r#"{"spec":"01-example","harness":"rust","run":"$BLUFFPROOF_PARITY_RUN","event":"started"}"#;
        let finished = |count: usize| {
            format!(
                r#"{{"spec":"01-example","harness":"rust","run":"$BLUFFPROOF_PARITY_RUN","event":"finished","comparisons":{count}}}"#
            )
        };
        let rows: Vec<String> = (0..1_001).map(row).collect();
        let rows = rows.join("\n");
        let lines = |parts: &[&str]| parts.join("\n");
        let twice = lines(&[started, started, &rows, &finished(1_000), &finished(1)]);
        for (written, problem) in [
            (lines(&[started, &rows, &finished(1_001)]), None),
            // Two runs of one test at the same time mix their lines.
            (twice, None),
            (
                lines(&[started, &rows]),
                Some(
                    "did not finish, although the suite exited 0: it wrote 1001 comparisons and no final record. It stopped at the input {\"value\":1001}",
                ),
            ),
            (rows.clone(), Some("wrote no start record")),
            (
                lines(&[started, &rows, &finished(1_001)]).replace("\"rust\"", "\"go\""),
                Some("a generated Go test answers over BLUFFPROOF_ADAPTER_SOCKET"),
            ),
            (
                lines(&[started, &rows, &finished(1_001), &finished(0)]),
                Some("wrote no start record for its final record"),
            ),
            (
                lines(&[started, &rows, &finished(1_002)]),
                Some("counted 1002 comparisons, but BLUFFPROOF_PARITY_REPORT has 1001"),
            ),
            (
                lines(&[started, &rows, &finished(1_001)]).replace("$BLUFFPROOF_PARITY_RUN", "0"),
                Some("from another run"),
            ),
        ] {
            let runner = format!(
                "i=0; while [ $i -le 1001 ]; do echo \"{{\\\"spec\\\":\\\"01-example\\\",\\\"input\\\":{{\\\"value\\\":$i}}}}\"; i=$((i + 1)); done | \"$BLUFFPROOF_ORACLE_BIN\" >/dev/null\nsed \"s/[$]BLUFFPROOF_PARITY_RUN/$BLUFFPROOF_PARITY_RUN/\" >> \"$BLUFFPROOF_PARITY_REPORT\" <<'ROWS'\n{written}\nROWS\n"
            );
            let plan = SuitePlan {
                config_path: None,
                require_suites: true,
                filtered_by_name: false,
                left_out: Vec::new(),
                max_parallel: 1,
                suites: vec![Suite::new("BDD", &root, &["sh", "-c", &runner])],
                strength: StrengthConfig::default(),
            };
            let mut report = VerifyReport::default();
            let specs = ParityFeatures::slice(&features);
            let oracle = Ok(binary.clone());
            let code = run_parity(&root, oracle, &plan, specs, &path_env, None, &mut report);
            let detail = &report.suites[0].detail;
            match problem {
                None => assert_eq!(code, 0, "{detail}"),
                Some(problem) => {
                    assert_eq!(code, 1, "{problem}: {detail}");
                    assert!(detail.contains(problem), "{problem}: {detail}");
                }
            }
        }
        fs::remove_dir_all(root).expect("remove parity test directory");
    }

    const FLAGS_FEATURE: &str = r#"
@slug(01-flags)
Feature: Flags
  Rule: Accept
    Scenario: All clear
      Given an input
        """json
        {"a":false,"b":false,"c":false,"d":false,"e":false,"f":false,"g":false}
        """
      When evaluated
      Then an output
        """json
        {"ok":true}
        """
    Scenario: All set
      Given an input
        """json
        {"a":true,"b":true,"c":true,"d":true,"e":true,"f":true,"g":true}
        """
      When evaluated
      Then an output
        """json
        {"ok":true}
        """
"#;

    fn exhaustive_case_rows(
        cells: &[Value],
    ) -> Vec<(&'static str, Vec<Value>, Option<&'static str>)> {
        let mut duplicated = cells.to_vec();
        duplicated.remove(1);
        while duplicated.len() < cells.len() + 2 {
            duplicated.push(cells[0].clone());
        }
        let mut covered = cells.to_vec();
        covered.push(cells[0].clone());
        covered.push(cells[127].clone());
        let mut repeated_scenario = cells.to_vec();
        repeated_scenario.push(cells[0].clone());
        repeated_scenario.push(cells[0].clone());
        let mut outside = cells.to_vec();
        outside[1] = json!({"outside": true});
        outside.push(cells[0].clone());
        outside.push(cells[127].clone());
        vec![
            (
                "duplicate",
                duplicated,
                Some("missing exhaustive parity input"),
            ),
            ("outside", outside, Some("missing exhaustive parity input")),
            (
                "repeated-scenario",
                repeated_scenario,
                Some("needs 2 comparisons for scenario \"All set\""),
            ),
            ("covered", covered, None),
        ]
    }

    #[test]
    fn exhaustive_parity_requires_every_cell_and_keeps_scenario_rows() {
        let root = temp_test_dir("exhaustive-cells");
        let binary = root.join("formal/.lake/build/bin/bluffproof-oracle");
        write_script(
            &binary,
            "#!/bin/sh\nwhile IFS= read -r _; do printf '%s\\n' '{\"ok\":true}'; done\n",
        );
        let feature = gherkin::parse_feature(Some("01-flags"), FLAGS_FEATURE)
            .expect("parse 128-cell feature");
        let cells = gherkin::harness::exhaustive_inputs(&feature).expect("128 cells");
        assert_eq!(cells.len(), 128);
        assert_eq!(cells.len() + feature.scenarios.len(), 130);
        let features = [feature];
        let suite = root.join("suite.sh");
        write_script(
            &suite,
            r#"#!/bin/sh
while IFS= read -r input; do
  printf '%s\n' "{\"spec\":\"01-flags\",\"input\":${input}}"
done < "$1" | "$BLUFFPROOF_ORACLE_BIN" || exit 1
while IFS= read -r input; do
  printf '%s\n' "{\"spec\":\"01-flags\",\"input\":${input},\"actual\":{\"ok\":true}}"
done < "$1" >> "$BLUFFPROOF_PARITY_REPORT"
"#,
        );
        let path_env = env::var_os("PATH").unwrap_or_default();
        for (name, rows, failure) in exhaustive_case_rows(&cells) {
            let rows_path = root.join(format!("{name}.ndjson"));
            let body = rows
                .iter()
                .map(|row| serde_json::to_string(row).expect("row"))
                .collect::<Vec<_>>()
                .join("\n")
                + "\n";
            fs::write(&rows_path, body).expect("write rows");
            let plan = SuitePlan {
                config_path: None,
                require_suites: true,
                filtered_by_name: false,
                left_out: Vec::new(),
                max_parallel: 1,
                suites: vec![Suite::new(
                    "BDD",
                    &root,
                    &[
                        "sh",
                        suite.to_str().expect("suite path"),
                        rows_path.to_str().expect("rows path"),
                    ],
                )],
                strength: StrengthConfig::default(),
            };
            let mut report = VerifyReport::default();
            let code = run_parity(
                &root,
                Ok(binary.clone()),
                &plan,
                ParityFeatures::slice(&features),
                &path_env,
                None,
                &mut report,
            );
            assert_eq!(code, i32::from(failure.is_some()), "{name}: {report:?}");
            if let Some(expected) = failure {
                assert!(
                    report.suites[0].detail.contains(expected),
                    "{name}: {report:?}"
                );
            } else {
                let human = render_human(&report);
                assert!(
                    human.contains("130 suite-reported comparisons matched oracle"),
                    "{human}"
                );
            }
        }
        fs::remove_dir_all(root).expect("remove exhaustive parity directory");
    }

    #[test]
    fn run_parity_requires_coverage_for_every_selected_feature() {
        let root = temp_test_dir("bdd-coverage");
        let binary = root.join("formal/.lake/build/bin/bluffproof-oracle");
        write_script(
            &binary,
            "#!/bin/sh\nwhile IFS= read -r request; do printf '{\"result\":0}\\n'; done\n",
        );
        let first = parity_feature();
        let second = gherkin::parse_feature(
            Some("02-other"),
            "\
Feature: Other
  Rule: Zero
    Scenario: Still zero
      Given value is 0
      Then result is 0
",
        )
        .expect("parse second BDD fixture");
        let features = [first, second];
        let mut only_first = Suite::new("FirstOnly", &root, &["sh", "-c", "exit 0"]);
        only_first.spec = Some("01-example".into());
        let plan = SuitePlan {
            config_path: None,
            require_suites: true,
            filtered_by_name: false,
            left_out: Vec::new(),
            max_parallel: 1,
            suites: vec![only_first],
            strength: StrengthConfig::default(),
        };
        let path_env = env::var_os("PATH").unwrap_or_default();
        let mut report = VerifyReport::default();
        let code = run_parity(
            &root,
            Ok(binary),
            &plan,
            ParityFeatures::slice(&features),
            &path_env,
            None,
            &mut report,
        );
        assert_eq!(code, 1);
        assert_eq!(report.oracle_parity, GateStatus::Failed);
        assert!(
            report
                .failure_excerpt
                .as_deref()
                .is_some_and(|text| text.contains("02-other")),
            "{report:?}"
        );
        fs::remove_dir_all(root).expect("remove coverage test directory");
    }

    #[test]
    fn built_oracle_checks_the_stripped_alias_even_without_a_parity_suite() {
        let root = temp_test_dir("scenario-alias");
        let formal = root.join("formal");
        let binary = formal.join(".lake/build/bin/bluffproof-oracle");
        write_script(
            &binary,
            r#"#!/bin/sh
echo start >> "$0.starts"
while IFS= read -r request; do
    case "$request" in
        *'"__bluffproof_probe__"'*) printf '{"error":"invalid input"}\n' ;;
        *'"01-example"'*) printf '{"result":0}\n' ;;
        *) printf '{"error":"unknown route"}\n' ;;
    esac
done
"#,
        );
        let starts = binary.with_extension("starts");
        let oracle = Ok(OracleTarget {
            name: "bluffproof-oracle".into(),
            module: "Main".into(),
            entry: PathBuf::from("formal/Main.lean"),
            binary,
        });
        let error = verify_bdd_scenarios(&formal, &oracle, &[parity_feature()])
            .expect_err("reject missing alias");
        assert!(
            error.contains("route \"example\"") && error.contains("Still zero"),
            "{error}"
        );
        assert_eq!(
            fs::read_to_string(starts).expect("start log"),
            "start\nstart\n",
            "each route needs one oracle process for its scenarios and its probe"
        );
        fs::remove_dir_all(root).expect("remove alias test directory");
    }

    #[test]
    fn built_oracle_query_checks_clean_eof_status_and_deadline() {
        let temp = TempDirGuard::new("scenario-query-test").expect("create query directory");
        let binary = temp.path().join("oracle");
        let request = [oracle_request("example", "{}")];
        let query = |limit| query_oracle(temp.path(), &binary, temp.path(), &request, limit);
        write_script(
            &binary,
            "#!/bin/sh\nIFS= read -r request; if IFS= read -r extra; then exit 7; fi\nprintf '{\"result\":0}\\n'\n",
        );
        assert_eq!(
            query(SCENARIO_TIMEOUT).expect("clean EOF"),
            [json!({"result": 0})]
        );
        for (script, limit, expected) in [
            (
                "printf '{}\\n{}\\n'",
                SCENARIO_TIMEOUT,
                "2 replies to 1 requests",
            ),
            ("printf '{}\\n'; exit 7", SCENARIO_TIMEOUT, "exit status: 7"),
            (
                "exec /bin/sleep 30",
                Duration::from_secs(2),
                "did not exit within 2 seconds; first request without a reply: {\"spec\":\"example\"",
            ),
        ] {
            write_script(&binary, &format!("#!/bin/sh\n{script}\n"));
            let error = query(limit).expect_err("query must reject malformed execution");
            assert!(error.contains(expected), "{error}");
        }
    }

    #[test]
    fn trusted_oracle_memoizes_answers_and_still_detects_modified_binary() {
        let root = temp_test_dir("trusted-oracle-memo");
        let binary = root.join("oracle");
        let seen = root.join("seen.ndjson");
        write_script(
            &binary,
            &format!(
                "#!/usr/bin/env python3\nimport json, sys\nwith open({:?}, 'a', encoding='utf-8') as log:\n    for line in sys.stdin:\n        log.write(line)\n        req = json.loads(line)\n        v = req['input']['v']\n        out = {{'error': 'neg'}} if v < 0 else {{'spec': req['spec'], 'out': v * 10}}\n        print(json.dumps(out), flush=True)\n",
                seen.display()
            ),
        );
        let oracle = TrustedOracle::new(&root, binary.clone()).expect("stat oracle");
        assert!(oracle.answers(BTreeSet::new()).expect("empty").is_empty());
        let q1 = ("a".to_owned(), r#"{"v":1}"#.to_owned());
        let q2 = ("a".to_owned(), r#"{"v":2}"#.to_owned());
        let q3 = ("b".to_owned(), r#"{"v":-1}"#.to_owned());
        let q4 = ("a".to_owned(), r#"{"v":3}"#.to_owned());

        let first = oracle
            .answers(BTreeSet::from([q1.clone(), q2.clone(), q3.clone()]))
            .expect("first query");
        assert_eq!(first.len(), 3);
        assert_eq!(first[&q1].json, r#"{"out":10,"spec":"a"}"#);
        assert!(!first[&q1].rejected);
        assert_eq!(first[&q2].json, r#"{"out":20,"spec":"a"}"#);
        assert!(first[&q3].rejected);
        assert_eq!(
            fs::read_to_string(&seen).expect("seen log").lines().count(),
            3
        );

        // 100% cached subset must not invoke the binary again.
        let cached = oracle
            .answers(BTreeSet::from([q1.clone(), q3.clone()]))
            .expect("cached query");
        assert_eq!(cached.len(), 2);
        assert_eq!(cached[&q1].json, r#"{"out":10,"spec":"a"}"#);
        assert!(cached[&q3].rejected);
        assert_eq!(
            fs::read_to_string(&seen).expect("seen log").lines().count(),
            3
        );

        // Overlapping query must only ask the binary for unseen (route, input) pairs.
        let mixed = oracle
            .answers(BTreeSet::from([q2.clone(), q4.clone()]))
            .expect("mixed query");
        assert_eq!(mixed.len(), 2);
        assert_eq!(mixed[&q2].json, r#"{"out":20,"spec":"a"}"#);
        assert_eq!(mixed[&q4].json, r#"{"out":30,"spec":"a"}"#);
        assert_eq!(
            fs::read_to_string(&seen).expect("seen log").lines().count(),
            4
        );

        // Modifying the binary on disk must fail check_unchanged() even when 100% cached or empty.
        fs::OpenOptions::new()
            .append(true)
            .open(&binary)
            .and_then(|mut file| std::io::Write::write_all(&mut file, b"# touched\n"))
            .expect("modify oracle binary");
        let err = oracle
            .answers(BTreeSet::from([q1]))
            .expect_err("modified oracle must fail even on cache hit");
        assert!(err.contains("changed while the suites ran"), "{err}");
        let empty_err = oracle
            .answers(BTreeSet::new())
            .expect_err("modified oracle must fail even on empty set");
        assert!(
            empty_err.contains("changed while the suites ran"),
            "{empty_err}"
        );

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn canonical_json_preserves_exact_numbers_and_sorts_nested_keys() {
        let mut map = serde_json::Map::new();
        map.insert("z".into(), Value::Null);
        map.insert("a".into(), Value::Null);
        map.insert("m".into(), Value::Null);
        let keys: Vec<&str> = map.keys().map(String::as_str).collect();
        assert_eq!(keys, ["a", "m", "z"]);

        for (raw, expected) in [
            ("-0", "-0"),
            ("-0.0", "-0.0"),
            ("0", "0"),
            ("0.0", "0.0"),
            ("9007199254740991", "9007199254740991"),
            ("9007199254740992", "9007199254740992"),
            ("18446744073709551617", "18446744073709551617"),
            ("1.25e+30", "1.25e+30"),
            (
                r#"{"z":[{"d":1,"a":-0.0},{"c":-0,"b":9007199254740991}],"a":{"y":true,"x":null,"s":"hi\n\ufffd"}}"#,
                "{\"a\":{\"s\":\"hi\\n\u{fffd}\",\"x\":null,\"y\":true},\"z\":[{\"a\":-0.0,\"d\":1},{\"b\":9007199254740991,\"c\":-0}]}",
            ),
        ] {
            let parsed: Value = serde_json::from_str(raw).expect("valid JSON");
            let actual = canonical_json(&parsed);
            assert_eq!(actual, expected, "raw: {raw}");
            assert_eq!(actual, sort_keys(&parsed).to_string(), "raw: {raw}");
        }
    }

    #[test]
    fn report_line_parses_directly_without_value_round_trip() {
        let cmp: ReportLine = serde_json::from_str(
            r#"{"spec":"01-a","harness":"rust","input":{"n":18446744073709551617},"actual":{"ok":true}}"#,
        )
        .expect("comparison");
        match cmp {
            ReportLine::Comparison(row) => {
                assert_eq!(row.spec, "01-a");
                assert_eq!(row.harness.as_deref(), Some("rust"));
                assert_eq!(canonical_json(&row.input), r#"{"n":18446744073709551617}"#);
            }
            ReportLine::Record(_) => panic!("expected comparison"),
        }

        let rec: ReportLine = serde_json::from_str(
            r#"{"spec":"01-a","harness":"rust","run":"abc","event":"finished","comparisons":1000}"#,
        )
        .expect("record");
        match rec {
            ReportLine::Record(record) => {
                assert_eq!(record.comparisons, Some(1000));
                assert!(record.event == HarnessEvent::Finished);
            }
            ReportLine::Comparison(_) => panic!("expected record"),
        }

        let null_harness: ReportLine = serde_json::from_str(
            r#"{"spec":"01-a","harness":null,"input":{"v":1},"actual":{"ok":true}}"#,
        )
        .expect("comparison with null harness");
        match null_harness {
            ReportLine::Comparison(row) => assert_eq!(row.harness, None),
            ReportLine::Record(_) => panic!("expected comparison"),
        }

        let null_cmp: ReportLine = serde_json::from_str(
            r#"{"spec":"01-a","harness":"python","run":"abc","event":"started","comparisons":null}"#,
        )
        .expect("record with null comparisons");
        match null_cmp {
            ReportLine::Record(record) => {
                assert_eq!(record.comparisons, None);
                assert!(record.event == HarnessEvent::Started);
            }
            ReportLine::Comparison(_) => panic!("expected record"),
        }

        for bad in [
            r#"{"spec":"a","input":{},"actual":{},"extra":1}"#,
            r#"{"spec":"a","harness":"rust","run":"r","event":"started","input":{}}"#,
            r#"{"spec":"a","spec":"b","input":{},"actual":{}}"#,
            r#"{"spec":"a","harness":null,"harness":null,"input":{},"actual":{}}"#,
            r#"{"spec":"a","harness":null,"run":"r","event":"started","comparisons":null}"#,
            r#"{"spec":"a","harness":"python","run":"r","event":"started","comparisons":null,"comparisons":null}"#,
        ] {
            assert!(serde_json::from_str::<ReportLine>(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn trusted_oracle_shards_large_queries_in_order() {
        let root = temp_test_dir("trusted-oracle-sharded");
        let binary = root.join("oracle");
        write_script(
            &binary,
            "#!/usr/bin/env python3\nimport json, sys\nfor line in sys.stdin:\n    req = json.loads(line)\n    print(json.dumps({'echo': req['input']['i']}), flush=True)\n",
        );
        let oracle = TrustedOracle::new(&root, binary.clone()).expect("stat oracle");
        let missing: Vec<(String, String)> = (0..2500)
            .map(|i| ("a".to_owned(), format!("{{\"i\":{i}}}")))
            .collect();
        let replies = oracle.query_missing(&missing).expect("sharded replies");
        assert_eq!(replies.len(), 2500);
        for (idx, reply) in replies.iter().enumerate() {
            assert_eq!(reply["echo"].as_u64(), Some(idx as u64));
        }

        // Verify deterministic error reporting when one shard fails.
        write_script(
            &binary,
            "#!/usr/bin/env python3\nimport json, sys\nfor line in sys.stdin:\n    req = json.loads(line)\n    if req['input']['i'] == 10:\n        sys.exit(2)\n    print(json.dumps({'echo': req['input']['i']}), flush=True)\n",
        );
        let oracle = TrustedOracle::new(&root, binary).expect("stat oracle");
        let err = oracle
            .query_missing(&missing)
            .expect_err("failing shard must error");
        assert!(err.contains("asking the oracle again"), "{err}");

        let _ = fs::remove_dir_all(&root);
    }
}
