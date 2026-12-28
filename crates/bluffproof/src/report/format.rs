//! Shared formatting, log clipping, report shrinking, and evidence extraction helpers.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use serde_json::Value;

use crate::diagnostics::{Counterexample, Shrink, parse_value};
use crate::gherkin::inputs::code::CodeConstants;
use crate::proof_cache::Source;

use super::{
    GateStatus, NotRun, OpenSpecReport, ProofCacheReport, RangeReport, Stage, VerifyReport,
    failed_suites, failure_excerpt, pipeline, stage_names, suite_failure_header,
};

const MAX_EVIDENCE_LINES: usize = 16;
const EVIDENCE_LINE_BYTES: usize = 240;
const FOLLOW_LINES: usize = 6;
const LOG_LINE_BYTES: usize = 400;
const OMISSION_LINE_BYTES: usize = 48;
const JSON_PARSE_LIMIT: usize = 262_144;
pub(super) const MAX_LISTED_NAMES: usize = 3;

const EXPECTED_PREFIXES: [&str; 4] = ["expected", "left:", "want:", "oracle:"];
const ACTUAL_PREFIXES: [&str; 5] = ["actual", "received", "right:", "got:", "implementation:"];
const WITNESS_KEYWORDS: [&str; 7] = [
    "minimal failing input",
    "counterexample",
    "falsifying example",
    "failed after",
    "shrunk",
    "seed:",
    "reproduce_failure",
];
const NOTE_KEYWORDS: [&str; 8] = [
    "error:",
    "note: evaluate ",
    "forbidden '",
    "disallowed axiom",
    "sorryax",
    "missing #print axioms",
    "panicked at",
    "assertion",
];
const JSON_EXPECTED_KEYS: [&str; 3] = ["expected", "oracle", "want"];
const JSON_ACTUAL_KEYS: [&str; 4] = ["actual", "received", "got", "implementation"];
const JSON_WITNESS_KEYS: [&str; 5] = ["spec", "seed", "input", "request", "case"];

impl OpenSpecReport {
    /// One line that never lets an unchecked capability pass for a verified one. `done` says what
    /// happened to the capabilities the config lists.
    pub(crate) fn summary(&self, done: &str) -> String {
        const MAX_LISTED: usize = 10;
        let total = self.capabilities.len() + self.unverified_capabilities.len();
        let mut out = format!(
            "{} of {} capabilities {done}",
            group_digits(self.capabilities.len()),
            group_digits(total)
        );
        for (label, names) in [
            ("not verified", &self.unverified_capabilities),
            ("changes applied", &self.changes),
            ("changes not applied", &self.pending_changes),
        ] {
            if !names.is_empty() {
                let listed: Vec<_> = names.iter().take(MAX_LISTED).map(String::as_str).collect();
                let _ = write!(out, "; {label}: {}", listed.join(", "));
                if names.len() > MAX_LISTED {
                    let _ = write!(out, " and {} more", group_digits(names.len() - MAX_LISTED));
                }
            }
        }
        out
    }
}

impl RangeReport {
    fn summary(&self) -> String {
        let Self {
            spec,
            field,
            min,
            max,
            ..
        } = self;
        if self.input {
            format!(
                "{spec} compares `{field}` only from {min} to {max}; nothing outside is compared"
            )
        } else {
            format!("{spec} allows the model to return `{field}` only from {min} to {max}")
        }
    }
}

/// The lines that name every range, with a last one for those that do not fit.
pub(super) fn range_lines(ranges: &[RangeReport]) -> Vec<String> {
    const LISTED: usize = 50;
    let listed = ranges.iter().take(LISTED);
    let mut lines: Vec<_> = listed
        .map(|range| clip_line(&range.summary(), 400))
        .collect();
    if ranges.len() > LISTED {
        let more = group_digits(ranges.len() - LISTED);
        lines.push(format!("{more} more, listed in the JSON report"));
    }
    lines
}

/// One line on the constants from the code, or `None` when no spec looked for any.
pub(super) fn code_summary(specs: &[CodeConstants]) -> Option<String> {
    if specs.is_empty() {
        return None;
    }
    let sum = |pick: fn(&CodeConstants) -> usize| specs.iter().map(pick).sum::<usize>();
    let (numbers, texts) = (sum(|spec| spec.numbers), sum(|spec| spec.texts));
    let mut out = format!(
        "{} and {} gave {} more inputs",
        count(numbers, "number"),
        count(texts, "text"),
        group_digits(sum(|spec| spec.inputs)),
    );
    for (total, label) in [
        (sum(|spec| spec.left_out), "constant"),
        (sum(|spec| spec.skipped_files), "file"),
    ] {
        if total > 0 {
            let _ = write!(out, "; {} left out", count(total, label));
        }
    }
    for (total, what) in [
        (sum(|spec| spec.partly_tried), "not tried"),
        (
            sum(|spec| spec.near_partly_tried),
            "without the numbers next to them",
        ),
    ] {
        if total > 0 {
            let _ = write!(out, "; {} {what} in every field", count(total, "constant"));
        }
    }
    Some(out)
}

impl ProofCacheReport {
    /// One line for a reader, or `None` when the proofs were checked as usual.
    pub(super) fn summary(&self) -> Option<String> {
        if self.used {
            let source = match self.source {
                Some(Source::Trusted) => "trusted cache",
                _ => "local cache",
            };
            let key = self.key.as_deref().unwrap_or_default();
            return Some(format!(
                "proofs were not checked again. They passed before for the same files ({source}, {})",
                key.get(..19).unwrap_or(key)
            ));
        }
        self.note.clone().or_else(|| {
            (self.modules_reused > 0).then(|| {
                format!(
                    "{} modules passed the kernel check before with the same files, and only the others were checked again",
                    self.modules_reused
                )
            })
        })
    }
}

impl NotRun {
    pub(super) fn summary(&self) -> Option<String> {
        let parts: Vec<_> = [
            not_run_part(&self.specs, "specs", "--spec"),
            not_run_part(&self.suites, "suites", "--suite"),
        ]
        .into_iter()
        .flatten()
        .collect();
        (!parts.is_empty()).then(|| parts.join("; "))
    }
}

fn not_run_part(names: &[String], noun: &str, option: &str) -> Option<String> {
    const LISTED: usize = 10;
    if names.is_empty() {
        return None;
    }
    let shown = names
        .iter()
        .take(LISTED)
        .map(|name| clip_line(name, 80))
        .collect::<Vec<_>>()
        .join(", ");
    let more = names.len().saturating_sub(LISTED);
    let suffix = if more > 0 {
        format!(" and {more} more")
    } else {
        String::new()
    };
    Some(format!("{noun} {shown}{suffix} (because of {option})"))
}

impl Shrink for VerifyReport {
    fn shrink(&mut self, bytes: usize, items: usize, passed: usize) {
        self.shrink_scalars(bytes);
        self.record_omitted(items, passed);
        self.shrink_diagnostics(bytes, items);
        self.shrink_specs(bytes, items, passed);
        self.shrink_suites(bytes, items);
        self.shrink_ranges_and_constants(bytes, items);
        self.shrink_not_run_and_warnings(bytes, items);
        self.shrink_openspec(bytes, items);
        self.shrink_strength(bytes, items);
    }
}

impl VerifyReport {
    fn shrink_scalars(&mut self, bytes: usize) {
        let texts = [
            &mut self.next_action,
            &mut self.toolchain_path,
            &mut self.oracle_override,
            &mut self.commit_sha,
            &mut self.run_url,
        ];
        for text in texts.into_iter().flatten() {
            *text = clip_line(text, bytes.min(1_000));
        }
        self.toolchain = clip_line(&self.toolchain, bytes);
        if let Some(text) = &mut self.failure_excerpt {
            *text = excerpt(text, bytes);
        }
    }

    fn record_omitted(&mut self, items: usize, passed: usize) {
        for (list, length, kept) in [
            ("diagnostics", self.diagnostics.len(), items),
            ("specs", self.specs.len(), passed),
            ("suites", self.suites.len(), items),
            ("warnings", self.warnings.len(), items),
            ("ranges", self.ranges.len(), items),
            ("codeConstants", self.code_constants.len(), items),
            ("strength", self.strength.len(), items),
        ] {
            if length > kept {
                self.omitted.insert(list.to_owned(), length - kept);
            }
        }
    }

    fn shrink_diagnostics(&mut self, bytes: usize, items: usize) {
        self.diagnostics.truncate(items);
        for found in &mut self.diagnostics {
            found.shrink(bytes);
        }
    }

    fn shrink_specs(&mut self, bytes: usize, items: usize, passed: usize) {
        self.specs.sort_by_key(|spec| spec.passed);
        self.specs.truncate(passed);
        for spec in &mut self.specs {
            spec.axioms.truncate(items);
            for text in [&mut spec.module_name, &mut spec.rel_path]
                .into_iter()
                .chain(&mut spec.axioms)
            {
                *text = clip_line(text, bytes);
            }
        }
    }

    /// Keeps the failing suites first and divides the output budget among them.
    fn shrink_suites(&mut self, bytes: usize, items: usize) {
        self.suites.sort_by_key(|suite| suite.passed);
        self.suites.truncate(items);
        let failed = self.suites.iter().filter(|suite| !suite.passed).count();
        for suite in &mut self.suites {
            suite.language = clip_line(&suite.language, bytes.min(200));
            suite.command = clip_line(&suite.command, bytes.min(400));
            suite.detail = excerpt(&suite.detail, bytes / failed.clamp(1, 3));
        }
    }

    fn shrink_ranges_and_constants(&mut self, bytes: usize, items: usize) {
        self.ranges.truncate(items);
        self.code_constants.truncate(items);
        let ranges = self
            .ranges
            .iter_mut()
            .flat_map(|range| [&mut range.spec, &mut range.field]);
        for name in ranges.chain(self.code_constants.iter_mut().map(|code| &mut code.spec)) {
            *name = clip_line(name, bytes);
        }
    }

    fn shrink_not_run_and_warnings(&mut self, bytes: usize, items: usize) {
        for names in [
            &mut self.not_run.specs,
            &mut self.not_run.suites,
            &mut self.warnings,
        ] {
            names.truncate(items);
            for name in names {
                *name = clip_line(name, bytes);
            }
        }
    }

    fn shrink_openspec(&mut self, bytes: usize, items: usize) {
        if let Some(openspec) = &mut self.openspec {
            for names in [
                &mut openspec.capabilities,
                &mut openspec.unverified_capabilities,
                &mut openspec.changes,
                &mut openspec.pending_changes,
            ] {
                names.truncate(items);
                for name in names {
                    *name = clip_line(name, bytes);
                }
            }
        }
    }

    fn shrink_strength(&mut self, bytes: usize, items: usize) {
        self.strength.truncate(items);
        for spec in &mut self.strength {
            spec.shrink(bytes, items);
        }
    }
}

/// The start and end of a log, without the blocks it repeats. The last lines in between that name
/// a counterexample or its seed are kept.
pub(super) fn excerpt(text: &str, max_bytes: usize) -> String {
    const KEPT: usize = 6;
    let text = without_repeats(text);
    let short = clip_log(&text, max_bytes, usize::MAX);
    if short.shown == short.total {
        return short.body;
    }
    let short = clip_log(&text, max_bytes / 4 * 3, usize::MAX);
    let key_lines: Vec<_> = text
        .lines()
        .filter(|line| is_excerpt_key_line(line))
        .collect();
    // The failing input matters most, then the lines after it.
    let input = key_lines
        .iter()
        .rposition(|line| line.contains("counterexample input:"));
    let first = input.unwrap_or(key_lines.len().saturating_sub(KEPT));
    let mut room = (max_bytes / 4).saturating_sub(" omitted, among them]".len());
    let mut kept: Vec<String> = key_lines[first..]
        .iter()
        .map(|line| clean_log_line(line))
        .filter(|line| !short.body.contains(line.as_str()))
        .filter(|line| {
            let left = room.checked_sub(line.len() + 1);
            room = left.unwrap_or(room);
            left.is_some()
        })
        .take(KEPT)
        .collect();
    if kept.is_empty() {
        return short.body;
    }
    kept.push(String::new());
    short.body.replacen(
        " omitted]\n",
        &format!(" omitted, among them]\n{}", kept.join("\n")),
        1,
    )
}

fn is_excerpt_key_line(line: &str) -> bool {
    let start = line.trim_start();
    start.starts_with("expected:")
        || start.starts_with("actual:")
        || start.starts_with("note: evaluate ")
        || line.contains("counterexample input:")
        || line.contains("BLUFFPROOF_PARITY_SEED=")
}

/// Drops a paragraph of a log that already appeared word for word, such as a panic message that
/// a test runner prints again in its summary.
fn without_repeats(text: &str) -> String {
    const SHORT: usize = 40;
    let mut seen = BTreeSet::new();
    let kept: Vec<_> = text
        .split("\n\n")
        .filter(|block| {
            let block = block.trim();
            block.len() < SHORT || seen.insert(block)
        })
        .collect();
    kept.join("\n\n")
}

/// Everything a failed run captured, for the log file.
pub(crate) fn full_log(report: &VerifyReport) -> String {
    let mut out = String::new();
    for source in diagnostic_sources(report, pipeline(report)) {
        let _ = writeln!(out, "{}:\n{}\n", source.title, source.text);
    }
    out
}

/// The input, expected and actual output that a test log names. With `shrunk`, the input a
/// generated parity test recorded, only the values printed for that input count.
pub(crate) fn counterexample(log: &str, shrunk: Option<&Value>) -> Option<Counterexample> {
    let evidence = collect_evidence(log, usize::MAX, usize::MAX);
    let value = |lines: &[(Mark, String)], wanted: Mark| {
        let found: Vec<_> = lines
            .iter()
            .filter(|(mark, _)| *mark == wanted)
            .map(|(mark, content)| evidence_value(*mark, content))
            .collect();
        (!found.is_empty()).then(|| parse_value(&found.join("\n")))
    };
    let input = |lines: &[(Mark, String)]| {
        lines
            .iter()
            .filter(|(mark, _)| *mark == Mark::Witness)
            .find_map(|(_, content)| witness_input(content))
            .map(parse_value)
            .or_else(|| value(lines, Mark::Witness))
    };
    let mut chunks = counterexample_chunks(&evidence.lines);
    if let Some(shrunk) = shrunk {
        chunks.retain(|chunk| input(chunk).as_ref() == Some(shrunk));
    }
    chunks
        .iter()
        .filter_map(|chunk| {
            Some(Counterexample {
                input: input(chunk)?,
                expected: value(chunk, Mark::Expected)?,
                actual: value(chunk, Mark::Actual)?,
                suite: None,
                seed: None,
                steps: None,
            })
        })
        .min_by_key(|found| found.input.to_string().len())
}

/// The value after the label that names a failing input.
fn witness_input(content: &str) -> Option<&str> {
    let lower = content.to_ascii_lowercase();
    ["counterexample input:", "minimal failing input:", "input:"]
        .iter()
        .find_map(|label| Some(lower.find(label)? + label.len()))
        .and_then(|start| content.get(start..))
        .map(str::trim)
        .filter(|value| !value.is_empty())
}

/// Splits the evidence of a log into one group per failure, and keeps those with both outputs.
pub(super) fn counterexample_chunks(lines: &[(Mark, String)]) -> Vec<Vec<(Mark, String)>> {
    let mut chunks: Vec<Vec<(Mark, String)>> = Vec::new();
    let mut current: Vec<(Mark, String)> = Vec::new();
    let mut saw_diff = false;
    for (mark, content) in lines {
        if *mark == Mark::Note {
            continue;
        }
        if *mark == Mark::Witness && saw_diff {
            chunks.push(std::mem::take(&mut current));
            saw_diff = false;
        }
        saw_diff |= matches!(mark, Mark::Expected | Mark::Actual);
        current.push((*mark, content.clone()));
    }
    if !current.is_empty() {
        chunks.push(current);
    }
    chunks.retain(|chunk| {
        let has = |wanted: Mark| chunk.iter().any(|(mark, _)| *mark == wanted);
        has(Mark::Expected) && has(Mark::Actual)
    });
    chunks
}

pub(super) fn evidence_value(mark: Mark, content: &str) -> &str {
    if mark == Mark::Witness
        && let Some(index) = content.to_ascii_lowercase().find("counterexample input:")
    {
        return content[index + "counterexample input:".len()..].trim_start();
    }
    let labels: &[&str] = match mark {
        Mark::Witness => &["counterexample", "input", "minimal failing input"],
        Mark::Expected => &["expected", "left", "want", "oracle"],
        Mark::Actual => &["actual", "received", "right", "got", "implementation"],
        Mark::Note => &[],
    };
    strip_labeled_prefix(content, labels).unwrap_or(content)
}

fn strip_labeled_prefix<'a>(content: &'a str, labels: &[&str]) -> Option<&'a str> {
    let (prefix, value) = content.split_once(':')?;
    labels
        .iter()
        .any(|label| prefix.eq_ignore_ascii_case(label))
        .then(|| value.trim_start())
}

pub(super) struct DiagnosticSource<'a> {
    pub(super) title: String,
    pub(super) text: &'a str,
    /// Whether the log compares outputs for an input. Only a suite and the scenario replay do.
    /// In a proof failure the same words come from a tactic, such as the constraints that
    /// `omega` calls a possible counterexample.
    pub(super) compares: bool,
}

impl DiagnosticSource<'_> {
    pub(super) fn evidence(&self) -> Evidence {
        let mut evidence = extract_evidence(self.text);
        if !self.compares {
            evidence.counterexample = false;
            for (mark, _) in &mut evidence.lines {
                *mark = Mark::Note;
            }
        }
        evidence
    }
}

/// Collects the failure excerpt and the output of each failed suite.
///
/// `run_verify` builds the excerpt of a suite failure by joining the suite outputs, so
/// an excerpt that starts with the first failed suite's header is skipped in favor of
/// one block per suite.
pub(super) fn diagnostic_sources(
    report: &VerifyReport,
    stages: [Stage; 5],
) -> Vec<DiagnosticSource<'_>> {
    let suites: Vec<_> = failed_suites(report)
        .into_iter()
        .filter(|suite| !suite.detail.trim().is_empty())
        .collect();
    let mut sources = Vec::new();
    if let Some(excerpt_text) = failure_excerpt(report) {
        let joined_from_suites = failed_suites(report)
            .first()
            .is_some_and(|suite| excerpt_text.starts_with(&suite_failure_header(suite)));
        if !joined_from_suites {
            let title = if report.bdd_scenarios == Some(GateStatus::Failed) {
                String::from("Corpus")
            } else {
                stage_names(stages, Stage::broke)
                    .first()
                    .map_or_else(|| String::from("bluffproof"), |name| (*name).to_owned())
            };
            sources.push(DiagnosticSource {
                title,
                text: excerpt_text,
                compares: report.bdd_scenarios == Some(GateStatus::Failed)
                    || report.oracle_parity == GateStatus::Failed,
            });
        }
    }
    for suite in suites {
        sources.push(DiagnosticSource {
            title: format!("{} suite", clip_inline(&suite.language, 40)),
            text: suite.detail.trim(),
            compares: true,
        });
    }
    sources
}

pub(super) fn pretty_json(text: &str, max_bytes: usize) -> Option<String> {
    let value = parse_json_container(text)?;
    let pretty = serde_json::to_string_pretty(&value).ok()?;
    (pretty.len() <= max_bytes).then_some(pretty)
}

fn parse_json_container(text: &str) -> Option<Value> {
    let trimmed = text.trim();
    if trimmed.len() > JSON_PARSE_LIMIT || !(trimmed.starts_with('{') || trimmed.starts_with('[')) {
        return None;
    }
    serde_json::from_str(trimmed).ok()
}

pub(super) fn fenced(language: &str, content: &str) -> String {
    let mut longest = 0_usize;
    let mut run = 0_usize;
    for c in content.chars() {
        run = if c == '`' { run + 1 } else { 0 };
        longest = longest.max(run);
    }
    let fence = "`".repeat(longest.max(2) + 1);
    format!("{fence}{language}\n{content}\n{fence}\n")
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Mark {
    Expected,
    Actual,
    Witness,
    Note,
}

impl Mark {
    const fn prefix(self) -> char {
        match self {
            Self::Expected => '-',
            Self::Actual => '+',
            Self::Witness | Self::Note => '!',
        }
    }
}

#[derive(Debug, Default)]
pub(super) struct Evidence {
    pub(super) lines: Vec<(Mark, String)>,
    pub(super) counterexample: bool,
    pub(super) truncated: bool,
    max_lines: usize,
    line_bytes: usize,
}

impl Evidence {
    pub(super) fn diff(&self) -> String {
        self.lines
            .iter()
            .map(|(mark, content)| format!("{} {content}", mark.prefix()))
            .collect::<Vec<_>>()
            .join("\n")
    }

    fn push(&mut self, mark: Mark, content: &str) {
        let line = (mark, clip_line(content, self.line_bytes));
        if self.lines.last() == Some(&line) {
            return;
        }
        if self.lines.len() >= self.max_lines {
            self.truncated = true;
            return;
        }
        self.counterexample |= mark != Mark::Note;
        self.lines.push(line);
    }
}

pub(super) fn extract_evidence(log: &str) -> Evidence {
    collect_evidence(log, MAX_EVIDENCE_LINES, EVIDENCE_LINE_BYTES)
}

fn collect_evidence(log: &str, max_lines: usize, line_bytes: usize) -> Evidence {
    let mut evidence = Evidence {
        max_lines,
        line_bytes,
        ..Evidence::default()
    };
    if let Some(pairs) = parse_json_container(log).as_ref().and_then(json_pairs) {
        for (mark, line) in pairs {
            evidence.push(mark, &line);
        }
        return evidence;
    }
    let mut in_diff = false;
    let mut follow = Follow::None;
    for raw in log.lines() {
        if evidence.truncated {
            break;
        }
        process_evidence_line(&mut evidence, raw, &mut in_diff, &mut follow);
    }
    evidence
}

fn process_evidence_line(
    evidence: &mut Evidence,
    raw: &str,
    in_diff: &mut bool,
    follow: &mut Follow,
) {
    let line = strip_ansi(raw);
    let trimmed = line.trim();
    if trimmed.is_empty() {
        *follow = Follow::None;
        return;
    }
    if is_diff_legend(trimmed) {
        *in_diff = true;
        return;
    }
    if let Some(pairs) = json_line_pairs(trimmed) {
        for (mark, content) in pairs {
            evidence.push(mark, &content);
        }
        *follow = Follow::None;
    } else if let Some((mark, content)) = classify(trimmed, *in_diff) {
        evidence.push(mark, content);
        *follow = Follow::after(mark, trimmed);
    } else if follow.accepts(&line) {
        evidence.push(follow.mark(), line.trim_end());
        *follow = follow.next();
    } else {
        *follow = Follow::None;
    }
}

#[derive(Debug, Clone, Copy)]
enum Follow {
    None,
    Witness(usize),
    LeanGoal(usize),
}

impl Follow {
    fn after(mark: Mark, trimmed: &str) -> Self {
        match mark {
            Mark::Witness => Self::Witness(FOLLOW_LINES),
            Mark::Note if trimmed.contains(".lean:") => Self::LeanGoal(FOLLOW_LINES),
            _ => Self::None,
        }
    }

    fn accepts(self, line: &str) -> bool {
        match self {
            Self::None | Self::Witness(0) | Self::LeanGoal(0) => false,
            Self::Witness(_) => line.starts_with([' ', '\t']),
            Self::LeanGoal(_) => true,
        }
    }

    const fn mark(self) -> Mark {
        match self {
            Self::LeanGoal(_) => Mark::Note,
            Self::None | Self::Witness(_) => Mark::Witness,
        }
    }

    const fn next(self) -> Self {
        match self {
            Self::None => Self::None,
            Self::Witness(left) => Self::Witness(left.saturating_sub(1)),
            Self::LeanGoal(left) => Self::LeanGoal(left.saturating_sub(1)),
        }
    }
}

/// A diff legend or hunk header. Only after one do bare `-` and `+` lines count as
/// evidence, so list bullets in build output are not mistaken for a diff.
fn is_diff_legend(trimmed: &str) -> bool {
    let lower = trimmed.to_ascii_lowercase();
    lower.starts_with("- expected") || lower.starts_with("+ received") || trimmed.starts_with("@@ ")
}

fn classify(trimmed: &str, in_diff: bool) -> Option<(Mark, &str)> {
    if in_diff && let Some(found) = classify_diff_line(trimmed) {
        return Some(found);
    }
    classify_labeled_line(trimmed).or_else(|| classify_witness_or_note(trimmed))
}

fn classify_diff_line(trimmed: &str) -> Option<(Mark, &str)> {
    [("- ", Mark::Expected), ("+ ", Mark::Actual)]
        .into_iter()
        .find_map(|(sign, mark)| {
            trimmed
                .strip_prefix(sign)
                .filter(|rest| !rest.trim().is_empty())
                .map(|rest| (mark, rest))
        })
}

fn classify_labeled_line(trimmed: &str) -> Option<(Mark, &str)> {
    let stripped = trimmed.strip_prefix("E ").map_or(trimmed, str::trim_start);
    let stripped_lower = stripped.to_ascii_lowercase();
    let labeled = |prefix: &&str| {
        stripped_lower
            .strip_prefix(*prefix)
            .is_some_and(|rest| prefix.ends_with(':') || rest.trim_start().starts_with(':'))
    };
    if EXPECTED_PREFIXES.iter().any(labeled) {
        Some((Mark::Expected, stripped))
    } else if ACTUAL_PREFIXES.iter().any(labeled) {
        Some((Mark::Actual, stripped))
    } else {
        None
    }
}

fn classify_witness_or_note(trimmed: &str) -> Option<(Mark, &str)> {
    let lower = trimmed.to_ascii_lowercase();
    if WITNESS_KEYWORDS.iter().any(|keyword| {
        lower.match_indices(keyword).any(|(index, _)| {
            lower[..index]
                .chars()
                .next_back()
                .is_none_or(|ch| !ch.is_ascii_alphanumeric())
        })
    }) {
        Some((Mark::Witness, trimmed))
    } else if trimmed.contains("FAIL") || NOTE_KEYWORDS.iter().any(|k| lower.contains(k)) {
        Some((Mark::Note, trimmed))
    } else {
        None
    }
}

fn json_line_pairs(trimmed: &str) -> Option<Vec<(Mark, String)>> {
    if !(trimmed.starts_with('{') && trimmed.ends_with('}')) {
        return None;
    }
    json_pairs(&serde_json::from_str(trimmed).ok()?)
}

fn json_pairs(value: &Value) -> Option<Vec<(Mark, String)>> {
    let object = value.as_object()?;
    let find = |keys: &[&'static str]| {
        keys.iter()
            .find_map(|key| object.get(*key).map(|found| (*key, found)))
    };
    let (expected_key, expected) = find(&JSON_EXPECTED_KEYS)?;
    let (actual_key, actual) = find(&JSON_ACTUAL_KEYS)?;
    let mut lines = Vec::new();
    for key in JSON_WITNESS_KEYS {
        if let Some(found) = object.get(key) {
            lines.push((Mark::Witness, format!("{key}: {found}")));
        }
    }
    lines.push((Mark::Expected, format!("{expected_key}: {expected}")));
    lines.push((Mark::Actual, format!("{actual_key}: {actual}")));
    Some(lines)
}

pub(crate) fn is_shell_safe(name: &str) -> bool {
    !name.is_empty()
        && name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '-'))
        && !name.starts_with('-')
}

pub(super) fn format_duration(ms: u64) -> String {
    if ms < 1_000 {
        format!("{ms}ms")
    } else if ms < 60_000 {
        let tenths = ms / 100;
        format!("{}.{}s", tenths / 10, tenths % 10)
    } else if ms < 3_600_000 {
        let seconds = ms / 1_000;
        format!("{}m {:02}s", seconds / 60, seconds % 60)
    } else {
        let minutes = ms / 60_000;
        format!("{}h {:02}m", minutes / 60, minutes % 60)
    }
}

pub(crate) fn group_digits(value: usize) -> String {
    let digits = value.to_string();
    let mut out = String::with_capacity(digits.len() + digits.len() / 3);
    for (index, digit) in digits.chars().enumerate() {
        if index > 0 && (digits.len() - index).is_multiple_of(3) {
            out.push(',');
        }
        out.push(digit);
    }
    out
}

pub(super) fn count(value: usize, noun: &str) -> String {
    let plural = if value == 1 { "" } else { "s" };
    format!("{} {noun}{plural}", group_digits(value))
}

pub(super) fn join_words(names: &[&str]) -> String {
    match names {
        [] => String::new(),
        [only] => (*only).to_owned(),
        [rest @ .., last] => format!("{} and {last}", rest.join(", ")),
    }
}

pub(super) fn list_capped(items: impl Iterator<Item = String>, total: usize) -> String {
    let mut out = items.take(MAX_LISTED_NAMES).collect::<Vec<_>>().join(", ");
    if total > MAX_LISTED_NAMES {
        let _ = write!(out, " and {} more", group_digits(total - MAX_LISTED_NAMES));
    }
    out
}

pub(super) fn truncate_bytes_utf8(text: &str, max_bytes: usize) -> &str {
    if text.len() <= max_bytes {
        return text;
    }
    let mut end = max_bytes;
    while !text.is_char_boundary(end) {
        end -= 1;
    }
    &text[..end]
}

pub(crate) fn strip_ansi(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        if c == '\u{1b}' {
            skip_escape_sequence(&mut chars);
        } else if c == '\n' || c == '\t' || !c.is_control() {
            out.push(c);
        }
    }
    out
}

fn skip_escape_sequence(chars: &mut std::str::Chars<'_>) {
    match chars.next() {
        Some('[') => skip_csi(chars),
        Some(']') => skip_osc(chars),
        _ => {}
    }
}

fn skip_csi(chars: &mut std::str::Chars<'_>) {
    for follower in chars.by_ref() {
        if ('@'..='~').contains(&follower) {
            break;
        }
    }
}

fn skip_osc(chars: &mut std::str::Chars<'_>) {
    for follower in chars.by_ref() {
        if follower == '\u{7}' || follower == '\u{1b}' {
            break;
        }
    }
}

pub(super) fn clip_inline(text: &str, max_bytes: usize) -> String {
    let cleaned = strip_ansi(text).replace(['\n', '\t'], " ");
    clip_line(cleaned.trim(), max_bytes)
}

pub(crate) fn clip_line(line: &str, max_bytes: usize) -> String {
    if line.len() <= max_bytes {
        return line.to_owned();
    }
    let mut cut = truncate_bytes_utf8(line, max_bytes.saturating_sub(3))
        .trim_end()
        .to_owned();
    cut.push_str("...");
    cut
}

pub(super) fn escape_text(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        if let Some(escaped) = escaped_html_entity(c) {
            out.push_str(escaped);
        } else if matches!(
            c,
            '|' | '`' | '*' | '_' | '[' | ']' | '~' | '\\' | '#' | '@'
        ) {
            let _ = write!(out, "&#{};", u32::from(c));
        } else {
            out.push(c);
        }
    }
    out
}

const fn escaped_html_entity(c: char) -> Option<&'static str> {
    match c {
        '&' => Some("&amp;"),
        '<' => Some("&lt;"),
        '>' => Some("&gt;"),
        '"' => Some("&quot;"),
        _ => None,
    }
}

pub(super) fn plain(value: &str, max_bytes: usize) -> String {
    escape_text(&clip_inline(value, max_bytes))
}

pub(super) fn code(value: &str, max_bytes: usize) -> String {
    let clipped = clip_inline(value, max_bytes);
    if clipped.is_empty() {
        return String::from("unnamed");
    }
    if clipped
        .chars()
        .any(|c| matches!(c, '`' | '|' | '<' | '>' | '&' | '\\'))
    {
        format!("<code>{}</code>", escape_text(&clipped))
    } else {
        format!("`{clipped}`")
    }
}

pub(super) struct LogExcerpt {
    pub(super) body: String,
    pub(super) shown: usize,
    pub(super) total: usize,
}

pub(super) fn clip_log(log: &str, max_bytes: usize, max_lines: usize) -> LogExcerpt {
    let lines: Vec<&str> = log.trim_matches('\n').lines().collect();
    let total = lines.len();
    if total <= max_lines {
        let body = lines
            .iter()
            .map(|line| clean_log_line(line))
            .collect::<Vec<_>>()
            .join("\n");
        if body.len() <= max_bytes {
            return LogExcerpt {
                body,
                shown: total,
                total,
            };
        }
    }

    let (head, head_bytes) = take_within(lines.iter(), max_lines / 4, max_bytes / 4);
    let (mut tail, _) = take_within(
        lines[head.len()..].iter().rev(),
        max_lines.saturating_sub(head.len()),
        max_bytes.saturating_sub(head_bytes + OMISSION_LINE_BYTES),
    );
    tail.reverse();

    let shown = head.len() + tail.len();
    let mut parts = head;
    parts.push(format!("[{} omitted]", count(total - shown, "line")));
    parts.extend(tail);
    LogExcerpt {
        body: parts.join("\n"),
        shown,
        total,
    }
}

fn clean_log_line(line: &str) -> String {
    clip_line(strip_ansi(line).trim_end(), LOG_LINE_BYTES)
}

fn take_within<'a>(
    lines: impl Iterator<Item = &'a &'a str>,
    max_lines: usize,
    max_bytes: usize,
) -> (Vec<String>, usize) {
    let mut taken = Vec::new();
    let mut used = 0_usize;
    for line in lines.take(max_lines) {
        let cleaned = clean_log_line(line);
        if used + cleaned.len() + 1 > max_bytes {
            break;
        }
        used += cleaned.len() + 1;
        taken.push(cleaned);
    }
    (taken, used)
}
