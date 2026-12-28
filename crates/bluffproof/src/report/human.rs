//! Terminal (human-readable) renderer for `bluffproof verify`.

use std::fmt::Write as _;

use serde_json::Value;

use crate::diagnostics::{Counterexample, MAX_OUTPUT};
use crate::strength;

use super::format::{
    DiagnosticSource, Mark, clip_inline, clip_line, code_summary, counterexample_chunks,
    diagnostic_sources, evidence_value, excerpt, format_duration, range_lines, truncate_bytes_utf8,
};
use super::{
    Decision, PROOF_ONLY_SUCCESS, ProofCacheReport, Stage, SuiteReportEntry, TOOLCHAIN_IN_PROJECT,
    VerifyReport, failed_stage, pipeline,
};

#[must_use]
pub(crate) fn render_human(report: &VerifyReport) -> String {
    let mut out = String::new();
    let status = if report.passed { "PASSED" } else { "FAILED" };
    let _ = writeln!(
        out,
        "bluffproof verify {status}: {}/{} specs, {} theorems, {} examples ({})",
        report.specs_passed,
        report.specs_total,
        report.theorems_verified,
        report.examples_verified,
        report.toolchain
    );

    let stages = pipeline(report);
    render_human_stages(&mut out, report, stages);
    render_human_settings(&mut out, report);
    for suite in &report.suites {
        render_human_suite(&mut out, suite);
    }
    for line in strength::lines(&report.strength) {
        let _ = writeln!(out, "  {line}");
    }
    if let Some(ms) = report.total_duration_ms {
        let _ = writeln!(out, "  Duration: {}", format_duration(ms));
    }
    render_human_verdict(&mut out, report);
    if !report.passed {
        render_human_failure(&mut out, report, stages);
        if out.len() >= MAX_OUTPUT {
            out = truncate_bytes_utf8(&out, MAX_OUTPUT - 2).to_owned();
            out.push('\n');
        }
    }
    out
}

/// The failed stage, and how the proofs, the corpus and parity went.
fn render_human_stages(out: &mut String, report: &VerifyReport, stages: [Stage; 5]) {
    if let Some(stage) = failed_stage(report, stages) {
        let _ = writeln!(out, "Failed stage: {stage}");
    }
    let stage_label = |stage: Stage| match stage {
        Stage::Passed => "passed",
        Stage::Failed | Stage::Halted => "failed",
        Stage::NotRun => "skipped",
    };
    let proofs = match &stages[..4] {
        proof_stages if proof_stages.iter().any(|stage| stage.broke()) => Stage::Failed,
        proof_stages if proof_stages.iter().all(|stage| *stage == Stage::Passed) => Stage::Passed,
        _ => Stage::NotRun,
    };
    let corpus = Stage::from_gate(report.bdd_scenarios.unwrap_or(report.lake_build));
    let _ = writeln!(
        out,
        "  Proofs: {} | Corpus: {} | Parity: {}",
        stage_label(proofs),
        stage_label(corpus),
        stage_label(stages[4])
    );
}

/// What the run was made with and what it left out.
fn render_human_settings(out: &mut String, report: &VerifyReport) {
    render_human_toolchain_and_warnings(out, report);
    render_human_scope_notes(out, report);
}

fn render_human_toolchain_and_warnings(out: &mut String, report: &VerifyReport) {
    if let Some(path) = &report.toolchain_path {
        let _ = writeln!(out, "  Lean toolchain: {}", clip_line(path, 300));
    }
    if report.toolchain_in_project == Some(true) {
        let _ = writeln!(out, "  Warning: {TOOLCHAIN_IN_PROJECT}");
    }
    if let Some(note) = &report.oracle_override {
        let _ = writeln!(out, "  Parity oracle override: {note}");
    }
    for warning in &report.warnings {
        let _ = writeln!(out, "  Warning: {}", clip_line(warning, 1_000));
    }
}

fn render_human_scope_notes(out: &mut String, report: &VerifyReport) {
    if let Some(cache) = report
        .proof_cache
        .as_ref()
        .and_then(ProofCacheReport::summary)
    {
        let _ = writeln!(out, "  Proof cache: {cache}");
    }
    if let Some(openspec) = &report.openspec {
        let _ = writeln!(out, "  OpenSpec: {}", openspec.summary("in this run"));
    }
    for line in range_lines(&report.ranges) {
        let _ = writeln!(out, "  Range: {line}");
    }
    if let Some(constants) = code_summary(&report.code_constants) {
        let _ = writeln!(out, "  Constants from the code: {constants}");
    }
    if let Some(left_out) = report.not_run.summary() {
        let _ = writeln!(out, "  Not run: {left_out}");
    }
}

fn render_human_suite(out: &mut String, suite: &SuiteReportEntry) {
    let icon = if suite.passed { "ok" } else { "FAIL" };
    let mut duration = format_duration(suite.duration_ms);
    if let Some(note) = suite_comparison_note(suite) {
        duration.push_str(&note);
    }
    let _ = writeln!(
        out,
        "  [{icon}] {} ({duration}): {}",
        clip_line(&suite.language, 80),
        clip_line(&suite.command, 200)
    );
}

fn suite_comparison_note(suite: &SuiteReportEntry) -> Option<String> {
    if !suite.passed {
        return None;
    }
    if let Some(count) = suite.suite_reported_comparisons {
        let whose = match suite.comparison_mode {
            Some("runner") => "",
            _ => "suite-reported ",
        };
        return Some(format!(", {count} {whose}comparisons matched oracle"));
    }
    suite
        .oracle_replies
        .map(|count| format!(", {count} oracle replies, suite-asserted"))
}

/// Says when a passing or unchecked run shows less than it seems to.
fn render_human_verdict(out: &mut String, report: &VerifyReport) {
    if report.passed && report.proof_only {
        let _ = writeln!(out, "{PROOF_ONLY_SUCCESS}");
    } else if report.decision == Decision::NotChecked
        && let Some(reason) = report.not_checked()
    {
        let _ = writeln!(out, "Not checked: {reason}.");
    }
}

/// The input and both outputs, or the steps of a sequence of commands.
fn values(found: &Counterexample, shown: impl Fn(&Value) -> String) -> String {
    if let Some(steps) = &found.steps {
        return steps.clone();
    }
    let mut out = String::new();
    for (label, value) in [
        ("Input", &found.input),
        ("Expected", &found.expected),
        ("Actual", &found.actual),
    ] {
        let _ = write!(out, "\n  {label}: {}", shown(value));
    }
    out
}

fn render_human_failure(out: &mut String, report: &VerifyReport, stages: [Stage; 5]) {
    const DETAILS: usize = 7_000;
    const VALUE: usize = 700;

    let found = report
        .diagnostics
        .iter()
        .find_map(|diagnostic| diagnostic.counterexample.as_ref());
    if let Some(found) = found {
        render_human_counterexample(out, found, VALUE);
    }
    render_human_diagnostics(out, report, VALUE);
    render_human_next_actions(out, report, VALUE);

    let sources = diagnostic_sources(report, stages);
    let budget = DETAILS / sources.len().clamp(1, 3);
    for source in sources.iter().take(3) {
        render_human_source_details(out, source, found.is_none(), budget);
    }
}

fn render_human_counterexample(out: &mut String, found: &Counterexample, value_limit: usize) {
    let shown = |value: &Value| {
        let text = value
            .as_str()
            .map_or_else(|| value.to_string(), str::to_owned);
        clip_line(&text, value_limit)
    };
    let origin = found.suite.as_ref().map_or_else(
        || String::from("Corpus"),
        |suite| format!("{} suite", clip_inline(suite, 40)),
    );
    let _ = writeln!(out, "\nCounterexample ({origin}){}", values(found, shown));
}

fn render_human_diagnostics(out: &mut String, report: &VerifyReport, value_limit: usize) {
    const LISTED: usize = 6;
    if !report.diagnostics.is_empty() {
        out.push('\n');
    }
    for diagnostic in report.diagnostics.iter().take(LISTED) {
        let mut diagnostic = diagnostic.clone();
        diagnostic.shrink(value_limit);
        let _ = writeln!(out, "{}", diagnostic.human());
    }
    if report.diagnostics.len() > LISTED {
        let _ = writeln!(out, "and {} more", report.diagnostics.len() - LISTED);
    }
}

fn render_human_next_actions(out: &mut String, report: &VerifyReport, value_limit: usize) {
    if let Some(next) = &report.next_action {
        let _ = writeln!(out, "\nNext: {}", clip_line(next, value_limit));
    }
    if let Some(path) = &report.log_path {
        let _ = writeln!(out, "Full log: {path}");
    }
}

fn render_human_source_details(
    out: &mut String,
    source: &DiagnosticSource<'_>,
    include_evidence: bool,
    budget: usize,
) {
    let evidence = source.evidence();
    if include_evidence && evidence.counterexample {
        let _ = writeln!(out, "\nCounterexample ({})", source.title);
        for (mark, content) in select_human_counterexample(&evidence.lines) {
            let label = match mark {
                Mark::Witness => "Input",
                Mark::Expected => "Expected",
                Mark::Actual => "Actual",
                Mark::Note => continue,
            };
            let _ = writeln!(out, "  {label}: {}", evidence_value(mark, &content));
        }
    }
    let _ = writeln!(
        out,
        "\n{} details:\n{}",
        source.title,
        excerpt(source.text, budget)
    );
}

fn select_human_counterexample(lines: &[(Mark, String)]) -> Vec<(Mark, String)> {
    let chosen = counterexample_chunks(lines)
        .into_iter()
        .min_by_key(|chunk| {
            let no_witness = usize::from(!chunk.iter().any(|(mark, _)| *mark == Mark::Witness));
            (no_witness, chunk.len())
        })
        .unwrap_or_else(|| {
            lines
                .iter()
                .filter(|(mark, _)| *mark != Mark::Note)
                .cloned()
                .collect()
        });

    let mut deduped: Vec<(Mark, String)> = Vec::with_capacity(chosen.len());
    for item in chosen {
        let value = evidence_value(item.0, &item.1);
        if deduped
            .last()
            .is_some_and(|(mark, prev)| *mark == item.0 && evidence_value(*mark, prev) == value)
        {
            continue;
        }
        deduped.push(item);
    }
    deduped
}
