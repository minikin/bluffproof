//! GitHub Actions output and PR-comment / step-summary Markdown renderers.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;

use crate::strength;

use super::format::{
    DiagnosticSource, Evidence, MAX_LISTED_NAMES, clip_inline, clip_line, clip_log, code,
    code_summary, count, diagnostic_sources, escape_text, fenced, format_duration, join_words,
    list_capped, plain, pretty_json, range_lines, truncate_bytes_utf8,
};
use super::{
    Decision, GateStatus, MAX_COMMENT_CHARS, PROOF_ONLY_SUCCESS, ProofCacheReport, STAGE_NAMES,
    SpecReportEntry, Stage, TOOLCHAIN_IN_PROJECT, VerifyReport, axiom_free_count, failed_specs,
    failed_stage, failed_suites, failure_excerpt, group_digits, is_shell_safe, pipeline,
    stage_names,
};

#[cfg(test)]
use super::DEFAULT_MARKER;

const GENERAL_DOMAIN: &str = "General";
const BAR_CELLS: usize = 12;
const MAX_LISTED_SUITES: usize = 6;
const MAX_LISTED_AXIOMS: usize = 4;
const MAX_FAILING_ROWS: usize = 20;
const FAILING_BUDGET: usize = 10_000;
const DIAGNOSTICS_BUDGET: usize = 18_000;
const MAX_DIAGNOSTIC_BLOCKS: usize = 3;
const LOG_BYTES: usize = 6_000;
const LOG_LINES: usize = 80;
const MIN_LOG_BYTES: usize = 256;

/// Keyword vocabulary that maps a spec module's leaf name to a domain label.
///
/// Rules are tried in order and the first match wins. A module with its own namespace
/// segment (`Specs.<Domain>.<Name>`) skips this table, and a leaf that matches nothing
/// lands in `General`.
const DOMAIN_VOCABULARY: &[(&str, &[&str])] = &[
    (
        "Security",
        &["rbac", "policy", "totp", "auth", "acl", "hmac"],
    ),
    (
        "Rate limiting",
        &[
            "bucket", "gcra", "rate", "limiter", "throttle", "quota", "window",
        ],
    ),
    (
        "Resilience",
        &[
            "circuit", "breaker", "backoff", "aimd", "retry", "timeout", "bulkhead", "jitter",
        ],
    ),
    (
        "Coordination",
        &[
            "raft", "paxos", "commit", "quorum", "election", "vote", "lease", "lock", "leader",
            "fencing", "saga",
        ],
    ),
    (
        "Logical clocks",
        &["lamport", "clock", "hlc", "causal", "timestamp"],
    ),
    (
        "CRDTs",
        &[
            "crdt",
            "gcounter",
            "pncounter",
            "gset",
            "orset",
            "twophaseset",
            "lww",
            "register",
        ],
    ),
    (
        "Encoding",
        &[
            "leb128", "varint", "zigzag", "utf8", "utf16", "base64", "base32", "base58", "hex",
            "codec", "encoding", "crc", "crc32", "checksum",
        ],
    ),
    (
        "Data formats",
        &[
            "json", "semver", "toml", "yaml", "csv", "uri", "url", "glob", "pointer", "patch",
        ],
    ),
    (
        "Networking",
        &[
            "ipv4", "ipv6", "ip", "cidr", "subnet", "tcp", "udp", "dns", "http", "mac",
        ],
    ),
    (
        "Identifiers",
        &["snowflake", "uuid", "ulid", "ksuid", "nanoid", "id"],
    ),
    (
        "Ledgers and money",
        &[
            "ledger", "money", "currency", "decimal", "balance", "account", "invoice",
        ],
    ),
    (
        "Data structures",
        &[
            "heap", "queue", "deque", "stack", "tree", "trie", "ring", "buffer", "bloom", "lru",
            "lfu", "cache", "bitset", "interval", "hash", "list", "map", "set",
        ],
    ),
    (
        "Scheduling",
        &[
            "scheduler",
            "schedule",
            "priority",
            "deadline",
            "timer",
            "cron",
            "wrr",
        ],
    ),
    ("State machines", &["fsm", "machine", "state", "workflow"]),
];

pub(crate) fn render_github_output(
    report: &VerifyReport,
    code: i32,
    path: Option<&Path>,
) -> String {
    let path = path.map_or_else(String::new, |path| path.to_string_lossy().into_owned());
    let mut out = String::new();
    for (name, value) in [
        (
            "status",
            if code == 0 { "passed" } else { "failed" }.to_owned(),
        ),
        ("exit-code", code.to_string()),
        (
            "failed-stage",
            failed_stage(report, pipeline(report))
                .unwrap_or_default()
                .into(),
        ),
        ("specs", report.specs_passed.to_string()),
        ("theorems", report.theorems_verified.to_string()),
        ("axiom-free", axiom_free_count(&report.specs).to_string()),
        ("oracle-suites", report.suites.len().to_string()),
        ("failed-suites", failed_suites(report).len().to_string()),
        ("decision", report.decision.as_str().to_owned()),
        ("comparisons", report.comparisons.to_string()),
        ("report-path", path),
    ] {
        append_github_output_var(&mut out, name, &value);
    }
    out
}

fn append_github_output_var(out: &mut String, name: &str, value: &str) {
    if value.contains(['\r', '\n']) {
        let mut delimiter = String::from("BLUFFPROOF_OUTPUT");
        while value.split(['\r', '\n']).any(|line| line == delimiter) {
            delimiter.push('_');
        }
        let _ = writeln!(out, "{name}<<{delimiter}\n{value}\n{delimiter}");
    } else {
        let _ = writeln!(out, "{name}={value}");
    }
}

#[cfg(test)]
#[must_use]
pub(super) fn render_markdown(report: &VerifyReport) -> String {
    render_pr_comment(report, DEFAULT_MARKER)
}

#[must_use]
pub(crate) fn render_pr_comment(report: &VerifyReport, marker: &str) -> String {
    let clean_marker = marker.trim();
    let stages = pipeline(report);
    let footer = render_footer(report);

    let mut out = format!("{clean_marker}\n");
    out.push_str(&render_heading(report, stages));

    let Some(budget) = MAX_COMMENT_CHARS.checked_sub(out.len() + footer.len() + 1) else {
        return render_minimal(report, clean_marker);
    };
    let body = if report.passed {
        render_pass_body(report, stages, budget)
    } else {
        render_failure_body(report, stages, budget)
    };
    out.push_str(&body);
    out.push('\n');
    out.push_str(&footer);

    if out.len() > MAX_COMMENT_CHARS {
        return render_minimal(report, clean_marker);
    }
    out
}

fn render_minimal(report: &VerifyReport, marker: &str) -> String {
    let status = if report.passed {
        "### ✅ Bluffproof verified\n"
    } else {
        "### ❌ Bluffproof verification failed\n"
    };
    let mut out = truncate_bytes_utf8(marker, MAX_COMMENT_CHARS - 1).to_owned();
    out.push('\n');
    if out.len() + status.len() <= MAX_COMMENT_CHARS {
        out.push_str(status);
    }
    out
}

fn render_heading(report: &VerifyReport, stages: [Stage; 5]) -> String {
    if report.passed {
        if report.specs_total == 0 {
            return String::from("### ✅ Bluffproof verified\n");
        }
        return format!(
            "### ✅ Bluffproof verified · {} of {} specs\n",
            group_digits(report.specs_passed),
            group_digits(report.specs_total)
        );
    }
    let mut broken = stage_names(stages, Stage::broke);
    broken.extend(report.preflight_failure);
    if report.bdd_scenarios == Some(GateStatus::Failed) {
        broken.push("Corpus");
    }
    if broken.is_empty() {
        String::from("### ❌ Bluffproof verification failed\n")
    } else {
        format!(
            "### ❌ Bluffproof verification failed · {}\n",
            broken.join(", ")
        )
    }
}

fn render_strip(report: &VerifyReport, stages: [Stage; 5]) -> String {
    let mut chips: Vec<String> = STAGE_NAMES
        .iter()
        .zip(stages)
        .map(|(name, stage)| match stage {
            Stage::Passed => format!("<kbd>✓ {name}</kbd>"),
            Stage::Failed | Stage::Halted => format!("<kbd><b>✗ {name}</b></kbd>"),
            Stage::NotRun => format!("<kbd>○ {name}</kbd>"),
        })
        .collect();
    match report.bdd_scenarios {
        Some(GateStatus::Passed) => chips.insert(4, "<kbd>✓ Corpus</kbd>".into()),
        Some(GateStatus::Failed) => chips.insert(4, "<kbd><b>✗ Corpus</b></kbd>".into()),
        _ => {}
    }
    let mut line = chips.join(" → ");
    if report.passed && stages.iter().all(|stage| *stage == Stage::Passed) {
        line.push_str(" ∎");
    }
    line.push('\n');
    line
}

struct Body {
    text: String,
    remaining: usize,
}

impl Body {
    const fn new(budget: usize) -> Self {
        Self {
            text: String::new(),
            remaining: budget,
        }
    }

    fn push(&mut self, section: &str) {
        let needed = section.len() + 1;
        if section.is_empty() || needed > self.remaining {
            return;
        }
        self.text.push('\n');
        self.text.push_str(section);
        self.remaining -= needed;
    }
}

pub(super) fn render_pass_body(report: &VerifyReport, stages: [Stage; 5], budget: usize) -> String {
    let mut body = Body::new(budget);
    body.push(&render_strip(report, stages));
    render_pass_warnings(report, &mut body);
    render_pass_notes(report, &mut body);
    body.push(&render_scorecard(report));
    body.push(&render_strength(report));
    let matrix = render_matrix(report, body.remaining.saturating_sub(1));
    body.push(&matrix);
    body.text
}

fn render_pass_warnings(report: &VerifyReport, body: &mut Body) {
    if report.proof_only {
        body.push(&format!("{PROOF_ONLY_SUCCESS}\n"));
    } else if !report.suites.is_empty() && report.decision == Decision::NotChecked {
        let reason = report.not_checked().unwrap_or_default();
        body.push(&format!(
            "> [!WARNING]\n> Not checked: {}.\n",
            escape_text(&reason)
        ));
    } else if report.suites.is_empty() {
        body.push(
            "> [!WARNING]\n> No differential suite ran. The formal specification proofs hold, but no implementation was tested against the compiled reference.\n",
        );
    }
}

fn render_pass_notes(report: &VerifyReport, body: &mut Body) {
    if let Some(cache) = report
        .proof_cache
        .as_ref()
        .and_then(ProofCacheReport::summary)
    {
        body.push(&format!(
            "> [!NOTE]\n> Proof cache: {}.\n",
            escape_text(&cache)
        ));
    }
    if let Some(openspec) = &report.openspec {
        body.push(&format!(
            "> [!NOTE]\n> OpenSpec: {}.\n",
            escape_text(&openspec.summary("in this run"))
        ));
    }
    if !report.ranges.is_empty() {
        let lines = range_lines(&report.ranges);
        let lines: Vec<_> = lines.iter().map(|line| escape_text(line)).collect();
        body.push(&format!("> [!NOTE]\n> Ranges: {}.\n", lines.join(".<br>")));
    }
    if let Some(constants) = code_summary(&report.code_constants) {
        body.push(&format!(
            "> [!NOTE]\n> Constants from the code: {}.\n",
            escape_text(&constants)
        ));
    }
    if let Some(left_out) = report.not_run.summary() {
        body.push(&format!(
            "> [!NOTE]\n> Not run: {}.\n",
            escape_text(&left_out)
        ));
    }
}

fn render_failure_body(report: &VerifyReport, stages: [Stage; 5], budget: usize) -> String {
    let lean_gate_broke = stages[..4].iter().any(|stage| stage.broke());
    let excerpt = failure_excerpt(report);
    let suspects = if lean_gate_broke {
        excerpt.map(implicated_modules).unwrap_or_default()
    } else {
        Vec::new()
    };

    let alert = render_failure_alert(report, stages, &suspects, excerpt);
    let strip = render_strip(report, stages);
    let repro = render_repro(report, &suspects);
    let scorecard = render_scorecard(report);

    let reserved = alert.len() + strip.len() + repro.len() + scorecard.len() + 4;
    let mut flexible = budget.saturating_sub(reserved);
    let failing = render_failing_checks(
        report,
        stages,
        &suspects,
        flexible.saturating_sub(1).min(FAILING_BUDGET),
    );
    flexible = flexible.saturating_sub(failing.len() + 1);
    let diagnostics = render_diagnostics(
        report,
        stages,
        flexible.saturating_sub(1).min(DIAGNOSTICS_BUDGET),
    );
    flexible = flexible.saturating_sub(diagnostics.len() + 1);
    let matrix = render_matrix(report, flexible.saturating_sub(1));

    let mut body = Body::new(budget);
    for section in [
        &alert,
        &strip,
        &failing,
        &diagnostics,
        &repro,
        &scorecard,
        &matrix,
    ] {
        body.push(section);
    }
    body.text
}

fn render_failure_alert(
    report: &VerifyReport,
    stages: [Stage; 5],
    suspects: &[String],
    excerpt: Option<&str>,
) -> String {
    let mut out = String::from("> [!CAUTION]\n");
    render_alert_headline(&mut out, report, stages, excerpt);
    render_alert_suites_and_specs(&mut out, report);
    render_alert_gate_summary(&mut out, report, stages, suspects);
    out
}

fn render_alert_headline(
    out: &mut String,
    report: &VerifyReport,
    stages: [Stage; 5],
    excerpt: Option<&str>,
) {
    let mut failed = stage_names(stages, |stage| stage == Stage::Failed);
    if report.bdd_scenarios == Some(GateStatus::Failed) {
        failed.push("Corpus");
    }
    let halted = stage_names(stages, |stage| stage == Stage::Halted);
    if !failed.is_empty() {
        let _ = writeln!(out, "> **{} failed.**", join_words(&failed));
    } else if let Some(name) = halted.first() {
        let _ = writeln!(out, "> **The pipeline stopped before {name}.**");
        if let Some(cause) = excerpt.and_then(first_cause_line) {
            let _ = writeln!(out, "> Cause: {}", code(cause, 160));
        }
    } else {
        out.push_str("> **Verification failed.**\n");
    }
}

fn render_alert_suites_and_specs(out: &mut String, report: &VerifyReport) {
    let suites = failed_suites(report);
    if !suites.is_empty() {
        let names = suites
            .iter()
            .map(|suite| format!("**{}**", plain(&suite.language, 40)));
        let _ = writeln!(
            out,
            "> {} of {} failed: {}.",
            group_digits(suites.len()),
            count(report.suites.len(), "differential suite"),
            list_capped(names, suites.len())
        );
    }
    let specs = failed_specs(report);
    if !specs.is_empty() {
        let names = specs.iter().map(|spec| code(&spec.module_name, 80));
        let _ = writeln!(
            out,
            "> {} of {} failed: {}.",
            group_digits(specs.len()),
            count(report.specs.len(), "spec"),
            list_capped(names, specs.len())
        );
    }
}

fn render_alert_gate_summary(
    out: &mut String,
    report: &VerifyReport,
    stages: [Stage; 5],
    suspects: &[String],
) {
    let specs = failed_specs(report);
    if stages[..4].iter().any(|stage| stage.broke()) {
        if report.specs_total > 0 {
            let _ = writeln!(
                out,
                "> {} of {} verified. Later stages did not run.",
                group_digits(report.specs_passed),
                count(report.specs_total, "spec")
            );
        }
        if !suspects.is_empty() {
            let names = suspects.iter().map(|name| code(name, 80));
            let _ = writeln!(
                out,
                "> The first errors point at {}.",
                list_capped(names, suspects.len())
            );
        }
    } else if specs.is_empty() && report.specs_total > 0 {
        let _ = writeln!(
            out,
            "> The Lean gates passed for all {}.",
            count(report.specs_total, "spec")
        );
    }
}

fn first_cause_line(excerpt: &str) -> Option<&str> {
    let mut lines = excerpt
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty());
    let first = lines.next()?;
    if first.ends_with(':') {
        return Some(lines.next().unwrap_or(first));
    }
    Some(first)
}

const fn gate_detail(index: usize, stage: Stage) -> &'static str {
    if index < 4 {
        lean_gate_detail(index, stage)
    } else {
        parity_gate_detail(index, stage)
    }
}

const fn lean_gate_detail(index: usize, stage: Stage) -> &'static str {
    match (index, stage) {
        (0, Stage::Failed) => {
            "a banned construct such as `sorry`, `axiom` or `native_decide` in a spec source"
        }
        (1, Stage::Failed) => "`lake build --wfail` reported an error or a warning",
        (1, Stage::Halted) => "spec discovery stopped the run before the build",
        (2, Stage::Failed) => "`leanchecker` reported a kernel verification error",
        (3, Stage::Failed) => "`#print axioms` reported a disallowed axiom or a missing theorem",
        _ => "the stage did not start",
    }
}

const fn parity_gate_detail(index: usize, stage: Stage) -> &'static str {
    match (index, stage) {
        (4, Stage::Failed) => "no differential test suite ran (`--require-suites`)",
        (4, _) => "no suite ran because the compiled Lean oracle was not available",
        _ => "the stage did not start",
    }
}

fn failing_rows(report: &VerifyReport, stages: [Stage; 5], suspects: &[String]) -> Vec<String> {
    let mut rows = Vec::new();
    push_gate_failing_rows(&mut rows, report, stages, suspects);
    push_suite_failing_rows(&mut rows, report);
    push_spec_failing_rows(&mut rows, report);
    rows
}

fn push_gate_failing_rows(
    rows: &mut Vec<String>,
    report: &VerifyReport,
    stages: [Stage; 5],
    suspects: &[String],
) {
    for (index, (name, stage)) in STAGE_NAMES.iter().zip(stages).enumerate() {
        if !stage.broke() || (index == 4 && stage == Stage::Failed && !report.suites.is_empty()) {
            continue;
        }
        let mut detail = String::from(gate_detail(index, stage));
        if index < 4 && !suspects.is_empty() {
            let names = suspects.iter().map(|module| code(module, 80));
            let _ = write!(detail, " · {}", list_capped(names, suspects.len()));
        }
        rows.push(format!("| ✗ **{name}** | gate | {detail} |\n"));
    }
}

fn push_suite_failing_rows(rows: &mut Vec<String>, report: &VerifyReport) {
    for suite in failed_suites(report) {
        let framework =
            framework_of(&suite.language).map_or_else(String::new, |name| format!(" `{name}`"));
        rows.push(format!(
            "| ✗ **{}**{framework} | suite · {} | {} exited with a failure |\n",
            plain(&suite.language, 40),
            format_duration(suite.duration_ms),
            code(display_command(&suite.command), 96)
        ));
    }
}

fn push_spec_failing_rows(rows: &mut Vec<String>, report: &VerifyReport) {
    for spec in failed_specs(report) {
        rows.push(format!(
            "| ✗ {} | spec · {} | {} · {} · axioms {} |\n",
            code(&spec.module_name, 80),
            plain(&domain_of(&spec.module_name), 40),
            count(spec.theorem_count, "theorem"),
            count(spec.example_count, "example"),
            axiom_cell(&spec.axioms)
        ));
    }
}

fn render_failing_checks(
    report: &VerifyReport,
    stages: [Stage; 5],
    suspects: &[String],
    budget: usize,
) -> String {
    let rows = failing_rows(report, stages, suspects);
    if rows.is_empty() {
        return String::new();
    }
    let header = "| Failing check | Kind | Detail |\n| :--- | :--- | :--- |\n";
    let notice_reserve = more_notice(rows.len(), "failing check").len();
    let mut out = String::from(header);
    let mut shown = 0_usize;
    for row in rows.iter().take(MAX_FAILING_ROWS) {
        if out.len() + row.len() + notice_reserve > budget {
            break;
        }
        out.push_str(row);
        shown += 1;
    }
    if shown == 0 {
        return String::new();
    }
    if shown < rows.len() {
        out.push_str(&more_notice(rows.len() - shown, "failing check"));
    }
    out
}

fn more_notice(omitted: usize, noun: &str) -> String {
    let plural = if omitted == 1 { "" } else { "s" };
    format!(
        "\n<sub>{} more {noun}{plural} not listed, to keep this comment under GitHub's size limit. Run <code>bluffproof verify --format json</code> for the full list.</sub>\n",
        group_digits(omitted)
    )
}

pub(super) fn render_diagnostics(
    report: &VerifyReport,
    stages: [Stage; 5],
    budget: usize,
) -> String {
    let mut sources = diagnostic_sources(report, stages);
    sources.truncate(MAX_DIAGNOSTIC_BLOCKS);
    if sources.is_empty() {
        return String::new();
    }
    let share = (budget / sources.len()).saturating_sub(1);
    let blocks: Vec<String> = sources
        .iter()
        .map(|source| render_diagnostic(source, share))
        .filter(|block| !block.is_empty())
        .collect();
    blocks.join("\n")
}

fn render_diagnostic(source: &DiagnosticSource<'_>, budget: usize) -> String {
    let evidence = source.evidence();
    let label = diagnostic_label(&evidence);
    let mut out = format!(
        "<details open>\n<summary><b>{label}</b> · {}</summary>\n\n",
        escape_text(&clip_inline(&source.title, 80))
    );
    let close = "\n</details>\n";
    if !evidence.lines.is_empty() {
        let mut diff = evidence.diff();
        if evidence.truncated {
            diff.push_str("\n# more matching lines are in the log excerpt");
        }
        out.push_str(&fenced("diff", &diff));
    }

    let nested = !evidence.lines.is_empty();
    let log_cap = budget
        .saturating_sub(out.len() + close.len() + 512)
        .min(LOG_BYTES);
    append_diagnostic_log(&mut out, source, log_cap, nested);
    out.push_str(close);
    if out.len() > budget {
        return String::new();
    }
    out
}

const fn diagnostic_label(evidence: &Evidence) -> &'static str {
    if evidence.lines.is_empty() {
        "Failure log"
    } else if evidence.counterexample {
        "Counterexample"
    } else {
        "Diagnostics"
    }
}

fn append_diagnostic_log(
    out: &mut String,
    source: &DiagnosticSource<'_>,
    log_cap: usize,
    nested: bool,
) {
    if log_cap < MIN_LOG_BYTES {
        return;
    }
    let json = if nested {
        None
    } else {
        pretty_json(source.text, log_cap)
    };
    out.push_str(&json.map_or_else(
        || render_log(source.text, log_cap, nested),
        |pretty| fenced("json", &pretty),
    ));
}

fn render_log(text: &str, max_bytes: usize, nested: bool) -> String {
    let log = clip_log(text, max_bytes, LOG_LINES);
    let fence = fenced("text", &log.body);
    if !nested {
        return fence;
    }
    let summary = if log.shown < log.total {
        format!(
            "Log excerpt · {} of {}",
            group_digits(log.shown),
            count(log.total, "line")
        )
    } else {
        format!("Log · {}", count(log.total, "line"))
    };
    format!("\n<details>\n<summary>{summary}</summary>\n\n{fence}\n</details>\n")
}

fn implicated_modules(text: &str) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    for line in text.lines() {
        if found.len() >= MAX_LISTED_NAMES {
            break;
        }
        if let Some(module) = module_from_lean_line(line)
            && !found.iter().any(|known| known == &module)
        {
            found.push(module);
        }
    }
    found
}

fn module_from_lean_line(line: &str) -> Option<String> {
    let end = line.find(".lean:")?;
    let token = line[..end]
        .rsplit(|c: char| c.is_whitespace() || matches!(c, '\'' | '"' | '(' | '`'))
        .next()
        .unwrap_or_default();
    let rel = if let Some(pos) = token.rfind("/Specs/") {
        &token[pos + 1..]
    } else if token.starts_with("Specs/") {
        token
    } else {
        return None;
    };
    let module = rel.replace('/', ".");
    let module = module
        .strip_suffix("Check")
        .filter(|base| !base.ends_with('.'))
        .unwrap_or(&module);
    is_shell_safe(module).then(|| module.to_owned())
}

fn render_repro(report: &VerifyReport, suspects: &[String]) -> String {
    let mut out = String::from(
        "> [!TIP]\n> Reproduce locally with the same five gates CI ran:\n>\n> ```sh\n> bluffproof verify\n> ```\n",
    );
    let failed = failed_specs(report);
    let target = failed
        .first()
        .map(|spec| spec.module_name.as_str())
        .or_else(|| suspects.first().map(String::as_str))
        .filter(|name| is_shell_safe(name));
    if let Some(name) = target {
        let _ = write!(
            out,
            ">\n> To iterate on one spec:\n>\n> ```sh\n> bluffproof verify --spec {name}\n> ```\n"
        );
    }
    out
}

fn render_scorecard(report: &VerifyReport) -> String {
    let mut out = String::from("| Scorecard | Result | Evidence |\n| :--- | ---: | :--- |\n");
    let _ = writeln!(
        out,
        "| **Specs verified** | **{} / {}** | {} |",
        group_digits(report.specs_passed),
        group_digits(report.specs_total),
        specs_evidence(report)
    );
    let _ = writeln!(
        out,
        "| **Theorems audited** | **{}** | {} |",
        group_digits(report.theorems_verified),
        theorems_evidence(report)
    );
    let _ = writeln!(
        out,
        "| **Checked examples** | **{}** | worked `example` cases, checked at build time |",
        group_digits(report.examples_verified)
    );
    let suites_passed = report.suites.iter().filter(|suite| suite.passed).count();
    let mut evidence = suites_evidence(report);
    if let Some(note) = &report.oracle_override {
        let _ = write!(evidence, " · ⚠ oracle override {}", code(note, 300));
    }
    let _ = writeln!(
        out,
        "| **Differential suites** | **{} / {}** | {evidence} |",
        group_digits(suites_passed),
        group_digits(report.suites.len()),
    );
    if let Some(summary) = strength::summary(&report.strength) {
        let _ = writeln!(out, "| **Strength** | | {} |", escape_text(&summary));
    }
    if report.toolchain_in_project == Some(true) {
        let path = report.toolchain_path.as_deref().unwrap_or_default();
        let _ = writeln!(
            out,
            "| **Lean toolchain** | **⚠ untrusted** | {} · {TOOLCHAIN_IN_PROJECT} |",
            code(path, 300)
        );
    }
    out
}

/// The faults that the suites missed, as plain text, because they quote the model.
fn render_strength(report: &VerifyReport) -> String {
    let lines = strength::lines(&report.strength);
    if lines.len() < 2 {
        return String::new();
    }
    let text = clip_line(&lines.join("\n"), 8_000);
    format!(
        "<details><summary>Strength of the compared inputs</summary>\n\n{}\n</details>\n",
        fenced("text", &text)
    )
}

pub(super) fn specs_evidence(report: &VerifyReport) -> String {
    if report.specs_total == 0 {
        return String::from("no spec module discovered");
    }
    let done = report.specs_passed.min(report.specs_total);
    let mut filled = scale(done, report.specs_total, BAR_CELLS);
    if done > 0 {
        filled = filled.max(1);
    }
    let percent = scale(done, report.specs_total, 100);
    let mut out = format!(
        "`{}{}` {percent}%",
        "█".repeat(filled),
        "░".repeat(BAR_CELLS.saturating_sub(filled))
    );
    let domains: BTreeSet<String> = report
        .specs
        .iter()
        .map(|spec| domain_of(&spec.module_name))
        .collect();
    if !domains.is_empty() {
        let _ = write!(out, " · {}", count(domains.len(), "domain"));
    }
    out
}

fn theorems_evidence(report: &VerifyReport) -> String {
    let scan = match report.forbidden_scan {
        GateStatus::Passed => "0 `sorry`",
        GateStatus::Failed => "banned construct found",
        GateStatus::Pending => "forbidden scan not run",
    };
    let audit = match report.axiom_audit {
        GateStatus::Passed => axiom_summary(&report.specs),
        GateStatus::Failed => String::from("axiom audit failed"),
        GateStatus::Pending => String::from("axiom audit not run"),
    };
    format!("{scan} · {audit}")
}

pub(super) fn axiom_summary(specs: &[SpecReportEntry]) -> String {
    if specs.is_empty() {
        return String::from("axiom audit passed");
    }
    let mut usage: BTreeMap<&str, usize> = BTreeMap::new();
    for spec in specs {
        for axiom in &spec.axioms {
            *usage.entry(axiom.as_str()).or_default() += 1;
        }
    }
    let free = axiom_free_count(specs);
    if free == 0 {
        return String::from("standard axioms only");
    }
    let mut ranked: Vec<(&str, usize)> = usage.into_iter().collect();
    ranked.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
    let total = ranked.len();
    let mut parts = vec![format!(
        "{} of {} axiom-free",
        group_digits(free),
        count(specs.len(), "spec")
    )];
    for (axiom, uses) in ranked.into_iter().take(MAX_LISTED_AXIOMS) {
        parts.push(format!("{} in {}", code(axiom, 48), group_digits(uses)));
    }
    if total > MAX_LISTED_AXIOMS {
        parts.push(format!("{} more", group_digits(total - MAX_LISTED_AXIOMS)));
    }
    parts.join(" · ")
}

fn suites_evidence(report: &VerifyReport) -> String {
    if report.suites.is_empty() {
        return String::from(if report.passed {
            "none detected"
        } else {
            "not run"
        });
    }
    let mut parts: Vec<String> = report
        .suites
        .iter()
        .take(MAX_LISTED_SUITES)
        .map(|suite| {
            let glyph = if suite.passed { '✓' } else { '✗' };
            let framework =
                framework_of(&suite.language).map_or_else(String::new, |name| format!(" `{name}`"));
            format!(
                "{glyph} {}{framework} {}",
                plain(&suite.language, 40),
                format_duration(suite.duration_ms)
            )
        })
        .collect();
    if report.suites.len() > MAX_LISTED_SUITES {
        parts.push(format!("{} more", report.suites.len() - MAX_LISTED_SUITES));
    }
    parts.join(" · ")
}

fn scale(done: usize, total: usize, cells: usize) -> usize {
    let wide = |value: usize| u128::try_from(value).unwrap_or(u128::MAX);
    let scaled = wide(done) * wide(cells) / wide(total).max(1);
    usize::try_from(scaled).unwrap_or(cells)
}

fn framework_of(language: &str) -> Option<&'static str> {
    match language.trim().to_ascii_lowercase().as_str() {
        "rust" => Some("proptest"),
        "typescript" | "javascript" => Some("fast-check"),
        "python" => Some("hypothesis"),
        _ => None,
    }
}

fn display_command(command: &str) -> &str {
    let program_end = command.find(char::is_whitespace).unwrap_or(command.len());
    command[..program_end]
        .rfind('/')
        .map_or(command, |slash| &command[slash + 1..])
}

struct MatrixRow<'a> {
    spec: &'a SpecReportEntry,
    domain: String,
    domain_key: String,
}

fn render_matrix(report: &VerifyReport, budget: usize) -> String {
    if report.specs.is_empty() {
        return String::new();
    }
    let mut rows: Vec<MatrixRow<'_>> = report
        .specs
        .iter()
        .map(|spec| {
            let domain = domain_of(&spec.module_name);
            MatrixRow {
                spec,
                domain_key: domain.to_lowercase(),
                domain,
            }
        })
        .collect();
    rows.sort_by(|a, b| matrix_key(a).cmp(&matrix_key(b)));
    let domains: BTreeSet<&str> = rows.iter().map(|row| row.domain.as_str()).collect();
    let total = rows.len();

    let header = "| Domain | Spec | Theorems | Examples | Axioms | Status |\n| :--- | :--- | ---: | ---: | :--- | :---: |\n";
    let close = "\n</details>\n";
    let reserve = matrix_summary(total, total, domains.len())
        .len()
        .max(matrix_summary(total.saturating_sub(1), total, domains.len()).len())
        + header.len()
        + more_notice(total, "spec").len()
        + close.len();

    let mut table = String::new();
    let mut shown = 0_usize;
    let mut previous: Option<&MatrixRow<'_>> = None;
    for row in &rows {
        let new_group = previous
            .is_none_or(|last| last.domain != row.domain || last.spec.passed != row.spec.passed);
        let line = matrix_line(row, new_group);
        if reserve + table.len() + line.len() > budget {
            break;
        }
        table.push_str(&line);
        shown += 1;
        previous = Some(row);
    }
    if shown == 0 {
        return String::new();
    }

    let mut out = matrix_summary(shown, total, domains.len());
    out.push_str(header);
    out.push_str(&table);
    if shown < total {
        out.push_str(&more_notice(total - shown, "spec"));
    }
    out.push_str(close);
    out
}

fn matrix_key<'a>(row: &'a MatrixRow<'_>) -> (bool, bool, &'a str, &'a str) {
    (
        row.spec.passed,
        row.domain == GENERAL_DOMAIN,
        row.domain_key.as_str(),
        row.spec.module_name.as_str(),
    )
}

fn matrix_summary(shown: usize, total: usize, domains: usize) -> String {
    let scope = if shown < total {
        format!(
            "showing {} of {}",
            group_digits(shown),
            count(total, "spec")
        )
    } else {
        count(total, "spec")
    };
    format!(
        "<details>\n<summary><b>Specification matrix</b> · {scope} · {}</summary>\n\n",
        count(domains, "domain")
    )
}

fn matrix_line(row: &MatrixRow<'_>, new_group: bool) -> String {
    let domain = if new_group {
        format!("**{}**", plain(&row.domain, 40))
    } else {
        String::new()
    };
    let status = if row.spec.passed {
        "✓"
    } else {
        "✗ **failed**"
    };
    format!(
        "| {domain} | {} | {} | {} | {} | {status} |\n",
        code(display_module(&row.spec.module_name), 80),
        group_digits(row.spec.theorem_count),
        group_digits(row.spec.example_count),
        axiom_cell(&row.spec.axioms)
    )
}

fn axiom_cell(axioms: &[String]) -> String {
    if axioms.is_empty() {
        return String::from("none");
    }
    let names = axioms.iter().map(|axiom| code(axiom, 48));
    list_capped(names, axioms.len())
}

fn display_module(module_name: &str) -> &str {
    module_name
        .strip_prefix("Specs.")
        .filter(|rest| !rest.is_empty())
        .unwrap_or(module_name)
}

pub(super) fn domain_of(module_name: &str) -> String {
    let segments: Vec<&str> = display_module(module_name)
        .split('.')
        .filter(|segment| !segment.is_empty())
        .collect();
    let Some((leaf, namespaces)) = segments.split_last() else {
        return String::from(GENERAL_DOMAIN);
    };
    if let Some(namespace) = namespaces.first() {
        let label = humanize(namespace);
        if !label.is_empty() {
            return label;
        }
    }
    let words: Vec<String> = split_words(leaf)
        .iter()
        .map(|word| word.to_lowercase())
        .collect();
    let joined = words.concat();
    DOMAIN_VOCABULARY
        .iter()
        .find(|(_, keywords)| {
            keywords
                .iter()
                .any(|keyword| joined == *keyword || words.iter().any(|word| word == keyword))
        })
        .map_or_else(
            || String::from(GENERAL_DOMAIN),
            |(label, _)| String::from(*label),
        )
}

pub(super) fn split_words(identifier: &str) -> Vec<&str> {
    let mut words = Vec::new();
    let chars: Vec<(usize, char)> = identifier.char_indices().collect();
    let mut start = 0_usize;
    for (position, &(offset, c)) in chars.iter().enumerate() {
        if c == '_' || c == '-' {
            if start < offset {
                words.push(&identifier[start..offset]);
            }
            start = offset + c.len_utf8();
        } else if is_word_boundary(&chars, position, c) && start < offset {
            words.push(&identifier[start..offset]);
            start = offset;
        }
    }
    if start < identifier.len() {
        words.push(&identifier[start..]);
    }
    words
}

fn is_word_boundary(chars: &[(usize, char)], position: usize, c: char) -> bool {
    if !c.is_uppercase() {
        return false;
    }
    let previous = position.checked_sub(1).map(|index| chars[index].1);
    let next = chars.get(position + 1).map(|&(_, following)| following);
    let after_lower = previous.is_some_and(|p| p.is_lowercase() || p.is_ascii_digit());
    let acronym_end =
        previous.is_some_and(char::is_uppercase) && next.is_some_and(char::is_lowercase);
    after_lower || acronym_end
}

fn humanize(segment: &str) -> String {
    let mut label = String::new();
    for word in split_words(segment) {
        if label.is_empty() {
            label.push_str(word);
        } else {
            label.push(' ');
            let is_acronym = word.chars().all(|c| !c.is_lowercase());
            if is_acronym {
                label.push_str(word);
            } else {
                label.push_str(&word.to_lowercase());
            }
        }
    }
    label
}

fn render_footer(report: &VerifyReport) -> String {
    let mut parts = Vec::new();
    let toolchain = clip_inline(&report.toolchain, 80);
    if !toolchain.is_empty() {
        parts.push(format!(
            "Lean toolchain <code>{}</code>",
            escape_text(&toolchain)
        ));
    }
    if let Some(duration) = footer_duration_part(report) {
        parts.push(duration);
    }
    let run_url = report.run_url.as_deref().and_then(safe_url);
    if let Some(commit) = footer_commit_part(report, run_url) {
        parts.push(commit);
    }
    if let Some(url) = run_url {
        parts.push(format!(
            "<a href=\"{}\">CI run</a>",
            url.replace('&', "&amp;")
        ));
    }
    if parts.is_empty() {
        parts.push(String::from("<code>bluffproof verify</code>"));
    }
    format!("<sub>{}</sub>\n", parts.join(" · "))
}

fn footer_duration_part(report: &VerifyReport) -> Option<String> {
    let verb = if report.passed {
        "verified in"
    } else {
        "failed after"
    };
    if let Some(total) = report.total_duration_ms {
        return Some(format!("{verb} {}", format_duration(total)));
    }
    if report.suites.is_empty() {
        return None;
    }
    let suites = report
        .suites
        .iter()
        .fold(0_u64, |sum, suite| sum.saturating_add(suite.duration_ms));
    Some(format!("suites ran for {}", format_duration(suites)))
}

fn footer_commit_part(report: &VerifyReport, run_url: Option<&str>) -> Option<String> {
    let sha = report
        .commit_sha
        .as_deref()
        .map(str::trim)
        .filter(|sha| is_commit_sha(sha))?;
    let short = &sha[..7];
    let repo_url = run_url.and_then(|url| url.split_once("/actions/runs/"));
    Some(match repo_url {
        Some((repo, _)) => format!(
            "commit <a href=\"{}/commit/{sha}\"><code>{short}</code></a>",
            repo.replace('&', "&amp;")
        ),
        None => format!("commit <code>{short}</code>"),
    })
}

fn is_commit_sha(sha: &str) -> bool {
    (7..=64).contains(&sha.len()) && sha.chars().all(|c| c.is_ascii_hexdigit())
}

fn safe_url(url: &str) -> Option<&str> {
    let url = url.trim();
    let has_scheme = url.starts_with("https://") || url.starts_with("http://");
    let is_plain = url.len() <= 300
        && url
            .chars()
            .all(|c| c.is_ascii_graphic() && !matches!(c, '"' | '\'' | '<' | '>' | '`'));
    (has_scheme && is_plain).then_some(url)
}
