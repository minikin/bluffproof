//! Report model and renderers for `bluffproof verify`.
//!
//! The Markdown renderer targets GitHub pull request comments and `$GITHUB_STEP_SUMMARY`.
//! GitHub strips `<style>`, `<script>` and inline CSS in both places, so the layout uses
//! only GFM tables, alert blocks, `<details>`, `<kbd>`, `<sub>` and fenced code.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::str::FromStr;

use serde::{Deserialize, Serialize};

/// Safe ceiling below GitHub's 65,536-character PR comment limit.
///
/// The renderer enforces it in bytes. A string that fits in bytes also fits in characters.
pub(crate) const MAX_COMMENT_CHARS: usize = 60_000;

pub(crate) const DEFAULT_MARKER: &str = "<!-- bluffproof-report -->";
const STAGE_NAMES: [&str; 5] = [
    "Forbidden Scan",
    "Lake Build",
    "Kernel Check",
    "Axiom Audit",
    "Oracle Parity",
];
const GENERAL_DOMAIN: &str = "General";

const BAR_CELLS: usize = 12;
const MAX_LISTED_NAMES: usize = 3;
const MAX_LISTED_SUITES: usize = 6;
const MAX_LISTED_AXIOMS: usize = 4;
const MAX_FAILING_ROWS: usize = 20;
const FAILING_BUDGET: usize = 10_000;
const DIAGNOSTICS_BUDGET: usize = 18_000;
const MAX_DIAGNOSTIC_BLOCKS: usize = 3;
const MAX_EVIDENCE_LINES: usize = 16;
const EVIDENCE_LINE_BYTES: usize = 240;
const FOLLOW_LINES: usize = 6;
const LOG_BYTES: usize = 6_000;
const LOG_LINES: usize = 80;
const LOG_LINE_BYTES: usize = 400;
const MIN_LOG_BYTES: usize = 256;
/// Upper bound for the `[N lines omitted]` line of a clipped log.
const OMISSION_LINE_BYTES: usize = 48;
const JSON_PARSE_LIMIT: usize = 262_144;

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
    "forbidden '",
    "disallowed axiom",
    "sorryax",
    "missing #print axioms",
    "panicked at",
    "assertion",
    "[rapid]",
];
const JSON_EXPECTED_KEYS: [&str; 3] = ["expected", "oracle", "want"];
const JSON_ACTUAL_KEYS: [&str; 4] = ["actual", "received", "got", "implementation"];
const JSON_WITNESS_KEYS: [&str; 5] = ["spec", "seed", "input", "request", "case"];

/// Output format selected with `bluffproof verify --format`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum OutputFormat {
    /// Plain text for a terminal.
    Human,
    /// The serialized [`VerifyReport`].
    Json,
    /// Markdown for a file or a GitHub Job Summary.
    Markdown,
    /// Markdown that starts with the sticky-comment marker.
    PrComment,
}

impl FromStr for OutputFormat {
    type Err = String;

    fn from_str(value: &str) -> Result<Self, Self::Err> {
        match value {
            "human" => Ok(Self::Human),
            "json" => Ok(Self::Json),
            "markdown" => Ok(Self::Markdown),
            "pr-comment" => Ok(Self::PrComment),
            other => Err(format!("unsupported --format '{other}'")),
        }
    }
}

/// Validates that `marker` is a non-empty single-line HTML comment compatible with PR comment upserts.
///
/// # Errors
///
/// Returns an error if `marker` is empty, spans multiple lines, or is not a single HTML comment.
pub(crate) fn validate_comment_marker(marker: &str) -> Result<String, String> {
    let trimmed = marker.trim();
    if trimmed.is_empty()
        || trimmed.contains(['\r', '\n'])
        || !trimmed.starts_with("<!--")
        || !trimmed.ends_with("-->")
    {
        return Err(String::from(
            "invalid --comment-marker: expected a single-line non-empty HTML comment",
        ));
    }
    let inner = &trimmed[4..trimmed.len() - 3];
    if inner.trim().is_empty() || inner.contains("-->") {
        return Err(String::from(
            "invalid --comment-marker: expected a non-empty single HTML comment body",
        ));
    }
    Ok(trimmed.to_owned())
}

/// Outcome of one verification gate.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) enum GateStatus {
    /// The gate has not run, usually because an earlier gate failed.
    #[default]
    Pending,
    /// The gate ran and passed.
    Passed,
    /// The gate ran and failed.
    Failed,
}

/// Per-module result of the Lean gates.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct SpecReportEntry {
    /// Lean module name, for example `Specs.TokenBucket`.
    pub(crate) module_name: String,
    /// Source path relative to `formal/`.
    pub(crate) rel_path: String,
    /// Number of public theorems covered by the axiom audit.
    pub(crate) theorem_count: usize,
    /// Number of `example` declarations checked at build time.
    pub(crate) example_count: usize,
    /// Union of the axioms the module's theorems depend on. Empty for constructive proofs.
    pub(crate) axioms: Vec<String>,
    /// Whether every gate passed for this module.
    pub(crate) passed: bool,
}

/// Result of one polyglot differential suite.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct SuiteReportEntry {
    /// Implementation language, for example `Rust` or `TypeScript`.
    pub(crate) language: String,
    /// Command line that ran the suite.
    pub(crate) command: String,
    /// Whether the suite ran the compiled oracle and exited successfully.
    pub(crate) passed: bool,
    /// Wall-clock duration in milliseconds.
    pub(crate) duration_ms: u64,
    /// Combined stdout and stderr of a failed suite. Empty on success.
    pub(crate) detail: String,
}

/// Full result of one `bluffproof verify` run.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct VerifyReport {
    /// Whether every gate and every suite passed.
    pub(crate) passed: bool,
    /// Pinned Lean toolchain, for example `leanprover/lean4:v4.36.0`.
    pub(crate) toolchain: String,
    /// Number of spec modules discovered.
    pub(crate) specs_total: usize,
    /// Number of spec modules that passed every Lean gate.
    pub(crate) specs_passed: usize,
    /// Number of theorems covered by the axiom audit.
    pub(crate) theorems_verified: usize,
    /// Number of `example` declarations checked at build time.
    pub(crate) examples_verified: usize,
    /// Scan for `sorry`, `axiom`, `native_decide` and other banned constructs.
    pub(crate) forbidden_scan: GateStatus,
    /// `lake build --wfail`.
    pub(crate) lake_build: GateStatus,
    /// Standalone kernel replay via `lake env leanchecker`.
    #[serde(default)]
    pub(crate) kernel_check: GateStatus,
    /// `#print axioms` audit of every public theorem.
    pub(crate) axiom_audit: GateStatus,
    /// Differential suite oracle-parity gate status.
    #[serde(default)]
    pub(crate) oracle_parity: GateStatus,
    /// Raw output of the failed gate, or the joined output of the failed suites.
    pub(crate) failure_excerpt: Option<String>,
    /// Per-module results. Empty when a Lean gate failed before the audit finished.
    pub(crate) specs: Vec<SpecReportEntry>,
    /// Differential suite results in execution order.
    pub(crate) suites: Vec<SuiteReportEntry>,
    /// Wall-clock duration of the whole run in milliseconds.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) total_duration_ms: Option<u64>,
    /// Commit the run verified. The footer shows the first seven characters.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) commit_sha: Option<String>,
    /// URL of the CI run that produced the report.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) run_url: Option<String>,
}

/// Renders the plain-text terminal summary.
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
    for suite in &report.suites {
        let icon = if suite.passed { "ok" } else { "FAIL" };
        let _ = writeln!(
            out,
            "  [{icon}] {} ({}ms): {}",
            suite.language, suite.duration_ms, suite.command
        );
    }
    if let Some(excerpt) = &report.failure_excerpt {
        let _ = writeln!(out, "\nFailure details:\n{excerpt}");
    }
    out
}

/// Renders the Markdown report with the default sticky-comment marker.
#[cfg(test)]
#[must_use]
fn render_markdown(report: &VerifyReport) -> String {
    render_pr_comment(report, DEFAULT_MARKER)
}

/// Renders the sticky PR comment.
///
/// The first line is `marker` with surrounding whitespace removed. The result never
/// exceeds [`MAX_COMMENT_CHARS`] bytes: sections are composed against a byte budget,
/// spec rows that do not fit are counted in a notice, and logs are clipped on line and
/// character boundaries. A marker longer than the cap is itself truncated.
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

/// Last-resort rendering for a marker that leaves no room for the report.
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

/// State of one pipeline stage as shown in the strip.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Stage {
    Passed,
    Failed,
    /// The run failed here without the stage reporting a failure of its own.
    Halted,
    NotRun,
}

impl Stage {
    const fn from_gate(gate: GateStatus) -> Self {
        match gate {
            GateStatus::Passed => Self::Passed,
            GateStatus::Failed => Self::Failed,
            GateStatus::Pending => Self::NotRun,
        }
    }

    const fn broke(self) -> bool {
        matches!(self, Self::Failed | Self::Halted)
    }
}

/// Derives the five-stage pipeline. Oracle Parity checks differential suites (or `--require-suites`).
///
/// `run_verify` can fail without marking a gate: spec discovery fails before Lake Build
/// and a missing oracle binary fails before any suite. The first stage that did not pass
/// is then marked [`Stage::Halted`], so the report always names where the run stopped.
fn pipeline(report: &VerifyReport) -> [Stage; 5] {
    let parity = if report.suites.is_empty() {
        Stage::from_gate(report.oracle_parity)
    } else if report.suites.iter().all(|suite| suite.passed) {
        Stage::Passed
    } else {
        Stage::Failed
    };
    let mut stages = [
        Stage::from_gate(report.forbidden_scan),
        Stage::from_gate(report.lake_build),
        Stage::from_gate(report.kernel_check),
        Stage::from_gate(report.axiom_audit),
        parity,
    ];
    if !report.passed
        && !stages.contains(&Stage::Failed)
        && let Some(first) = stages.iter_mut().find(|stage| **stage != Stage::Passed)
    {
        *first = Stage::Halted;
    }
    stages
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
    let broken = stage_names(stages, Stage::broke);
    if broken.is_empty() {
        String::from("### ❌ Bluffproof verification failed\n")
    } else {
        format!(
            "### ❌ Bluffproof verification failed · {}\n",
            broken.join(", ")
        )
    }
}

fn stage_names(stages: [Stage; 5], pick: fn(Stage) -> bool) -> Vec<&'static str> {
    STAGE_NAMES
        .iter()
        .zip(stages)
        .filter(|(_, stage)| pick(*stage))
        .map(|(name, _)| *name)
        .collect()
}

/// Renders the pipeline as a chain of `<kbd>` chips. The chain ends in the end-of-proof
/// mark only when all five stages passed.
fn render_strip(report: &VerifyReport, stages: [Stage; 5]) -> String {
    let chips: Vec<String> = STAGE_NAMES
        .iter()
        .zip(stages)
        .map(|(name, stage)| match stage {
            Stage::Passed => format!("<kbd>✓ {name}</kbd>"),
            Stage::Failed | Stage::Halted => format!("<kbd><b>✗ {name}</b></kbd>"),
            Stage::NotRun => format!("<kbd>○ {name}</kbd>"),
        })
        .collect();
    let mut line = chips.join(" → ");
    if report.passed && stages.iter().all(|stage| *stage == Stage::Passed) {
        line.push_str(" ∎");
    }
    line.push('\n');
    line
}

/// Accumulates sections separated by blank lines and drops any section that would
/// exceed the byte budget.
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

fn render_pass_body(report: &VerifyReport, stages: [Stage; 5], budget: usize) -> String {
    let mut body = Body::new(budget);
    body.push(&render_strip(report, stages));
    if report.suites.is_empty() {
        body.push(
            "> [!WARNING]\n> No differential suite ran. The formal specification proofs hold, but no implementation was tested against the compiled reference.\n",
        );
    }
    body.push(&render_scorecard(report));
    let matrix = render_matrix(report, body.remaining.saturating_sub(1));
    body.push(&matrix);
    body.text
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

fn failure_excerpt(report: &VerifyReport) -> Option<&str> {
    report
        .failure_excerpt
        .as_deref()
        .map(str::trim)
        .filter(|text| !text.is_empty())
}

fn failed_suites(report: &VerifyReport) -> Vec<&SuiteReportEntry> {
    report.suites.iter().filter(|suite| !suite.passed).collect()
}

fn failed_specs(report: &VerifyReport) -> Vec<&SpecReportEntry> {
    report.specs.iter().filter(|spec| !spec.passed).collect()
}

fn render_failure_alert(
    report: &VerifyReport,
    stages: [Stage; 5],
    suspects: &[String],
    excerpt: Option<&str>,
) -> String {
    let mut out = String::from("> [!CAUTION]\n");
    let failed = stage_names(stages, |stage| stage == Stage::Failed);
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
    out
}

/// First line that states a cause. A label line ending in `:` is skipped when a line follows it.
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
    match (index, stage) {
        (0, Stage::Failed) => {
            "a banned construct such as `sorry`, `axiom` or `native_decide` in a spec source"
        }
        (1, Stage::Failed) => "`lake build --wfail` reported an error or a warning",
        (1, Stage::Halted) => "spec discovery stopped the run before the build",
        (2, Stage::Failed) => "`lake env leanchecker` reported a kernel verification error",
        (3, Stage::Failed) => "`#print axioms` reported a disallowed axiom or a missing theorem",
        (4, Stage::Failed) => "no differential test suite ran (`--require-suites`)",
        (4, _) => "no suite ran because the compiled Lean oracle was not available",
        _ => "the stage did not start",
    }
}

fn failing_rows(report: &VerifyReport, stages: [Stage; 5], suspects: &[String]) -> Vec<String> {
    let mut rows = Vec::new();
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
    rows
}

/// Renders the failing gates, suites and specs as a table that stays outside `<details>`.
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

/// One block of failure output with the label shown in its `<summary>`.
struct DiagnosticSource<'a> {
    title: String,
    text: &'a str,
}

/// Shared header prefix used when joining failed suite outputs in [`verify`](crate::verify) and
/// filtering duplicate excerpts in [`diagnostic_sources`].
pub(crate) fn suite_failure_header(suite: &SuiteReportEntry) -> String {
    format!("{} ({}):", suite.language, suite.command)
}

/// Collects the failure excerpt and the output of each failed suite.
///
/// `run_verify` builds the excerpt of a suite failure by joining the suite outputs, so
/// an excerpt that starts with the first failed suite's header is skipped in favor of
/// one block per suite.
fn diagnostic_sources(report: &VerifyReport, stages: [Stage; 5]) -> Vec<DiagnosticSource<'_>> {
    let suites: Vec<&SuiteReportEntry> = failed_suites(report)
        .into_iter()
        .filter(|suite| !suite.detail.trim().is_empty())
        .collect();
    let mut sources = Vec::new();
    if let Some(excerpt) = failure_excerpt(report) {
        let joined_from_suites = failed_suites(report)
            .first()
            .is_some_and(|suite| excerpt.starts_with(&suite_failure_header(suite)));
        if !joined_from_suites {
            let title = stage_names(stages, Stage::broke)
                .first()
                .map_or_else(|| String::from("bluffproof"), |name| (*name).to_owned());
            sources.push(DiagnosticSource {
                title,
                text: excerpt,
            });
        }
    }
    for suite in suites {
        sources.push(DiagnosticSource {
            title: format!("{} suite", clip_inline(&suite.language, 40)),
            text: suite.detail.trim(),
        });
    }
    sources.truncate(MAX_DIAGNOSTIC_BLOCKS);
    sources
}

fn render_diagnostics(report: &VerifyReport, stages: [Stage; 5], budget: usize) -> String {
    let sources = diagnostic_sources(report, stages);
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

/// Renders one `<details open>` block: the extracted evidence as a `diff` fence, then the
/// clipped log. With evidence present the log moves into a nested collapsed block.
fn render_diagnostic(source: &DiagnosticSource<'_>, budget: usize) -> String {
    let evidence = extract_evidence(source.text);
    let label = if evidence.lines.is_empty() {
        "Failure log"
    } else if evidence.counterexample {
        "Counterexample"
    } else {
        "Diagnostics"
    };
    let mut out = format!(
        "<details open>\n<summary><b>{label}</b> · {}</summary>\n\n",
        escape_text(&clip_inline(&source.title, 80))
    );
    let close = "\n</details>\n";
    if !evidence.lines.is_empty() {
        let mut diff = evidence.lines.join("\n");
        if evidence.truncated {
            diff.push_str("\n# more matching lines are in the log excerpt");
        }
        out.push_str(&fenced("diff", &diff));
    }

    let nested = !evidence.lines.is_empty();
    let log_cap = budget
        .saturating_sub(out.len() + close.len() + 512)
        .min(LOG_BYTES);
    if log_cap >= MIN_LOG_BYTES {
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
    out.push_str(close);
    if out.len() > budget {
        return String::new();
    }
    out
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

/// Pretty-prints `text` when it is one JSON object or array that fits `max_bytes`.
fn pretty_json(text: &str, max_bytes: usize) -> Option<String> {
    let value = parse_json_container(text)?;
    let pretty = serde_json::to_string_pretty(&value).ok()?;
    (pretty.len() <= max_bytes).then_some(pretty)
}

fn parse_json_container(text: &str) -> Option<serde_json::Value> {
    let trimmed = text.trim();
    if trimmed.len() > JSON_PARSE_LIMIT || !(trimmed.starts_with('{') || trimmed.starts_with('[')) {
        return None;
    }
    serde_json::from_str(trimmed).ok()
}

/// Wraps `content` in a code fence longer than any backtick run inside it.
fn fenced(language: &str, content: &str) -> String {
    let mut longest = 0_usize;
    let mut run = 0_usize;
    for c in content.chars() {
        run = if c == '`' { run + 1 } else { 0 };
        longest = longest.max(run);
    }
    let fence = "`".repeat(longest.max(2) + 1);
    format!("{fence}{language}\n{content}\n{fence}\n")
}

/// Role of an evidence line. It selects the `diff` prefix and with it the color GitHub applies.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mark {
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

/// Lines pulled out of a failure log for the `diff` fence.
#[derive(Debug, Default)]
struct Evidence {
    lines: Vec<String>,
    counterexample: bool,
    truncated: bool,
}

impl Evidence {
    fn push(&mut self, mark: Mark, content: &str) {
        let line = format!(
            "{} {}",
            mark.prefix(),
            clip_line(content, EVIDENCE_LINE_BYTES)
        );
        if self.lines.last() == Some(&line) {
            return;
        }
        if self.lines.len() >= MAX_EVIDENCE_LINES {
            self.truncated = true;
            return;
        }
        self.counterexample |= mark != Mark::Note;
        self.lines.push(line);
    }
}

/// Extracts counterexample and diagnostic lines from a failure log.
///
/// It recognizes a JSON record with an expected and an actual value, the `-` and `+`
/// lines of a vitest or jest diff, labeled `expected`, `actual`, `left:` and `right:`
/// lines, the counterexample banners of proptest, fast-check, hypothesis and rapid, and
/// compiler or audit error lines. Scanning stops once the block is full.
fn extract_evidence(log: &str) -> Evidence {
    let mut evidence = Evidence::default();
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
        let line = strip_ansi(raw);
        let trimmed = line.trim();
        if trimmed.is_empty() {
            follow = Follow::None;
            continue;
        }
        in_diff |= is_diff_legend(trimmed);
        if let Some(pairs) = json_line_pairs(trimmed) {
            for (mark, content) in pairs {
                evidence.push(mark, &content);
            }
            follow = Follow::None;
        } else if let Some((mark, content)) = classify(trimmed, in_diff) {
            evidence.push(mark, content);
            follow = Follow::after(mark, trimmed);
        } else if follow.accepts(&line) {
            evidence.push(follow.mark(), line.trim_end());
            follow = follow.next();
        } else {
            follow = Follow::None;
        }
    }
    evidence
}

/// Lines that continue the previous evidence line without a marker of their own.
#[derive(Debug, Clone, Copy)]
enum Follow {
    None,
    /// Indented lines of a multi-line counterexample value.
    Witness(usize),
    /// The goal state Lean prints under an `error:` line.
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
    if in_diff {
        for (sign, mark) in [("- ", Mark::Expected), ("+ ", Mark::Actual)] {
            if let Some(rest) = trimmed.strip_prefix(sign)
                && !rest.trim().is_empty()
            {
                return Some((mark, rest));
            }
        }
    }
    let lower = trimmed.to_ascii_lowercase();
    if EXPECTED_PREFIXES.iter().any(|p| lower.starts_with(p)) {
        return Some((Mark::Expected, trimmed));
    }
    if ACTUAL_PREFIXES.iter().any(|p| lower.starts_with(p)) {
        return Some((Mark::Actual, trimmed));
    }
    if WITNESS_KEYWORDS.iter().any(|k| lower.contains(k)) {
        return Some((Mark::Witness, trimmed));
    }
    if trimmed.contains("FAIL") || NOTE_KEYWORDS.iter().any(|k| lower.contains(k)) {
        return Some((Mark::Note, trimmed));
    }
    None
}

fn json_line_pairs(trimmed: &str) -> Option<Vec<(Mark, String)>> {
    if !(trimmed.starts_with('{') && trimmed.ends_with('}')) {
        return None;
    }
    json_pairs(&serde_json::from_str(trimmed).ok()?)
}

/// Turns a JSON record that carries an expected and an actual value into evidence lines.
fn json_pairs(value: &serde_json::Value) -> Option<Vec<(Mark, String)>> {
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

/// Finds spec modules named by Lean diagnostics such as `Specs/TokenBucket.lean:12:4`.
fn implicated_modules(text: &str) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    for line in text.lines() {
        if found.len() >= MAX_LISTED_NAMES {
            break;
        }
        let Some(end) = line.find(".lean:") else {
            continue;
        };
        let token = line[..end]
            .rsplit(|c: char| c.is_whitespace() || matches!(c, '\'' | '"' | '(' | '`'))
            .next()
            .unwrap_or_default();
        let rel = if let Some(pos) = token.rfind("/Specs/") {
            &token[pos + 1..]
        } else if token.starts_with("Specs/") {
            token
        } else {
            continue;
        };
        let module = rel.replace('/', ".");
        let module = module
            .strip_suffix("Check")
            .filter(|base| !base.ends_with('.'))
            .unwrap_or(&module);
        if is_shell_safe(module) && !found.iter().any(|known| known == module) {
            found.push(module.to_owned());
        }
    }
    found
}

fn is_shell_safe(name: &str) -> bool {
    !name.is_empty()
        && name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '-'))
        && !name.starts_with('-')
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
    let _ = writeln!(
        out,
        "| **Differential suites** | **{} / {}** | {} |",
        group_digits(suites_passed),
        group_digits(report.suites.len()),
        suites_evidence(report)
    );
    out
}

fn specs_evidence(report: &VerifyReport) -> String {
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

fn axiom_summary(specs: &[SpecReportEntry]) -> String {
    if specs.is_empty() {
        return String::from("axiom audit passed");
    }
    let mut usage: BTreeMap<&str, usize> = BTreeMap::new();
    for spec in specs {
        for axiom in &spec.axioms {
            *usage.entry(axiom.as_str()).or_default() += 1;
        }
    }
    let free = specs.iter().filter(|spec| spec.axioms.is_empty()).count();
    if usage.is_empty() {
        return format!("all {} axiom-free", count(specs.len(), "spec"));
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

/// Computes `done * cells / total` rounded down, without overflow. `done` must not exceed `total`.
fn scale(done: usize, total: usize, cells: usize) -> usize {
    let wide = |value: usize| u128::try_from(value).unwrap_or(u128::MAX);
    let scaled = wide(done) * wide(cells) / wide(total).max(1);
    usize::try_from(scaled).unwrap_or(cells)
}

/// Property-testing framework each differential suite uses, keyed by language.
fn framework_of(language: &str) -> Option<&'static str> {
    match language.trim().to_ascii_lowercase().as_str() {
        "rust" => Some("proptest"),
        "typescript" | "javascript" => Some("fast-check"),
        "python" => Some("hypothesis"),
        "go" | "golang" => Some("rapid"),
        _ => None,
    }
}

/// Drops the directory of the program so CI paths do not crowd the table.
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

/// Renders the collapsed per-spec table, grouped by domain with failed specs first.
///
/// Rows are added while they fit `budget`. The rest are counted in a notice, and the
/// closing `</details>` is always part of the reserved size.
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

/// Module name without the `Specs.` root that every spec module shares.
fn display_module(module_name: &str) -> &str {
    module_name
        .strip_prefix("Specs.")
        .filter(|rest| !rest.is_empty())
        .unwrap_or(module_name)
}

/// Derives a domain label from a Lean module name.
///
/// A namespace segment between the root and the leaf (`Specs.RateLimit.TokenBucket`)
/// is authoritative. Otherwise the words of the leaf are matched against
/// [`DOMAIN_VOCABULARY`], and anything unmatched is `General`.
fn domain_of(module_name: &str) -> String {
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

/// Splits an identifier on `_`, `-` and `PascalCase` boundaries. Digits stay with the
/// word they follow, and an acronym ends before its last capital (`LWWRegister`).
fn split_words(identifier: &str) -> Vec<&str> {
    let mut words = Vec::new();
    let chars: Vec<(usize, char)> = identifier.char_indices().collect();
    let mut start = 0_usize;
    for (position, &(offset, c)) in chars.iter().enumerate() {
        if c == '_' || c == '-' {
            if start < offset {
                words.push(&identifier[start..offset]);
            }
            start = offset + c.len_utf8();
            continue;
        }
        let previous = position.checked_sub(1).map(|index| chars[index].1);
        let next = chars.get(position + 1).map(|&(_, following)| following);
        let after_lower = previous.is_some_and(|p| p.is_lowercase() || p.is_ascii_digit());
        let acronym_end =
            previous.is_some_and(char::is_uppercase) && next.is_some_and(char::is_lowercase);
        if c.is_uppercase() && (after_lower || acronym_end) && start < offset {
            words.push(&identifier[start..offset]);
            start = offset;
        }
    }
    if start < identifier.len() {
        words.push(&identifier[start..]);
    }
    words
}

/// Turns a namespace segment into a sentence-case label: `RateLimit` becomes `Rate limit`.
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
    let verb = if report.passed {
        "verified in"
    } else {
        "failed after"
    };
    if let Some(total) = report.total_duration_ms {
        parts.push(format!("{verb} {}", format_duration(total)));
    } else if !report.suites.is_empty() {
        let suites = report
            .suites
            .iter()
            .fold(0_u64, |sum, suite| sum.saturating_add(suite.duration_ms));
        parts.push(format!("suites ran for {}", format_duration(suites)));
    }
    let run_url = report.run_url.as_deref().and_then(safe_url);
    let commit = report
        .commit_sha
        .as_deref()
        .map(str::trim)
        .filter(|sha| is_commit_sha(sha));
    if let Some(sha) = commit {
        let short = &sha[..7];
        let repo_url = run_url.and_then(|url| url.split_once("/actions/runs/"));
        parts.push(match repo_url {
            Some((repo, _)) => format!(
                "commit <a href=\"{}/commit/{sha}\"><code>{short}</code></a>",
                repo.replace('&', "&amp;")
            ),
            None => format!("commit <code>{short}</code>"),
        });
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

fn is_commit_sha(sha: &str) -> bool {
    (7..=64).contains(&sha.len()) && sha.chars().all(|c| c.is_ascii_hexdigit())
}

/// Accepts an `http` or `https` URL that is safe to place in an `href` attribute.
fn safe_url(url: &str) -> Option<&str> {
    let url = url.trim();
    let has_scheme = url.starts_with("https://") || url.starts_with("http://");
    let is_plain = url.len() <= 300
        && url
            .chars()
            .all(|c| c.is_ascii_graphic() && !matches!(c, '"' | '\'' | '<' | '>' | '`'));
    (has_scheme && is_plain).then_some(url)
}

/// Formats milliseconds as `420ms`, `3.4s`, `2m 05s` or `1h 02m`.
fn format_duration(ms: u64) -> String {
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

/// Formats a count with thousands separators: `3000` becomes `3,000`.
fn group_digits(value: usize) -> String {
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

/// Formats `value` with `noun`, adding a plural `s` unless the value is one.
fn count(value: usize, noun: &str) -> String {
    let plural = if value == 1 { "" } else { "s" };
    format!("{} {noun}{plural}", group_digits(value))
}

/// Joins names as `A`, `A and B` or `A, B and C`.
fn join_words(names: &[&str]) -> String {
    match names {
        [] => String::new(),
        [only] => (*only).to_owned(),
        [rest @ .., last] => format!("{} and {last}", rest.join(", ")),
    }
}

/// Joins the first [`MAX_LISTED_NAMES`] items and counts the rest.
fn list_capped(items: impl Iterator<Item = String>, total: usize) -> String {
    let mut out = items.take(MAX_LISTED_NAMES).collect::<Vec<_>>().join(", ");
    if total > MAX_LISTED_NAMES {
        let _ = write!(out, " and {} more", group_digits(total - MAX_LISTED_NAMES));
    }
    out
}

/// Truncates `text` to at most `max_bytes` bytes without splitting a UTF-8 character.
fn truncate_bytes_utf8(text: &str, max_bytes: usize) -> &str {
    if text.len() <= max_bytes {
        return text;
    }
    let mut end = max_bytes;
    while !text.is_char_boundary(end) {
        end -= 1;
    }
    &text[..end]
}

/// Removes ANSI escape sequences and control characters other than newline and tab.
fn strip_ansi(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        if c == '\u{1b}' {
            match chars.next() {
                Some('[') => {
                    for follower in chars.by_ref() {
                        if ('@'..='~').contains(&follower) {
                            break;
                        }
                    }
                }
                Some(']') => {
                    for follower in chars.by_ref() {
                        if follower == '\u{7}' || follower == '\u{1b}' {
                            break;
                        }
                    }
                }
                _ => {}
            }
        } else if c == '\n' || c == '\t' || !c.is_control() {
            out.push(c);
        }
    }
    out
}

/// Returns a single-line copy of `text` without control characters, clipped to
/// `max_bytes` with an ASCII `...` suffix.
fn clip_inline(text: &str, max_bytes: usize) -> String {
    let cleaned = strip_ansi(text).replace(['\n', '\t'], " ");
    clip_line(cleaned.trim(), max_bytes)
}

/// Clips one line to `max_bytes` on a character boundary and marks the cut with `...`.
fn clip_line(line: &str, max_bytes: usize) -> String {
    if line.len() <= max_bytes {
        return line.to_owned();
    }
    let mut cut = truncate_bytes_utf8(line, max_bytes.saturating_sub(3))
        .trim_end()
        .to_owned();
    cut.push_str("...");
    cut
}

/// Escapes text for Markdown and HTML contexts. Entities also neutralize table pipes,
/// emphasis, links, `@mentions` and `#123` references.
fn escape_text(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '|' | '`' | '*' | '_' | '[' | ']' | '~' | '\\' | '#' | '@' => {
                let _ = write!(out, "&#{};", u32::from(c));
            }
            _ => out.push(c),
        }
    }
    out
}

/// Clips and escapes a value for running text, table cells included.
fn plain(value: &str, max_bytes: usize) -> String {
    escape_text(&clip_inline(value, max_bytes))
}

/// Renders a value as inline code: a backtick span when the value allows it, an escaped
/// `<code>` element otherwise.
fn code(value: &str, max_bytes: usize) -> String {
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

/// A log clipped to its head and tail.
struct LogExcerpt {
    body: String,
    shown: usize,
    total: usize,
}

/// Keeps the first quarter and the last three quarters of the byte and line budget,
/// with a one-line count of what was left out in between.
fn clip_log(log: &str, max_bytes: usize, max_lines: usize) -> LogExcerpt {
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

/// Takes cleaned lines while both budgets hold. Returns the lines and the bytes they
/// use, counting one newline each.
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

#[cfg(test)]
mod tests {
    use super::*;

    const MARKER: &str = "<!-- bluffproof-report -->";

    const SPEC_NAMES: [&str; 36] = [
        "TokenBucket",
        "LeakyBucket",
        "Gcra",
        "SlidingWindow",
        "CircuitBreaker",
        "AimdBackoff",
        "RetryBudget",
        "RaftVote",
        "TwoPhaseCommit",
        "LeaseLock",
        "QuorumRead",
        "LamportClock",
        "VectorClock",
        "HybridClock",
        "GCounter",
        "PnCounter",
        "OrSet",
        "LwwRegister",
        "Leb128",
        "Utf8Validator",
        "Base64",
        "Crc32",
        "JsonPointer",
        "JsonMergePatch",
        "Semver",
        "Ipv4Cidr",
        "HttpByteRange",
        "SnowflakeId",
        "Ulid",
        "DoubleEntryLedger",
        "RingBuffer",
        "LfuCache",
        "IntervalMerge",
        "ConsistentHash",
        "BloomFilter",
        "Pagination",
    ];

    fn spec(name: &str, index: usize) -> SpecReportEntry {
        SpecReportEntry {
            module_name: format!("Specs.{name}"),
            rel_path: format!("Specs/{name}.lean"),
            theorem_count: 4 + index % 4,
            example_count: 8 + index % 7,
            axioms: if index % 7 == 3 {
                vec![String::from("propext")]
            } else {
                Vec::new()
            },
            passed: true,
        }
    }

    fn suite(language: &str, command: &str, duration_ms: u64) -> SuiteReportEntry {
        SuiteReportEntry {
            language: String::from(language),
            command: String::from(command),
            passed: true,
            duration_ms,
            detail: String::new(),
        }
    }

    fn passing_report() -> VerifyReport {
        let specs: Vec<SpecReportEntry> = SPEC_NAMES
            .iter()
            .enumerate()
            .map(|(index, name)| spec(name, index))
            .collect();
        VerifyReport {
            passed: true,
            toolchain: String::from("leanprover/lean4:v4.36.0"),
            specs_total: specs.len(),
            specs_passed: specs.len(),
            theorems_verified: specs.iter().map(|s| s.theorem_count).sum(),
            examples_verified: specs.iter().map(|s| s.example_count).sum(),
            forbidden_scan: GateStatus::Passed,
            lake_build: GateStatus::Passed,
            kernel_check: GateStatus::Passed,
            axiom_audit: GateStatus::Passed,
            oracle_parity: GateStatus::Passed,
            failure_excerpt: None,
            specs,
            suites: vec![
                suite("Rust", "cargo test --locked --workspace", 3_412),
                suite(
                    "TypeScript",
                    "/home/runner/work/app/app/node_modules/.bin/vitest run",
                    2_180,
                ),
                suite("Go", "go test -v ./...", 420),
                suite("Python", "pytest", 4_870),
            ],
            total_duration_ms: Some(48_230),
            commit_sha: Some(String::from("a1b2c3d4e5f60718293a4b5c6d7e8f9012345678")),
            run_url: Some(String::from(
                "https://github.com/acme/limiter/actions/runs/7350012345",
            )),
        }
    }

    const FAST_CHECK_LOG: &str = "\u{1b}[31m FAIL \u{1b}[39m tests/lean_oracle_token_bucket.test.ts > token bucket > matches the Lean oracle\nError: Property failed after 37 tests\n{ seed: -1819918769, path: \"36:2:1\", endOnFailure: true }\nCounterexample: [{\"capacity\":5,\"refillPerTick\":1,\"requests\":[{\"id\":0,\"cost\":5,\"at\":0},{\"id\":1,\"cost\":1,\"at\":1}]}]\nShrunk 4 time(s)\nGot error: AssertionError: expected { allowedCount: 1, ...(2) } to strictly equal { allowedCount: 2, ...(2) }\n\n- Expected\n+ Received\n\n  Object {\n-   \"allowedCount\": 2,\n+   \"allowedCount\": 1,\n    \"deniedCount\": 0,\n  }\n\n Test Files  1 failed | 17 passed (18)\n";

    fn suite_failure_report() -> VerifyReport {
        let mut report = passing_report();
        report.passed = false;
        report.suites[1].passed = false;
        report.suites[1].detail = String::from(FAST_CHECK_LOG);
        report.failure_excerpt = Some(format!(
            "TypeScript ({}):\n{FAST_CHECK_LOG}",
            report.suites[1].command
        ));
        report
    }

    fn lake_failure_report() -> VerifyReport {
        VerifyReport {
            toolchain: String::from("leanprover/lean4:v4.36.0"),
            specs_total: 36,
            forbidden_scan: GateStatus::Passed,
            lake_build: GateStatus::Failed,
            failure_excerpt: Some(String::from(
                "lake build --wfail failed:\n✖ [14/74] Building Specs.TokenBucket\nerror: Specs/TokenBucket.lean:212:8: unsolved goals\ncase succ\nn : Nat\n⊢ refill (n + 1) ≤ capacity\nerror: Lean exited with code 1\nSome required targets logged failures:\n- Specs.TokenBucket\nerror: build failed\n",
            )),
            total_duration_ms: Some(9_300),
            ..VerifyReport::default()
        }
    }

    fn count_of(haystack: &str, needle: &str) -> usize {
        haystack.matches(needle).count()
    }

    fn assert_well_formed(comment: &str) {
        assert!(
            comment.len() <= MAX_COMMENT_CHARS,
            "bytes: {}",
            comment.len()
        );
        assert!(comment.chars().count() <= MAX_COMMENT_CHARS);
        assert_eq!(
            count_of(comment, "<details"),
            count_of(comment, "</details>"),
            "unbalanced <details>"
        );
        let fences = comment
            .lines()
            .filter(|line| line.trim_start_matches("> ").starts_with("```"))
            .count();
        assert_eq!(fences % 2, 0, "unbalanced code fences");
        for banned in [
            '\u{2014}', '\u{2026}', '\u{201c}', '\u{201d}', '\u{2018}', '\u{2019}',
        ] {
            assert!(!strip_fences(comment).contains(banned), "banned {banned:?}");
        }
    }

    /// Drops fenced code so prose checks do not trip on quoted logs.
    fn strip_fences(comment: &str) -> String {
        let mut inside = false;
        let mut out = String::new();
        for line in comment.lines() {
            if line.trim_start_matches("> ").starts_with("```") {
                inside = !inside;
            } else if !inside {
                out.push_str(line);
                out.push('\n');
            }
        }
        out
    }

    #[test]
    fn clean_pass_renders_strip_scorecard_matrix_and_footer() {
        let comment = render_pr_comment(&passing_report(), MARKER);
        assert_well_formed(&comment);
        assert!(comment.starts_with(
            "<!-- bluffproof-report -->\n### ✅ Bluffproof verified · 36 of 36 specs\n"
        ));
        assert!(comment.contains(
            "<kbd>✓ Forbidden Scan</kbd> → <kbd>✓ Lake Build</kbd> → <kbd>✓ Kernel Check</kbd> → <kbd>✓ Axiom Audit</kbd> → <kbd>✓ Oracle Parity</kbd> ∎\n"
        ));
        assert!(comment.contains("| **Specs verified** | **36 / 36** | `████████████` 100% · "));
        assert!(comment.contains("0 `sorry` · 31 of 36 specs axiom-free · `propext` in 5"));
        assert!(comment.contains("✓ Rust `proptest` 3.4s"));
        assert!(comment.contains("✓ TypeScript `fast-check` 2.1s"));
        assert!(comment.contains("✓ Go `rapid` 420ms"));
        assert!(comment.contains("✓ Python `hypothesis` 4.8s"));
        assert!(comment.contains("| **Differential suites** | **4 / 4** |"));
        assert!(!comment.contains("[!CAUTION]"));
        assert!(!comment.contains("<details open>"));
        assert!(comment.ends_with(
            "<sub>Lean toolchain <code>leanprover/lean4:v4.36.0</code> · verified in 48.2s · commit <a href=\"https://github.com/acme/limiter/commit/a1b2c3d4e5f60718293a4b5c6d7e8f9012345678\"><code>a1b2c3d</code></a> · <a href=\"https://github.com/acme/limiter/actions/runs/7350012345\">CI run</a></sub>\n"
        ));
    }

    #[test]
    fn clean_pass_matrix_lists_every_spec_grouped_by_domain() {
        let comment = render_pr_comment(&passing_report(), MARKER);
        assert!(comment.contains("<summary><b>Specification matrix</b> · 36 specs · "));
        for name in SPEC_NAMES {
            assert_eq!(count_of(&comment, &format!("| `{name}` |")), 1, "{name}");
        }
        assert!(comment.contains("| **Rate limiting** | `Gcra` | "));
        assert!(comment.contains("|  | `LeakyBucket` | "));
        assert!(comment.contains("| **General** | `Pagination` | "));
        let rate = comment.find("**Rate limiting**").unwrap_or(usize::MAX);
        let general = comment.find("**General**").unwrap_or(0);
        assert!(rate < general, "General sorts last");
        assert!(comment.contains("| `propext` | ✓ |"));
        assert!(comment.contains("| none | ✓ |"));
    }

    #[test]
    fn pass_without_suites_warns_and_omits_the_proof_mark() {
        let mut report = passing_report();
        report.oracle_parity = GateStatus::Pending;
        report.suites.clear();
        let comment = render_pr_comment(&report, MARKER);
        assert_well_formed(&comment);
        assert!(comment.contains("<kbd>○ Oracle Parity</kbd>\n"));
        assert!(!comment.contains('∎'));
        assert!(comment.contains("> [!WARNING]\n> No differential suite ran."));
        assert!(comment.contains("| **Differential suites** | **0 / 0** | none detected |"));
    }

    #[test]
    fn suite_failure_shows_caution_failing_row_and_counterexample() {
        let comment = render_pr_comment(&suite_failure_report(), MARKER);
        assert_well_formed(&comment);
        assert!(comment.starts_with(
            "<!-- bluffproof-report -->\n### ❌ Bluffproof verification failed · Oracle Parity\n"
        ));
        assert!(comment.contains(
            "> [!CAUTION]\n> **Oracle Parity failed.**\n> 1 of 4 differential suites failed: **TypeScript**.\n> The Lean gates passed for all 36 specs.\n"
        ));
        assert!(comment.contains("<kbd>✓ Axiom Audit</kbd> → <kbd><b>✗ Oracle Parity</b></kbd>\n"));
        assert!(!comment.contains('∎'));
        assert!(comment.contains(
            "| ✗ **TypeScript** `fast-check` | suite · 2.1s | `vitest run` exited with a failure |"
        ));
        assert!(comment.contains("<details open>\n<summary><b>Counterexample</b> · TypeScript suite</summary>\n\n```diff\n"));
        assert!(comment.contains("! FAIL  tests/lean_oracle_token_bucket.test.ts"));
        assert!(comment.contains("! Counterexample: [{\"capacity\":5,"));
        assert!(comment.contains("-   \"allowedCount\": 2,\n+   \"allowedCount\": 1,\n"));
        assert!(!comment.contains('\u{1b}'), "ANSI escapes are stripped");
        assert_eq!(
            count_of(&comment, "<details open>"),
            1,
            "joined excerpt is not repeated"
        );
        assert!(comment.contains("> [!TIP]\n> Reproduce locally with the same five gates CI ran:\n>\n> ```sh\n> bluffproof verify\n> ```\n"));
        let table = comment.find("| Failing check |").unwrap_or(usize::MAX);
        let matrix = comment
            .find("<summary><b>Specification matrix")
            .unwrap_or(0);
        assert!(
            table < matrix,
            "failing rows come before the collapsed matrix"
        );
        assert!(comment.contains("failed after 48.2s"));
    }

    #[test]
    fn lake_build_failure_names_the_gate_the_module_and_a_spec_command() {
        let comment = render_pr_comment(&lake_failure_report(), MARKER);
        assert_well_formed(&comment);
        assert!(comment.contains("### ❌ Bluffproof verification failed · Lake Build\n"));
        assert!(comment.contains("> **Lake Build failed.**\n> 0 of 36 specs verified. Later stages did not run.\n> The first errors point at `Specs.TokenBucket`.\n"));
        assert!(comment.contains(
            "<kbd>✓ Forbidden Scan</kbd> → <kbd><b>✗ Lake Build</b></kbd> → <kbd>○ Kernel Check</kbd> → <kbd>○ Axiom Audit</kbd> → <kbd>○ Oracle Parity</kbd>\n"
        ));
        assert!(comment.contains("| ✗ **Lake Build** | gate | `lake build --wfail` reported an error or a warning · `Specs.TokenBucket` |"));
        assert!(comment.contains("<summary><b>Diagnostics</b> · Lake Build</summary>"));
        assert!(comment.contains(
            "```diff\n! error: Specs/TokenBucket.lean:212:8: unsolved goals\n! case succ\n! n : Nat\n! ⊢ refill (n + 1) ≤ capacity\n! error: Lean exited with code 1\n! error: build failed\n```\n"
        ));
        assert!(comment.contains("> bluffproof verify --spec Specs.TokenBucket\n"));
        assert!(comment.contains("| **Specs verified** | **0 / 36** | `░░░░░░░░░░░░` 0% |"));
        assert!(comment.contains("0 `sorry` · axiom audit not run"));
        assert!(comment.contains("| **Differential suites** | **0 / 0** | not run |"));
        assert!(!comment.contains("Specification matrix"));
    }

    #[test]
    fn failure_without_a_failed_gate_names_the_stage_where_the_run_stopped() {
        let mut report = passing_report();
        report.passed = false;
        report.oracle_parity = GateStatus::Pending;
        report.suites.clear();
        report.failure_excerpt = Some(String::from(
            "compiled Lean oracle binary not found under formal/.lake/build/bin",
        ));
        let comment = render_pr_comment(&report, MARKER);
        assert_well_formed(&comment);
        assert!(comment.contains("failed · Oracle Parity\n"));
        assert!(
            comment
                .contains("> **The pipeline stopped before Oracle Parity.**\n> Cause: `compiled Lean oracle binary not found under formal/.lake/build/bin`\n")
        );
        assert!(
            comment
                .contains("| ✗ **Oracle Parity** | gate | no suite ran because the compiled Lean oracle was not available |")
        );

        let mut require_suites = passing_report();
        require_suites.passed = false;
        require_suites.oracle_parity = GateStatus::Failed;
        require_suites.suites.clear();
        require_suites.failure_excerpt = Some(String::from(
            "no differential test suites were detected (--require-suites)",
        ));
        let comment = render_pr_comment(&require_suites, MARKER);
        assert_well_formed(&comment);
        assert!(comment.contains("failed · Oracle Parity\n"));
        assert!(comment.contains("> **Oracle Parity failed.**\n"));
        assert!(comment.contains("no differential test suite ran (`--require-suites`)"));

        let discovery = VerifyReport {
            forbidden_scan: GateStatus::Passed,
            failure_excerpt: Some(String::from(
                "Spec discovery failed:\nno matching spec modules discovered under formal/Specs",
            )),
            ..VerifyReport::default()
        };
        let comment = render_pr_comment(&discovery, MARKER);
        assert_well_formed(&comment);
        assert!(comment.contains(
            "> **The pipeline stopped before Lake Build.**\n> Cause: `no matching spec modules discovered under formal/Specs`\n"
        ));
        assert!(comment.contains("spec discovery stopped the run before the build"));
    }

    #[test]
    fn failed_spec_rows_stay_outside_collapsed_details() {
        let mut report = passing_report();
        report.passed = false;
        report.axiom_audit = GateStatus::Failed;
        report.specs_passed = 35;
        report.specs[2].passed = false;
        report.specs[2].axioms = vec![String::from("sorryAx")];
        report.suites.clear();
        report.failure_excerpt = Some(String::from(
            "Axiom audit failed:\nsorryAx detected in Lean axiom audit output",
        ));
        let comment = render_pr_comment(&report, MARKER);
        assert_well_formed(&comment);
        assert!(comment.contains("> 1 of 36 specs failed: `Specs.Gcra`.\n"));
        let row = "| ✗ `Specs.Gcra` | spec · Rate limiting | ";
        let position = comment.find(row).unwrap_or(usize::MAX);
        let first_details = comment.find("<details").unwrap_or(0);
        assert!(
            position < first_details,
            "failed spec row precedes every <details>"
        );
        assert!(
            comment.contains("| **Rate limiting** | `Gcra` | 6 | 10 | `sorryAx` | ✗ **failed** |")
        );
        assert!(comment.contains("> bluffproof verify --spec Specs.Gcra\n"));
        assert!(comment.contains("| **Specs verified** | **35 / 36** | `███████████░` 97% · "));
    }

    #[test]
    fn json_counterexample_record_becomes_a_diff() {
        let mut report = suite_failure_report();
        report.suites[1].detail = String::from(
            "{\"spec\":\"TokenBucket\",\"input\":{\"capacity\":5},\"expected\":{\"allowed\":true},\"actual\":{\"allowed\":false}}",
        );
        let comment = render_pr_comment(&report, MARKER);
        assert_well_formed(&comment);
        assert!(comment.contains(
            "```diff\n! spec: \"TokenBucket\"\n! input: {\"capacity\":5}\n- expected: {\"allowed\":true}\n+ actual: {\"allowed\":false}\n```\n"
        ));

        report.suites[1].detail =
            String::from("{\"error\":\"oracle closed the pipe\",\"code\":32}");
        let comment = render_pr_comment(&report, MARKER);
        assert!(comment.contains("<summary><b>Failure log</b> · TypeScript suite</summary>\n\n```json\n{\n  \"code\": 32,\n"));
    }

    #[test]
    fn framework_banners_are_recognized_as_counterexamples() {
        let proptest = "thread 'prop_matches_oracle' panicked at tests/gcra.rs:88:9:\nTest failed: oracle mismatch.\nminimal failing input: input = Request {\n    burst: 1,\n    at: 0,\n}\n\tsuccesses: 12\n";
        let evidence = extract_evidence(proptest);
        assert!(evidence.counterexample);
        assert_eq!(
            evidence.lines[0],
            "! thread 'prop_matches_oracle' panicked at tests/gcra.rs:88:9:"
        );
        assert_eq!(
            evidence.lines[1],
            "! minimal failing input: input = Request {"
        );
        assert_eq!(evidence.lines[2], "!     burst: 1,");

        let hypothesis = "Falsifying example: test_matches_oracle(\n    payload={'capacity': 0},\n)\nE   AssertionError: assert {'ok': False} == {'ok': True}\n";
        let evidence = extract_evidence(hypothesis);
        assert!(evidence.counterexample);
        assert_eq!(evidence.lines.len(), 3);
        assert_eq!(
            evidence.lines[2],
            "! E   AssertionError: assert {'ok': False} == {'ok': True}"
        );

        let rust_assert = "assertion `left == right` failed: oracle mismatch\n  left: Decision { allowed: false }\n right: Decision { allowed: true }\n";
        let evidence = extract_evidence(rust_assert);
        assert_eq!(evidence.lines[1], "- left: Decision { allowed: false }");
        assert_eq!(evidence.lines[2], "+ right: Decision { allowed: true }");

        let quiet = extract_evidence("everything is fine\nnothing to see\n");
        assert!(quiet.lines.is_empty() && !quiet.counterexample);
    }

    fn huge_report(filler: &str) -> VerifyReport {
        let specs: Vec<SpecReportEntry> = (1..=600)
            .map(|i| SpecReportEntry {
                module_name: format!(
                    "Specs.Überprüfung証明{filler}VeryLongSpecificationModuleNumber{i}"
                ),
                rel_path: format!("Specs/Module{i}.lean"),
                theorem_count: 5,
                example_count: 2,
                axioms: vec![String::from("propext"), String::from("Classical.choice")],
                passed: i % 97 != 0,
            })
            .collect();
        let noisy_line = format!("{filler}日本語のログ 🚀 error: mismatch {filler}\n");
        let mut report = passing_report();
        report.passed = false;
        report.specs_total = specs.len();
        report.specs_passed = specs.iter().filter(|s| s.passed).count();
        report.specs = specs;
        for suite in &mut report.suites {
            suite.passed = false;
            suite.detail = noisy_line.repeat(40_000);
        }
        report.failure_excerpt = Some(noisy_line.repeat(60_000));
        report
    }

    #[test]
    fn huge_reports_stay_under_the_cap_on_every_character_alignment() {
        for filler in ["", "a", "ab", "abc", "é", "証", "🚀", "a🚀é証"] {
            let report = huge_report(filler);
            let comment = render_pr_comment(&report, MARKER);
            assert_well_formed(&comment);
            assert!(comment.starts_with("<!-- bluffproof-report -->\n### ❌"));
            assert!(comment.contains("> [!CAUTION]\n"));
            assert!(comment.contains("> bluffproof verify\n"));
            assert!(comment.contains("not listed, to keep this comment under GitHub's size limit"));
            assert!(comment.contains("<summary><b>Specification matrix</b> · showing "));
            assert!(
                comment.trim_end().ends_with("</sub>"),
                "footer survives truncation"
            );
            assert!(
                comment.len() > MAX_COMMENT_CHARS / 2,
                "budget is used, not wasted"
            );
        }
    }

    #[test]
    fn cap_holds_across_spec_counts_and_excerpt_sizes() {
        for specs in [0_usize, 1, 36, 300, 520, 600, 5_000] {
            for excerpt_chars in [0_usize, 1, 4_000, 250_000] {
                let mut report = huge_report("é");
                report.specs.truncate(specs.min(600));
                while report.specs.len() < specs {
                    report.specs.push(spec("LateArrival証", report.specs.len()));
                }
                report.specs_total = specs;
                report.suites.truncate(excerpt_chars % 3);
                report.failure_excerpt = Some("🚀".repeat(excerpt_chars));
                let comment = render_pr_comment(&report, MARKER);
                assert_well_formed(&comment);
                assert!(comment.trim_end().ends_with("</sub>"));
                report.passed = true;
                assert_well_formed(&render_pr_comment(&report, MARKER));
            }
        }
    }

    #[test]
    fn truncated_matrix_survives_every_budget_alignment() {
        let mut report = passing_report();
        report.specs = (0..2_000)
            .map(|index| spec(&format!("Module{index}"), index))
            .collect();
        report.specs_total = 2_000;
        report.specs_passed = 2_000;
        for shift in 0..=160 {
            // Each extra toolchain byte moves the matrix budget by one byte.
            report.toolchain = "x".repeat(shift % 80 + 1);
            report.specs[0].module_name = format!("Specs.Module0{}", "y".repeat(shift / 4));
            let comment = render_pr_comment(&report, MARKER);
            assert_well_formed(&comment);
            assert!(
                comment.contains("<summary><b>Specification matrix</b> · showing "),
                "matrix dropped at shift {shift}"
            );
            assert!(comment.contains("more specs not listed"), "shift {shift}");
            assert!(MAX_COMMENT_CHARS - comment.len() < 64, "shift {shift}");
        }
    }

    #[test]
    fn joined_suite_excerpt_is_not_repeated_when_the_first_suite_printed_nothing() {
        let mut report = suite_failure_report();
        report.suites[0].passed = false;
        report.failure_excerpt = Some(format!(
            "Rust (cargo test --locked --workspace):\n\n\nTypeScript ({}):\n{FAST_CHECK_LOG}",
            report.suites[1].command
        ));
        let comment = render_pr_comment(&report, MARKER);
        assert_well_formed(&comment);
        assert_eq!(count_of(&comment, "<details open>"), 1);
        assert!(
            comment.contains("> 2 of 4 differential suites failed: **Rust**, **TypeScript**.\n")
        );
    }

    #[test]
    fn six_hundred_passing_specs_keep_the_closing_tags_and_footer() {
        let mut report = huge_report("証🚀");
        report.passed = true;
        report.failure_excerpt = None;
        for spec in &mut report.specs {
            spec.passed = true;
        }
        for suite in &mut report.suites {
            suite.passed = true;
            suite.detail.clear();
        }
        let comment = render_pr_comment(&report, MARKER);
        assert_well_formed(&comment);
        let notice = comment.find("more specs not listed").unwrap_or(usize::MAX);
        let close = comment.rfind("</details>").unwrap_or(0);
        let footer = comment.rfind("<sub>Lean toolchain").unwrap_or(0);
        assert!(notice < close && close < footer);
        assert!(
            MAX_COMMENT_CHARS - comment.len() < 400,
            "rows fill the budget"
        );
    }

    #[test]
    fn hostile_strings_cannot_break_tables_fences_or_mentions() {
        let mut report = suite_failure_report();
        report.specs[0].module_name = String::from("Specs.Bad|Name`<script>");
        report.specs[0].passed = false;
        report.suites[1].language = String::from("Type|Script @octocat <b>");
        report.suites[1].detail =
            String::from("```\nerror: fence breaker\n````\n</details>\n\u{1b}]0;title\u{7}done\n");
        report.toolchain = String::from("lean\n<img src=x>");
        report.run_url = Some(String::from("javascript:alert(1)"));
        report.commit_sha = Some(String::from("not-a-sha"));
        let comment = render_pr_comment(&report, MARKER);
        assert!(comment.len() <= MAX_COMMENT_CHARS);
        assert!(!comment.contains("<script>") && !comment.contains("<img"));
        assert!(!comment.contains("@octocat") && !comment.contains("javascript:"));
        assert!(comment.contains("<code>Specs.Bad&#124;Name&#96;&lt;script&gt;</code>"));
        assert!(comment.contains("**Type&#124;Script &#64;octocat &lt;b&gt;**"));
        assert!(
            comment
                .contains("`````text\n```\nerror: fence breaker\n````\n</details>\ndone\n`````\n")
        );
        assert!(
            comment
                .contains("<sub>Lean toolchain <code>lean &lt;img src=x&gt;</code> · failed after")
        );
        assert!(!comment.contains("commit"));
        assert!(
            !comment.contains("> bluffproof verify --spec"),
            "unsafe names never reach a shell command"
        );
    }

    #[test]
    fn custom_marker_is_trimmed_and_stays_on_line_one() {
        let comment = render_pr_comment(&passing_report(), "  <!-- team-a:lean -->\n");
        assert!(comment.starts_with("<!-- team-a:lean -->\n### ✅"));
        assert!(!comment.contains(MARKER));
        assert!(render_markdown(&passing_report()).starts_with("<!-- bluffproof-report -->\n"));
        assert!(
            render_pr_comment(&suite_failure_report(), "<!-- x -->")
                .starts_with("<!-- x -->\n### ❌")
        );
    }

    #[test]
    fn oversized_marker_yields_to_the_size_cap() {
        let marker = "証".repeat(MAX_COMMENT_CHARS);
        let comment = render_pr_comment(&huge_report("é"), &marker);
        assert!(comment.len() <= MAX_COMMENT_CHARS);
        assert!(comment.chars().all(|c| c == '証' || c == '\n'));

        let near = format!("<!-- {} -->", "m".repeat(MAX_COMMENT_CHARS - 2_000));
        let comment = render_pr_comment(&huge_report("é"), &near);
        assert!(comment.len() <= MAX_COMMENT_CHARS);
        assert!(comment.starts_with(&format!("{near}\n### ❌")));
    }

    #[test]
    fn truncate_bytes_utf8_never_splits_a_character() {
        let sample = "aé証🚀";
        for max in 0..=sample.len() + 2 {
            let cut = truncate_bytes_utf8(sample, max);
            assert!(cut.len() <= max && sample.starts_with(cut));
        }
        assert_eq!(truncate_bytes_utf8(sample, 2), "a");
        assert_eq!(truncate_bytes_utf8(sample, 6), "aé証");
        assert_eq!(clip_line("証証証証", 9), "証証...");
        assert_eq!(clip_inline("  a\n\tb\u{1b}[1mc\u{1b}[0m  ", 40), "a  bc");
    }

    #[test]
    fn durations_counts_and_bars_are_formatted_for_scanning() {
        assert_eq!(format_duration(0), "0ms");
        assert_eq!(format_duration(420), "420ms");
        assert_eq!(format_duration(3_449), "3.4s");
        assert_eq!(format_duration(59_999), "59.9s");
        assert_eq!(format_duration(125_000), "2m 05s");
        assert_eq!(format_duration(3_725_000), "1h 02m");
        assert_eq!(format_duration(u64::MAX), "5124095576030h 25m");
        assert_eq!(group_digits(0), "0");
        assert_eq!(group_digits(999), "999");
        assert_eq!(group_digits(1_000), "1,000");
        assert_eq!(group_digits(1_234_567), "1,234,567");
        assert_eq!(count(1, "spec"), "1 spec");
        assert_eq!(count(2_000, "spec"), "2,000 specs");
        assert_eq!(join_words(&["A", "B", "C"]), "A, B and C");

        let mut report = passing_report();
        report.specs_total = 600;
        report.specs_passed = 1;
        assert!(specs_evidence(&report).starts_with("`█░░░░░░░░░░░` 0%"));
        report.specs_passed = 599;
        assert!(specs_evidence(&report).starts_with("`███████████░` 99%"));
        report.specs_passed = usize::MAX;
        report.specs_total = usize::MAX;
        assert!(specs_evidence(&report).starts_with("`████████████` 100%"));
    }

    #[test]
    fn domains_come_from_namespaces_then_vocabulary_then_general() {
        assert_eq!(domain_of("Specs.TokenBucket"), "Rate limiting");
        assert_eq!(domain_of("Specs.CircuitBreaker"), "Resilience");
        assert_eq!(domain_of("Specs.TwoPhaseCommit"), "Coordination");
        assert_eq!(domain_of("Specs.VectorClock"), "Logical clocks");
        assert_eq!(domain_of("Specs.GCounter"), "CRDTs");
        assert_eq!(domain_of("Specs.OrSet"), "CRDTs");
        assert_eq!(domain_of("Specs.LWWRegister"), "CRDTs");
        assert_eq!(domain_of("Specs.Utf8Validator"), "Encoding");
        assert_eq!(domain_of("Specs.JsonMergePatch"), "Data formats");
        assert_eq!(domain_of("Specs.Ipv4Cidr"), "Networking");
        assert_eq!(domain_of("Specs.SnowflakeId"), "Identifiers");
        assert_eq!(domain_of("Specs.DoubleEntryLedger"), "Ledgers and money");
        assert_eq!(domain_of("Specs.ring_buffer"), "Data structures");
        assert_eq!(domain_of("Specs.Billing.ProrationRule"), "Billing");
        assert_eq!(domain_of("Specs.RateLimit.TokenBucket"), "Rate limit");
        assert_eq!(domain_of("Specs.HTTPCache.Etag"), "HTTP cache");
        assert_eq!(domain_of("Specs.ShoppingCart"), "General");
        assert_eq!(domain_of("Payments.Refund"), "Payments");
        assert_eq!(domain_of(""), "General");
        assert_eq!(split_words("LWWRegister"), ["LWW", "Register"]);
        assert_eq!(split_words("Ipv4Cidr"), ["Ipv4", "Cidr"]);
    }

    #[test]
    fn clip_log_keeps_head_and_tail_within_the_byte_budget() {
        let text = (1..=5_000).fold(String::new(), |mut acc, i| {
            let _ = writeln!(acc, "line {i} 証");
            acc
        });
        let log = clip_log(&text, 1_000, 40);
        assert!(log.body.len() <= 1_000);
        assert_eq!(log.total, 5_000);
        assert!(log.shown <= 40 && log.shown > 20);
        assert!(log.body.starts_with("line 1 証\n"));
        assert!(log.body.ends_with("line 5000 証"));
        assert!(log.body.contains(&format!(
            "[{} lines omitted]",
            group_digits(5_000 - log.shown)
        )));

        let short = clip_log("a\nb\n", 1_000, 40);
        assert_eq!(
            (short.body.as_str(), short.shown, short.total),
            ("a\nb", 2, 2)
        );

        let wide = clip_log(&"x".repeat(5_000), 1_000, 40);
        assert!(wide.body.len() <= 1_000);
    }

    #[test]
    fn json_keeps_camel_case_keys_and_accepts_reports_without_metadata() {
        let json = serde_json::to_value(passing_report()).unwrap_or_default();
        assert_eq!(json["specsPassed"], 36);
        assert_eq!(json["theoremsVerified"], 198);
        assert_eq!(json["forbiddenScan"], "passed");
        assert_eq!(json["totalDurationMs"], 48_230);
        assert_eq!(json["specs"][0]["moduleName"], "Specs.TokenBucket");

        let bare = serde_json::to_string(&VerifyReport::default()).unwrap_or_default();
        assert!(!bare.contains("totalDurationMs") && !bare.contains("commitSha"));
        assert!(!bare.contains("runUrl"));
        let parsed: VerifyReport = serde_json::from_str(&bare).unwrap_or_else(|_| passing_report());
        assert!(!parsed.passed && parsed.commit_sha.is_none());
        assert_eq!(parsed.lake_build, GateStatus::Pending);
    }

    #[test]
    fn human_summary_renders_status_counts_and_failure_details() {
        let text = render_human(&suite_failure_report());
        assert!(text.starts_with("bluffproof verify FAILED: 36/36 specs, 198 theorems, "));
        assert!(text.contains("  [ok] Rust (3412ms): cargo test --locked --workspace\n"));
        assert!(text.contains("  [FAIL] TypeScript (2180ms): "));
        assert!(text.contains("\nFailure details:\nTypeScript ("));
    }
}
