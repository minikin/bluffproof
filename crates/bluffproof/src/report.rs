//! Report model and renderers for `bluffproof verify`.
//!
//! The Markdown renderer targets GitHub pull request comments and `$GITHUB_STEP_SUMMARY`.
//! GitHub strips `<style>`, `<script>` and inline CSS in both places, so the layout uses
//! only GFM tables, alert blocks, `<details>`, `<kbd>`, `<sub>` and fenced code.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;
use std::str::FromStr;

use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::diagnostics::{
    self, Counterexample, Diagnostic, Failure, MAX_OUTPUT, ModelValue, SCHEMA_VERSION, Shrink,
    SuiteFacts, parse_value,
};

use crate::gherkin::inputs::code::CodeConstants;
use crate::proof_cache::Source;
use crate::strength::{self, SpecStrength};
use crate::verify::RouteInputs;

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
const PROOF_ONLY_SUCCESS: &str = "Lean proofs passed. Oracle parity skipped.";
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum OutputFormat {
    Human,
    Json,
    Markdown,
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

pub(crate) fn validate_comment_marker(marker: &str) -> Result<String, String> {
    let trimmed = marker.trim();
    if trimmed.is_empty() || trimmed.contains(['\r', '\n']) {
        return Err(String::from(
            "invalid --comment-marker: expected a single-line non-empty HTML comment",
        ));
    }
    let Some(inner) = trimmed
        .strip_prefix("<!--")
        .and_then(|rest| rest.strip_suffix("-->"))
    else {
        return Err(String::from(
            "invalid --comment-marker: expected a single-line non-empty HTML comment",
        ));
    };
    if inner.trim().is_empty() || inner.contains("-->") {
        return Err(String::from(
            "invalid --comment-marker: expected a non-empty single HTML comment body",
        ));
    }
    Ok(trimmed.to_owned())
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) enum GateStatus {
    #[default]
    Pending,
    Passed,
    Failed,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct SpecReportEntry {
    pub(crate) module_name: String,
    pub(crate) rel_path: String,
    pub(crate) theorem_count: usize,
    pub(crate) example_count: usize,
    pub(crate) axioms: Vec<String>,
    pub(crate) passed: bool,
    /// How many of the report's comparisons are about this spec.
    #[serde(default)]
    pub(crate) comparisons: usize,
}

/// What a consumer may conclude from a run.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum Decision {
    /// The proofs hold and the implementation agreed with the model wherever they were compared.
    Passed,
    /// The project is wrong or incomplete.
    Failed,
    /// The proofs hold, and nothing says the implementation follows them.
    NotChecked,
    /// The run could not judge the project.
    #[default]
    Error,
}

impl Decision {
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::Passed => "passed",
            Self::Failed => "failed",
            Self::NotChecked => "not_checked",
            Self::Error => "error",
        }
    }
}

// These labels are interned by the deserializer rather than borrowed from the report.
type ComparisonMode = &'static str;

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct SuiteReportEntry {
    pub(crate) language: String,
    pub(crate) command: String,
    pub(crate) passed: bool,
    pub(crate) duration_ms: u64,
    pub(crate) detail: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) oracle_replies: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) suite_reported_comparisons: Option<usize>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "deserialize_comparison_mode"
    )]
    pub(crate) comparison_mode: Option<ComparisonMode>,
}

fn deserialize_comparison_mode<'de, D: serde::Deserializer<'de>>(
    deserializer: D,
) -> Result<Option<&'static str>, D::Error> {
    let mode = Option::<String>::deserialize(deserializer)?;
    match mode.as_deref() {
        None => Ok(None),
        Some("suite_reported") => Ok(Some("suite_reported")),
        Some("suite_assertions") => Ok(Some("suite_assertions")),
        Some("runner") => Ok(Some("runner")),
        Some(other) => Err(serde::de::Error::unknown_variant(
            other,
            &["suite_reported", "suite_assertions", "runner"],
        )),
    }
}

/// The `OpenSpec` capabilities a run checked, and what it did not check.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct OpenSpecReport {
    pub(crate) capabilities: Vec<String>,
    pub(crate) unverified_capabilities: Vec<String>,
    pub(crate) changes: Vec<String>,
    pub(crate) pending_changes: Vec<String>,
}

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

/// A `@range` of a checked feature.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct RangeReport {
    /// The spec module.
    pub(crate) spec: String,
    pub(crate) field: String,
    pub(crate) min: i64,
    pub(crate) max: i64,
    /// Whether the feature has the field in its input, its output or both.
    pub(crate) input: bool,
    pub(crate) output: bool,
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
fn range_lines(ranges: &[RangeReport]) -> Vec<String> {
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

fn counted(count: usize, noun: &str) -> String {
    let end = if count == 1 { "" } else { "s" };
    format!("{} {noun}{end}", group_digits(count))
}

/// One line on the constants from the code, or `None` when no spec looked for any.
fn code_summary(specs: &[CodeConstants]) -> Option<String> {
    let sum = |count: fn(&CodeConstants) -> usize| specs.iter().map(count).sum::<usize>();
    let (numbers, texts) = (sum(|spec| spec.numbers), sum(|spec| spec.texts));
    let mut out = format!(
        "{} and {} gave {} more inputs",
        counted(numbers, "number"),
        counted(texts, "text"),
        group_digits(sum(|spec| spec.inputs)),
    );
    for (count, label) in [
        (sum(|spec| spec.left_out), "constant"),
        (sum(|spec| spec.skipped_files), "file"),
    ] {
        if count > 0 {
            let _ = write!(out, "; {} left out", counted(count, label));
        }
    }
    for (count, what) in [
        (sum(|spec| spec.partly_tried), "not tried"),
        (
            sum(|spec| spec.near_partly_tried),
            "without the numbers next to them",
        ),
    ] {
        if count > 0 {
            let _ = write!(
                out,
                "; {} {what} in every field",
                counted(count, "constant")
            );
        }
    }
    (!specs.is_empty()).then_some(out)
}

/// What the proof cache did in a run that used one.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct ProofCacheReport {
    /// Whether the build, the kernel check and the audits were skipped.
    pub(crate) used: bool,
    /// Whether this run recorded its result.
    pub(crate) stored: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) source: Option<Source>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) key: Option<String>,
    /// How many modules the kernel did not check again because they and all they import passed
    /// before.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub(crate) modules_reused: usize,
    /// Why the cache was not used, or the result not stored.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) note: Option<String>,
}

#[expect(
    clippy::trivially_copy_pass_by_ref,
    reason = "serde passes a reference"
)]
fn is_zero(count: &usize) -> bool {
    *count == 0
}

impl ProofCacheReport {
    pub(crate) fn new(source: Source) -> Self {
        Self {
            used: false,
            stored: false,
            source: Some(source),
            key: None,
            modules_reused: 0,
            note: None,
        }
    }

    pub(crate) fn unusable(reason: String) -> Self {
        Self {
            used: false,
            stored: false,
            source: None,
            key: None,
            modules_reused: 0,
            note: Some(reason),
        }
    }

    /// One line for a reader, or `None` when the proofs were checked as usual.
    fn summary(&self) -> Option<String> {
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

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct VerifyReport {
    #[serde(default)]
    pub(crate) schema_version: SchemaVersion,
    #[serde(default)]
    pub(crate) decision: Decision,
    pub(crate) passed: bool,
    #[serde(default)]
    pub(crate) failed_stage: Option<diagnostics::Stage>,
    /// What failed, the cause first.
    #[serde(default)]
    pub(crate) diagnostics: Vec<Diagnostic>,
    #[serde(default)]
    pub(crate) next_action: Option<String>,
    /// The complete log of a failed run, from the project root.
    #[serde(default)]
    pub(crate) log_path: Option<String>,
    pub(crate) toolchain: String,
    /// The Lean installation that checked the proofs, or `lake` when the run ended before that.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) toolchain_path: Option<String>,
    /// Set when that installation is in the repository, so a change to the project can replace it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) toolchain_in_project: Option<bool>,
    pub(crate) specs_total: usize,
    pub(crate) specs_passed: usize,
    pub(crate) theorems_verified: usize,
    pub(crate) examples_verified: usize,
    /// How often a passing suite compared the implementation with the oracle.
    #[serde(default)]
    pub(crate) comparisons: usize,
    pub(crate) forbidden_scan: GateStatus,
    pub(crate) lake_build: GateStatus,
    #[serde(default)]
    pub(crate) kernel_check: GateStatus,
    pub(crate) axiom_audit: GateStatus,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) bdd_scenarios: Option<GateStatus>,
    #[serde(default)]
    pub(crate) oracle_parity: GateStatus,
    /// Set when parity ran an oracle named by `BLUFFPROOF_ORACLE_BIN` or `LEAN_ORACLE_BIN`
    /// instead of the one this run built, so its source was never checked.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) oracle_override: Option<String>,
    /// Set when the override's bytes are not those of the oracle this run built, so a passing run
    /// cannot stand for the checked source and its stamp is not complete.
    #[serde(skip)]
    pub(crate) oracle_override_unmatched: bool,
    /// What a reader should look at although the run does not fail for it.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(crate) warnings: Vec<String>,
    /// Set when the project keeps `OpenSpec` specs, so the ones left out are named.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) openspec: Option<OpenSpecReport>,
    /// The number ranges of the checked features. Nothing outside them is compared.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(crate) ranges: Vec<RangeReport>,
    /// The constants of the production code that became inputs, by spec.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(crate) code_constants: Vec<CodeConstants>,
    /// Set when the run looked for its proofs in a cache.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) proof_cache: Option<ProofCacheReport>,
    /// The strength score of each spec that a suite compared. Information, unless the project sets
    /// a threshold.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(crate) strength: Vec<SpecStrength>,
    pub(crate) failure_excerpt: Option<String>,
    pub(crate) specs: Vec<SpecReportEntry>,
    pub(crate) suites: Vec<SuiteReportEntry>,
    /// How many entries of each list a failed run left out to stay short.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub(crate) omitted: BTreeMap<String, usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) total_duration_ms: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) commit_sha: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) run_url: Option<String>,
    /// What `--spec` and `--suite` left out.
    #[serde(default, skip_serializing_if = "NotRun::is_empty")]
    pub(crate) not_run: NotRun,
    #[serde(skip)]
    pub(crate) proof_only: bool,
    /// The spec modules that a suite had to compare and none did.
    #[serde(skip)]
    pub(crate) uncompared: Vec<String>,
    #[serde(skip)]
    pub(crate) preflight_failure: Option<&'static str>,
    /// The error, where the stage says more than its text.
    #[serde(skip)]
    pub(crate) failure: Option<Failure>,
    /// By suite name.
    #[serde(skip)]
    pub(crate) suite_facts: BTreeMap<String, SuiteFacts>,
    /// What each suite compared, in the order of `suites`.
    #[serde(skip)]
    pub(crate) suite_inputs: Vec<RouteInputs>,
    /// What the models return for scenarios whose examples do not build.
    #[serde(skip)]
    pub(crate) model_values: Vec<ModelValue>,
}

/// The specs and suites a narrowed run left out.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct NotRun {
    pub(crate) specs: Vec<String>,
    pub(crate) suites: Vec<String>,
}

impl NotRun {
    fn is_empty(&self) -> bool {
        self.specs.is_empty() && self.suites.is_empty()
    }

    fn summary(&self) -> Option<String> {
        const LISTED: usize = 10;
        let part = |names: &[String], noun: &str, option: &str| {
            let shown = names
                .iter()
                .take(LISTED)
                .map(|name| clip_line(name, 80))
                .collect::<Vec<_>>()
                .join(", ");
            let more = names.len().saturating_sub(LISTED);
            let more = if more > 0 {
                format!(" and {more} more")
            } else {
                String::new()
            };
            (!names.is_empty()).then(|| format!("{noun} {shown}{more} (because of {option})"))
        };
        let parts: Vec<_> = [
            part(&self.specs, "specs", "--spec"),
            part(&self.suites, "suites", "--suite"),
        ]
        .into_iter()
        .flatten()
        .collect();
        (!parts.is_empty()).then(|| parts.join("; "))
    }
}

/// The version of the JSON report. Reports from before it existed read as the current one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(transparent)]
pub(crate) struct SchemaVersion(u32);

impl Default for SchemaVersion {
    fn default() -> Self {
        Self(SCHEMA_VERSION)
    }
}

impl VerifyReport {
    /// Zero comparisons, and comparisons with an oracle this run did not build, are never a pass.
    pub(crate) fn decide(&self, code: i32) -> Decision {
        match code {
            0 if self.not_checked().is_some() => Decision::NotChecked,
            0 => Decision::Passed,
            1 | 2 => Decision::Error,
            _ => Decision::Failed,
        }
    }

    /// Why a run that exits 0 says too little about the implementation.
    pub(crate) fn not_checked(&self) -> Option<String> {
        if self.comparisons == 0 || self.oracle_parity != GateStatus::Passed {
            Some("no suite compared the implementation with the model".into())
        } else if self.oracle_override_unmatched {
            Some(
                "the suites compared the implementation with an oracle this run did not build"
                    .into(),
            )
        } else if self.uncompared.is_empty() {
            None
        } else {
            Some(format!(
                "no suite compared the implementation with {}",
                clip_line(&self.uncompared.join(", "), 200)
            ))
        }
    }

    pub(crate) fn to_json(&self) -> String {
        if self.passed {
            diagnostics::to_json(self)
        } else {
            diagnostics::fit(self)
        }
    }
}

/// The result is only as good as the toolchain, and this one is not to be trusted.
pub(crate) const TOOLCHAIN_IN_PROJECT: &str = "The Lean toolchain is inside the project, so whoever can change the project can make it accept any proof. Run `bluffproof verify --fresh` with a toolchain outside the project for a result that does not depend on it.";

impl Shrink for VerifyReport {
    fn shrink(&mut self, bytes: usize, items: usize, passed: usize) {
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
        self.diagnostics.truncate(items);
        for found in &mut self.diagnostics {
            found.shrink(bytes);
        }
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
        self.shrink_suites(bytes, items);
        self.ranges.truncate(items);
        self.code_constants.truncate(items);
        let ranges = self
            .ranges
            .iter_mut()
            .flat_map(|range| [&mut range.spec, &mut range.field]);
        for name in ranges.chain(self.code_constants.iter_mut().map(|code| &mut code.spec)) {
            *name = clip_line(name, bytes);
        }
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
        self.shrink_openspec(bytes, items);
        self.strength.truncate(items);
        for spec in &mut self.strength {
            spec.shrink(bytes, items);
        }
    }
}

impl VerifyReport {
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
}

/// The start and end of a log, without the blocks it repeats. The last lines in between that name
/// a counterexample or its seed are kept.
pub(crate) fn excerpt(text: &str, max_bytes: usize) -> String {
    const KEPT: usize = 6;
    let text = without_repeats(text);
    let short = clip_log(&text, max_bytes, usize::MAX);
    if short.shown == short.total {
        return short.body;
    }
    let short = clip_log(&text, max_bytes / 4 * 3, usize::MAX);
    let key_lines: Vec<_> = text
        .lines()
        .filter(|line| {
            let start = line.trim_start();
            start.starts_with("expected:")
                || start.starts_with("actual:")
                || start.starts_with("note: evaluate ")
                || line.contains("counterexample input:")
                || line.contains("BLUFFPROOF_PARITY_SEED=")
        })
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

/// The stage that failed, by the name the reports show.
pub(crate) fn failed_stage_name(report: &VerifyReport) -> Option<&'static str> {
    failed_stage(report, pipeline(report))
}

fn failed_stage(report: &VerifyReport, stages: [Stage; 5]) -> Option<&'static str> {
    if let Some(preflight) = report.preflight_failure {
        return Some(preflight);
    }
    if report
        .failure_excerpt
        .as_deref()
        .is_some_and(|text| text.starts_with("Spec discovery failed:"))
    {
        return Some("Spec Discovery");
    }
    if report.bdd_scenarios == Some(GateStatus::Failed) {
        return Some("Corpus");
    }
    stage_names(stages, Stage::broke).into_iter().next()
}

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
    out
}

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
    if suite.passed {
        if let Some(count) = suite.suite_reported_comparisons {
            let whose = match suite.comparison_mode {
                Some("runner") => "",
                _ => "suite-reported ",
            };
            let _ = write!(duration, ", {count} {whose}comparisons matched oracle");
        } else if let Some(count) = suite.oracle_replies {
            let _ = write!(duration, ", {count} oracle replies, suite-asserted");
        }
    }
    let _ = writeln!(
        out,
        "  [{icon}] {} ({duration}): {}",
        clip_line(&suite.language, 80),
        clip_line(&suite.command, 200)
    );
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
    const LISTED: usize = 6;
    const VALUE: usize = 700;
    let shown = |value: &Value| {
        let text = value
            .as_str()
            .map_or_else(|| value.to_string(), str::to_owned);
        clip_line(&text, VALUE)
    };
    let found = report
        .diagnostics
        .iter()
        .find_map(|diagnostic| diagnostic.counterexample.as_ref());
    if let Some(found) = found {
        let origin = found.suite.as_ref().map_or_else(
            || String::from("Corpus"),
            |suite| format!("{} suite", clip_inline(suite, 40)),
        );
        let _ = writeln!(out, "\nCounterexample ({origin}){}", values(found, shown));
    }
    if !report.diagnostics.is_empty() {
        out.push('\n');
    }
    for diagnostic in report.diagnostics.iter().take(LISTED) {
        let mut diagnostic = diagnostic.clone();
        diagnostic.shrink(VALUE);
        let _ = writeln!(out, "{}", diagnostic.human());
    }
    if report.diagnostics.len() > LISTED {
        let _ = writeln!(out, "and {} more", report.diagnostics.len() - LISTED);
    }
    let next = report
        .next_action
        .iter()
        .map(|next| format!("\nNext: {}\n", clip_line(next, VALUE)))
        .chain(
            report
                .log_path
                .iter()
                .map(|path| format!("Full log: {path}\n")),
        );
    let next: String = next.collect();
    out.push_str(&next);

    let sources = diagnostic_sources(report, stages);
    let budget = DETAILS / sources.len().clamp(1, 3);
    for source in sources.iter().take(3) {
        let evidence = source.evidence();
        if found.is_none() && evidence.counterexample {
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
}

/// Splits the evidence of a log into one group per failure, and keeps those with both outputs.
fn counterexample_chunks(lines: &[(Mark, String)]) -> Vec<Vec<(Mark, String)>> {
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

fn evidence_value(mark: Mark, content: &str) -> &str {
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
    if let Some((prefix, value)) = content.split_once(':')
        && labels
            .iter()
            .any(|label| prefix.eq_ignore_ascii_case(label))
    {
        return value.trim_start();
    }
    content
}

#[cfg(test)]
#[must_use]
fn render_markdown(report: &VerifyReport) -> String {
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Stage {
    Passed,
    Failed,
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
    // The gate can fail after every suite passed, for example when no suite ran a generated test.
    let parity = if report.suites.is_empty() || report.oracle_parity == GateStatus::Failed {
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
        && report.preflight_failure.is_none()
        && report.bdd_scenarios != Some(GateStatus::Failed)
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

fn stage_names(stages: [Stage; 5], pick: fn(Stage) -> bool) -> Vec<&'static str> {
    STAGE_NAMES
        .iter()
        .zip(stages)
        .filter(|(_, stage)| pick(*stage))
        .map(|(name, _)| *name)
        .collect()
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

fn render_pass_body(report: &VerifyReport, stages: [Stage; 5], budget: usize) -> String {
    let mut body = Body::new(budget);
    body.push(&render_strip(report, stages));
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
    body.push(&render_scorecard(report));
    body.push(&render_strength(report));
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
        (2, Stage::Failed) => "`leanchecker` reported a kernel verification error",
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

struct DiagnosticSource<'a> {
    title: String,
    text: &'a str,
    /// Whether the log compares outputs for an input. Only a suite and the scenario replay do.
    /// In a proof failure the same words come from a tactic, such as the constraints that
    /// `omega` calls a possible counterexample.
    compares: bool,
}

impl DiagnosticSource<'_> {
    fn evidence(&self) -> Evidence {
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
            let title = if report.bdd_scenarios == Some(GateStatus::Failed) {
                String::from("Corpus")
            } else {
                stage_names(stages, Stage::broke)
                    .first()
                    .map_or_else(|| String::from("bluffproof"), |name| (*name).to_owned())
            };
            sources.push(DiagnosticSource {
                title,
                text: excerpt,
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

fn render_diagnostics(report: &VerifyReport, stages: [Stage; 5], budget: usize) -> String {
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

#[derive(Debug, Default)]
struct Evidence {
    lines: Vec<(Mark, String)>,
    counterexample: bool,
    truncated: bool,
    max_lines: usize,
    line_bytes: usize,
}

impl Evidence {
    fn diff(&self) -> String {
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

fn extract_evidence(log: &str) -> Evidence {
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
        let line = strip_ansi(raw);
        let trimmed = line.trim();
        if trimmed.is_empty() {
            follow = Follow::None;
            continue;
        }
        if is_diff_legend(trimmed) {
            in_diff = true;
            continue;
        }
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
    if in_diff {
        for (sign, mark) in [("- ", Mark::Expected), ("+ ", Mark::Actual)] {
            if let Some(rest) = trimmed.strip_prefix(sign)
                && !rest.trim().is_empty()
            {
                return Some((mark, rest));
            }
        }
    }
    let stripped = trimmed.strip_prefix("E ").map_or(trimmed, str::trim_start);
    let stripped_lower = stripped.to_ascii_lowercase();
    let labeled = |prefix: &&str| {
        stripped_lower
            .strip_prefix(*prefix)
            .is_some_and(|rest| prefix.ends_with(':') || rest.trim_start().starts_with(':'))
    };
    if EXPECTED_PREFIXES.iter().any(labeled) {
        return Some((Mark::Expected, stripped));
    }
    if ACTUAL_PREFIXES.iter().any(labeled) {
        return Some((Mark::Actual, stripped));
    }
    let lower = trimmed.to_ascii_lowercase();
    if WITNESS_KEYWORDS.iter().any(|keyword| {
        lower.match_indices(keyword).any(|(index, _)| {
            lower[..index]
                .chars()
                .next_back()
                .is_none_or(|ch| !ch.is_ascii_alphanumeric())
        })
    }) {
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

pub(crate) fn is_shell_safe(name: &str) -> bool {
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

fn axiom_free_count(specs: &[SpecReportEntry]) -> usize {
    specs
        .iter()
        .filter(|spec| spec.passed && spec.axioms.is_empty())
        .count()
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

fn safe_url(url: &str) -> Option<&str> {
    let url = url.trim();
    let has_scheme = url.starts_with("https://") || url.starts_with("http://");
    let is_plain = url.len() <= 300
        && url
            .chars()
            .all(|c| c.is_ascii_graphic() && !matches!(c, '"' | '\'' | '<' | '>' | '`'));
    (has_scheme && is_plain).then_some(url)
}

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

fn count(value: usize, noun: &str) -> String {
    let plural = if value == 1 { "" } else { "s" };
    format!("{} {noun}{plural}", group_digits(value))
}

fn join_words(names: &[&str]) -> String {
    match names {
        [] => String::new(),
        [only] => (*only).to_owned(),
        [rest @ .., last] => format!("{} and {last}", rest.join(", ")),
    }
}

fn list_capped(items: impl Iterator<Item = String>, total: usize) -> String {
    let mut out = items.take(MAX_LISTED_NAMES).collect::<Vec<_>>().join(", ");
    if total > MAX_LISTED_NAMES {
        let _ = write!(out, " and {} more", group_digits(total - MAX_LISTED_NAMES));
    }
    out
}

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

pub(crate) fn strip_ansi(text: &str) -> String {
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

fn clip_inline(text: &str, max_bytes: usize) -> String {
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

fn plain(value: &str, max_bytes: usize) -> String {
    escape_text(&clip_inline(value, max_bytes))
}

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

struct LogExcerpt {
    body: String,
    shown: usize,
    total: usize,
}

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
            comparisons: 0,
        }
    }

    fn suite(language: &str, command: &str, duration_ms: u64) -> SuiteReportEntry {
        SuiteReportEntry {
            language: String::from(language),
            command: String::from(command),
            passed: true,
            duration_ms,
            detail: String::new(),
            oracle_replies: None,
            suite_reported_comparisons: None,
            comparison_mode: None,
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
                suite("Python", "pytest", 4_870),
            ],
            total_duration_ms: Some(48_230),
            commit_sha: Some(String::from("a1b2c3d4e5f60718293a4b5c6d7e8f9012345678")),
            run_url: Some(String::from(
                "https://github.com/acme/limiter/actions/runs/7350012345",
            )),
            ..VerifyReport::default()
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
        assert!(comment.contains("✓ Python `hypothesis` 4.8s"));
        assert!(comment.contains("| **Differential suites** | **3 / 3** |"));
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
    fn a_parity_failure_after_passing_suites_is_not_shown_as_passed() {
        let mut report = passing_report();
        report.passed = false;
        report.oracle_parity = GateStatus::Failed;
        report.failure_excerpt = Some("no suite ran tests/01_clamp_oracle.rs".into());
        let human = render_human(&report);
        for line in ["Failed stage: Oracle Parity", "Parity: failed"] {
            assert!(human.contains(line), "{line}: {human}");
        }
        assert!(!human.contains("Parity: passed"), "{human}");
    }

    #[test]
    fn a_narrowed_run_names_what_it_left_out() {
        let mut report = passing_report();
        assert!(!render_human(&report).contains("Not run"));
        assert!(!report.to_json().contains("notRun"));
        report.not_run = NotRun {
            specs: (0..12).map(|index| format!("Specs.S{index}")).collect(),
            suites: vec!["python".into()],
        };
        let line = "Not run: specs Specs.S0, Specs.S1, Specs.S2, Specs.S3, Specs.S4, Specs.S5, Specs.S6, Specs.S7, Specs.S8, Specs.S9 and 2 more (because of --spec); suites python (because of --suite)";
        assert!(render_human(&report).contains(line));
        assert!(render_markdown(&report).contains("Not run: specs Specs.S0"));
        assert!(report.to_json().contains("\"notRun\""));
    }

    #[test]
    fn constants_that_were_not_tried_are_named_in_every_report() {
        let mut report = passing_report();
        report.code_constants = vec![CodeConstants {
            numbers: 91,
            left_out: 3,
            partly_tried: 90,
            near_partly_tried: 91,
            inputs: 3_000,
            ..CodeConstants::default()
        }];
        let line = "Constants from the code: 91 numbers and 0 texts gave 3,000 more inputs; 3 constants left out; 90 constants not tried in every field; 91 constants without the numbers next to them in every field";
        assert!(render_human(&report).contains(line));
        let comment = render_pr_comment(&report, MARKER);
        assert!(comment.contains(line), "{comment}");
        let json = report.to_json();
        assert!(
            json.contains("\"leftOut\"") && json.contains("\"partlyTried\""),
            "{json}"
        );
    }

    #[test]
    fn cached_proofs_are_named_in_every_text_report() {
        let mut cache = ProofCacheReport::new(Source::Trusted);
        cache.used = true;
        cache.key = Some("sha256:0123456789abcdef".into());
        let mut report = VerifyReport {
            passed: true,
            proof_cache: Some(cache),
            ..VerifyReport::default()
        };
        for text in [
            render_human(&report),
            render_pr_comment(&report, DEFAULT_MARKER),
        ] {
            assert!(text.contains("proofs were not checked again"), "{text}");
            assert!(text.contains("trusted cache"), "{text}");
        }
        report.proof_cache = Some(ProofCacheReport::new(Source::Local));
        assert!(!render_human(&report).contains("Proof cache"));
        report.proof_cache = Some(ProofCacheReport::unusable("it is damaged".into()));
        assert!(render_human(&report).contains("Proof cache: it is damaged"));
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
            "> [!CAUTION]\n> **Oracle Parity failed.**\n> 1 of 3 differential suites failed: **TypeScript**.\n> The Lean gates passed for all 36 specs.\n"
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
            evidence.diff().lines().next().unwrap(),
            "! thread 'prop_matches_oracle' panicked at tests/gcra.rs:88:9:"
        );
        assert_eq!(
            evidence.diff().lines().nth(1).unwrap(),
            "! minimal failing input: input = Request {"
        );
        assert_eq!(evidence.diff().lines().nth(2).unwrap(), "!     burst: 1,");

        let hypothesis = "Falsifying example: test_matches_oracle(\n    payload={'capacity': 0},\n)\nE   AssertionError: assert {'ok': False} == {'ok': True}\n";
        let evidence = extract_evidence(hypothesis);
        assert!(evidence.counterexample);
        assert_eq!(evidence.lines.len(), 3);
        assert_eq!(
            evidence.diff().lines().nth(2).unwrap(),
            "! E   AssertionError: assert {'ok': False} == {'ok': True}"
        );

        let rust_assert = "assertion `left == right` failed: oracle mismatch\n  left: Decision { allowed: false }\n right: Decision { allowed: true }\n";
        let evidence = extract_evidence(rust_assert);
        assert_eq!(
            evidence.diff().lines().nth(1).unwrap(),
            "- left: Decision { allowed: false }"
        );
        assert_eq!(
            evidence.diff().lines().nth(2).unwrap(),
            "+ right: Decision { allowed: true }"
        );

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
                comparisons: 0,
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
    fn a_shortened_report_counts_what_each_list_lost() {
        let mut report = huge_report("");
        report.suites = vec![report.suites[0].clone(); 30];
        report.diagnostics = (0..50)
            .map(|index| {
                Diagnostic::new(
                    diagnostics::Stage::LakeBuild,
                    diagnostics::Code::Mismatch,
                    format!("failure {index}"),
                )
            })
            .collect();
        let shown: Value = serde_json::from_str(&diagnostics::fit(&report)).expect("JSON");
        for (list, total) in [("diagnostics", 50), ("specs", 600), ("suites", 30)] {
            let kept = shown[list].as_array().expect("list").len();
            assert!(kept > 0 && kept < total, "{list}: {kept}");
            assert_eq!(shown["omitted"][list], total - kept, "{list}");
        }
        assert_eq!(shown["specs"][0]["passed"], false, "failures come first");
        report.passed = true;
        let whole: Value = serde_json::from_str(&report.to_json()).expect("JSON");
        assert_eq!(whole["specs"].as_array().expect("specs").len(), 600);
        assert!(whole.get("omitted").is_none());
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
            comment.contains("> 2 of 3 differential suites failed: **Rust**, **TypeScript**.\n")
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
        assert!(validate_comment_marker("<!-->").is_err());
        assert!(validate_comment_marker("<!--->").is_err());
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
    fn a_short_excerpt_names_the_failing_input_before_the_rest() {
        let filler = "a line of the test runner that says nothing\n".repeat(40);
        let important = "counterexample input: {\"balance\":0,\"change\":-1,\"limit\":null}\nexpected: {\"accepted\":true,\"balance\":-1,\"owed\":1}\nactual: {\"accepted\":false,\"balance\":0,\"owed\":null}\n";
        let seed = "seed: 3734035561 (set BLUFFPROOF_PARITY_SEED=3734035561 to repeat this run)\n";
        let log = format!("{filler}{important}{seed}{filler}last line");
        let all: Vec<_> = important.lines().chain([seed.trim_end()]).collect();
        for (bytes, kept) in [(4_000, 4), (1_000, 3), (700, 2), (400, 1)] {
            let text = excerpt(&log, bytes);
            assert!(text.len() <= bytes, "{}: {text}", text.len());
            let found: Vec<_> = text.lines().filter(|line| all.contains(line)).collect();
            assert_eq!(found, all[..kept], "{bytes}: {text}");
        }
        // An input that is too long itself does not push out the other lines.
        let oversized = log.replace(":null}", &format!(":{}}}", "1".repeat(300)));
        assert!(excerpt(&oversized, 1_000).contains("expected: "));
    }

    #[test]
    fn omega_constraints_are_not_a_counterexample() {
        let log = "lake build --wfail failed:\nerror: Specs/Shipping.lean:52:2: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  a ≥ 0\nwhere\n a := ↑input.total\nexpected: a\nactual: b";
        let mut report = VerifyReport {
            forbidden_scan: GateStatus::Passed,
            lake_build: GateStatus::Failed,
            failure_excerpt: Some(log.into()),
            ..VerifyReport::default()
        };
        let human = render_human(&report);
        let comment = render_diagnostics(&report, pipeline(&report), 10_000);
        for text in [&human, &comment] {
            assert!(
                !text.contains("Counterexample") && !text.contains("Input:"),
                "{text}"
            );
            assert!(
                text.contains("Specs/Shipping.lean:52:2: omega could not"),
                "{text}"
            );
            assert!(text.contains("a ≥ 0"), "{text}");
        }
        report.lake_build = GateStatus::Passed;
        report.bdd_scenarios = Some(GateStatus::Failed);
        assert!(render_human(&report).contains("Counterexample (Corpus)"));
    }

    #[test]
    fn a_pass_needs_comparisons_of_every_feature_with_the_built_oracle() {
        let checked = VerifyReport {
            comparisons: 100,
            ..passing_report()
        };
        assert_eq!(checked.decide(0), Decision::Passed);
        for code in [1, 2] {
            assert_eq!(checked.decide(code), Decision::Error);
        }
        for code in [10, 11, 12, 13] {
            assert_eq!(checked.decide(code), Decision::Failed);
        }
        for (gap, reason) in [
            (
                VerifyReport {
                    comparisons: 0,
                    ..checked.clone()
                },
                "no suite compared the implementation with the model",
            ),
            (
                VerifyReport {
                    oracle_parity: GateStatus::Pending,
                    ..checked.clone()
                },
                "no suite compared the implementation with the model",
            ),
            (
                VerifyReport {
                    oracle_override_unmatched: true,
                    ..checked.clone()
                },
                "an oracle this run did not build",
            ),
            (
                VerifyReport {
                    uncompared: vec!["Specs.Refunds".into()],
                    ..checked.clone()
                },
                "with Specs.Refunds",
            ),
        ] {
            let mut gap = gap;
            gap.decision = gap.decide(0);
            assert_eq!(gap.decision, Decision::NotChecked);
            let human = render_human(&gap);
            assert!(
                human.contains("Not checked: ") && human.contains(reason),
                "{human}"
            );
            let comment = render_pass_body(&gap, pipeline(&gap), 10_000);
            assert!(comment.contains(reason), "{comment}");
            let outputs = render_github_output(&gap, 0, None);
            assert!(outputs.contains("\ndecision=not_checked\n"), "{outputs}");
        }
        // A report from before the field existed never reads as a pass.
        assert_eq!(VerifyReport::default().decision, Decision::Error);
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
    fn github_outputs_include_all_action_keys_and_multiline_paths() {
        let path = Path::new("reports/\nBLUFFPROOF_OUTPUT\ncomment.md");
        let text = render_github_output(&suite_failure_report(), 1, Some(path));
        assert!(text.starts_with(
            "status=failed\nexit-code=1\nfailed-stage=Oracle Parity\nspecs=36\ntheorems=198\naxiom-free=31\noracle-suites=3\nfailed-suites=1\n"
        ));
        assert!(text.ends_with(
            "report-path<<BLUFFPROOF_OUTPUT_\nreports/\nBLUFFPROOF_OUTPUT\ncomment.md\nBLUFFPROOF_OUTPUT_\n"
        ));
    }

    #[test]
    fn axiom_summary_reports_standard_axioms_when_none_are_free() {
        let mut entry = spec("TokenBucket", 0);
        entry.axioms = vec!["propext".into()];
        assert_eq!(axiom_summary(&[entry]), "standard axioms only");
    }

    #[test]
    fn human_counterexample_reads_bare_expected_and_actual_labels() {
        let mut report = suite_failure_report();
        report.suites[1].detail = String::from("counterexample input: 0\nexpected: 0\nactual: 1\n");
        report.failure_excerpt = None;
        let text = render_human(&report);
        assert!(text.contains("  Input: 0\n  Expected: 0\n  Actual: 1\n"));
        assert_eq!(text.matches("  Input: ").count(), 1);
    }

    #[test]
    fn custom_suite_name_omits_framework_label() {
        let mut report = passing_report();
        report.suites.push(suite("Integration", "just parity", 420));
        let comment = render_pr_comment(&report, MARKER);
        assert!(comment.contains("✓ Integration 420ms"));
    }

    #[test]
    fn human_counterexample_deduplicates_multi_shrink_proptest_output() {
        let mut report = suite_failure_report();
        report.suites[1].detail = String::from(concat!(
            "thread 'det' panicked:\n",
            "assertion `left == right` failed: counterexample input: q1\n",
            "  left: false\n",
            " right: true\n",
            "thread 'prop' panicked:\n",
            "assertion `left == right` failed: counterexample input: q2\n",
            "  left: false\n",
            " right: true\n",
            "minimal failing input: query = q2\n",
        ));
        report.failure_excerpt = None;
        let text = render_human(&report);
        assert!(text.contains("  Input: q1\n  Expected: false\n  Actual: true\n"));
        assert_eq!(text.matches("  Input: ").count(), 1);
        assert_eq!(text.matches("  Expected: ").count(), 1);
        assert_eq!(text.matches("  Actual: ").count(), 1);
    }

    #[test]
    fn human_summary_renders_status_counts_and_failure_details() {
        let text = render_human(&suite_failure_report());
        assert!(text.starts_with("bluffproof verify FAILED: 36/36 specs, 198 theorems, "));
        assert!(text.contains("  [ok] Rust (3.4s): cargo test --locked --workspace\n"));
        assert!(text.contains("  [FAIL] TypeScript (2.1s): "));
        assert!(text.contains("Failed stage: Oracle Parity"));
        assert!(text.contains("Proofs: passed | Corpus: passed | Parity: failed"));
        assert!(text.contains("  Input: [{\"capacity\":5"));
        assert!(text.contains("  Expected:   \"allowedCount\": 2,"));
        assert!(text.contains("  Actual:   \"allowedCount\": 1,"));
        assert!(text.contains("TypeScript suite details:"));
    }

    #[test]
    fn human_counterexample_handles_python_scaffold_pytest_output() {
        let mut report = suite_failure_report();
        report.suites[1].language = String::from("Python");
        report.suites[1].detail = String::from(concat!(
            "    for expected, value in zip(responses, values):\n",
            "        actual = evaluate(value)\n",
            ">       assert expected == actual, _mismatch(value, expected, actual)\n",
            "E       AssertionError: counterexample input: 3\n",
            "E       expected: {'result': 3}\n",
            "E       actual: {'result': 4}\n",
            "E       assert {'result': 3} == {'result': 4}\n",
        ));
        report.failure_excerpt = None;
        let text = render_human(&report);
        assert!(text.contains("  Input: 3\n  Expected: {'result': 3}\n  Actual: {'result': 4}\n"));
        assert_eq!(text.matches("  Expected: ").count(), 1);
        assert_eq!(text.matches("  Actual: ").count(), 1);
    }

    #[test]
    fn spec_discovery_failure_reports_spec_discovery_and_skips_corpus() {
        let discovery = VerifyReport {
            forbidden_scan: GateStatus::Passed,
            failure_excerpt: Some(String::from(
                "Spec discovery failed:\nno matching spec modules discovered under formal/Specs",
            )),
            ..VerifyReport::default()
        };
        let human = render_human(&discovery);
        assert!(human.contains("Failed stage: Spec Discovery\n"));
        assert!(human.contains("Proofs: failed | Corpus: skipped | Parity: skipped\n"));
        let gh = render_github_output(&discovery, 1, None);
        assert!(gh.contains("failed-stage=Spec Discovery\n"));
    }

    #[test]
    fn openspec_summary_names_what_was_left_out() {
        let names = |count: usize| (0..count).map(|n| format!("c{n}")).collect::<Vec<_>>();
        let summary = OpenSpecReport {
            capabilities: names(2),
            unverified_capabilities: names(12),
            changes: names(1),
            pending_changes: Vec::new(),
        }
        .summary("in this run");
        assert_eq!(
            summary,
            "2 of 14 capabilities in this run; not verified: c0, c1, c2, c3, c4, c5, c6, c7, c8, c9 and 2 more; changes applied: c0"
        );
    }
}
