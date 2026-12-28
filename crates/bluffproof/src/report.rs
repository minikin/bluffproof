//! Report model and renderers for `bluffproof verify`.
//!
//! The Markdown renderer targets GitHub pull request comments and `$GITHUB_STEP_SUMMARY`.
//! GitHub strips `<style>`, `<script>` and inline CSS in both places, so the layout uses
//! only GFM tables, alert blocks, `<details>`, `<kbd>`, `<sub>` and fenced code.

mod format;
mod github;
mod human;
#[cfg(test)]
mod tests;

use std::collections::BTreeMap;
use std::str::FromStr;

use serde::{Deserialize, Serialize};

use crate::diagnostics::{self, Failure, ModelValue, SCHEMA_VERSION, SuiteFacts};
use crate::gherkin::inputs::code::CodeConstants;
use crate::proof_cache::Source;
use crate::strength::SpecStrength;
use crate::verify::RouteInputs;

pub(crate) use format::{
    clip_line, counterexample, full_log, group_digits, is_shell_safe, strip_ansi,
};
pub(crate) use github::{render_github_output, render_pr_comment};
pub(crate) use human::render_human;

/// Safe ceiling below GitHub's 65,536-character PR comment limit.
///
/// The renderer enforces it in bytes. A string that fits in bytes also fits in characters.
pub(crate) const MAX_COMMENT_CHARS: usize = 60_000;

pub(crate) const DEFAULT_MARKER: &str = "<!-- bluffproof-report -->";

/// The result is only as good as the toolchain, and this one is not to be trusted.
pub(crate) const TOOLCHAIN_IN_PROJECT: &str = "The Lean toolchain is inside the project, so whoever can change the project can make it accept any proof. Run `bluffproof verify --fresh` with a toolchain outside the project for a result that does not depend on it.";

pub(super) const STAGE_NAMES: [&str; 5] = [
    "Forbidden Scan",
    "Lake Build",
    "Kernel Check",
    "Axiom Audit",
    "Oracle Parity",
];
pub(super) const PROOF_ONLY_SUCCESS: &str = "Lean proofs passed. Oracle parity skipped.";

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
    pub(crate) diagnostics: Vec<diagnostics::Diagnostic>,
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Stage {
    Passed,
    Failed,
    Halted,
    NotRun,
}

impl Stage {
    pub(super) const fn from_gate(gate: GateStatus) -> Self {
        match gate {
            GateStatus::Passed => Self::Passed,
            GateStatus::Failed => Self::Failed,
            GateStatus::Pending => Self::NotRun,
        }
    }

    pub(super) const fn broke(self) -> bool {
        matches!(self, Self::Failed | Self::Halted)
    }
}

/// Derives the five-stage pipeline. Oracle Parity checks differential suites (or `--require-suites`).
///
/// `run_verify` can fail without marking a gate: spec discovery fails before Lake Build
/// and a missing oracle binary fails before any suite. The first stage that did not pass
/// is then marked [`Stage::Halted`], so the report always names where the run stopped.
pub(super) fn pipeline(report: &VerifyReport) -> [Stage; 5] {
    let mut stages = [
        Stage::from_gate(report.forbidden_scan),
        Stage::from_gate(report.lake_build),
        Stage::from_gate(report.kernel_check),
        Stage::from_gate(report.axiom_audit),
        parity_stage(report),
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

fn parity_stage(report: &VerifyReport) -> Stage {
    // The gate can fail after every suite passed, for example when no suite ran a generated test.
    if report.suites.is_empty() || report.oracle_parity == GateStatus::Failed {
        Stage::from_gate(report.oracle_parity)
    } else if report.suites.iter().all(|suite| suite.passed) {
        Stage::Passed
    } else {
        Stage::Failed
    }
}

pub(super) fn stage_names(stages: [Stage; 5], pick: fn(Stage) -> bool) -> Vec<&'static str> {
    STAGE_NAMES
        .iter()
        .zip(stages)
        .filter(|(_, stage)| pick(*stage))
        .map(|(name, _)| *name)
        .collect()
}

/// The stage that failed, by the name the reports show.
pub(crate) fn failed_stage_name(report: &VerifyReport) -> Option<&'static str> {
    failed_stage(report, pipeline(report))
}

pub(super) fn failed_stage(report: &VerifyReport, stages: [Stage; 5]) -> Option<&'static str> {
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

pub(super) fn failure_excerpt(report: &VerifyReport) -> Option<&str> {
    report
        .failure_excerpt
        .as_deref()
        .map(str::trim)
        .filter(|text| !text.is_empty())
}

pub(super) fn failed_suites(report: &VerifyReport) -> Vec<&SuiteReportEntry> {
    report.suites.iter().filter(|suite| !suite.passed).collect()
}

pub(super) fn failed_specs(report: &VerifyReport) -> Vec<&SpecReportEntry> {
    report.specs.iter().filter(|spec| !spec.passed).collect()
}

pub(crate) fn suite_failure_header(suite: &SuiteReportEntry) -> String {
    format!("{} ({}):", suite.language, suite.command)
}

pub(super) fn axiom_free_count(specs: &[SpecReportEntry]) -> usize {
    specs
        .iter()
        .filter(|spec| spec.passed && spec.axioms.is_empty())
        .count()
}
