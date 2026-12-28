#[cfg(unix)]
mod adapter;
mod build_output;
mod cached;
mod cargo_lock;
mod fresh;
mod gates;
mod init;
mod lake_outputs;
mod lean_tools;
mod model_values;
mod native;
mod outputs;
mod parity;
mod prove;
mod results;
mod source_check;
mod strength;
mod suite_process;
mod suites;
mod targets;
mod temporary;
#[cfg(test)]
mod tests;
mod toolchain;
#[path = "verify/env.rs"]
mod verify_env;

pub(crate) use init::{
    DEFAULT_LEAN_TOOLCHAIN, EMPTY_LAKE_MANIFEST, InitLanguage, InstallScope, LAKEFILE_TEMPLATE,
    ORACLE_WIRE_TEMPLATE, canonical_target, create_dir_all_for, is_valid_slug, render_dispatch_arm,
    render_main_lean_template, run_init, strip_numeric_prefix, to_pascal_case,
};
#[cfg(test)]
pub(crate) use lean_tools::audit_fixture;
pub(crate) use lean_tools::{STOPPED, UNREADABLE};
pub(crate) use parity::canonical_json;
pub(crate) use prove::{ProveOptions, run_prove};
pub(crate) use strength::RouteInputs;
pub(crate) use suites::{SuiteOptions, bdd_language, parity_suites_exist};
pub(crate) use targets::lake_name;
pub(crate) use toolchain::run_toolchain;
pub(crate) use verify_env::{
    comes_with_a_commit, find_init_root, find_repo_root, has_formal_lakefile, run_doctor,
};

pub(in crate::verify) use gates::{
    LeanCheck, LeanGateResult, REASK_TIMEOUT, check_threshold, finish_preparation,
    lean_gates_in_place, oracle_request, prepare_build, query_oracle, run_parity_and_strength,
    shown,
};
#[cfg(test)]
pub(in crate::verify) use gates::{SCENARIO_TIMEOUT, verify_bdd_scenarios};
pub(in crate::verify) use init::materialize_empty_lake_manifest;
#[cfg(test)]
pub(in crate::verify) use parity::{SuiteObservations, comparison_minimum, mark_oracle_override};
#[cfg(test)]
pub(in crate::verify) use suites::{CLASSIC_MIN_DISTINCT, run_parity, slug_aliases};
pub(in crate::verify) use suites::{
    CLASSIC_MIN_REPLIES, ParityFeatures, Suite, SuitePlan, parity_failed, route_module,
    run_in_order,
};
pub(in crate::verify) use targets::{
    ORACLE_TARGETS, OracleTarget, config_text, executable_path, preflight_specs_dir, push_relative,
    resolve_oracle_target, specs_source_dir, target_modules,
};
pub(in crate::verify) use temporary::TempDirGuard;
#[cfg(test)]
pub(in crate::verify) use tests::layout_tests;
pub(in crate::verify) use verify_env::{
    Doctor, augmented_env, elapsed_ms, leads_into, lean_environment, lean_path_env,
    normalize_env_path, note_toolchain, project_top, read_toolchain, resolve_command_in_path,
    shared_elan_home,
};

#[cfg(test)]
use std::collections::BTreeSet;
#[cfg(test)]
use std::env;
use std::fs;
#[cfg(all(test, unix))]
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
#[cfg(test)]
use std::sync::atomic::{AtomicUsize, Ordering};
#[cfg(test)]
use std::thread;
#[cfg(test)]
use std::time::Duration;
use std::time::Instant;

#[cfg(test)]
use serde_json::json;

use crate::config::StrengthConfig;
use crate::diagnostics::{self, Code, Failure, Stage};
use crate::gherkin::inputs::{self, ParityInputs};
use crate::report::{GateStatus, OutputFormat, VerifyReport};
use crate::{agents, gherkin, lake_policy, proof_cache};

use lake_outputs::{lake_outputs, require_snapshot, snapshot_excluding_lake_outputs};
use lean_tools::LeanTools;
use outputs::{finalize_verify, reject_report_outputs, validate_report_outputs};
use suites::ClassicScope;

/// The last stage to run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Until {
    Build,
    End,
}

pub(crate) struct VerifyOptions {
    pub(crate) format: OutputFormat,
    pub(crate) output_path: Option<PathBuf>,
    pub(crate) json_output_path: Option<PathBuf>,
    pub(crate) github_output_path: Option<PathBuf>,
    pub(crate) comment_marker: String,
    pub(crate) spec_filter: Option<String>,
    pub(crate) proof_only: bool,
    pub(crate) until: Until,
    pub(crate) github_annotations: bool,
    /// Build from a copy of the sources instead of trusting `formal/.lake`.
    pub(crate) fresh: bool,
    pub(crate) cache: proof_cache::CacheOptions,
    /// Where to save the proofs and their build output for `--proof-cache`.
    pub(crate) save_proofs: Option<PathBuf>,
    pub(crate) suites: SuiteOptions,
}

pub(super) const INPUTS_CHANGED: &str =
    "verification inputs changed during verification. Run `bluffproof verify` again.";

pub(crate) fn run_verify(repo_root: &Path, opts: &VerifyOptions) -> i32 {
    let started = Instant::now();
    let mut report = VerifyReport {
        toolchain: read_toolchain(repo_root),
        commit_sha: verify_env::ci_commit_sha(),
        run_url: verify_env::ci_run_url(),
        proof_only: opts.proof_only,
        ..VerifyReport::default()
    };
    let plan = SuitePlan::resolve(repo_root, &opts.suites, opts.proof_only);
    let fallback = SuitePlan {
        config_path: opts.suites.config_path.clone(),
        require_suites: false,
        filtered_by_name: false,
        left_out: Vec::new(),
        max_parallel: 1,
        suites: Vec::new(),
        strength: StrengthConfig::default(),
    };
    if let Err(err) = validate_report_outputs(repo_root, opts, plan.as_ref().unwrap_or(&fallback)) {
        return reject_report_outputs(&mut report, opts, err);
    }
    match plan {
        Ok(plan) if opts.until == Until::Build => build_proofs(repo_root, opts, &plan, &mut report),
        Ok(plan) => {
            report.not_run.suites.clone_from(&plan.left_out);
            verify_and_stamp(repo_root, opts, &plan, &mut report, started)
        }
        Err(err) => fail_verify_config(repo_root, opts, &mut report, err, started),
    }
}

fn fail_verify_config(
    repo_root: &Path,
    opts: &VerifyOptions,
    report: &mut VerifyReport,
    err: String,
    started: Instant,
) -> i32 {
    report.preflight_failure = Some("Config");
    report.failure_excerpt = Some(err);
    report.total_duration_ms = Some(elapsed_ms(started));
    let config_path = opts.suites.config_path.as_deref();
    let code = diagnostics::conclude(repo_root, config_path, report, 2);
    annotate(repo_root, opts, report);
    finalize_verify(report, opts, code, || Ok(()))
}

/// `verify --build-only`. It writes no stamp and never says that something is verified.
fn build_proofs(
    root: &Path,
    opts: &VerifyOptions,
    plan: &SuitePlan,
    report: &mut VerifyReport,
) -> i32 {
    let code = verify_project(root, opts, plan, &lake_policy::load(root), report);
    if report.lake_build == GateStatus::Passed {
        println!(
            "Checked the sources and built the proofs. Nothing is verified yet: run `bluffproof verify`."
        );
        return 0;
    }
    let code = diagnostics::conclude(root, plan.config_path.as_deref(), report, code);
    finalize_verify(report, opts, code, || Ok(()))
}

/// The runner reads workflow commands from both streams, and the report goes to stdout.
fn annotate(root: &Path, opts: &VerifyOptions, report: &VerifyReport) {
    if opts.github_annotations {
        eprint!("{}", diagnostics::annotations(root, &report.diagnostics));
    }
}

fn verify_and_stamp(
    root: &Path,
    opts: &VerifyOptions,
    plan: &SuitePlan,
    report: &mut VerifyReport,
    started: Instant,
) -> i32 {
    let (has_suites, should_stamp) = should_stamp_run(root, opts, plan);
    let config_path = opts.suites.config_path.as_deref();
    let outputs: Vec<PathBuf> = opts
        .report_outputs()
        .map(|(_, path)| path.to_path_buf())
        .collect();
    let lake_config = lake_policy::load(root);
    let lake_out = lake_config
        .as_ref()
        .map_or(Ok(None), |lakefile| lake_outputs(root, lakefile));
    let snapshot = || {
        let lake_out = lake_out.clone()?;
        snapshot_excluding_lake_outputs(root, config_path, &outputs, lake_out.as_ref())
    };
    let before = should_stamp.then(|| {
        cargo_lock::write_missing(root, (!opts.proof_only).then_some(plan));
        materialize_empty_lake_manifest(root, lake_config.as_ref().ok()).and_then(|()| snapshot())
    });
    if let Some(Ok(snapshot)) = &before {
        warn_about_unread(&snapshot.unread);
    }
    let mut code = run_verify_stages(root, opts, plan, &lake_config, report);
    if let Err(err) = validate_report_outputs(root, opts, plan) {
        return reject_report_outputs(report, opts, err);
    }
    let pending = prepare_pending_stamp(
        root,
        (opts, plan),
        (has_suites, &mut code),
        before,
        &snapshot,
        &lake_out,
        report,
    );
    report.total_duration_ms = Some(elapsed_ms(started));
    code = diagnostics::conclude(root, config_path, report, code);
    annotate(root, opts, report);
    finalize_verify(report, opts, code, || {
        persist_final_stamp(root, config_path, &outputs, &lake_out, &snapshot, pending)
    })
}

fn should_stamp_run(root: &Path, opts: &VerifyOptions, plan: &SuitePlan) -> (bool, bool) {
    let has_suites = if opts.proof_only {
        SuitePlan::resolve(root, &opts.suites, false).map_or(true, |plan| !plan.suites.is_empty())
    } else {
        !plan.suites.is_empty()
    };
    (has_suites, !opts.proof_only || !has_suites)
}

fn run_verify_stages(
    root: &Path,
    opts: &VerifyOptions,
    plan: &SuitePlan,
    lake_config: &Result<toml::Table, String>,
    report: &mut VerifyReport,
) -> i32 {
    match missing_project(root) {
        Some(failure) => refuse(report, failure),
        None => verify_project(root, opts, plan, lake_config, report),
    }
}

fn prepare_pending_stamp<F>(
    root: &Path,
    (opts, plan): (&VerifyOptions, &SuitePlan),
    (has_suites, code): (bool, &mut i32),
    before: Option<Result<agents::InputSnapshot, String>>,
    snapshot: &F,
    lake_out: &Result<Option<agents::LakeOutputs>, String>,
    report: &mut VerifyReport,
) -> Option<(agents::InputSnapshot, agents::PreparedStamp)>
where
    F: Fn() -> Result<agents::InputSnapshot, String>,
{
    let before = before.filter(|_| *code == 0)?;
    let complete = opts.spec_filter.is_none()
        && !plan.filtered_by_name
        && opts.suites.config_path.is_none()
        && !report.oracle_override_unmatched;
    let prepared = before.and_then(|before| {
        require_snapshot(&before, snapshot, lake_out.clone()?.as_ref())?;
        Ok((before, agents::prepare_stamp(root, !has_suites, complete)?))
    });
    match prepared {
        Ok(stamp) => Some(stamp),
        Err(err) => {
            report.passed = false;
            report.preflight_failure = Some("Stamp");
            report.failure_excerpt = Some(err);
            *code = 1;
            None
        }
    }
}

fn persist_final_stamp<F>(
    root: &Path,
    config_path: Option<&Path>,
    outputs: &[PathBuf],
    lake_out: &Result<Option<agents::LakeOutputs>, String>,
    snapshot: &F,
    pending: Option<(agents::InputSnapshot, agents::PreparedStamp)>,
) -> Result<(), String>
where
    F: Fn() -> Result<agents::InputSnapshot, String>,
{
    let Some((before, stamp)) = pending else {
        return Ok(());
    };
    let lake_out = lake_out.clone()?;
    let final_hash = if outputs.is_empty() {
        before.fingerprint
    } else {
        require_snapshot(&before, snapshot, lake_out.as_ref())?;
        agents::fingerprint_with(root, config_path, &[], lake_out.as_ref())?
    };
    stamp.persist(root, config_path, lake_out.as_ref(), &final_hash)
}

/// A session hook must not read a data set or `/usr` because a link in the project says so. The
/// stamp covers what such a link says and not what it leads to, which the user has to know.
fn warn_about_unread(links: &[PathBuf]) {
    for link in links {
        eprintln!(
            "warning: {} leads to a place outside the project that is too large to track. After a change there, run `bluffproof verify` again: the session hook does not see it.",
            link.display()
        );
    }
}

fn verify_project(
    repo_root: &Path,
    opts: &VerifyOptions,
    plan: &SuitePlan,
    lakefile: &Result<toml::Table, String>,
    report: &mut VerifyReport,
) -> i32 {
    let (path_env, elan_home, lean_path) = match lean_environment(repo_root, opts.fresh, report) {
        Ok(tools) => tools,
        Err(code) => return code,
    };
    // The copy of a fresh run holds the oracle, so it lives until the suites are done.
    let Some((_fresh, mut gates)) = lean_gates_in_place(
        repo_root,
        (opts, plan),
        lakefile,
        &lean_path,
        elan_home.as_deref(),
        report,
    ) else {
        return 1;
    };
    note_toolchain(repo_root, &gates.tools, report);
    let preparation = gates.preparation.take();
    if opts.proof_only {
        finish_preparation(preparation);
        report.passed = true;
        return 0;
    }
    let inputs = match plan_parity_inputs(repo_root, opts.fresh, plan, &gates) {
        Ok(inputs) => inputs,
        Err(err) => return parity_failed(report, err),
    };
    report.code_constants.clone_from(&inputs.code);
    let parity_specs = build_parity_features(&gates, &inputs, opts.spec_filter.is_some());
    if let Err(err) = check_threshold(plan.strength.min_percent, parity_specs) {
        report.preflight_failure = Some("Config");
        report.failure_excerpt = Some(err);
        return 2;
    }
    run_parity_and_strength(
        repo_root,
        (opts, plan),
        lakefile,
        (&gates, preparation),
        parity_specs,
        (&path_env, elan_home.as_deref()),
        report,
    )
}

fn build_parity_features<'a>(
    gates: &'a LeanGateResult,
    inputs: &'a ParityInputs,
    filtered_by_spec: bool,
) -> ParityFeatures<'a> {
    ParityFeatures {
        selected: &gates.checked.features,
        inputs,
        all_slugs: &gates.checked.all_slugs,
        filtered_by_spec,
        classic_scope: Some(ClassicScope {
            selected: &gates.selected_classic_stems,
            all: &gates.all_classic_stems,
            routes: &gates.route_stems,
            support: &gates.support_stems,
        }),
    }
}

/// Runs the proof stages of `verify` on every spec for `prove`, and returns the exit code and what
/// they found. Nothing else than `verify` itself writes the stamp.
pub(super) fn check_proofs(root: &Path, config_path: Option<&Path>) -> (i32, VerifyReport) {
    let opts = VerifyOptions {
        format: OutputFormat::Human,
        output_path: None,
        json_output_path: None,
        github_output_path: None,
        comment_marker: String::new(),
        spec_filter: None,
        proof_only: true,
        until: Until::End,
        github_annotations: false,
        fresh: false,
        // Only a run of `verify` decides what the cache holds.
        cache: prove::NO_CACHE,
        save_proofs: None,
        suites: SuiteOptions {
            config_path: config_path.map(Path::to_path_buf),
            ..SuiteOptions::default()
        },
    };
    let mut report = VerifyReport {
        toolchain: read_toolchain(root),
        proof_only: true,
        ..VerifyReport::default()
    };
    let code = match SuitePlan::resolve(root, &opts.suites, true) {
        Ok(plan) => verify_project(root, &opts, &plan, &lake_policy::load(root), &mut report),
        Err(err) => {
            report.preflight_failure = Some("Config");
            report.failure_excerpt = Some(err);
            2
        }
    };
    let code = diagnostics::conclude(root, config_path, &mut report, code);
    (code, report)
}

fn plan_parity_inputs(
    repo_root: &Path,
    fresh: bool,
    plan: &SuitePlan,
    gates: &LeanGateResult,
) -> Result<ParityInputs, String> {
    if plan.suites.is_empty() {
        return Ok(ParityInputs::default());
    }
    let inputs = ParityInputs::plan(
        repo_root,
        &gates.checked.features,
        &gates.checked.all_slugs,
        |sampled| {
            inputs::model_constants(sampled, |modules| {
                let tools = &gates.tools;
                let extract =
                    || tools.run_lean(&native::CONSTANTS, modules, "the model constant extractor");
                match &gates.cache {
                    Some(cache) => cache.constants(tools, modules, extract),
                    None => extract(),
                }
            })
        },
    )?;
    // A seed in a checkout would give every such run the same inputs.
    if fresh || proof_cache::in_ci() {
        return Ok(inputs);
    }
    Ok(inputs.repeat_failed(repo_root))
}

/// What to say when `verify` or `doctor` runs where no project is.
pub(in crate::verify) fn missing_project(root: &Path) -> Option<Failure> {
    let formal = fs::symlink_metadata(root.join("formal"));
    if !formal.is_err_and(|err| err.kind() == std::io::ErrorKind::NotFound) {
        return None;
    }
    let features = gherkin::compiler::specs_dir_state(root)
        == gherkin::compiler::SpecsDirState::HasRegularFeatures;
    let step = if matches!(gherkin::openspec::configured(root), Ok(Some(_))) {
        "`.bluffproof.toml` selects OpenSpec capabilities, so run `bluffproof compile`."
    } else if features {
        "`specs/` holds features, so run `bluffproof compile`."
    } else {
        "Run `bluffproof init <slug> --bdd` to start one, or change to the directory of your project."
    };
    Some(Failure::at(Stage::Config, Code::Project)(format!(
        "no Bluffproof project here: {} has no formal/ directory. {step}",
        root.display()
    )))
}

fn refuse(report: &mut VerifyReport, failure: Failure) -> i32 {
    report.preflight_failure = Some("Config");
    report.failure_excerpt = Some(failure.message.clone());
    report.failure = Some(failure);
    1
}

/// A check module out of step with its spec, or a mistyped `--spec`, is no fault of a feature.
pub(in crate::verify) fn discovery_failure(err: &str) -> Option<Failure> {
    let code = if err.starts_with("no spec is called") {
        Code::Config
    } else if !err.contains("missing `#print axioms")
        && !err.contains("missing paired check module")
    {
        return None;
    } else if err.contains("Run `bluffproof compile`") {
        Code::OutOfSync
    } else {
        Code::StaleEdit
    };
    Some(Failure::at(Stage::SpecDiscovery, code)(err))
}
