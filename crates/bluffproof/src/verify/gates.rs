//! Lean proof gates: forbidden-token scans, Lake build, kernel replay, axiom/meaning
//! audits, and scenario replay against the built oracle.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use serde_json::{Value, json};

use super::cached::{ProofCache, SpecAxioms};
use super::lean_tools::{LeanTools, run_lake_build};
use super::native::{Preparation, Programs};
use super::parity::is_wire_error;
use super::suites::{SuitePlan, parity_failed, run_parity_with_cache};
use super::targets::{
    OracleTarget, lake_build_targets, one_source_per_module, parity_oracle_binary,
    preflight_specs_dir, push_unique_target, relocated_feature_layout, resolve_oracle_target,
    specs_source_dir,
};
use super::temporary::TempDirGuard;
use super::{Until, build_output, toolchain};
use super::{
    VerifyOptions, discovery_failure, fresh, model_values, results, source_check, strength,
};
use crate::diagnostics::{Code, Failure, Stage};
use crate::gherkin::{self, FeatureSpec};
use crate::lake_policy;
use crate::lean_audit::{
    AuditRecords, AuditedModule, AxiomAudit, DiscoveredSpec, discover_specs,
    format_spec_module_name, module_axioms, parse_audit, scan_forbidden_tokens_with_main,
    verify_audit, verify_meaning,
};
use crate::proof_cache;
use crate::report::{GateStatus, RangeReport, SpecReportEntry, VerifyReport};

pub(super) const SCENARIO_TIMEOUT: Duration = Duration::from_secs(30);
pub(super) const REASK_TIMEOUT: Duration = Duration::from_secs(30);
/// Added to the timeout of a batch for each request in it.
const TIMEOUT_PER_REQUEST: Duration = Duration::from_millis(10);

pub(super) struct LeanGateResult {
    pub(super) checked: gherkin::compiler::CheckedFeatures,
    pub(super) selected_classic_stems: Vec<String>,
    pub(super) all_classic_stems: Vec<String>,
    pub(super) route_stems: gherkin::compiler::MainRouteMap,
    pub(super) support_stems: BTreeSet<String>,
    pub(super) packages: Vec<lake_policy::LakePackage>,
    pub(super) modules: Vec<AuditedModule>,
    pub(super) oracle: Result<OracleTarget, String>,
    pub(super) tools: LeanTools,
    /// Holds the oracle and the modules of saved proofs until the suites are done.
    pub(super) cache: Option<ProofCache>,
    /// Compiles native Lean checks in the background while suites run; dropped on early failure.
    pub(super) preparation: Option<Preparation>,
}

pub(super) struct LeanCheck<'a> {
    pub(super) repo_root: &'a Path,
    pub(super) packages: &'a [lake_policy::LakePackage],
    pub(super) specs: &'a [DiscoveredSpec],
    pub(super) blocks: &'a BTreeMap<String, gherkin::compiler::GeneratedBlocks>,
    /// The selected features.
    pub(super) features: &'a [FeatureSpec],
    /// The compiled features by the name of their file in `Specs`, in lowercase.
    pub(super) feature_modules: &'a BTreeSet<String>,
    pub(super) entry: Option<&'a str>,
    /// The file of the oracle entry.
    pub(super) entry_path: &'a Path,
    pub(super) lakefile: &'a toml::Table,
    /// Whether `--spec` limits the run.
    pub(super) filtered: bool,
    pub(super) programs: Arc<Programs>,
}

type ProofCheckOutcome = (SpecAxioms, LeanTools, Vec<AuditedModule>);

/// Runs the Lean stages in the project or, with `--fresh`, in the returned copy of it.
pub(super) fn lean_gates_in_place(
    repo_root: &Path,
    (opts, plan): (&VerifyOptions, &SuitePlan),
    lakefile: &Result<toml::Table, String>,
    lean_path: &OsStr,
    elan_home: Option<&Path>,
    report: &mut VerifyReport,
) -> Option<(Option<fresh::FreshProject>, LeanGateResult)> {
    let fresh = match fresh_project(repo_root, opts, lakefile, report) {
        Ok(fresh) => fresh,
        Err(err) => {
            report.lake_build = GateStatus::Failed;
            report.failure_excerpt = Some(err.message.clone());
            report.failure = Some(err);
            return None;
        }
    };
    let mut cache = match ProofCache::open(repo_root, opts) {
        Ok(cache) => cache,
        Err(err) => return save_proofs_failed(report, &err),
    };
    let build_root = fresh.as_ref().map_or(repo_root, fresh::FreshProject::root);
    let gates = run_lean_gates(
        (repo_root, build_root),
        (opts, plan),
        lakefile,
        (lean_path, elan_home),
        &mut cache,
        report,
    );
    report.proof_cache = cache.report.take();
    if gates.is_none() {
        rewrite_fresh_errors(fresh.as_ref(), report);
    }
    let mut gates = gates?;
    gates.cache = Some(cache);
    Some((fresh, gates))
}

fn rewrite_fresh_errors(fresh: Option<&fresh::FreshProject>, report: &mut VerifyReport) {
    let Some(fresh) = fresh else {
        return;
    };
    let failure = report.failure.as_mut().map(|failure| &mut failure.message);
    for text in report.failure_excerpt.iter_mut().chain(failure) {
        *text = fresh.in_project(text);
    }
}

pub(super) fn save_proofs_failed<T>(report: &mut VerifyReport, reason: &str) -> Option<T> {
    report.preflight_failure = Some("Proof Cache");
    report.failure_excerpt = Some(format!("--save-proofs saved nothing: {reason}"));
    None
}

/// The copy `--fresh` builds in. An invalid Lake configuration is left to the Lean stages, which
/// name it and stop before they build.
fn fresh_project(
    repo_root: &Path,
    opts: &VerifyOptions,
    lakefile: &Result<toml::Table, String>,
    report: &VerifyReport,
) -> Result<Option<fresh::FreshProject>, Failure> {
    let Some(lakefile) = lakefile.as_ref().ok().filter(|_| opts.fresh) else {
        return Ok(None);
    };
    if report.toolchain_in_project == Some(true) {
        return Err(Failure::at(Stage::LakeBuild, Code::Toolchain)(
            "`lake` or `lean` comes from inside the project, which --fresh does not trust. Install the toolchain with `bluffproof toolchain`, or set BLUFFPROOF_ELAN_HOME to one outside the project.",
        ));
    }
    fresh::FreshProject::copy(repo_root, opts.suites.config_path.as_deref(), lakefile)
        .map(Some)
        .map_err(Failure::at(Stage::LakeBuild, Code::Internal))
}

/// Whether `oracle` holds the same bytes as the artifact this run built. A missing target or a
/// read error counts as a mismatch.
pub(super) fn matches_built_oracle(
    oracle: &super::parity::ParityOracle,
    built: &Result<OracleTarget, String>,
) -> bool {
    let Ok(target) = built else {
        return false;
    };
    match (fs::read(&oracle.path), fs::read(&target.binary)) {
        (Ok(used), Ok(built)) => used == built,
        _ => false,
    }
}

/// The spec modules that `--spec` leaves out. A module with a problem of its own does not stop a
/// run that skips it, and then none are named.
fn specs_left_out(formal_dir: &Path, specs_root: &Path, specs: &[DiscoveredSpec]) -> Vec<String> {
    let every = discover_specs(formal_dir, specs_root, None).unwrap_or_default();
    every
        .into_iter()
        .map(|spec| spec.module_name)
        .filter(|name| specs.iter().all(|spec| spec.module_name != *name))
        .collect()
}

/// `lakefile` is the effective Lake configuration this run read, or the error reading it.
fn run_lean_gates(
    (project_root, repo_root): (&Path, &Path),
    (opts, plan): (&VerifyOptions, &SuitePlan),
    lakefile: &Result<toml::Table, String>,
    tool_env: (&OsStr, Option<&Path>),
    cache: &mut ProofCache,
    report: &mut VerifyReport,
) -> Option<LeanGateResult> {
    let formal_dir = repo_root.join("formal");
    // A configuration error is reported after spec discovery, as before, but a readable
    // configuration already names the oracle entry the forbidden-token scan exempts.
    let (mut oracle, main_path, packages) =
        resolve_oracle_and_packages(&formal_dir, repo_root, lakefile);
    scan_sources(
        &formal_dir,
        &main_path,
        packages.as_deref().unwrap_or_default(),
        report,
    )?;
    let checked = check_project_features(
        (project_root, repo_root),
        opts,
        lakefile.as_ref().ok(),
        &oracle,
        report,
    )?;
    let (lakefile, packages) = unwrap_lake_config(lakefile, packages, report)?;
    let (specs_root, specs) =
        find_specs(&formal_dir, lakefile, opts.spec_filter.as_deref(), report)?;
    if let Err(err) = super::suites::preflight_suites(project_root, plan, &checked) {
        parity_failed(report, err);
        return None;
    }
    build_and_finish_gates(
        (project_root, repo_root, &formal_dir, &specs_root),
        (opts, plan),
        (lakefile, packages, &main_path),
        (checked, &specs),
        tool_env,
        (&mut oracle, cache),
        report,
    )
}

fn resolve_oracle_and_packages(
    formal_dir: &Path,
    repo_root: &Path,
    lakefile: &Result<toml::Table, String>,
) -> (
    Result<OracleTarget, String>,
    PathBuf,
    Result<Vec<lake_policy::LakePackage>, String>,
) {
    let oracle = lakefile
        .as_ref()
        .map_err(Clone::clone)
        .and_then(|lakefile| resolve_oracle_target(formal_dir, lakefile));
    let main_path = oracle.as_ref().map_or_else(
        |_| formal_dir.join("Main.lean"),
        |t| repo_root.join(&t.entry),
    );
    let packages = match lakefile {
        Ok(_) => lake_policy::packages(repo_root),
        Err(err) => Err(err.clone()),
    };
    (oracle, main_path, packages)
}

fn check_project_features(
    (project_root, repo_root): (&Path, &Path),
    opts: &VerifyOptions,
    lakefile: Option<&toml::Table>,
    oracle: &Result<OracleTarget, String>,
    report: &mut VerifyReport,
) -> Option<gherkin::compiler::CheckedFeatures> {
    let checked = check_features(repo_root, opts, lakefile, oracle, report)?;
    if project_root != repo_root {
        check_features(project_root, opts, lakefile, oracle, report)?;
    }
    Some(checked)
}

fn unwrap_lake_config<'a>(
    lakefile: &'a Result<toml::Table, String>,
    packages: Result<Vec<lake_policy::LakePackage>, String>,
    report: &mut VerifyReport,
) -> Option<(&'a toml::Table, Vec<lake_policy::LakePackage>)> {
    let configured = lakefile
        .as_ref()
        .map_err(Clone::clone)
        .and_then(|lakefile| Ok((lakefile, packages?)));
    match configured {
        Ok(configured) => Some(configured),
        Err(err) => {
            report.lake_build = GateStatus::Failed;
            report.failure_excerpt = Some(err);
            None
        }
    }
}

fn build_and_finish_gates(
    (project_root, repo_root, formal_dir, specs_root): (&Path, &Path, &Path, &Path),
    (opts, plan): (&VerifyOptions, &SuitePlan),
    (lakefile, packages, main_path): (&toml::Table, Vec<lake_policy::LakePackage>, &Path),
    (checked, specs): (gherkin::compiler::CheckedFeatures, &[DiscoveredSpec]),
    tool_env: (&OsStr, Option<&Path>),
    (oracle, cache): (&mut Result<OracleTarget, String>, &mut ProofCache),
    report: &mut VerifyReport,
) -> Option<LeanGateResult> {
    let entry = oracle.as_ref().ok().map(|target| target.module.clone());
    let check = LeanCheck {
        repo_root,
        packages: &packages,
        specs,
        blocks: &checked.blocks,
        features: &checked.features,
        feature_modules: &checked.all_modules,
        entry: entry.as_deref(),
        entry_path: main_path,
        lakefile,
        filtered: opts.spec_filter.is_some(),
        programs: Arc::new(Programs::new(&opts.cache, opts.fresh, project_root)),
    };
    let (proofs, preparation) =
        reuse_or_check_proofs(&check, (opts, plan), tool_env, oracle, cache, report)?;
    replay_checked_build(formal_dir, oracle, &checked.features, cache, report)?;
    if let Err(err) = cache.keep(&check, opts, &proofs.0, &proofs.1, &proofs.2) {
        return save_proofs_failed(report, &err);
    }
    let mut gates = finish_lean_gates(
        (repo_root, specs_root),
        packages,
        checked,
        specs,
        proofs,
        std::mem::replace(oracle, Err(String::new())),
        report,
    );
    gates.preparation = preparation;
    Some(gates)
}

/// The directory of the specs and those that this run checks. Notes the others in the report.
fn find_specs(
    formal_dir: &Path,
    lakefile: &toml::Table,
    spec_filter: Option<&str>,
    report: &mut VerifyReport,
) -> Option<(PathBuf, Vec<DiscoveredSpec>)> {
    let discovered = specs_source_dir(formal_dir, lakefile).and_then(|specs_root| {
        discover_specs(formal_dir, &specs_root, spec_filter).map(|specs| (specs_root, specs))
    });
    let (specs_root, specs) = match discovered {
        Ok(found) => found,
        Err(err) => {
            report.failure = discovery_failure(&err);
            report.failure_excerpt = Some(format!("Spec discovery failed:\n{err}"));
            return None;
        }
    };
    report.specs_total = specs.len();
    if spec_filter.is_some() {
        report.not_run.specs = specs_left_out(formal_dir, &specs_root, &specs);
    }
    Some((specs_root, specs))
}

/// Replays the scenarios, and fails when the modules are not those that were checked.
fn replay_checked_build(
    formal_dir: &Path,
    oracle: &Result<OracleTarget, String>,
    features: &[FeatureSpec],
    cache: &ProofCache,
    report: &mut VerifyReport,
) -> Option<()> {
    replay_scenarios(formal_dir, oracle, features, report)?;
    if let Err(err) = cache.build_unchanged() {
        report.lake_build = GateStatus::Failed;
        report.failure_excerpt = Some(err);
        return None;
    }
    Some(())
}

/// Scans the project and its dependencies for forbidden Lean, and records the result.
fn scan_sources(
    formal_dir: &Path,
    main_path: &Path,
    packages: &[lake_policy::LakePackage],
    report: &mut VerifyReport,
) -> Option<()> {
    let scanned = scan_forbidden_tokens_with_main(formal_dir, main_path)
        .and_then(|()| packages.iter().skip(1).try_for_each(scan_dependency));
    if let Err(err) = scanned {
        report.forbidden_scan = GateStatus::Failed;
        report.failure_excerpt = Some(format!("Forbidden Lean construct scan failed:\n{err}"));
        return None;
    }
    report.forbidden_scan = GateStatus::Passed;
    Some(())
}

fn ranges_of(feature: &gherkin::FeatureSpec) -> impl Iterator<Item = RangeReport> {
    feature.ranges.iter().map(|(field, declared)| RangeReport {
        spec: feature.module.clone(),
        field: field.clone(),
        min: declared.range.min,
        max: declared.range.max,
        input: declared.input,
        output: declared.output,
    })
}

/// Reads the features and checks that their compiled files are current.
fn check_features(
    repo_root: &Path,
    opts: &VerifyOptions,
    lakefile: Option<&toml::Table>,
    oracle: &Result<OracleTarget, String>,
    report: &mut VerifyReport,
) -> Option<gherkin::compiler::CheckedFeatures> {
    let checked = gherkin::compiler::verify_features(
        repo_root,
        &preflight_specs_dir(&repo_root.join("formal"), lakefile),
        opts.spec_filter.as_deref(),
        opts.suites.config_path.as_deref(),
    );
    match checked {
        Ok(checked) => {
            report.openspec.clone_from(&checked.openspec);
            report.ranges = checked.features.iter().flat_map(ranges_of).collect();
            Some(checked)
        }
        Err(err) => {
            let cause =
                lakefile.and_then(|lakefile| relocated_feature_layout(repo_root, lakefile, oracle));
            report.failure_excerpt = Some(match cause {
                Some(cause) => format!("Spec discovery failed:\n{err}\n{cause}"),
                None => format!("Spec discovery failed:\n{err}"),
            });
            report.failure = Some(err);
            None
        }
    }
}

/// Takes the results of the build, the kernel check and the audits from the proof cache, or runs
/// these stages.
fn reuse_or_check_proofs(
    check: &LeanCheck<'_>,
    (opts, plan): (&VerifyOptions, &SuitePlan),
    (path_env, elan_home): (&OsStr, Option<&Path>),
    oracle: &mut Result<OracleTarget, String>,
    cache: &mut ProofCache,
    report: &mut VerifyReport,
) -> Option<(ProofCheckOutcome, Option<Preparation>)> {
    refuse_tracked_builds(check, report)?;
    match try_cached_proofs(check, opts, (path_env, elan_home), oracle, cache, report) {
        CachedProofs::Hit(hit) => Some((hit, None)),
        CachedProofs::Miss => compile_and_check_proofs(
            check,
            (opts, plan),
            (path_env, elan_home),
            oracle,
            cache,
            report,
        ),
        CachedProofs::Error => None,
    }
}

enum CachedProofs {
    Hit(ProofCheckOutcome),
    Miss,
    Error,
}

fn refuse_tracked_builds(check: &LeanCheck<'_>, report: &mut VerifyReport) -> Option<()> {
    if let Err(err) = toolchain::refuse_tracked_builds(check.packages, check.lakefile) {
        report.forbidden_scan = GateStatus::Failed;
        report.failure_excerpt = Some(format!("Forbidden Lean construct scan failed:\n{err}"));
        report.failure = Some(Failure::at(Stage::ForbiddenScan, Code::TrackedBuild)(err));
        return None;
    }
    Some(())
}

fn try_cached_proofs(
    check: &LeanCheck<'_>,
    opts: &VerifyOptions,
    tool_env: (&OsStr, Option<&Path>),
    oracle: &mut Result<OracleTarget, String>,
    cache: &mut ProofCache,
    report: &mut VerifyReport,
) -> CachedProofs {
    if opts.until == Until::Build {
        return CachedProofs::Miss;
    }
    match cache.find(check, opts, tool_env, oracle) {
        Ok(Some(hit)) => {
            report.lake_build = GateStatus::Passed;
            report.kernel_check = GateStatus::Passed;
            report.axiom_audit = GateStatus::Passed;
            CachedProofs::Hit((hit.axioms, hit.tools, hit.modules))
        }
        Ok(None) => CachedProofs::Miss,
        Err(err) => {
            save_proofs_failed::<()>(report, &err);
            CachedProofs::Error
        }
    }
}

fn compile_and_check_proofs(
    check: &LeanCheck<'_>,
    (opts, plan): (&VerifyOptions, &SuitePlan),
    (path_env, elan_home): (&OsStr, Option<&Path>),
    oracle: &mut Result<OracleTarget, String>,
    cache: &mut ProofCache,
    report: &mut VerifyReport,
) -> Option<(ProofCheckOutcome, Option<Preparation>)> {
    let sources = match source_check::run(check, path_env, elan_home) {
        Ok(sources) => sources,
        Err(err) => {
            report.forbidden_scan = GateStatus::Failed;
            report.failure_excerpt = Some(format!("Forbidden Lean construct scan failed:\n{err}"));
            return None;
        }
    };
    // The checks after the build need these, and compiling them can use the time that Lake takes.
    let preparation = Preparation::start(&check.programs, &needed_programs(check, opts, plan));
    let binary = oracle.as_ref().ok().map(|target| target.binary.as_path());
    if let Err(err) = build_modules(check, binary, path_env, elan_home) {
        drop(preparation);
        report.lake_build = GateStatus::Failed;
        report.model_values = model_values::read(check, &err, path_env, elan_home);
        report.failure_excerpt = Some(format!("lake build --wfail failed:\n{err}"));
        return None;
    }
    report.lake_build = GateStatus::Passed;
    if opts.until == Until::Build {
        return None;
    }
    cache.built(check.packages, oracle);
    let proofs = run_proof_checks(check, &sources, path_env, elan_home, cache, report)?;
    Some((proofs, Some(preparation)))
}

fn needed_programs(
    check: &LeanCheck<'_>,
    opts: &VerifyOptions,
    plan: &SuitePlan,
) -> Vec<&'static super::native::Program> {
    if opts.until == Until::Build {
        return Vec::new();
    }
    let mut needed = vec![&super::native::MEANING, &super::native::AUDIT];
    if !opts.proof_only && !check.features.is_empty() {
        needed.push(&super::native::CONSTANTS);
    }
    if adds_strength_program(opts, plan) {
        needed.push(&super::native::STRENGTH);
    }
    needed
}

fn adds_strength_program(opts: &VerifyOptions, plan: &SuitePlan) -> bool {
    !opts.proof_only && !plan.suites.is_empty() && plan.strength.enabled != Some(false)
}

/// Refuses compiled files that a build must not load. Each command that starts a build of the project
/// calls this first, because the build itself loads modules and runs their initializers. Returns the
/// number of outputs that Lake has to build again.
pub(super) fn prepare_build(
    formal_dir: &Path,
    (packages, lakefile): (&[lake_policy::LakePackage], &toml::Table),
    oracle: Option<&Path>,
    tools: Option<&LeanTools>,
) -> Result<usize, String> {
    toolchain::refuse_tracked_builds(packages, lakefile)?;
    one_source_per_module(formal_dir, lakefile)?;
    let discarded = build_output::discard_unrecorded(formal_dir, packages, oracle)?;
    // The build takes a module of the project before one of Lean.
    tools.map_or(Ok(()), LeanTools::check_module_roots)?;
    Ok(discarded)
}

fn build_modules(
    check: &LeanCheck<'_>,
    oracle: Option<&Path>,
    path_env: &OsStr,
    elan_home: Option<&Path>,
) -> Result<(), String> {
    let formal_dir = check.repo_root.join("formal");
    let mut targets = lake_build_targets(check.lakefile);
    // Every audited module is a target of its own, so none can be read from an older build.
    for spec in check.specs {
        push_unique_target(&mut targets, &format!("+{}", spec.module_name));
        push_unique_target(&mut targets, &format!("+{}", spec.check_module()));
    }
    // The checks after the build report a toolchain that cannot be used.
    let tools = LeanTools::resolve(check, check.packages, path_env, elan_home).ok();
    let project = (check.packages, check.lakefile);
    let discarded = prepare_build(&formal_dir, project, oracle, tools.as_ref())?;
    if discarded > 0 {
        eprintln!(
            "warning: {discarded} build outputs in formal/ differ from Lake's record of them. Something else changed them, so Lake builds them again."
        );
    }
    run_lake_build(&formal_dir, path_env, elan_home, &targets)?;
    oracle.map_or(Ok(()), build_output::check_linked)
}

fn scan_dependency(package: &lake_policy::LakePackage) -> Result<(), String> {
    // A dependency has no oracle entry, so no file gets its `partial` exemption.
    scan_forbidden_tokens_with_main(&package.dir, Path::new(""))
}

/// Audits the built modules and replays them through the kernel. The audit runs first because it
/// lists the modules to replay.
fn run_proof_checks(
    check: &LeanCheck<'_>,
    sources: &source_check::CheckedSources,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    cache: &mut ProofCache,
    report: &mut VerifyReport,
) -> Option<ProofCheckOutcome> {
    let (tools, records) = audit_modules(check, sources, path_env, elan_home, report)?;
    let audited = verify_audit(check.blocks, check.specs, &records);
    let (kernel, meaning) = run_kernel_and_meaning(
        &tools,
        check,
        sources,
        &records,
        cache,
        needs_meaning(&audited),
    );
    if let Err(err) = kernel {
        report.kernel_check = GateStatus::Failed;
        report.failure_excerpt = Some(format!("leanchecker failed:\n{err}"));
        return None;
    }
    report.kernel_check = GateStatus::Passed;
    record_axiom_audit(check, tools, records.modules, audited, meaning, report)
}

fn needs_meaning(audited: &Result<AxiomAudit, String>) -> bool {
    audited.is_ok()
        || audited
            .as_ref()
            .is_err_and(|err| err.starts_with("VACUOUS_THM:"))
}

fn audit_modules(
    check: &LeanCheck<'_>,
    sources: &source_check::CheckedSources,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    report: &mut VerifyReport,
) -> Option<(LeanTools, AuditRecords)> {
    let audited =
        LeanTools::resolve(check, check.packages, path_env, elan_home).and_then(|tools| {
            tools.check_module_roots()?;
            let output = tools.audit(check.specs, check.entry)?;
            let records = parse_audit(&output, check.specs.len())?;
            sources.cover(&records.modules)?;
            source_check::one_library_each(&records.modules, check.packages, check.entry)?;
            sources.list_theorems(check.specs)?;
            Ok((tools, records))
        });
    match audited {
        Ok(audited) => Some(audited),
        Err(err) => {
            report.axiom_audit = GateStatus::Failed;
            report.failure_excerpt = Some(format!("Lean axiom audit invocation failed:\n{err}"));
            None
        }
    }
}

fn run_kernel_and_meaning(
    tools: &LeanTools,
    check: &LeanCheck<'_>,
    sources: &source_check::CheckedSources,
    records: &AuditRecords,
    cache: &mut ProofCache,
    run_meaning: bool,
) -> (Result<(), String>, Option<Result<(), String>>) {
    thread::scope(|scope| {
        let meaning =
            run_meaning.then(|| scope.spawn(|| check_meaning(tools, check, sources, records)));
        let kernel = cache.check_kernel(&records.modules, check.filtered, tools);
        let meaning = meaning.map(|handle| {
            handle
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
        });
        (kernel, meaning)
    })
}

fn record_axiom_audit(
    check: &LeanCheck<'_>,
    tools: LeanTools,
    modules: Vec<AuditedModule>,
    audited: Result<AxiomAudit, String>,
    meaning: Option<Result<(), String>>,
    report: &mut VerifyReport,
) -> Option<ProofCheckOutcome> {
    let result = match (audited, meaning) {
        (Ok(map), Some(meaning)) => meaning.map(|()| map),
        (Err(err), Some(meaning)) => Err(with_other_errors(err, meaning)),
        (result, None) => result,
    };
    match result {
        Ok(map) => {
            report.axiom_audit = GateStatus::Passed;
            let axioms = |module: &str| module_axioms(&map, module).into_iter().collect();
            let specs = check
                .specs
                .iter()
                .map(|spec| (spec.module_name.clone(), axioms(&spec.module_name)))
                .collect();
            Some((specs, tools, modules))
        }
        Err(err) => {
            report.axiom_audit = GateStatus::Failed;
            report.failure_excerpt = Some(format!("Axiom audit failed:\n{err}"));
            None
        }
    }
}

/// The error about a statement that is empty by its form, with what the meaning check finds, so that
/// one run reports all empty theorems.
pub(super) fn with_other_errors(err: String, meaning: Result<(), String>) -> String {
    let Err(others) = meaning else {
        return err;
    };
    if others.contains(&err) {
        others
    } else {
        format!("{err}\n{others}")
    }
}

/// The meaning check loads the project's Lean extensions, so it runs in a process of its own after
/// the main audit has refused what is forbidden, and its output can only fail the run.
fn check_meaning(
    tools: &LeanTools,
    check: &LeanCheck<'_>,
    sources: &source_check::CheckedSources,
    records: &AuditRecords,
) -> Result<(), String> {
    let output = tools.check_meaning(check.specs, check.blocks, sources.input())?;
    verify_meaning(check.blocks, check.specs, records, &output)
}

fn finish_lean_gates(
    (repo_root, specs_root): (&Path, &Path),
    packages: Vec<lake_policy::LakePackage>,
    checked: gherkin::compiler::CheckedFeatures,
    specs: &[DiscoveredSpec],
    (mut axioms, tools, modules): ProofCheckOutcome,
    oracle: Result<OracleTarget, String>,
    report: &mut VerifyReport,
) -> LeanGateResult {
    for spec in specs {
        report.theorems_verified += spec.theorems.len();
        report.examples_verified += spec.example_count;
        report.specs_passed += 1;
        report.specs.push(SpecReportEntry {
            module_name: spec.module_name.clone(),
            rel_path: spec.rel_path.clone(),
            theorem_count: spec.theorems.len(),
            example_count: spec.example_count,
            axioms: axioms.remove(&spec.module_name).unwrap_or_default(),
            passed: true,
            comparisons: 0,
        });
    }

    let selected_classic_stems = specs
        .iter()
        .filter_map(|spec| {
            spec.rel_path
                .strip_prefix("Specs/")
                .and_then(|s| s.strip_suffix(".lean"))
                .filter(|stem| !checked.all_modules.contains(&stem.to_ascii_lowercase()))
                .map(str::to_owned)
        })
        .collect();
    let all_classic_stems = gherkin::compiler::classic_spec_stems(specs_root, &checked.all_modules);
    let route_stems = match &oracle {
        Ok(target) => gherkin::compiler::oracle_route_stems(repo_root, &target.entry, specs_root),
        Err(err) => gherkin::compiler::MainRouteMap::unproven(Path::new("formal"), err.clone()),
    };
    LeanGateResult {
        checked,
        selected_classic_stems,
        all_classic_stems,
        route_stems,
        support_stems: gherkin::compiler::support_module_stems(specs_root),
        packages,
        modules,
        oracle,
        tools,
        cache: None,
        preparation: None,
    }
}

/// Replays the scenarios of the compiled features, if any, and records the result.
fn replay_scenarios(
    formal_dir: &Path,
    oracle: &Result<OracleTarget, String>,
    features: &[FeatureSpec],
    report: &mut VerifyReport,
) -> Option<()> {
    if features.is_empty() {
        return Some(());
    }
    if let Err(err) = verify_bdd_scenarios(formal_dir, oracle, features) {
        report.bdd_scenarios = Some(GateStatus::Failed);
        report.failure_excerpt = Some(format!("Built-oracle scenario audit failed:\n{err}"));
        return None;
    }
    report.bdd_scenarios = Some(GateStatus::Passed);
    Some(())
}

pub(super) fn verify_bdd_scenarios(
    formal_dir: &Path,
    oracle: &Result<OracleTarget, String>,
    features: &[FeatureSpec],
) -> Result<(), String> {
    let target = oracle.as_ref().map_err(Clone::clone)?;
    if target.name != "bluffproof-oracle" || target.entry != Path::new("formal/Main.lean") {
        return Err(format!(
            "compiled features need the generated `bluffproof-oracle` built from formal/Main.lean, but Lake builds `{}` from {}",
            target.name,
            target.entry.display()
        ));
    }
    let temp = TempDirGuard::new("bluffproof-scenarios")?;
    let primary: Vec<(&FeatureSpec, &str)> = features
        .iter()
        .map(|feature| (feature, feature.slug.as_str()))
        .collect();
    verify_route_batch(formal_dir, &target.binary, temp.path(), &primary)?;

    let aliases: Vec<(&FeatureSpec, &str)> = features
        .iter()
        .filter_map(|feature| {
            let slug = feature.slug.as_str();
            let alias = super::init::strip_numeric_prefix(slug);
            (alias != slug).then_some((feature, alias))
        })
        .collect();
    verify_route_batch(formal_dir, &target.binary, temp.path(), &aliases)
}

fn verify_route_batch(
    formal_dir: &Path,
    binary: &Path,
    temp: &Path,
    routes: &[(&FeatureSpec, &str)],
) -> Result<(), String> {
    if routes.is_empty() {
        return Ok(());
    }
    let probe = json!({"__bluffproof_probe__": null}).to_string();
    let mut requests = Vec::new();
    let mut batches = Vec::with_capacity(routes.len());
    for &(feature, route) in routes {
        let start = requests.len();
        requests.extend(
            feature
                .scenarios
                .iter()
                .map(|scenario| json!(scenario.input).to_string())
                .chain([probe.clone()])
                .map(|input| oracle_request(route, &input)),
        );
        batches.push((feature, route, start..requests.len()));
    }
    let replies =
        query_oracle(formal_dir, binary, temp, &requests, SCENARIO_TIMEOUT).map_err(|err| {
            let (feature, route, _) = batches
                .iter()
                .find(|(_, route, _)| err.contains(&format!("{{\"spec\":{},", json!(route))))
                .unwrap_or(&batches[0]);
            format!("spec {:?}, route {route:?}: {err}", feature.slug)
        })?;
    for (feature, route, range) in batches {
        check_scenario_replies(feature, route, &replies[range])?;
    }
    Ok(())
}

fn check_scenario_replies(
    feature: &FeatureSpec,
    route: &str,
    replies: &[Value],
) -> Result<(), String> {
    let slug = feature.slug.as_str();
    for (scenario, actual) in feature.scenarios.iter().zip(replies) {
        if actual.as_object() != Some(&scenario.output) {
            return Err(format!(
                "spec {slug:?}, route {route:?}, scenario {:?}: expected {}, got {actual}",
                scenario.title,
                json!(scenario.output)
            ));
        }
    }
    let actual = &replies[feature.scenarios.len()];
    if !is_wire_error(actual) {
        return Err(format!(
            "spec {slug:?}, route {route:?}, invalid-wire probe: expected a string error, got {actual}"
        ));
    }
    Ok(())
}

/// One request line for the oracle. The oracle rejects a literal U+FFFD, because Lean puts one
/// in place of each invalid UTF-8 sequence, so a genuine one travels as an escape.
pub(super) fn oracle_request(route: &str, input_json: &str) -> String {
    format!("{{\"spec\":{},\"input\":{input_json}}}", json!(route)).replace('\u{FFFD}', "\\ufffd")
}

/// Asks one oracle process every request and returns one reply per request, in order. The
/// process gets `base` plus a little per request before it is killed.
pub(super) fn query_oracle(
    cwd: &Path,
    binary: &Path,
    temp: &Path,
    requests: &[String],
    base: Duration,
) -> Result<Vec<Value>, String> {
    let count = u32::try_from(requests.len()).unwrap_or(u32::MAX);
    let timeout = base.saturating_add(TIMEOUT_PER_REQUEST.saturating_mul(count));
    // Regular files give the oracle EOF and prevent pipe backpressure during a batch.
    let output_path = temp.join("stdout");
    let stderr_path = temp.join("stderr");
    let outcome = spawn_and_wait_oracle(
        cwd,
        binary,
        temp,
        requests,
        (&output_path, &stderr_path),
        timeout,
    )
    .map_err(|err| err.to_string())?;
    decode_oracle_replies(&output_path, requests, outcome)
}

fn spawn_and_wait_oracle(
    cwd: &Path,
    binary: &Path,
    temp: &Path,
    requests: &[String],
    (output_path, stderr_path): (&Path, &Path),
    timeout: Duration,
) -> std::io::Result<Result<(), String>> {
    let input_path = temp.join("stdin");
    let mut input = requests.join("\n");
    input.push('\n');
    fs::write(&input_path, input)?;
    let mut child = Command::new(binary)
        .current_dir(cwd)
        .env_remove("__BLUFFPROOF_REAL_ORACLE")
        .env_remove("__BLUFFPROOF_ORACLE_REPLIES")
        .stdin(fs::File::open(input_path)?)
        .stdout(fs::File::create(output_path)?)
        .stderr(fs::File::create(stderr_path)?)
        .spawn()?;
    wait_for_oracle(&mut child, stderr_path, timeout)
}

fn wait_for_oracle(
    child: &mut std::process::Child,
    stderr_path: &Path,
    timeout: Duration,
) -> std::io::Result<Result<(), String>> {
    let deadline = Instant::now() + timeout;
    let mut poll = Duration::from_micros(200);
    loop {
        match child.try_wait() {
            Ok(Some(status)) if status.success() => return Ok(Ok(())),
            Ok(Some(status)) => {
                let stderr = fs::read(stderr_path).unwrap_or_default();
                return Ok(Err(format!(
                    "oracle exited with {status}: {}",
                    String::from_utf8_lossy(&stderr).trim()
                )));
            }
            Ok(None) if Instant::now() < deadline => {
                thread::sleep(poll);
                poll = (poll * 2).min(Duration::from_millis(5));
            }
            result => {
                let _ = child.kill();
                let _ = child.wait();
                return result.map(|_| {
                    Err(format!(
                        "oracle did not exit within {} seconds",
                        timeout.as_secs()
                    ))
                });
            }
        }
    }
}

pub(super) fn finish_preparation(preparation: Option<Preparation>) {
    if let Some(preparation) = preparation {
        preparation.finish();
    }
}

pub(super) fn run_parity_and_strength(
    repo_root: &Path,
    (opts, plan): (&VerifyOptions, &SuitePlan),
    lakefile: &Result<toml::Table, String>,
    (gates, preparation): (&LeanGateResult, Option<Preparation>),
    parity_specs: super::suites::ParityFeatures<'_>,
    (path_env, elan_home): (&OsStr, Option<&Path>),
    report: &mut VerifyReport,
) -> i32 {
    let bluffproof_bin = std::env::var_os("BLUFFPROOF_ORACLE_BIN");
    let legacy_bin = std::env::var_os("LEAN_ORACLE_BIN");
    let oracle = parity_oracle_binary(
        &gates.oracle,
        bluffproof_bin.as_deref(),
        legacy_bin.as_deref(),
    );
    let oracle_path = oracle
        .as_ref()
        .map(|oracle| oracle.path.clone())
        .map_err(Clone::clone);
    let override_used = oracle
        .as_ref()
        .ok()
        .filter(|o| o.override_var.is_some())
        .cloned();
    if let Some(oracle) = &override_used
        && let Err(err) = check_override(oracle, &gates.oracle, plan, report)
    {
        return parity_failed(report, err);
    }
    let parity_cache = super::suites::open_parity_cache(
        repo_root,
        opts,
        plan,
        lakefile,
        oracle_path.as_deref().ok(),
        report.oracle_override_unmatched,
    );
    let code = run_parity_with_cache(
        repo_root,
        oracle.map(|o| o.path),
        plan,
        parity_specs,
        path_env,
        elan_home,
        report,
        parity_cache.as_ref(),
    );
    note_override(override_used.as_ref(), report);
    if code != 0 {
        return code;
    }
    score_project_strength(
        repo_root,
        (opts, plan),
        lakefile,
        (gates, preparation),
        oracle_path,
        parity_specs,
        report,
    )
}

fn score_project_strength(
    repo_root: &Path,
    (opts, plan): (&VerifyOptions, &SuitePlan),
    lakefile: &Result<toml::Table, String>,
    (gates, preparation): (&LeanGateResult, Option<Preparation>),
    oracle_path: Result<PathBuf, String>,
    parity_specs: super::suites::ParityFeatures<'_>,
    report: &mut VerifyReport,
) -> i32 {
    if plan.strength.enabled == Some(false) {
        finish_preparation(preparation);
        return 0;
    }
    // Every check has passed. From here on only a threshold of the project can fail the run.
    let sources = spec_sources(repo_root, lakefile);
    let results = strength_results(
        repo_root,
        opts,
        gates,
        oracle_path.as_deref().ok(),
        sources.as_deref(),
        report,
    );
    let context = strength::Context {
        root: repo_root,
        sources,
        tools: &gates.tools,
        oracle: strength_oracle(repo_root, oracle_path, report),
        results,
    };
    let jobs = strength::jobs(parity_specs, report);
    report.strength = strength::score(&context, &jobs);
    finish_preparation(preparation);
    check_strength(plan.strength.min_percent, parity_specs, report)
}

fn strength_results(
    repo_root: &Path,
    opts: &VerifyOptions,
    gates: &LeanGateResult,
    oracle: Option<&Path>,
    sources: Option<&Path>,
    report: &VerifyReport,
) -> Option<results::StrengthResults> {
    let valid_oracle = oracle.filter(|_| !report.oracle_override_unmatched)?;
    report.proof_cache.as_ref()?.key.as_ref()?;
    let store = proof_cache::Store::choose(&opts.cache, opts.fresh, repo_root)
        .ok()??
        .results()?;
    results::StrengthResults::open_for_modules(
        store,
        &gates.packages,
        valid_oracle,
        (repo_root, sources),
        &gates.tools,
        &gates.modules,
    )
}

/// Refuses an oracle that this run did not build when the project requires suites.
fn check_override(
    oracle: &super::parity::ParityOracle,
    built: &Result<OracleTarget, String>,
    plan: &SuitePlan,
    report: &mut VerifyReport,
) -> Result<(), String> {
    report.oracle_override_unmatched = !matches_built_oracle(oracle, built);
    if plan.require_suites && !plan.suites.is_empty() && report.oracle_override_unmatched {
        super::parity::mark_oracle_override(report, oracle);
        return Err(unmatched_override_error(oracle, built));
    }
    Ok(())
}

/// Names the oracle that the suites asked, when it is not the one of this run.
fn note_override(oracle: Option<&super::parity::ParityOracle>, report: &mut VerifyReport) {
    let Some(oracle) = oracle else {
        return;
    };
    if report.suites.is_empty() {
        report.oracle_override_unmatched = false;
    } else {
        super::parity::mark_oracle_override(report, oracle);
    }
}

fn unmatched_override_error(
    oracle: &super::parity::ParityOracle,
    built: &Result<OracleTarget, String>,
) -> String {
    let var = oracle.override_var.unwrap_or("BLUFFPROOF_ORACLE_BIN");
    let built = match built {
        Ok(target) => format!("the oracle this run built, {}", target.binary.display()),
        Err(err) => format!("an oracle this run built ({err})"),
    };
    format!(
        "{var}={} does not match {built}, so parity with it says nothing about the proven model. Unset {var} to test against the built oracle; required suites (--require-suites or require_suites) accept only the built oracle",
        oracle.path.display()
    )
}

/// The directory of the module `Specs.X` without `Specs/X.lean`.
fn spec_sources(repo_root: &Path, lakefile: &Result<toml::Table, String>) -> Option<PathBuf> {
    let specs = specs_source_dir(&repo_root.join("formal"), lakefile.as_ref().ok()?).ok()?;
    specs.parent().map(Path::to_path_buf)
}

/// The oracle that confirms the advice of the score, or why there cannot be a score.
fn strength_oracle(
    repo_root: &Path,
    path: Result<PathBuf, String>,
    report: &VerifyReport,
) -> Result<super::parity::TrustedOracle, String> {
    if report.oracle_override_unmatched {
        return Err("the suites asked an oracle that this run did not build".into());
    }
    super::parity::TrustedOracle::new(repo_root, path?)
}

/// Refuses a threshold for hand-written specs, before any suite runs.
pub(super) fn check_threshold(
    min_percent: Option<u8>,
    specs: super::suites::ParityFeatures<'_>,
) -> Result<(), String> {
    match (min_percent, super::suites::classic_modules(specs).next()) {
        (Some(_), Some(stem)) => Err(format!(
            "[strength] min_percent cannot be used with a hand-written spec such as {}. Its test chooses its own inputs, and they can change from run to run, so the same code could pass once and fail once. Remove `min_percent`, or check the features alone with `--spec` and a configuration file of their own.",
            format_spec_module_name(stem)
        )),
        _ => Ok(()),
    }
}

/// Fails the run when a suite notices less than the project asks for, and when nobody can tell,
/// because a spec has no score.
fn check_strength(
    min_percent: Option<u8>,
    specs: super::suites::ParityFeatures<'_>,
    report: &mut VerifyReport,
) -> i32 {
    let Some(min_percent) = min_percent else {
        return 0;
    };
    let found = crate::strength::shortfall(
        &report.strength,
        &super::suites::compared_modules(specs),
        min_percent,
    );
    let code = match (found.unscored.is_empty(), found.below.is_empty()) {
        (true, true) => {
            for spec in &mut report.strength {
                spec.min_percent = Some(min_percent);
            }
            return 0;
        }
        (true, false) => Code::Strength,
        (false, _) => Code::Unscored,
    };
    let message = [found.unscored, found.below].concat().join("\n");
    report.passed = false;
    report.preflight_failure = Some("Strength");
    report.failure_excerpt = Some(message.clone());
    report.failure = Some(Failure::at(Stage::Strength, code)(message));
    1
}

fn decode_oracle_replies(
    output_path: &Path,
    requests: &[String],
    outcome: Result<(), String>,
) -> Result<Vec<Value>, String> {
    let output = fs::read(output_path).map_err(|err| err.to_string())?;
    let mut lines: Vec<&[u8]> = output.split(|&byte| byte == b'\n').collect();
    // What follows the last newline is empty, or a reply the oracle did not finish.
    lines.pop();
    if let Err(err) = outcome {
        return Err(match requests.get(lines.len()) {
            Some(request) => format!("{err}; first request without a reply: {}", shown(request)),
            None => err,
        });
    }
    if lines.len() != requests.len() {
        return Err(format!(
            "oracle returned {} replies to {} requests",
            lines.len(),
            requests.len()
        ));
    }
    lines
        .into_iter()
        .zip(requests)
        .map(|(line, request)| {
            serde_json::from_slice(line)
                .map_err(|err| format!("invalid JSON reply to {}: {err}", shown(request)))
        })
        .collect()
}

/// `text`, cut to a length that fits in an error message.
pub(super) fn shown(text: &str) -> String {
    const MAX_CHARS: usize = 400;
    match text.char_indices().nth(MAX_CHARS) {
        Some((end, _)) => format!("{}... ({} bytes)", &text[..end], text.len()),
        None => text.to_owned(),
    }
}
