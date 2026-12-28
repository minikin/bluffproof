//! Differential test suite planning, Cargo/adapter preflight, and parity execution.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use serde_json::Value;

use super::cached::{ParityCache, is_cacheable_suite};
use super::init::{InitLanguage, strip_numeric_prefix, to_pascal_case};
use super::parity::{
    ParityRequirements, SuiteObservations, TrustedOracle, comparison_minimum, run_suite,
};
use super::verify_env::command_in_path;
use crate::config::{Config, StrengthConfig, SuiteConfig};
use crate::diagnostics::{self, SuiteFacts};
use crate::gherkin;
use crate::gherkin::FeatureSpec;
use crate::gherkin::inputs::{self, ParityInputs};
use crate::lean_audit::{format_spec_module_name, listed_names};
use crate::report::{GateStatus, SuiteReportEntry, VerifyReport, suite_failure_header};

pub(super) const CLASSIC_MIN_REPLIES: usize = 100;
/// Distinct accepted inputs a suite must report for each hand-written spec it covers.
pub(super) const CLASSIC_MIN_DISTINCT: usize = 100;
const DEFAULT_SUITE_TIMEOUT: Duration = Duration::from_secs(600);

#[derive(Default)]
pub(crate) struct SuiteOptions {
    pub(crate) config_path: Option<PathBuf>,
    pub(crate) names: Vec<String>,
    pub(crate) require_suites: bool,
}

pub(super) struct SuitePlan {
    pub(super) config_path: Option<PathBuf>,
    pub(super) require_suites: bool,
    pub(super) filtered_by_name: bool,
    /// The configured suites that `--suite` leaves out.
    pub(super) left_out: Vec<String>,
    pub(super) max_parallel: usize,
    pub(super) suites: Vec<Suite>,
    pub(super) strength: StrengthConfig,
}

pub(super) struct Suite {
    pub(super) name: String,
    pub(super) cwd: PathBuf,
    pub(super) argv: Vec<String>,
    pub(super) spec: Option<String>,
    pub(super) env: BTreeMap<String, String>,
    pub(super) timeout: Duration,
}

impl Suite {
    pub(super) fn new(name: &str, cwd: &Path, argv: &[&str]) -> Self {
        Self {
            name: name.into(),
            cwd: cwd.into(),
            argv: argv.iter().map(|arg| (*arg).into()).collect(),
            spec: None,
            env: BTreeMap::new(),
            timeout: DEFAULT_SUITE_TIMEOUT,
        }
    }

    pub(super) fn program(&self) -> PathBuf {
        let path = Path::new(&self.argv[0]);
        if path.file_name() == Some(path.as_os_str()) {
            path.into()
        } else {
            self.cwd.join(path)
        }
    }

    pub(super) fn path_env<'a>(&'a self, default: &'a OsStr) -> &'a OsStr {
        self.env.get("PATH").map_or(default, OsStr::new)
    }

    pub(super) fn check(&self, path_env: &OsStr) -> Result<(), String> {
        if !self.cwd.is_dir() {
            return Err(format!(
                "working directory does not exist: {}",
                self.cwd.display()
            ));
        }
        let program = self.program();
        if !command_in_path(&program, self.path_env(path_env), &self.cwd) {
            let hint = missing_program_hint(&self.argv[0], &self.cwd);
            return Err(format!("program {} is missing{hint}", program.display()));
        }
        Ok(())
    }
}

fn missing_program_hint(program: &str, cwd: &Path) -> &'static str {
    match program {
        "./node_modules/.bin/vitest" if !gherkin::harness::npm_has_dependency(cwd, "vitest") => {
            "; a generated parity test runs without it, so create one with `bluffproof init`, or add vitest to package.json"
        }
        "./node_modules/.bin/vitest" => "; run `npm ci`",
        "pytest" => "; install pytest in PATH or .venv/bin",
        "go" => {
            "; install Go 1.21 or later from https://go.dev/dl/ and put its bin directory in PATH"
        }
        _ => "",
    }
}

impl SuitePlan {
    pub(super) fn resolve(
        repo_root: &Path,
        options: &SuiteOptions,
        proof_only: bool,
    ) -> Result<Self, String> {
        let (config_path, config) = match Config::load(repo_root, options.config_path.as_deref())? {
            Some((path, config)) => (Some(path), config),
            None => (None, Config::default()),
        };

        check_suite_names(&config, &options.names)?;
        let left_out = left_out_suites(config.suites.as_ref(), &options.names);
        let suites = resolve_plan_suites(
            repo_root,
            config_path.as_deref(),
            config.suites,
            &options.names,
            proof_only,
        );

        Ok(Self {
            config_path,
            require_suites: !proof_only
                && (options.require_suites || config.require_suites.unwrap_or(false)),
            filtered_by_name: !options.names.is_empty(),
            left_out,
            max_parallel: config
                .max_parallel_suites
                .map_or_else(default_parallel_suites, |limit| {
                    usize::try_from(limit.get()).unwrap_or(usize::MAX)
                }),
            suites,
            strength: config.strength.unwrap_or_default(),
        })
    }
}

fn left_out_suites(
    configured: Option<&BTreeMap<String, SuiteConfig>>,
    names: &[String],
) -> Vec<String> {
    let Some(configured) = configured.filter(|_| !names.is_empty()) else {
        return Vec::new();
    };
    configured
        .keys()
        .filter(|name| !names.contains(name))
        .cloned()
        .collect()
}

fn resolve_plan_suites(
    repo_root: &Path,
    config_path: Option<&Path>,
    configured: Option<BTreeMap<String, SuiteConfig>>,
    names: &[String],
    proof_only: bool,
) -> Vec<Suite> {
    if proof_only {
        return Vec::new();
    }
    let Some(configured) = configured else {
        return detect_suites(repo_root);
    };
    let config_dir = config_path.and_then(Path::parent).unwrap_or(repo_root);
    configured
        .into_iter()
        .filter(|(name, _)| names.is_empty() || names.contains(name))
        .map(|(name, suite)| Suite {
            name,
            cwd: suite
                .cwd
                .map_or_else(|| config_dir.to_path_buf(), |cwd| config_dir.join(cwd)),
            argv: suite.command,
            spec: suite.spec,
            env: suite.env.unwrap_or_default(),
            timeout: suite
                .timeout_seconds
                .map_or(DEFAULT_SUITE_TIMEOUT, |seconds| {
                    Duration::from_secs(u64::from(seconds.get()))
                }),
        })
        .collect()
}

fn check_suite_names(config: &Config, names: &[String]) -> Result<(), String> {
    if names.is_empty() {
        return Ok(());
    }
    let configured = config
        .suites
        .as_ref()
        .filter(|suites| !suites.is_empty())
        .ok_or("--suite requires at least one configured suite")?;
    for name in names {
        if !configured.contains_key(name) {
            return Err(format!(
                "unknown suite {name:?}; configured suites: {}",
                listed_names(&configured.keys().cloned().collect::<Vec<_>>())
            ));
        }
    }
    Ok(())
}

/// Half the cores, at least one. Test runners use several threads each, and a suite starved of
/// CPU can miss its own timeouts.
fn default_parallel_suites() -> usize {
    thread::available_parallelism().map_or(1, |cores| (cores.get() / 2).max(1))
}

pub(crate) fn parity_suites_exist(root: &Path) -> bool {
    SuitePlan::resolve(root, &SuiteOptions::default(), false)
        .map_or(true, |plan| !plan.suites.is_empty())
}

pub(crate) fn bdd_language(root: &Path) -> InitLanguage {
    if root.join("Cargo.toml").is_file() {
        InitLanguage::Rust
    } else if root.join("package.json").is_file() {
        InitLanguage::TypeScript
    } else if root.join("pyproject.toml").is_file() {
        InitLanguage::Python
    } else if root.join("go.mod").is_file() {
        InitLanguage::Go
    } else {
        InitLanguage::Rust
    }
}

pub(super) fn detect_suites(repo_root: &Path) -> Vec<Suite> {
    let mut suites = Vec::new();
    if repo_root.join("Cargo.toml").is_file() {
        suites.push(Suite::new(
            "Rust",
            repo_root,
            &["cargo", "test", "--locked", "--workspace"],
        ));
    }
    if repo_root.join("package.json").is_file() {
        suites.push(detect_ts_suite(repo_root));
    }
    if repo_root.join("pyproject.toml").is_file() {
        suites.push(detect_python_suite(repo_root));
    }
    suites.extend(go_suite(repo_root));
    suites
}

fn detect_ts_suite(repo_root: &Path) -> Suite {
    let mut suite = Suite::new(
        "TypeScript",
        repo_root,
        &["./node_modules/.bin/vitest", "run"],
    );
    if !repo_root.join("node_modules/.bin/vitest").is_file()
        && !gherkin::harness::npm_has_dependency(repo_root, "vitest")
    {
        let tests = bdd_tests(repo_root, ".oracle.test.ts");
        if !tests.is_empty() {
            suite = Suite::new("TypeScript", repo_root, &["node", "--test"]);
            suite.argv.extend(tests);
        }
    }
    suite
}

fn detect_python_suite(repo_root: &Path) -> Suite {
    let mut suite = Suite::new("Python", repo_root, &["pytest"]);
    if !repo_root.join(".venv/bin/pytest").is_file()
        && gherkin::compiler::specs_dir_state(repo_root)
            == gherkin::compiler::SpecsDirState::HasRegularFeatures
        && !bdd_tests(repo_root, "_oracle.py").is_empty()
    {
        suite = Suite::new(
            "Python",
            repo_root,
            &[
                "python3",
                "-m",
                "unittest",
                "discover",
                "-s",
                "tests",
                "-p",
                "test_*_oracle.py",
            ],
        );
    }
    suite
}

fn go_suite(root: &Path) -> Option<Suite> {
    // Go keeps the result of a test that passed. `-count=1` runs it again.
    let command = ["go", "test", "-count=1", "./tests/..."];
    let tested = root.join("go.mod").is_file() && gherkin::harness::has_go_tests(root);
    tested.then(|| Suite::new("Go", root, &command))
}

fn bdd_tests(root: &Path, suffix: &str) -> Vec<String> {
    let Ok(entries) = fs::read_dir(root.join("tests")) else {
        return Vec::new();
    };
    let mut tests: Vec<_> = entries
        .flatten()
        .filter_map(|entry| {
            let name = entry.file_name().into_string().ok()?;
            name.ends_with(suffix).then(|| format!("tests/{name}"))
        })
        .collect();
    tests.sort();
    tests
}

#[derive(Clone, Copy)]
pub(super) struct ClassicScope<'a> {
    pub(super) selected: &'a [String],
    pub(super) all: &'a [String],
    pub(super) routes: &'a gherkin::compiler::MainRouteMap,
    /// Modules that only support other specs, so a suite owes them no evidence.
    pub(super) support: &'a BTreeSet<String>,
}

#[derive(Clone, Copy)]
pub(super) struct ParityFeatures<'a> {
    pub(super) selected: &'a [FeatureSpec],
    /// The inputs every suite must compare, whatever else it generates.
    pub(super) inputs: &'a ParityInputs,
    pub(super) all_slugs: &'a [String],
    pub(super) filtered_by_spec: bool,
    pub(super) classic_scope: Option<ClassicScope<'a>>,
}

#[cfg(test)]
impl<'a> ParityFeatures<'a> {
    pub(super) fn slice(selected: &'a [FeatureSpec]) -> Self {
        static NONE: std::sync::LazyLock<ParityInputs> =
            std::sync::LazyLock::new(ParityInputs::default);
        Self {
            selected,
            inputs: &NONE,
            all_slugs: &[],
            filtered_by_spec: false,
            classic_scope: None,
        }
    }
}

/// The checks of the suites that need no Lean, run before the proofs so that a slow build does
/// not hide them. `run_parity` checks again, since files can change in between.
pub(super) fn preflight_suites(
    root: &Path,
    plan: &SuitePlan,
    checked: &gherkin::compiler::CheckedFeatures,
) -> Result<(), String> {
    if plan.suites.is_empty() {
        return Ok(());
    }
    // In the order of `prepare_suites`, so the same problem is named first.
    let features = &checked.features;
    check_cargo_targets(root, features)?;
    let active: BTreeSet<&str> = checked.all_slugs.iter().map(String::as_str).collect();
    gherkin::harness::check_no_orphan_harnesses(root, &active)?;
    let covered = covered_preflight_features(plan, features)?;
    if !covered.is_empty() {
        gherkin::harness::check_production_adapters(root, &covered, plan.config_path.as_deref())?;
    }
    Ok(())
}

fn covered_preflight_features<'a>(
    plan: &SuitePlan,
    features: &'a [FeatureSpec],
) -> Result<Vec<&'a FeatureSpec>, String> {
    let aliases = slug_aliases(features.iter().map(|feature| feature.slug.as_str()));
    let mut covered = BTreeMap::new();
    for suite in &plan.suites {
        let targets = suite_targets(suite, features, &aliases);
        if !targets.is_empty() {
            check_cargo_lock(suite)?;
        }
        covered.extend(targets.into_iter().map(|feature| (&feature.slug, feature)));
    }
    Ok(covered.into_values().collect())
}

/// `cargo test --locked` cannot write the lock file it lacks. Cargo decides again when the
/// suite runs, so this refuses only a project it is sure about.
pub(super) fn check_cargo_lock(suite: &Suite) -> Result<(), String> {
    let mut args = suite.argv.iter().map(String::as_str);
    let cargo_test = args.next() == Some("cargo") && args.next() == Some("test");
    let options: Vec<_> = args.take_while(|arg| *arg != "--").collect();
    let locked = options
        .iter()
        .any(|arg| matches!(*arg, "--locked" | "--frozen"));
    if cargo_test && locked && !moves_the_lock_file(&options, suite) && lacks_lock_file(&suite.cwd)
    {
        return Err(format!(
            "suite {:?} runs `cargo test` with --locked, and there is no Cargo.lock in {} or above it. Run `cargo generate-lockfile` there, commit Cargo.lock, then run `bluffproof verify` again.",
            suite.name,
            suite.cwd.display()
        ));
    }
    Ok(())
}

/// Whether an option, a variable or a Cargo configuration can put the manifest or the lock file
/// elsewhere.
fn moves_the_lock_file(options: &[&str], suite: &Suite) -> bool {
    let option = options.iter().any(|arg| {
        ["--manifest-path", "--lockfile-path", "--config", "-C", "-Z"]
            .iter()
            .any(|flag| arg.starts_with(flag))
    });
    let moves = |name: &str| {
        ["CARGO_RESOLVER_", "CARGO_UNSTABLE_", "__CARGO_TEST_"]
            .iter()
            .any(|prefix| name.starts_with(prefix))
    };
    let variable = suite.env.keys().any(|name| moves(name))
        || env::vars_os().any(|(name, _)| name.to_str().is_some_and(moves));
    option || variable || configured_elsewhere(suite)
}

fn configured_elsewhere(suite: &Suite) -> bool {
    let home = suite
        .env
        .get("CARGO_HOME")
        .map(PathBuf::from)
        .or_else(|| env::var_os("CARGO_HOME").map(PathBuf::from))
        .or_else(|| env::var_os("HOME").map(|home| Path::new(&home).join(".cargo")));
    let local = suite.cwd.ancestors().map(|dir| dir.join(".cargo"));
    local.chain(home).any(|dir| {
        ["config", "config.toml"].iter().any(|name| {
            read_table(&dir.join(name)).map_or(true, |table| {
                table.is_some_and(|table| {
                    ["include", "resolver", "unstable"]
                        .iter()
                        .any(|key| table.contains_key(*key))
                })
            })
        })
    })
}

/// The TOML table in `path`. `Ok(None)` when there is no file.
fn read_table(path: &Path) -> Result<Option<toml::Table>, ()> {
    match fs::read_to_string(path) {
        Ok(text) => text.parse().map(Some).map_err(|_| ()),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(_) => Err(()),
    }
}

/// Whether the package at `cwd` surely has no lock file: none above it, and none in the
/// workspace its manifest names.
fn lacks_lock_file(cwd: &Path) -> bool {
    // Cargo sees where a link leads.
    let Ok(cwd) = fs::canonicalize(cwd) else {
        return false;
    };
    let manifests: Result<Vec<_>, ()> = cwd
        .ancestors()
        .map(|dir| Ok(read_table(&dir.join("Cargo.toml"))?.map(|table| (dir, table))))
        .collect();
    let Ok(manifests) = manifests else {
        return false;
    };
    let Some((package, manifest)) = manifests.into_iter().flatten().next() else {
        return false;
    };
    let named = manifest
        .get("package")
        .and_then(|table| table.get("workspace"));
    let workspace = match named.map(|path| path.as_str()) {
        None => None,
        Some(Some(path)) => match fs::canonicalize(package.join(path)) {
            Ok(dir) => Some(dir),
            Err(_) => return false,
        },
        Some(None) => return false,
    };
    !cwd.ancestors()
        .chain(workspace.iter().flat_map(|dir| dir.ancestors()))
        .any(|dir| dir.join("Cargo.lock").exists())
}

pub(super) fn empty_suite_parity(
    root: &Path,
    require_suites: bool,
    report: &mut VerifyReport,
) -> i32 {
    if require_suites {
        report.oracle_parity = GateStatus::Failed;
        let mut message = String::from(
            "no differential test suites were selected (--require-suites or require_suites)",
        );
        if let Some(manifest) = manifest_below(root) {
            let _ = write!(
                message,
                ". `verify` starts a suite by itself only for a manifest in the main folder, and found {}. Name the command that runs the tests in a [suites.<name>] table of .bluffproof.toml",
                manifest.display()
            );
            if manifest.ends_with("go.mod") {
                let _ = write!(
                    message,
                    ". The generated tests need a module of their own in tests/. The section \"Other layouts\" of the Go guide shows both files: {}",
                    diagnostics::GO_LAYOUTS
                );
            }
        }
        report.failure_excerpt = Some(message);
        return 1;
    }
    report.oracle_parity = GateStatus::Pending;
    report.passed = true;
    0
}

/// A manifest at most two folders below `root`, when `root` itself has none.
fn manifest_below(root: &Path) -> Option<PathBuf> {
    let manifest_in = |folder: &Path| {
        let mut paths = gherkin::harness::MANIFESTS
            .iter()
            .map(|name| folder.join(name));
        paths.find(|path| path.is_file())
    };
    if manifest_in(root).is_some() {
        return None;
    }
    let mut folders = vec![root.to_path_buf()];
    for _ in 0..2 {
        folders = folders
            .iter()
            .flat_map(|folder| folders_in(folder))
            .collect();
        folders.sort();
        if let Some(found) = folders.iter().find_map(|folder| manifest_in(folder)) {
            return found.strip_prefix(root).ok().map(Path::to_path_buf);
        }
    }
    None
}

/// The folders in `folder` that can hold a project's own code.
fn folders_in(folder: &Path) -> Vec<PathBuf> {
    let entries = fs::read_dir(folder).into_iter().flatten().flatten();
    let own = |name: &str| {
        !name.starts_with('.') && !matches!(name, "node_modules" | "target" | "vendor" | "formal")
    };
    entries
        .filter(|entry| entry.file_type().is_ok_and(|kind| kind.is_dir()))
        .filter(|entry| entry.file_name().to_str().is_some_and(own))
        .map(|entry| entry.path())
        .collect()
}

pub(super) fn open_parity_cache(
    repo_root: &Path,
    opts: &super::VerifyOptions,
    plan: &SuitePlan,
    lakefile: &Result<toml::Table, String>,
    oracle_binary: Option<&Path>,
    oracle_override_unmatched: bool,
) -> Option<ParityCache> {
    let binary = oracle_binary?;
    let lake_out = lakefile.as_ref().ok().and_then(|lf| {
        super::lake_outputs::lake_outputs(repo_root, lf)
            .ok()
            .flatten()
    });
    ParityCache::open(
        repo_root,
        opts,
        plan,
        lake_out.as_ref(),
        binary,
        oracle_override_unmatched,
    )
}

pub(super) fn parity_failed(report: &mut VerifyReport, reason: String) -> i32 {
    report.oracle_parity = GateStatus::Failed;
    report.failure_excerpt = Some(reason);
    1
}

#[cfg(test)]
pub(super) fn run_parity(
    root: &Path,
    oracle_bin: Result<PathBuf, String>,
    plan: &SuitePlan,
    specs: ParityFeatures<'_>,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    report: &mut VerifyReport,
) -> i32 {
    run_parity_with_cache(
        root, oracle_bin, plan, specs, path_env, elan_home, report, None,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "parity orchestration accepts optional local suite cache"
)]
pub(super) fn run_parity_with_cache(
    root: &Path,
    oracle_bin: Result<PathBuf, String>,
    plan: &SuitePlan,
    specs: ParityFeatures<'_>,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    report: &mut VerifyReport,
    parity_cache: Option<&ParityCache>,
) -> i32 {
    let aliases = slug_aliases(specs.selected.iter().map(|feature| feature.slug.as_str()));
    let Some((suite_runs, oracle)) =
        prepare_and_open_oracle(root, oracle_bin, plan, specs, &aliases, report)
    else {
        return i32::from(!report.passed);
    };
    let (runs, miss_keys) = execute_suites(
        &suite_runs,
        plan,
        &oracle,
        path_env,
        elan_home,
        parity_cache,
    );
    conclude_parity(
        root,
        plan,
        specs,
        &oracle,
        parity_cache,
        runs,
        &miss_keys,
        report,
    )
}

fn prepare_and_open_oracle<'a>(
    root: &Path,
    oracle_bin: Result<PathBuf, String>,
    plan: &'a SuitePlan,
    specs: ParityFeatures<'a>,
    aliases: &'a BTreeMap<&'a str, &'a str>,
    report: &mut VerifyReport,
) -> Option<(SuiteRuns<'a>, TrustedOracle)> {
    if plan.suites.is_empty() {
        empty_suite_parity(root, plan.require_suites, report);
        return None;
    }
    let suite_runs = match prepare_suites(root, plan, specs, aliases) {
        Ok((runs, warnings)) => {
            report.warnings.extend(warnings);
            runs
        }
        Err(err) => {
            parity_failed(report, err);
            return None;
        }
    };
    if suite_runs.is_empty() {
        empty_suite_parity(root, plan.require_suites, report);
        return None;
    }
    match oracle_bin.and_then(|binary| TrustedOracle::new(root, binary)) {
        Ok(oracle) => Some((suite_runs, oracle)),
        Err(err) => {
            parity_failed(report, err);
            None
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "parity conclusion records suites, verifies oracle integrity, and persists hits"
)]
fn conclude_parity(
    root: &Path,
    plan: &SuitePlan,
    specs: ParityFeatures<'_>,
    oracle: &TrustedOracle,
    parity_cache: Option<&ParityCache>,
    runs: Vec<(SuiteReportEntry, SuiteObservations)>,
    miss_keys: &[MissCacheMeta],
    report: &mut VerifyReport,
) -> i32 {
    let oracle_unchanged = oracle.check_unchanged();
    let tested = record_suites(root, specs, runs, report);
    report.uncompared = uncompared(specs, report);
    let all_suites_ok = report.suites.iter().all(|s| s.passed);
    if let Some(code) = check_parity_completion(
        root,
        plan,
        specs,
        &oracle_unchanged,
        &tested,
        all_suites_ok,
        report,
    ) {
        return code;
    }
    if oracle_unchanged.is_ok()
        && let Some(cache) = parity_cache
    {
        store_cached_suites(cache, miss_keys, report, oracle.binary());
    }
    finalize_parity_status(all_suites_ok, report)
}

fn check_parity_completion(
    root: &Path,
    plan: &SuitePlan,
    specs: ParityFeatures<'_>,
    oracle_unchanged: &Result<(), String>,
    tested: &BTreeSet<(String, String)>,
    all_suites_ok: bool,
    report: &mut VerifyReport,
) -> Option<i32> {
    if !all_suites_ok {
        return None;
    }
    if let Err(err) = oracle_unchanged {
        return Some(parity_failed(report, err.clone()));
    }
    if !plan.filtered_by_name
        && let Err(err) = check_generated_tests_ran(root, specs.selected, tested)
    {
        return Some(parity_failed(report, err));
    }
    None
}

fn finalize_parity_status(all_suites_ok: bool, report: &mut VerifyReport) -> i32 {
    report.passed = all_suites_ok;
    if all_suites_ok {
        report.oracle_parity = GateStatus::Passed;
        return 0;
    }
    report.oracle_parity = GateStatus::Failed;
    if report.failure_excerpt.is_none() {
        report.failure_excerpt = Some(failed_suites(report));
    }
    1
}

struct MissCacheMeta {
    index: usize,
    key: String,
    tested: BTreeSet<(String, String)>,
    compared: BTreeMap<String, usize>,
    seeds: BTreeMap<String, (u32, bool)>,
}

fn execute_suites<'a>(
    suite_runs: &[(&'a Suite, ParityRequirements<'a>)],
    plan: &SuitePlan,
    oracle: &TrustedOracle,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    parity_cache: Option<&ParityCache>,
) -> (
    Vec<(SuiteReportEntry, SuiteObservations)>,
    Vec<MissCacheMeta>,
) {
    let mut results: Vec<Option<(SuiteReportEntry, SuiteObservations)>> =
        (0..suite_runs.len()).map(|_| None).collect();
    let mut misses = Vec::new();
    for (index, (suite, requirements)) in suite_runs.iter().enumerate() {
        let key = parity_cache
            .filter(|_| suite.check(path_env).is_ok())
            .and_then(|cache| {
                cache
                    .suite_key(plan, suite, requirements, path_env, elan_home)
                    .ok()
            });
        if let Some(hit) = lookup_cached_suite(parity_cache, key.as_deref(), suite, requirements) {
            results[index] = Some(hit);
            continue;
        }
        misses.push((index, *suite, requirements, key));
    }
    let ran = run_in_order(&misses, plan.max_parallel, |&(_, suite, reqs, _)| {
        run_suite(suite, oracle, path_env, elan_home, reqs)
    });
    let miss_meta = collect_miss_meta(misses, ran, &mut results);
    let ordered = results
        .into_iter()
        .map(|item| item.expect("every suite has a result"))
        .collect();
    (ordered, miss_meta)
}

fn lookup_cached_suite(
    parity_cache: Option<&ParityCache>,
    key: Option<&str>,
    suite: &Suite,
    requirements: &ParityRequirements<'_>,
) -> Option<(SuiteReportEntry, SuiteObservations)> {
    let started = Instant::now();
    parity_cache?.get(key?, suite, requirements, started)
}

fn collect_miss_meta(
    misses: Vec<(usize, &Suite, &ParityRequirements<'_>, Option<String>)>,
    ran: Vec<(SuiteReportEntry, SuiteObservations)>,
    results: &mut [Option<(SuiteReportEntry, SuiteObservations)>],
) -> Vec<MissCacheMeta> {
    let mut miss_meta = Vec::new();
    for ((index, _, _, key), (entry, observed)) in misses.into_iter().zip(ran) {
        if let Some(key) = key
            && is_cacheable_suite(&entry, &observed)
        {
            miss_meta.push(MissCacheMeta {
                index,
                key,
                tested: observed.tested.clone(),
                compared: observed.compared.clone(),
                seeds: observed.seeds.clone(),
            });
        }
        results[index] = Some((entry, observed));
    }
    miss_meta
}

fn store_cached_suites(
    cache: &ParityCache,
    misses: &[MissCacheMeta],
    report: &VerifyReport,
    oracle_binary: &Path,
) {
    for miss in misses {
        let Some(entry) = report.suites.get(miss.index) else {
            continue;
        };
        let Some(inputs) = report.suite_inputs.get(miss.index) else {
            continue;
        };
        cache.keep_parts(
            &miss.key,
            entry,
            &miss.tested,
            &miss.compared,
            inputs,
            &miss.seeds,
            oracle_binary,
        );
    }
}

/// Each slug by itself and by its name without the number in front.
pub(super) fn slug_aliases<'a>(slugs: impl Iterator<Item = &'a str>) -> BTreeMap<&'a str, &'a str> {
    let mut aliases = BTreeMap::new();
    for slug in slugs {
        aliases.insert(slug, slug);
        aliases.insert(strip_numeric_prefix(slug), slug);
    }
    aliases
}

type SuiteRuns<'a> = Vec<(&'a Suite, ParityRequirements<'a>)>;

/// The suites to run with what each must show, after the checks of the parity tests themselves,
/// and what those checks warn about.
fn prepare_suites<'a>(
    root: &Path,
    plan: &'a SuitePlan,
    specs: ParityFeatures<'a>,
    aliases: &'a BTreeMap<&'a str, &'a str>,
) -> Result<(SuiteRuns<'a>, Vec<String>), String> {
    check_cargo_targets(root, specs.selected)?;
    let runs = plan_suite_requirements(&plan.suites, specs, aliases, plan.filtered_by_name)?;
    let active_slugs: BTreeSet<&str> = specs.all_slugs.iter().map(String::as_str).collect();
    gherkin::harness::check_no_orphan_harnesses(root, &active_slugs)?;
    let covered = unique_covered_features(&runs);
    let warnings = if covered.is_empty() {
        Vec::new()
    } else {
        gherkin::harness::check_production_adapters(root, &covered, plan.config_path.as_deref())?
    };
    Ok((runs, warnings))
}

fn unique_covered_features<'a>(runs: &[(&Suite, ParityRequirements<'a>)]) -> Vec<&'a FeatureSpec> {
    let mut seen = BTreeSet::new();
    runs.iter()
        .flat_map(|(_, requirements)| requirements.targets.iter().copied())
        .filter(|feature| seen.insert(feature.slug.as_str()))
        .collect()
}

/// Adds the finished suites to the report. Returns the slug and language of each generated parity
/// test that ran.
fn record_suites(
    root: &Path,
    specs: ParityFeatures<'_>,
    runs: Vec<(SuiteReportEntry, SuiteObservations)>,
    report: &mut VerifyReport,
) -> BTreeSet<(String, String)> {
    let mut tested = BTreeSet::new();
    report.warnings.extend(repeated_seeds(specs, &runs));
    let seeds = runs.iter().flat_map(|(_, observed)| &observed.seeds);
    if let Err(err) = inputs::remember_seeds(root, seeds) {
        eprintln!("warning: the next run cannot repeat the inputs of this one: {err}");
    }
    for (entry, observed) in runs {
        tested.extend(record_single_suite(root, specs, entry, observed, report));
    }
    tested
}

fn record_single_suite(
    root: &Path,
    specs: ParityFeatures<'_>,
    mut entry: SuiteReportEntry,
    observed: SuiteObservations,
    report: &mut VerifyReport,
) -> BTreeSet<(String, String)> {
    report.suite_facts.insert(
        entry.language.clone(),
        SuiteFacts {
            failing: observed.failing.clone(),
            exited_zero: observed.exited_zero,
            problem: observed.problem,
        },
    );
    // In the order in which the suite compared them.
    let mut failing = observed.before;
    failing.extend(observed.failing);
    for note in save_failing_inputs(root, specs.selected, &failing) {
        entry.detail.push('\n');
        entry.detail.push_str(&note);
    }
    count_comparisons(report, specs, &observed.compared);
    report.suite_inputs.push(observed.inputs);
    report.suites.push(entry);
    observed.tested
}

/// Says which features got the random inputs of the last failed run again.
fn repeated_seeds(
    specs: ParityFeatures<'_>,
    runs: &[(SuiteReportEntry, SuiteObservations)],
) -> BTreeSet<String> {
    let seeds = runs.iter().flat_map(|(_, observed)| &observed.seeds);
    seeds
        .filter(|(slug, (seed, _))| specs.inputs.failed_seed(slug) == Some(*seed))
        .map(|(slug, (seed, _))| {
            format!("{slug}: the random inputs use the seed {seed} again, because the last run failed with it. They change again after a run that passes.")
        })
        .collect()
}

/// The output of every suite that failed.
fn failed_suites(report: &VerifyReport) -> String {
    let failed = report.suites.iter().filter(|suite| !suite.passed);
    failed
        .map(|suite| format!("{}\n{}", suite_failure_header(suite), suite.detail))
        .collect::<Vec<_>>()
        .join("\n\n")
}

/// The stems of the selected hand-written specs, without the modules that only support others.
pub(super) fn classic_modules(specs: ParityFeatures<'_>) -> impl Iterator<Item = &String> {
    specs.classic_scope.into_iter().flat_map(|classic| {
        let selected = classic.selected.iter();
        selected.filter(|stem| !classic.support.contains(*stem))
    })
}

/// The selected modules that a suite has to compare.
pub(super) fn compared_modules(specs: ParityFeatures<'_>) -> BTreeSet<String> {
    let features = specs.selected.iter().map(|feature| &feature.module);
    features
        .chain(classic_modules(specs))
        .map(|stem| format_spec_module_name(stem))
        .collect()
}

/// The specs that no passing suite compared, which `--suite` allows. A module that only supports
/// other specs needs no comparison.
fn uncompared(specs: ParityFeatures<'_>, report: &VerifyReport) -> Vec<String> {
    let expected = compared_modules(specs);
    report
        .specs
        .iter()
        .filter(|spec| spec.comparisons == 0 && expected.contains(&spec.module_name))
        .map(|spec| spec.module_name.clone())
        .collect()
}

/// The spec module that a route of the oracle evaluates.
pub(super) fn route_module(specs: ParityFeatures<'_>, route: &str) -> Option<String> {
    let feature = specs.selected.iter().find(|feature| feature.slug == route);
    let owner = feature.map(|feature| feature.module.as_str()).or_else(|| {
        let routes = &specs.classic_scope?.routes.routes;
        routes.get(route)?.as_deref()
    });
    owner.map(format_spec_module_name)
}

/// Adds what a passing suite compared to the report and to the spec each route evaluates.
fn count_comparisons(
    report: &mut VerifyReport,
    specs: ParityFeatures<'_>,
    compared: &BTreeMap<String, usize>,
) {
    for (route, count) in compared {
        report.comparisons += count;
        let module = route_module(specs, route);
        if let Some(spec) = report
            .specs
            .iter_mut()
            .find(|spec| Some(&spec.module_name) == module.as_ref())
        {
            spec.comparisons += count;
        }
    }
}

/// Runs `job` on every item with at most `limit` threads and returns the results in item order.
pub(super) fn run_in_order<T: Sync, R: Send>(
    items: &[T],
    limit: usize,
    job: impl Fn(&T) -> R + Sync,
) -> Vec<R> {
    let workers = limit.clamp(1, items.len().max(1));
    if workers == 1 {
        return items.iter().map(job).collect();
    }
    let next = AtomicUsize::new(0);
    let mut results: Vec<(usize, R)> = thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                scope.spawn(|| {
                    let mut done = Vec::new();
                    loop {
                        let index = next.fetch_add(1, Ordering::Relaxed);
                        let Some(item) = items.get(index) else {
                            return done;
                        };
                        done.push((index, job(item)));
                    }
                })
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|handle| match handle.join() {
                Ok(done) => done,
                Err(panic) => std::panic::resume_unwind(panic),
            })
            .collect()
    });
    results.sort_by_key(|(index, _)| *index);
    results.into_iter().map(|(_, result)| result).collect()
}

/// Adds the failing inputs a suite reported to `specs/corpus`, and returns a note per feature.
fn save_failing_inputs(
    root: &Path,
    features: &[FeatureSpec],
    failing: &[(String, Value)],
) -> Vec<String> {
    let mut notes = Vec::new();
    for feature in features {
        let found: Vec<Value> = failing
            .iter()
            .filter(|(slug, _)| *slug == feature.slug)
            .map(|(_, input)| input.clone())
            .collect();
        if !found.is_empty() {
            notes.push(
                inputs::save_failing_inputs(root, feature, &found)
                    .unwrap_or_else(|err| format!("Could not save the failing input: {err}")),
            );
        }
    }
    notes
}

/// Cargo runs a file in `tests/` unless the manifest says otherwise. `autotests = false`, or an
/// entry with the test's name and another file, keeps an unchanged parity test from running.
pub(super) fn check_cargo_targets(root: &Path, features: &[FeatureSpec]) -> Result<(), String> {
    let manifest = root.join("Cargo.toml");
    let source = match fs::read_to_string(&manifest) {
        Ok(source) => source,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(err) => return Err(format!("cannot read Cargo.toml: {err}")),
    };
    // Cargo reports a manifest it cannot read.
    let Ok(manifest) = source.parse::<toml::Table>() else {
        return Ok(());
    };
    let Some(package) = manifest.get("package") else {
        return Ok(());
    };
    let automatic = package.get("autotests").and_then(toml::Value::as_bool) != Some(false);
    let targets: Vec<&toml::Value> = manifest
        .get("test")
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
        .collect();
    for feature in features {
        check_feature_cargo_targets(root, feature, automatic, &targets)?;
    }
    Ok(())
}

fn check_feature_cargo_targets(
    root: &Path,
    feature: &FeatureSpec,
    automatic: bool,
    targets: &[&toml::Value],
) -> Result<(), String> {
    let tests = gherkin::harness::generated_tests(root, feature);
    for (_, path) in tests
        .iter()
        .filter(|(_, path)| path.extension().is_some_and(|extension| extension == "rs"))
    {
        let (Some(stem), Ok(relative)) = (path.file_stem(), path.strip_prefix(root)) else {
            continue;
        };
        if let Some(problem) = cargo_target_problem(targets, automatic, stem, relative) {
            return Err(format!(
                "Cargo does not run the parity test {}: {problem}. Correct Cargo.toml.",
                relative.display()
            ));
        }
    }
    Ok(())
}

fn cargo_target_problem(
    targets: &[&toml::Value],
    automatic: bool,
    stem: &OsStr,
    relative: &Path,
) -> Option<&'static str> {
    let text = |target: &toml::Value, key: &str| {
        target
            .get(key)
            .and_then(toml::Value::as_str)
            .map(PathBuf::from)
    };
    let named = |target: &toml::Value| text(target, "name").is_some_and(|name| name == stem);
    let runs_it = |target: &toml::Value| {
        text(target, "path").map_or_else(
            || named(target),
            |path| {
                let written = path
                    .components()
                    .filter(|part| *part != std::path::Component::CurDir);
                written.eq(relative.components())
            },
        )
    };
    let off =
        |target: &&&toml::Value| target.get("test").and_then(toml::Value::as_bool) == Some(false);
    if targets
        .iter()
        .any(|target| named(target) && !runs_it(target))
    {
        Some("a [[test]] entry gives its name to another file")
    } else if targets.iter().filter(off).any(|target| runs_it(target)) {
        Some("its [[test]] entry has `test = false`")
    } else if !automatic && !targets.iter().any(|target| runs_it(target)) {
        Some("`autotests = false` turns it off and no [[test]] entry names it")
    } else {
        None
    }
}

/// Fails when a generated parity test exists that no suite ran, such as the Rust test of a
/// project whose `[suites]` table only names TypeScript.
fn check_generated_tests_ran(
    root: &Path,
    features: &[FeatureSpec],
    tested: &BTreeSet<(String, String)>,
) -> Result<(), String> {
    for feature in features {
        for (tag, path) in gherkin::harness::generated_tests(root, feature) {
            if !tested.contains(&(feature.slug.clone(), tag.to_owned())) {
                let path = path.strip_prefix(root).unwrap_or(&path).display();
                return Err(format!(
                    "{path} is a generated parity test, but no suite ran it, so the {tag} implementation of {:?} is unchecked. Add a suite that runs it to `[suites]` in .bluffproof.toml, or delete the file if the project has no {tag} implementation.",
                    feature.slug
                ));
            }
        }
    }
    Ok(())
}

/// The routes whose replies count for `stem`: those whose arm is proven to evaluate it.
fn owned_routes(classic: ClassicScope<'_>, stem: &str) -> BTreeSet<String> {
    classic
        .routes
        .routes
        .iter()
        .filter(|(_, target)| {
            target
                .as_deref()
                .is_some_and(|t| t.eq_ignore_ascii_case(stem))
        })
        .map(|(route, _)| route.clone())
        .collect()
}

fn require_owned_routes(
    suite_name: &str,
    label: &str,
    stem: &str,
    classic: ClassicScope<'_>,
) -> Result<BTreeSet<String>, String> {
    if let Some(reason) = &classic.routes.unproven {
        return Err(format!(
            "suite {suite_name:?} targets spec {label:?}, but no oracle route can be credited to a spec: {reason}"
        ));
    }
    let allowed = owned_routes(classic, stem);
    if allowed.is_empty() {
        return Err(format!(
            "suite {suite_name:?} targets spec {label:?} ({stem}), which has no oracle route proven to evaluate it in {}",
            classic.routes.entry
        ));
    }
    Ok(allowed)
}

/// The classic module a suite's `spec` key names and the routes whose replies count for it, or
/// `None` when that module is not selected.
pub(super) fn resolve_classic_spec_scope(
    suite_name: &str,
    spec: &str,
    classic: ClassicScope<'_>,
    filtered_by_name: bool,
) -> Result<Option<(String, BTreeSet<String>)>, String> {
    let stem = find_classic_stem(suite_name, spec, classic)?;
    if !classic.selected.iter().any(|s| s == stem) {
        if filtered_by_name {
            return Err(format!(
                "suite {suite_name:?} targets spec {stem:?}, which is excluded by --spec"
            ));
        }
        return Ok(None);
    }
    require_owned_routes(suite_name, spec, stem, classic).map(|routes| Some((stem.clone(), routes)))
}

fn find_classic_stem<'a>(
    suite_name: &str,
    spec: &str,
    classic: ClassicScope<'a>,
) -> Result<&'a String, String> {
    // A route counts only for the module its arm is proven to evaluate. Without that proof the
    // suite fails rather than falling back to an alias or a naming convention.
    let stem = match classic.routes.routes.get(spec) {
        Some(Some(stem)) => classic.all.iter().find(|s| s.eq_ignore_ascii_case(stem)),
        Some(None) => {
            return Err(format!(
                "suite {suite_name:?} targets spec {spec:?}, whose route in {} is not proven to evaluate exactly one spec module",
                classic.routes.entry
            ));
        }
        None => {
            let pascal = to_pascal_case(strip_numeric_prefix(spec));
            classic.all.iter().find(|stem| {
                stem.eq_ignore_ascii_case(spec)
                    || (!pascal.is_empty() && stem.eq_ignore_ascii_case(&pascal))
                    || format_spec_module_name(stem).eq_ignore_ascii_case(spec)
            })
        }
    };
    if let Some(stem) = stem {
        return Ok(stem);
    }
    if let Some(reason) = &classic.routes.unproven {
        return Err(format!(
            "suite {suite_name:?} targets spec {spec:?}, but no oracle route can be credited to a spec: {reason}"
        ));
    }
    Err(format!(
        "suite {suite_name:?} targets unknown spec {spec:?}"
    ))
}

/// A suite without a `spec` key proves each selected classic module separately, counting only
/// evidence on routes proven to evaluate that module. Support modules are left out, unless
/// nothing else is selected.
pub(super) fn unscoped_classic_groups(
    suite_name: &str,
    has_targets: bool,
    classic: ClassicScope<'_>,
) -> Result<Vec<(String, BTreeSet<String>)>, String> {
    let supports = |stem: &String| classic.support.contains(stem);
    let nothing_else = !has_targets && classic.selected.iter().all(supports);
    classic
        .selected
        .iter()
        .filter(|stem| nothing_else || !supports(stem))
        .map(|stem| {
            require_owned_routes(suite_name, stem, stem, classic)
                .map(|routes| (stem.clone(), routes))
        })
        .collect()
}

/// Labelled sets of oracle routes, each of which must reach the evidence minimums on its own.
type RouteGroups = Vec<(String, BTreeSet<String>)>;

/// The route groups whose replies count for a suite, recording the classic modules it covers.
/// `None` when the suite targets a classic module that is not selected.
fn suite_route_groups(
    suite: &Suite,
    no_targets: bool,
    specs: ParityFeatures<'_>,
    filtered_by_name: bool,
    covered_classic: &mut BTreeSet<String>,
) -> Result<Option<RouteGroups>, String> {
    if no_targets && let Some(spec) = suite.spec.as_deref() {
        let allowed = if let Some(classic) = specs.classic_scope {
            let Some((stem, allowed)) =
                resolve_classic_spec_scope(&suite.name, spec, classic, filtered_by_name)?
            else {
                return Ok(None);
            };
            covered_classic.insert(stem);
            allowed
        } else {
            BTreeSet::from([spec.to_owned(), strip_numeric_prefix(spec).to_owned()])
        };
        return Ok(Some(vec![(spec.to_owned(), allowed)]));
    }
    let Some(classic) = specs.classic_scope.filter(|_| suite.spec.is_none()) else {
        return Ok(Some(Vec::new()));
    };
    covered_classic.extend(classic.selected.iter().cloned());
    unscoped_classic_groups(&suite.name, !no_targets, classic).map(Some)
}

pub(super) fn plan_suite_requirements<'a>(
    suites: &'a [Suite],
    specs: ParityFeatures<'a>,
    aliases: &'a BTreeMap<&'a str, &'a str>,
    filtered_by_name: bool,
) -> Result<Vec<(&'a Suite, ParityRequirements<'a>)>, String> {
    let all_aliases = slug_aliases(specs.all_slugs.iter().map(String::as_str));
    let mut covered = BTreeSet::new();
    let mut covered_classic = BTreeSet::new();
    let mut planned = Vec::with_capacity(suites.len());
    for suite in suites {
        if let Some(req) = plan_single_suite(
            suite,
            specs,
            aliases,
            &all_aliases,
            filtered_by_name,
            (&mut covered, &mut covered_classic),
        )? {
            planned.push((suite, req));
        }
    }
    if !filtered_by_name || specs.filtered_by_spec {
        // With no suite selected at all, `run_parity` reports the empty selection instead.
        let classic = specs.classic_scope.filter(|_| !planned.is_empty());
        check_every_spec_covered(specs.selected, &covered, classic, &covered_classic)?;
    }
    Ok(planned)
}

fn plan_single_suite<'a>(
    suite: &Suite,
    specs: ParityFeatures<'a>,
    aliases: &'a BTreeMap<&'a str, &'a str>,
    all_aliases: &BTreeMap<&str, &str>,
    filtered_by_name: bool,
    (covered, covered_classic): (&mut BTreeSet<&'a str>, &mut BTreeSet<String>),
) -> Result<Option<ParityRequirements<'a>>, String> {
    let targets = suite_targets(suite, specs.selected, aliases);
    if targets.is_empty()
        && let Some(spec) = suite.spec.as_deref()
        && let Some(full_slug) = all_aliases.get(spec)
    {
        if filtered_by_name {
            return Err(format!(
                "suite {:?} targets feature {full_slug:?}, which is excluded by --spec",
                suite.name
            ));
        }
        return Ok(None);
    }
    let Some(route_groups) = suite_route_groups(
        suite,
        targets.is_empty(),
        specs,
        filtered_by_name,
        covered_classic,
    )?
    else {
        return Ok(None);
    };
    covered.extend(targets.iter().map(|feature| feature.slug.as_str()));
    let min_valid_replies = suite_min_replies(&targets, specs.inputs);
    Ok(Some(ParityRequirements {
        min_valid_replies,
        min_distinct: CLASSIC_MIN_DISTINCT,
        targets,
        inputs: specs.inputs,
        aliases,
        route_groups,
        unscoped: suite.spec.is_none(),
    }))
}

fn suite_min_replies(targets: &[&FeatureSpec], inputs: &ParityInputs) -> usize {
    if targets.is_empty() {
        CLASSIC_MIN_REPLIES
    } else {
        targets
            .iter()
            .map(|feature| comparison_minimum(feature, inputs))
            .sum()
    }
}

/// The features a suite must cover: the one its `spec` key names, or else every selected one.
fn suite_targets<'a>(
    suite: &Suite,
    selected: &'a [FeatureSpec],
    aliases: &BTreeMap<&str, &str>,
) -> Vec<&'a FeatureSpec> {
    let named = |feature: &&FeatureSpec| {
        let spec = suite.spec.as_deref();
        spec.is_none_or(|spec| aliases.get(spec) == Some(&feature.slug.as_str()))
    };
    selected.iter().filter(named).collect()
}

/// Fails for the first selected feature or hand-written spec that no suite covers.
fn check_every_spec_covered(
    features: &[FeatureSpec],
    covered: &BTreeSet<&str>,
    classic: Option<ClassicScope<'_>>,
    covered_classic: &BTreeSet<String>,
) -> Result<(), String> {
    let uncovered = features
        .iter()
        .find(|feature| !covered.contains(feature.slug.as_str()));
    if let Some(feature) = uncovered {
        return Err(format!(
            "no selected parity suite covers feature {:?}",
            feature.slug
        ));
    }
    let uncovered = classic.and_then(|classic| {
        let mut owed = classic.selected.iter();
        owed.find(|stem| !covered_classic.contains(*stem) && !classic.support.contains(*stem))
    });
    match uncovered {
        Some(stem) => Err(format!("no selected parity suite covers spec {stem:?}")),
        None => Ok(()),
    }
}
