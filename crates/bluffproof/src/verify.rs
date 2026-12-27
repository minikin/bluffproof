#[cfg(unix)]
mod adapter;
mod build_output;
mod cached;
mod cargo_lock;
mod fresh;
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
mod temporary;
mod toolchain;

pub(crate) use prove::{ProveOptions, run_prove};
pub(crate) use strength::RouteInputs;
pub(crate) use temporary::TempDirGuard;
pub(crate) use toolchain::run_toolchain;

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::ffi::{OsStr, OsString};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;

use serde_json::{Value, json};

use crate::config::{Config, StrengthConfig};
use crate::diagnostics::{self, Code, CommandReport, Failure, Stage, SuiteFacts};
use crate::gherkin::FeatureSpec;
use crate::gherkin::inputs::{self, ParityInputs};
use crate::lean_audit::{
    AuditRecords, DiscoveredSpec, canonical_lean_ident_segment, discover_specs,
    format_spec_module_name, listed_names, module_axioms, parse_audit,
    scan_forbidden_tokens_with_main, verify_audit, verify_meaning,
};
use crate::project_fs::ProjectRoot;
use crate::report::TOOLCHAIN_IN_PROJECT;
use crate::report::{
    GateStatus, OutputFormat, RangeReport, SpecReportEntry, SuiteReportEntry, VerifyReport,
    suite_failure_header,
};
use crate::repository::Repository;
use crate::{agents, gherkin, lake_policy, proof_cache};

use cached::{ProofCache, SpecAxioms};
use lake_outputs::{
    LibraryModules, TargetModules, all_lake_targets, lake_outputs, lake_targets, require_snapshot,
    snapshot_excluding_lake_outputs, source_dir,
};
#[cfg(test)]
pub(crate) use lean_tools::audit_fixture;
use lean_tools::{LeanTools, run_lake_build};
pub(crate) use lean_tools::{STOPPED, UNREADABLE};
use native::{Preparation, Programs};
use outputs::{finalize_verify, reject_report_outputs, validate_report_outputs};
pub(crate) use parity::canonical_json;
#[cfg(test)]
use parity::{OracleObservations, check_route_groups};
use parity::{
    ParityOracle, ParityRequirements, SuiteObservations, TrustedOracle, comparison_minimum,
    is_wire_error, mark_oracle_override, oracle_env_override, run_suite,
};

const CLASSIC_MIN_REPLIES: usize = 100;
/// Distinct accepted inputs a suite must report for each hand-written spec it covers.
const CLASSIC_MIN_DISTINCT: usize = 100;
const SCENARIO_TIMEOUT: Duration = Duration::from_secs(30);
const REASK_TIMEOUT: Duration = Duration::from_secs(30);
/// Added to the timeout of a batch for each request in it.
const TIMEOUT_PER_REQUEST: Duration = Duration::from_millis(10);
const DEFAULT_SUITE_TIMEOUT: Duration = Duration::from_secs(600);
const SHARED_ELAN_HOME: &str = "BLUFFPROOF_ELAN_HOME";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum InstallScope {
    Local,
    Global,
}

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

#[derive(Default)]
pub(crate) struct SuiteOptions {
    pub(crate) config_path: Option<PathBuf>,
    pub(crate) names: Vec<String>,
    pub(crate) require_suites: bool,
}

struct SuitePlan {
    config_path: Option<PathBuf>,
    require_suites: bool,
    filtered_by_name: bool,
    /// The configured suites that `--suite` leaves out.
    left_out: Vec<String>,
    max_parallel: usize,
    suites: Vec<Suite>,
    strength: StrengthConfig,
}

struct Suite {
    name: String,
    cwd: PathBuf,
    argv: Vec<String>,
    spec: Option<String>,
    env: BTreeMap<String, String>,
    timeout: Duration,
}

impl Suite {
    fn new(name: &str, cwd: &Path, argv: &[&str]) -> Self {
        Self {
            name: name.into(),
            cwd: cwd.into(),
            argv: argv.iter().map(|arg| (*arg).into()).collect(),
            spec: None,
            env: BTreeMap::new(),
            timeout: DEFAULT_SUITE_TIMEOUT,
        }
    }

    fn program(&self) -> PathBuf {
        let path = Path::new(&self.argv[0]);
        if path.file_name() == Some(path.as_os_str()) {
            path.into()
        } else {
            self.cwd.join(path)
        }
    }

    fn path_env<'a>(&'a self, default: &'a OsStr) -> &'a OsStr {
        self.env.get("PATH").map_or(default, OsStr::new)
    }

    fn check(&self, path_env: &OsStr) -> Result<(), String> {
        if !self.cwd.is_dir() {
            return Err(format!(
                "working directory does not exist: {}",
                self.cwd.display()
            ));
        }
        let program = self.program();
        if !command_in_path(&program, self.path_env(path_env), &self.cwd) {
            let hint = match self.argv[0].as_str() {
                "./node_modules/.bin/vitest"
                    if !gherkin::harness::npm_has_dependency(&self.cwd, "vitest") =>
                {
                    "; a generated parity test runs without it, so create one with `bluffproof init`, or add vitest to package.json"
                }
                "./node_modules/.bin/vitest" => "; run `npm ci`",
                "pytest" => "; install pytest in PATH or .venv/bin",
                "go" => {
                    "; install Go 1.21 or later from https://go.dev/dl/ and put its bin directory in PATH"
                }
                _ => "",
            };
            return Err(format!("program {} is missing{hint}", program.display()));
        }
        Ok(())
    }
}

impl SuitePlan {
    fn resolve(repo_root: &Path, options: &SuiteOptions, proof_only: bool) -> Result<Self, String> {
        let loaded = Config::load(repo_root, options.config_path.as_deref())?;
        let (config_path, config) = match loaded {
            Some((path, config)) => (Some(path), config),
            None => (None, Config::default()),
        };

        check_suite_names(&config, &options.names)?;
        let left_out = match &config.suites {
            Some(configured) if !options.names.is_empty() => configured
                .keys()
                .filter(|name| !options.names.contains(name))
                .cloned()
                .collect(),
            _ => Vec::new(),
        };
        let suites = if proof_only {
            Vec::new()
        } else if let Some(configured) = config.suites {
            let config_dir = config_path
                .as_deref()
                .and_then(Path::parent)
                .unwrap_or(repo_root);
            configured
                .into_iter()
                .filter(|(name, _)| options.names.is_empty() || options.names.contains(name))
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
        } else {
            detect_suites(repo_root)
        };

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

fn detect_suites(repo_root: &Path) -> Vec<Suite> {
    let mut suites = Vec::new();
    for (manifest, name, argv) in [
        (
            "Cargo.toml",
            "Rust",
            &["cargo", "test", "--locked", "--workspace"][..],
        ),
        (
            "package.json",
            "TypeScript",
            &["./node_modules/.bin/vitest", "run"],
        ),
        ("pyproject.toml", "Python", &["pytest"]),
    ] {
        if repo_root.join(manifest).is_file() {
            let mut suite = Suite::new(name, repo_root, argv);
            if name == "TypeScript"
                && !repo_root.join("node_modules/.bin/vitest").is_file()
                && !gherkin::harness::npm_has_dependency(repo_root, "vitest")
            {
                let tests = bdd_tests(repo_root, ".oracle.test.ts");
                if !tests.is_empty() {
                    suite = Suite::new(name, repo_root, &["node", "--test"]);
                    suite.argv.extend(tests);
                }
            } else if name == "Python"
                && !repo_root.join(".venv/bin/pytest").is_file()
                && gherkin::compiler::specs_dir_state(repo_root)
                    == gherkin::compiler::SpecsDirState::HasRegularFeatures
                && !bdd_tests(repo_root, "_oracle.py").is_empty()
            {
                suite = Suite::new(
                    name,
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
            suites.push(suite);
        }
    }
    suites.extend(go_suite(repo_root));
    suites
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

pub(crate) const DEFAULT_LEAN_TOOLCHAIN: &str = "leanprover/lean4:v4.36.0\n";
pub(crate) const ORACLE_WIRE_TEMPLATE: &str = include_str!("oracle_wire_template.lean");
pub(crate) const LAKEFILE_TEMPLATE: &str = "\
name = \"formal\"
defaultTargets = [\"Specs\", \"bluffproof-oracle\"]

[[lean_lib]]
name = \"Specs\"

[[lean_exe]]
name = \"bluffproof-oracle\"
root = \"Main\"
";

pub(crate) const EMPTY_LAKE_MANIFEST: &str = r#"{"version": "1.3.0",
 "packagesDir": ".lake/packages",
 "packages": [],
 "name": "formal",
 "lakeDir": ".lake",
 "fixedToolchain": false}
"#;

/// Whether `dir` holds a Lake configuration in `formal/`. Lake reads either file.
pub(crate) fn has_formal_lakefile(dir: &Path) -> bool {
    ["formal/lakefile.lean", "formal/lakefile.toml"]
        .iter()
        .any(|name| dir.join(name).is_file())
}

#[must_use]
pub(crate) fn find_repo_root(start: &Path) -> PathBuf {
    let mut cur = start.to_path_buf();
    loop {
        if has_formal_lakefile(&cur)
            || gherkin::compiler::specs_dir_state(&cur)
                == gherkin::compiler::SpecsDirState::HasRegularFeatures
            || cur.join(".git").exists()
        {
            return cur;
        }
        if !cur.pop() {
            return start.to_path_buf();
        }
    }
}

#[must_use]
pub(crate) fn find_init_root(start: &Path) -> PathBuf {
    let manifests = gherkin::harness::MANIFESTS;
    if has_formal_lakefile(start)
        || manifests.iter().any(|name| start.join(name).is_file())
        || start.join(".git").exists()
    {
        return start.to_path_buf();
    }
    find_repo_root(start)
}

fn resolve_elan_dirs(
    repo_root: &Path,
    explicit_elan: Option<&OsStr>,
    home: Option<&OsStr>,
) -> (Option<PathBuf>, Option<PathBuf>) {
    let local_elan = repo_root.join(".elan");
    let local_bin = local_elan.join("bin");
    if local_bin.is_dir() {
        return (Some(local_bin), Some(local_elan));
    }

    if let Some(raw) = explicit_elan
        && let Some(eh) = normalize_env_path(raw)
    {
        let bin = eh.join("bin");
        if bin.is_dir() {
            return (Some(bin), Some(eh));
        }
    }

    // Stop at `.git` so monorepo examples can share the parent checkout's `.elan` without escaping the repo.
    for anc in repo_root.ancestors().skip(1) {
        let cand = anc.join(".elan");
        let cand_bin = cand.join("bin");
        if cand_bin.is_dir() {
            return (Some(cand_bin), Some(cand));
        }
        if anc.join(".git").exists() {
            break;
        }
    }

    if let Some(raw) = home
        && let Some(home_dir) = normalize_env_path(raw)
    {
        let home_bin = home_dir.join(".elan/bin");
        if home_bin.is_dir() {
            return (Some(home_bin), None);
        }
    }

    (None, None)
}

fn augmented_env(repo_root: &Path) -> Result<(OsString, Option<PathBuf>), String> {
    augmented_env_from(repo_root, repo_root)
}

/// `augmented_env`, looking for a project `.elan` at or above `elan_root`.
fn augmented_env_from(
    repo_root: &Path,
    elan_root: &Path,
) -> Result<(OsString, Option<PathBuf>), String> {
    let mut entries: Vec<PathBuf> = Vec::new();
    let explicit_elan = env::var_os("ELAN_HOME");
    let home = env::var_os("HOME");
    let (elan_bin, elan_home) = if let Some(shared) = shared_elan_home()? {
        (Some(shared.join("bin")), Some(shared))
    } else {
        resolve_elan_dirs(elan_root, explicit_elan.as_deref(), home.as_deref())
    };
    if let Some(bin) = elan_bin {
        entries.push(bin);
    }

    let venv_bin = repo_root.join(".venv/bin");
    if venv_bin.is_dir() {
        entries.push(venv_bin);
    }

    if let Some(existing) = env::var_os("PATH") {
        entries.extend(env::split_paths(&existing));
    }
    let joined = env::join_paths(entries)
        .map_err(|err| format!("failed constructing PATH entries: {err}"))?;
    Ok((joined, elan_home))
}

/// The search path for `lake` and `lean`. A virtual environment is for the project's test suites:
/// a `lake` in there must not stand in for the toolchain's.
fn lean_path_env(path_env: &OsStr, repo_root: &Path) -> OsString {
    let project_venv = repo_root.join(".venv/bin");
    let entries = env::split_paths(path_env).filter(|entry| {
        let is_venv = entry
            .parent()
            .is_some_and(|dir| repo_root.join(dir).join("pyvenv.cfg").exists());
        *entry != project_venv && !is_venv
    });
    env::join_paths(entries).unwrap_or_else(|_| path_env.to_owned())
}

fn shared_elan_home() -> Result<Option<PathBuf>, String> {
    env::var_os(SHARED_ELAN_HOME)
        .filter(|path| !path.is_empty())
        .map(PathBuf::from)
        .map(|path| {
            if !path.is_absolute() {
                return Err(format!("{SHARED_ELAN_HOME} must be an absolute path"));
            }
            Ok(path)
        })
        .transpose()
}

fn read_toolchain(repo_root: &Path) -> String {
    let tc_path = repo_root.join("formal/lean-toolchain");
    fs::read_to_string(tc_path)
        .map(|s| s.trim().to_owned())
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| String::from("leanprover/lean4:stable"))
}

fn command_in_path(program: &Path, path_env: &OsStr, cwd: &Path) -> bool {
    resolve_command_in_path(program, path_env, cwd).is_some()
}

fn resolve_command_in_path(program: &Path, path_env: &OsStr, cwd: &Path) -> Option<PathBuf> {
    fn executable(path: &Path) -> bool {
        fs::metadata(path).is_ok_and(|metadata| {
            if !metadata.is_file() {
                return false;
            }
            #[cfg(unix)]
            return metadata.permissions().mode() & 0o111 != 0;
            #[cfg(not(unix))]
            true
        })
    }

    let available = |path: PathBuf| {
        if executable(&path) {
            Some(path)
        } else if cfg!(windows) && path.extension().is_none() {
            ["exe", "cmd", "bat", "com"]
                .iter()
                .map(|ext| path.with_extension(ext))
                .find(|candidate| executable(candidate))
        } else {
            None
        }
    };
    if program.file_name() != Some(program.as_os_str()) {
        return available(cwd.join(program));
    }
    env::split_paths(path_env).find_map(|dir| available(cwd.join(dir).join(program)))
}

/// The oracle `doctor` reports, resolved from the Lake configuration the same way `verify`
/// resolves it.
fn oracle_build_readiness(
    repo_root: &Path,
    bluffproof_bin: Option<&OsStr>,
    legacy_bin: Option<&OsStr>,
) -> Result<String, String> {
    if let Some(found) = oracle_env_override(bluffproof_bin, legacy_bin) {
        let oracle = found?;
        return Ok(oracle
            .override_note()
            .unwrap_or_else(|| oracle.path.display().to_string()));
    }
    let formal_dir = repo_root.join("formal");
    let lakefile = lake_policy::load(repo_root)?;
    let target = resolve_oracle_target(&formal_dir, &lakefile)?;
    if target.binary.is_file() {
        Ok(format!("built ({})", target.binary.display()))
    } else {
        Ok(format!(
            "ready to build `{}` from {}",
            target.name,
            target.entry.display()
        ))
    }
}

/// What `doctor` looked at. Prints each check as it runs, or keeps them for the JSON report.
struct Doctor {
    json: bool,
    checks: Vec<Value>,
    blockers: Vec<Failure>,
}

impl Doctor {
    fn check(&mut self, name: &str, status: &str) {
        if self.json {
            self.checks.push(json!({"name": name, "status": status}));
        } else {
            println!("  {name}: {status}");
        }
    }

    fn block(&mut self, code: Code, reason: impl Into<String>) {
        self.blockers.push(Failure::at(Stage::Doctor, code)(reason));
    }

    fn verdict(self, root: &Path, toolchain: &str) -> i32 {
        let code = i32::from(!self.blockers.is_empty()) * 2;
        if self.json {
            let details = [
                ("toolchain".into(), json!(toolchain)),
                ("checks".into(), Value::Array(self.checks)),
            ];
            CommandReport::new("doctor", details.into_iter().collect())
                .failed(root, &self.blockers)
                .print();
        } else if let Some(reason) = self.blockers.first() {
            eprintln!("Not ready: {reason}");
        } else {
            println!("Ready.");
        }
        code
    }
}

pub(crate) fn run_doctor(repo_root: &Path, options: &SuiteOptions, json: bool) -> i32 {
    let mut doctor = Doctor {
        json,
        checks: Vec::new(),
        blockers: Vec::new(),
    };
    let (path_env, elan_home) = match augmented_env(repo_root) {
        Ok(env_pair) => env_pair,
        Err(err) => {
            doctor.block(Code::Toolchain, err);
            return doctor.verdict(repo_root, &read_toolchain(repo_root));
        }
    };
    let toolchain = read_toolchain(repo_root);

    if !json {
        println!("Repository: {}", repo_root.display());
        println!("Pinned Lean toolchain: {toolchain}");
    }
    let missing = missing_project(repo_root);
    if let Some(failure) = &missing {
        doctor.check("Project", &failure.message);
        doctor.block(failure.code, failure.message.clone());
    }
    toolchain::check(
        repo_root,
        &path_env,
        elan_home.as_deref(),
        &toolchain,
        &mut doctor,
    );

    let plan = match SuitePlan::resolve(repo_root, options, false) {
        Ok(plan) => plan,
        Err(err) => {
            doctor.block(Code::Config, err);
            return doctor.verdict(repo_root, &toolchain);
        }
    };
    if let Some(path) = &plan.config_path {
        doctor.check("Config", &format!("{} (valid)", path.display()));
    } else {
        doctor.check("Config", "no .bluffproof.toml");
    }

    doctor_openspec(repo_root, options, &mut doctor);
    let bluffproof_bin = env::var_os("BLUFFPROOF_ORACLE_BIN");
    let legacy_bin = env::var_os("LEAN_ORACLE_BIN");
    if missing.is_none() {
        doctor_oracle(
            repo_root,
            bluffproof_bin.as_deref(),
            legacy_bin.as_deref(),
            &mut doctor,
        );
    }
    doctor_suites(&plan, &path_env, &mut doctor);
    doctor.verdict(repo_root, &toolchain)
}

fn doctor_oracle(
    repo_root: &Path,
    bluffproof_bin: Option<&OsStr>,
    legacy_bin: Option<&OsStr>,
    doctor: &mut Doctor,
) {
    match oracle_build_readiness(repo_root, bluffproof_bin, legacy_bin) {
        Ok(status) => doctor.check("Oracle", &status),
        Err(err) => {
            doctor.check("Oracle", &err);
            doctor.block(Code::Setup, err);
        }
    }
}

/// Looks for the program of each suite. None of them runs.
fn doctor_suites(plan: &SuitePlan, path_env: &OsStr, doctor: &mut Doctor) {
    if plan.suites.is_empty() {
        let status = if plan.require_suites {
            "required but none selected"
        } else {
            "none selected"
        };
        doctor.check("Parity suites", status);
        if plan.require_suites {
            doctor.block(
                Code::Setup,
                "parity suites are required but none are selected.",
            );
        }
    }
    for suite in &plan.suites {
        let name = format!("Suite {}", suite.name);
        match suite.check(path_env) {
            Ok(()) => doctor.check(
                &name,
                &format!("{} ({})", suite.argv.join(" "), suite.cwd.display()),
            ),
            Err(err) => {
                doctor.check(&name, &err);
                doctor.block(Code::Setup, err);
            }
        }
    }
}

fn doctor_openspec(repo_root: &Path, options: &SuiteOptions, doctor: &mut Doctor) {
    match gherkin::openspec::load(repo_root, options.config_path.as_deref()) {
        Ok(project) => {
            if let Some(openspec) = project.coverage.report(|_| true) {
                doctor.check("OpenSpec", &openspec.summary("selected"));
            }
        }
        Err(err) => {
            doctor.check("OpenSpec", &err);
            doctor.block(Code::Feature, err);
        }
    }
}

pub(crate) fn is_valid_slug(slug: &str) -> bool {
    let mut chars = slug.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_lowercase() || first.is_ascii_digit()) || slug.len() > 80 {
        return false;
    }
    chars.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-' || c == '_')
        && slug != "oracle-wire"
        && slug != "oracle_wire"
}

pub(crate) fn render_dispatch_arm(slug: &str, short_slug: &str, pascal: &str) -> String {
    if short_slug == slug {
        format!("| \"{slug}\" => Specs.{pascal}.evalWireJson inputJson")
    } else {
        format!("| \"{short_slug}\" | \"{slug}\" => Specs.{pascal}.evalWireJson inputJson")
    }
}

pub(crate) fn render_main_lean_template(dispatch_arm: &str, pascal: &str) -> String {
    format!(
        "\
import Lean.Data.Json
import Specs.OracleWire
import Specs.{pascal}

open Lean
open Specs.OracleWire

private def dispatchSpec (slug : String) (inputJson : Json) : Except String Json :=
  match slug with
  {dispatch_arm}
  | other => Except.error s!\"unknown spec '{{other}}'\"

private def processPayload (j : Json) : Except String Json := do
  checkExactKeys \"envelope\" [\"spec\", \"input\"] j
  let specJson ← getObjField \"envelope\" \"spec\" j
  let slug ← specJson.getStr?
  let inputJson ← getObjField \"envelope\" \"input\" j
  dispatchSpec slug inputJson

private def processLine (line : String) : String :=
  let outcome : Except String Json := do
    validateRawNumberTokens false line
    let j ← Json.parse line
    processPayload j
  match outcome with
  | Except.ok out => out.compress
  | Except.error msg => (Json.mkObj [(\"error\", toJson msg)]).compress

private partial def loop (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    pure ()
  else
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then
      stdout.putStrLn (Json.mkObj [(\"error\", toJson \"empty request line\")]).compress
      stdout.flush
    else
      stdout.putStrLn (processLine trimmed)
      stdout.flush
    loop stdin stdout

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  loop stdin stdout
"
    )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum InitLanguage {
    Rust,
    TypeScript,
    Python,
    /// Only for features. Its test is an adapter, which a hand-written spec cannot use.
    Go,
}

impl std::str::FromStr for InitLanguage {
    type Err = String;

    fn from_str(lang: &str) -> Result<Self, Self::Err> {
        match lang {
            "rust" => Ok(Self::Rust),
            "ts" => Ok(Self::TypeScript),
            "python" => Ok(Self::Python),
            "go" => Ok(Self::Go),
            _ => Err(format!(
                "unknown --lang {lang:?}; expected rust, ts, python, or go"
            )),
        }
    }
}

const RUST_PARITY_TEMPLATE: &str = r##"use std::fs::OpenOptions;
use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};
use std::sync::mpsc;
use std::time::Duration;

fn evaluate(value: u64) -> String {
    format!(r#"{{"result":{value}}}"#)
}

#[test]
fn matches_lean_oracle() {
    let Some(bin) = std::env::var_os("BLUFFPROOF_ORACLE_BIN") else {
        return;
    };
    let mut oracle = Command::new(bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("start Lean oracle");
    let mut requests = oracle.stdin.take().expect("oracle stdin");
    let stdout = BufReader::new(oracle.stdout.take().expect("oracle stdout"));
    let (send, replies) = mpsc::channel();
    std::thread::spawn(move || {
        for reply in stdout.lines().map_while(Result::ok) {
            if send.send(reply).is_err() {
                break;
            }
        }
    });
    // `bluffproof verify` names this file and compares every line in it with the oracle.
    let mut report = std::env::var_os("BLUFFPROOF_PARITY_REPORT").map(|path| {
        OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .expect("open parity report")
    });
    for value in (0_u64..99).chain([9_007_199_254_740_991]) {
        let input = format!(r#""spec":"@slug@","input":{{"value":{value}}}"#);
        writeln!(requests, "{{{input}}}").expect("write oracle request");
        let expected = replies
            .recv_timeout(Duration::from_secs(30))
            .unwrap_or_else(|err| {
                let _ = oracle.kill();
                panic!("no oracle reply for input {value} within 30 seconds: {err}")
            });
        let actual = evaluate(value);
        if let Some(report) = &mut report {
            writeln!(report, r#"{{{input},"actual":{actual}}}"#).expect("write parity report");
        }
        assert_eq!(expected, actual, "counterexample input: {value}");
    }
    drop(requests);
    assert!(oracle.wait().expect("wait for oracle").success());
}
"##;

const TYPESCRIPT_PARITY_TEMPLATE: &str = r#"import { spawnSync } from "node:child_process";
import { appendFileSync } from "node:fs";
import { expect, test } from "vitest";

const ORACLE_TIMEOUT_MS = 30_000;

function evaluate(value: number) {
  return { result: value };
}

// The test limit is longer than the oracle limit, so a hang names the input that caused it.
test.skipIf(!process.env.BLUFFPROOF_ORACLE_BIN)("matches the Lean oracle", { timeout: 60_000 }, () => {
  const values = [...Array.from({ length: 99 }, (_, index) => index), Number.MAX_SAFE_INTEGER];
  const input = values.map(value => JSON.stringify({ spec: "@slug@", input: { value } })).join("\n");
  const oracle = spawnSync(process.env.BLUFFPROOF_ORACLE_BIN!, [], {
    input: input + "\n",
    encoding: "utf8",
    timeout: ORACLE_TIMEOUT_MS,
  });
  const replies = (oracle.stdout ?? "").split("\n").slice(0, -1);
  if (oracle.error) {
    throw new Error(`no oracle reply for input ${values[replies.length]}: ${oracle.error.message}`);
  }
  expect(oracle.status, oracle.stderr).toBe(0);
  const responses = replies.map(line => JSON.parse(line));
  expect(responses).toHaveLength(values.length);
  for (const [index, value] of values.entries()) {
    const actual = evaluate(value);
    // `bluffproof verify` names this file and compares every line in it with the oracle.
    if (process.env.BLUFFPROOF_PARITY_REPORT) {
      const row = JSON.stringify({ spec: "@slug@", input: { value }, actual });
      appendFileSync(process.env.BLUFFPROOF_PARITY_REPORT, row + "\n");
    }
    expect(actual, `counterexample input: ${value}`).toEqual(responses[index]);
  }
});
"#;

const PYTHON_PARITY_TEMPLATE: &str = r#"import json
import os
import subprocess

import pytest

ORACLE_TIMEOUT_SECONDS = 30


def evaluate(value):
    return {"result": value}


def _mismatch(value, expected, actual):
    return f"counterexample input: {value}\nexpected: {expected}\nactual: {actual}"


def _record(value, actual):
    # `bluffproof verify` names this file and compares every line in it with the oracle.
    path = os.environ.get("BLUFFPROOF_PARITY_REPORT")
    if path:
        row = {"spec": "@slug@", "input": {"value": value}, "actual": actual}
        with open(path, "a", encoding="utf-8") as report:
            report.write(json.dumps(row) + "\n")


def test_matches_lean_oracle():
    binary = os.environ.get("BLUFFPROOF_ORACLE_BIN")
    if not binary:
        pytest.skip("run bluffproof verify to supply the Lean oracle")
    values = [*range(99), 9_007_199_254_740_991]
    requests = [json.dumps({"spec": "@slug@", "input": {"value": value}}) for value in values]
    try:
        oracle = subprocess.run(
            [binary],
            input=("\n".join(requests) + "\n").encode(),
            stdout=subprocess.PIPE,
            check=True,
            timeout=ORACLE_TIMEOUT_SECONDS,
        )
    except subprocess.TimeoutExpired as error:
        answered = (error.stdout or b"").count(b"\n")
        raise AssertionError(f"no oracle reply for input {values[answered]}: {error}") from None
    responses = [json.loads(line) for line in oracle.stdout.splitlines()]
    assert len(responses) == len(values)
    for expected, value in zip(responses, values):
        actual = evaluate(value)
        _record(value, actual)
        assert expected == actual, _mismatch(value, expected, actual)
        assert type(actual.get("result")) is int, _mismatch(value, expected, actual)
"#;

fn scaffold_parity(
    repo_root: &Path,
    slug: &str,
    language: InitLanguage,
) -> Result<(PathBuf, String), String> {
    let snake = slug.replace('-', "_");
    let (path, template) = match language {
        InitLanguage::Rust => (format!("tests/{snake}_oracle.rs"), RUST_PARITY_TEMPLATE),
        InitLanguage::TypeScript => (
            format!("tests/{snake}.oracle.test.ts"),
            TYPESCRIPT_PARITY_TEMPLATE,
        ),
        InitLanguage::Python => (
            format!("tests/test_{snake}_oracle.py"),
            PYTHON_PARITY_TEMPLATE,
        ),
        InitLanguage::Go => {
            return Err(format!(
                "error: Go needs a Gherkin feature. Run `bluffproof init {slug} --bdd --lang go`."
            ));
        }
    };
    Ok((repo_root.join(path), template.replace("@slug@", slug)))
}

/// The Lean module name `init` scaffolds for `slug`, or the usage error to print.
fn init_module_name(slug: &str) -> Result<String, String> {
    if !is_valid_slug(slug) {
        return Err(format!(
            "error: invalid spec slug '{slug}'; expected lowercase [0-9a-z][0-9a-z_-]* (not 'oracle-wire')"
        ));
    }
    let pascal = to_pascal_case(strip_numeric_prefix(slug));
    if pascal.is_empty()
        || pascal == "OracleWire"
        || pascal.starts_with(|c: char| c.is_ascii_digit())
    {
        return Err(format!(
            "error: slug '{slug}' does not yield a valid Lean module name"
        ));
    }
    Ok(pascal)
}

pub(crate) fn run_init(repo_root: &Path, slug: &str, language: InitLanguage) -> i32 {
    let planned = init_module_name(slug)
        .and_then(|pascal| Ok((pascal, scaffold_parity(repo_root, slug, language)?)));
    let (pascal, (parity_path, parity_content)) = match planned {
        Ok(planned) => planned,
        Err(err) => {
            eprintln!("{err}");
            return 2;
        }
    };
    let short_slug = strip_numeric_prefix(slug);
    let spec_path = repo_root.join(format!("specs/{slug}.md"));
    let formal_dir = repo_root.join("formal");
    let toolchain_path = formal_dir.join("lean-toolchain");
    let lakefile_path = formal_dir.join("lakefile.toml");
    let oracle_wire_path = formal_dir.join("Specs/OracleWire.lean");
    let specs_entry_path = formal_dir.join("Specs.lean");
    let main_entry_path = formal_dir.join("Main.lean");
    let lean_spec_path = formal_dir.join(format!("Specs/{pascal}.lean"));
    let lean_check_path = formal_dir.join(format!("Specs/{pascal}Check.lean"));

    let dispatch_arm = render_dispatch_arm(slug, short_slug, &pascal);
    let specs_entry_content =
        format!("import Specs.OracleWire\nimport Specs.{pascal}\nimport Specs.{pascal}Check\n");
    let main_entry_content = render_main_lean_template(&dispatch_arm, &pascal);
    let spec_doc_content = format!(
        "# Spec: {pascal}\n\n**Status:** Draft\n**Module:** `formal/Specs/{pascal}.lean`.\n\n## Context\n\nDescribe the state-machine problem and the boundary cases this spec pins.\n\n## Wire contract\n\nUnsigned integers in `0 .. 9007199254740991`, `camelCase` keys.\n\n- `SpecInput`: `{{\"value\": uint}}`\n- `SpecOutput`: `{{\"result\": uint}}`\n\n## Rules\n\n- **Rule 1:** Output `result` equals `value`.\n\n## Acceptance tests\n\n### Scenario: Identity round trip\n\n```text\nGiven value = 3\nWhen  evaluating SpecInput\nThen  result = 3\n```\n"
    );
    let lean_spec_content = format!(
        "import Lean.Data.Json\nimport Specs.OracleWire\n\nnamespace Specs.{pascal}\n\nopen Lean (FromJson Json ToJson)\n\nstructure SpecInput where\n  value : Nat\n  deriving Repr, DecidableEq, FromJson, ToJson\n\nstructure SpecOutput where\n  result : Nat\n  deriving Repr, DecidableEq, FromJson, ToJson\n\ndef evaluate (input : SpecInput) : SpecOutput :=\n  {{ result := input.value }}\n\ndef evalWireJson (j : Json) : Except String Json := do\n  OracleWire.checkExactKeys \"payload\" [\"value\"] j\n  let input ← Lean.fromJson? (α := SpecInput) j\n  OracleWire.checkSafeNat \"payload.value\" input.value\n  let output := evaluate input\n  OracleWire.checkSafeNat \"output.result\" output.result\n  pure (Lean.toJson output)\n\nexample : evaluate {{ value := 3 }} = {{ result := 3 }} := by\n  decide\n\ntheorem evaluate_identity (x : SpecInput) : (evaluate x).result = x.value := by\n  rfl\n\nend Specs.{pascal}\n"
    );
    let lean_check_content =
        format!("import Specs.{pascal}\n\n#print axioms Specs.{pascal}.evaluate_identity\n");

    let files: [(&Path, &str); 10] = [
        (&toolchain_path, DEFAULT_LEAN_TOOLCHAIN),
        (&lakefile_path, LAKEFILE_TEMPLATE),
        (&formal_dir.join("lake-manifest.json"), EMPTY_LAKE_MANIFEST),
        (&oracle_wire_path, ORACLE_WIRE_TEMPLATE),
        (&specs_entry_path, &specs_entry_content),
        (&main_entry_path, &main_entry_content),
        (&spec_path, &spec_doc_content),
        (&lean_spec_path, &lean_spec_content),
        (&lean_check_path, &lean_check_content),
        (&parity_path, &parity_content),
    ];

    let project = ProjectRoot::new(repo_root);
    let mut created = Vec::new();
    let mut existing = Vec::new();
    for (path, content) in files {
        match project.write_new(path, content) {
            Ok(true) => created.push(path),
            Ok(false) => existing.push(path),
            Err(err) => {
                eprintln!("{err}");
                return 1;
            }
        }
    }

    if !created.is_empty() {
        println!("Created for {slug}: {}", display_paths(&created));
    }
    if !existing.is_empty() {
        println!("Skipped existing files: {}", display_paths(&existing));
    }

    let mut next_steps = Vec::new();
    if existing.contains(&specs_entry_path.as_path()) {
        next_steps.push(format!(
            "Add `import Specs.{pascal}` and `import Specs.{pascal}Check` to formal/Specs.lean"
        ));
    }
    if existing.contains(&main_entry_path.as_path()) {
        next_steps.push(format!("Add `import Specs.{pascal}` to formal/Main.lean."));
        next_steps.push(format!(
            "Add `{dispatch_arm}` to the dispatch in formal/Main.lean."
        ));
    }
    next_steps.push(String::from(
        "Run `bluffproof verify --proof-only` to check the Lean proofs first.",
    ));
    next_steps.push(format!(
        "Call your implementation from {} and run `bluffproof verify --require-suites`.",
        parity_path
            .strip_prefix(repo_root)
            .unwrap_or(&parity_path)
            .display()
    ));
    println!("Next steps:");
    for (idx, step) in next_steps.iter().enumerate() {
        println!("  {}. {step}", idx + 1);
    }
    0
}

fn display_paths(paths: &[&Path]) -> String {
    paths
        .iter()
        .map(|path| path.display().to_string())
        .collect::<Vec<_>>()
        .join(", ")
}

pub(crate) fn strip_numeric_prefix(slug: &str) -> &str {
    if let Some((prefix, rest)) = slug.split_once(['-', '_'])
        && !prefix.is_empty()
        && prefix.chars().all(|c| c.is_ascii_digit())
        && !rest.is_empty()
    {
        return rest;
    }
    slug
}

pub(crate) fn canonical_target(path: &Path) -> Option<PathBuf> {
    path.ancestors().find_map(|ancestor| {
        let target = fs::canonicalize(ancestor).ok()?;
        let suffix = path.strip_prefix(ancestor).ok()?;
        Some(if suffix.as_os_str().is_empty() {
            target
        } else {
            target.join(suffix)
        })
    })
}

pub(crate) fn create_dir_all_for(file_path: &Path) -> Result<(), String> {
    if let Some(parent) = file_path.parent() {
        fs::create_dir_all(parent)
            .map_err(|err| format!("failed creating {}: {err}", parent.display()))?;
    }
    Ok(())
}

pub(crate) fn to_pascal_case(slug: &str) -> String {
    slug.split(['-', '_'])
        .filter(|part| !part.is_empty())
        .map(|part| {
            let mut chars = part.chars();
            match chars.next() {
                Some(first) => {
                    let mut out = first.to_uppercase().to_string();
                    out.push_str(chars.as_str());
                    out
                }
                None => String::new(),
            }
        })
        .collect()
}

pub(crate) fn run_verify(repo_root: &Path, opts: &VerifyOptions) -> i32 {
    let started = Instant::now();
    let mut report = VerifyReport {
        toolchain: read_toolchain(repo_root),
        commit_sha: ci_commit_sha(),
        run_url: ci_run_url(),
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
        Err(err) => {
            report.preflight_failure = Some("Config");
            report.failure_excerpt = Some(err);
            report.total_duration_ms = Some(elapsed_ms(started));
            let config_path = opts.suites.config_path.as_deref();
            let code = diagnostics::conclude(repo_root, config_path, &mut report, 2);
            annotate(repo_root, opts, &report);
            finalize_verify(&mut report, opts, code, || Ok(()))
        }
    }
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

const INPUTS_CHANGED: &str =
    "verification inputs changed during verification. Run `bluffproof verify` again.";

fn verify_and_stamp(
    root: &Path,
    opts: &VerifyOptions,
    plan: &SuitePlan,
    report: &mut VerifyReport,
    started: Instant,
) -> i32 {
    let has_suites = if opts.proof_only {
        SuitePlan::resolve(root, &opts.suites, false).map_or(true, |plan| !plan.suites.is_empty())
    } else {
        !plan.suites.is_empty()
    };
    let should_stamp = !opts.proof_only || !has_suites;
    let config_path = opts.suites.config_path.as_deref();
    let outputs = opts
        .report_outputs()
        .map(|(_, path)| path.to_path_buf())
        .collect::<Vec<_>>();
    let lake_config = lake_policy::load(root);
    let lake_outputs = lake_config
        .as_ref()
        .map_or(Ok(None), |lakefile| lake_outputs(root, lakefile));
    let snapshot = || {
        let lake_outputs = lake_outputs.clone()?;
        snapshot_excluding_lake_outputs(root, config_path, &outputs, lake_outputs.as_ref())
    };
    let before = should_stamp.then(|| {
        cargo_lock::write_missing(root, (!opts.proof_only).then_some(plan));
        materialize_empty_lake_manifest(root, lake_config.as_ref().ok()).and_then(|()| snapshot())
    });
    if let Some(Ok(snapshot)) = &before {
        warn_about_unread(&snapshot.unread);
    }
    let mut code = match missing_project(root) {
        Some(failure) => refuse(report, failure),
        None => verify_project(root, opts, plan, &lake_config, report),
    };
    if let Err(err) = validate_report_outputs(root, opts, plan) {
        return reject_report_outputs(report, opts, err);
    }
    let mut pending = None;
    if code == 0
        && let Some(before) = before
    {
        let complete = opts.spec_filter.is_none()
            && !plan.filtered_by_name
            && config_path.is_none()
            && !report.oracle_override_unmatched;
        let prepared = before.and_then(|before| {
            require_snapshot(&before, &snapshot, lake_outputs.clone()?.as_ref())?;
            Ok((before, agents::prepare_stamp(root, !has_suites, complete)?))
        });
        match prepared {
            Ok(stamp) => pending = Some(stamp),
            Err(err) => {
                report.passed = false;
                report.preflight_failure = Some("Stamp");
                report.failure_excerpt = Some(err);
                code = 1;
            }
        }
    }
    report.total_duration_ms = Some(elapsed_ms(started));
    code = diagnostics::conclude(root, config_path, report, code);
    annotate(root, opts, report);
    finalize_verify(report, opts, code, || {
        if let Some((before, stamp)) = pending {
            let lake_outputs = lake_outputs.clone()?;
            let final_hash = if outputs.is_empty() {
                before.fingerprint
            } else {
                require_snapshot(&before, &snapshot, lake_outputs.as_ref())?;
                agents::fingerprint_with(root, config_path, &[], lake_outputs.as_ref())?
            };
            stamp.persist(root, config_path, lake_outputs.as_ref(), &final_hash)?;
        }
        Ok(())
    })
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

/// Writes the manifest Lake would create on its first build of a package without dependencies,
/// so that build does not change the verification inputs.
fn materialize_empty_lake_manifest(
    root: &Path,
    lakefile: Option<&toml::Table>,
) -> Result<(), String> {
    let path = root.join("formal/lake-manifest.json");
    let Some(lakefile) = lakefile.filter(|lakefile| !lakefile.contains_key("require")) else {
        return Ok(());
    };
    let name = lakefile
        .get("name")
        .and_then(toml::Value::as_str)
        .and_then(lake_name)
        .and_then(|parts| match parts.as_slice() {
            [only]
                if only
                    .chars()
                    .all(|ch| ch.is_ascii_alphanumeric() || ch == '_') =>
            {
                Some(only.clone())
            }
            _ => None,
        });
    // How Lake records an escaped or non-identifier package name is not modelled, so such a
    // package keeps the template name.
    let name = name.unwrap_or_else(|| String::from("formal"));
    if !path.exists() {
        ProjectRoot::new(root).write_new(&path, &empty_lake_manifest(&name)?)?;
    }
    Ok(())
}

/// `EMPTY_LAKE_MANIFEST` with the package `name`, set as a JSON field so a change to the
/// template's layout cannot silently keep the template name.
fn empty_lake_manifest(name: &str) -> Result<String, String> {
    let mut manifest: Value = serde_json::from_str(EMPTY_LAKE_MANIFEST)
        .map_err(|err| format!("invalid empty Lake manifest template: {err}"))?;
    let field = manifest
        .get_mut("name")
        .ok_or("the empty Lake manifest template has no `name` field")?;
    *field = Value::from(name);
    serde_json::to_string_pretty(&manifest)
        .map(|text| text + "\n")
        .map_err(|err| format!("serializing the empty Lake manifest: {err}"))
}

/// The search path for suites, the elan home and the search path for Lean, or the exit code of a
/// run without a usable toolchain.
fn lean_environment(
    repo_root: &Path,
    fresh: bool,
    report: &mut VerifyReport,
) -> Result<(OsString, Option<PathBuf>, OsString), i32> {
    // A toolchain in the project is as easy to replace as the build output next to it.
    let elan_root = if fresh { Path::new("/") } else { repo_root };
    let (path_env, elan_home) = match augmented_env_from(repo_root, elan_root) {
        Ok(env_pair) => env_pair,
        Err(err) => {
            report.preflight_failure = Some("Toolchain");
            report.failure_excerpt = Some(err);
            return Err(1);
        }
    };
    if let Err(err) = lake_policy::check_toolchain(&report.toolchain) {
        report.preflight_failure = Some("Toolchain");
        report.failure_excerpt = Some(err);
        return Err(1);
    }
    let lean_path = lean_path_env(&path_env, repo_root);
    if !command_in_path(Path::new("lake"), &lean_path, repo_root) {
        report.preflight_failure = Some("Toolchain");
        report.failure_excerpt = Some(format!(
            "'lake' not found. Install Lean 4 ({}) with `bluffproof toolchain{}",
            report.toolchain,
            if fresh {
                "`. --fresh does not use the project's .elan."
            } else {
                " --local`."
            }
        ));
        return Err(2);
    }
    let project = project_top(repo_root);
    let commands = ["lake", "lean"]
        .map(|tool| resolve_command_in_path(Path::new(tool), &lean_path, repo_root));
    let in_project = commands
        .iter()
        .flatten()
        .chain(&elan_home)
        .any(|path| leads_into(path, &project));
    let candidates: Vec<&Path> = commands
        .iter()
        .flatten()
        .chain(&elan_home)
        .map(PathBuf::as_path)
        .collect();
    if let Err(err) = toolchain::refuse_tracked_any(repo_root, &candidates) {
        report.preflight_failure = Some("Toolchain");
        report.failure_excerpt = Some(err);
        return Err(1);
    }
    report.toolchain_path = commands[0].as_ref().map(|path| path.display().to_string());
    report.toolchain_in_project = in_project.then_some(true);
    Ok((path_env, elan_home, lean_path))
}

/// Whether Git tracks `path`, or cannot say so. `verify` did not write such a file here.
pub(crate) fn comes_with_a_commit(repo_root: &Path, path: &Path) -> bool {
    !matches!(toolchain::tracked_at(repo_root, &[path]), Ok(None))
}

/// The top of the Git repository that holds the project, or the project directory outside of one,
/// with its links resolved.
fn project_top(repo_root: &Path) -> PathBuf {
    let written = || {
        repo_root
            .canonicalize()
            .unwrap_or_else(|_| repo_root.to_path_buf())
    };
    Repository::find(repo_root).map_or_else(|_| written(), |(found, _)| found.top)
}

/// Whether `path` is below `dir` as it is written or with its links followed. A link in the
/// project is as easy to change as a file.
fn leads_into(path: &Path, dir: &Path) -> bool {
    let resolved = |path: &Path| path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    let dir = [dir.to_path_buf(), resolved(dir)];
    let paths = [path.to_path_buf(), resolved(path)];
    // The parent directories of the path may be links as well.
    let parent = path.parent().map(resolved);
    paths
        .iter()
        .chain(&parent)
        .any(|path| dir.iter().any(|dir| path.starts_with(dir)))
}

/// Names the toolchain that checked the proofs, on stderr too when the project holds it.
fn note_toolchain(repo_root: &Path, tools: &LeanTools, report: &mut VerifyReport) {
    let sysroot = tools.sysroot();
    if leads_into(sysroot, &project_top(repo_root)) {
        report.toolchain_in_project = Some(true);
    }
    report.toolchain_path = Some(sysroot.display().to_string());
    if report.toolchain_in_project == Some(true) {
        eprintln!("warning: {TOOLCHAIN_IN_PROJECT}");
    }
}

fn verify_project(
    repo_root: &Path,
    opts: &VerifyOptions,
    plan: &SuitePlan,
    lakefile: &Result<toml::Table, String>,
    report: &mut VerifyReport,
) -> i32 {
    let tools = match lean_environment(repo_root, opts.fresh, report) {
        Ok(tools) => tools,
        Err(code) => return code,
    };
    let (path_env, elan_home, lean_path) = tools;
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
    let parity_specs = ParityFeatures {
        selected: &gates.checked.features,
        inputs: &inputs,
        all_slugs: &gates.checked.all_slugs,
        filtered_by_spec: opts.spec_filter.is_some(),
        classic_scope: Some(ClassicScope {
            selected: &gates.selected_classic_stems,
            all: &gates.all_classic_stems,
            routes: &gates.route_stems,
            support: &gates.support_stems,
        }),
    };
    if let Err(err) = check_threshold(plan.strength.min_percent, parity_specs) {
        report.preflight_failure = Some("Config");
        report.failure_excerpt = Some(err);
        return 2;
    }
    let bluffproof_bin = env::var_os("BLUFFPROOF_ORACLE_BIN");
    let legacy_bin = env::var_os("LEAN_ORACLE_BIN");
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
    let code = run_parity(
        repo_root,
        oracle.map(|o| o.path),
        plan,
        parity_specs,
        &path_env,
        elan_home.as_deref(),
        report,
    );
    note_override(override_used.as_ref(), report);
    if code != 0 {
        return code;
    }
    score_project_strength(
        repo_root,
        (opts, plan),
        lakefile,
        (&gates, preparation),
        oracle_path,
        parity_specs,
        report,
    )
}

fn finish_preparation(preparation: Option<Preparation>) {
    if let Some(preparation) = preparation {
        preparation.finish();
    }
}

fn score_project_strength(
    repo_root: &Path,
    (opts, plan): (&VerifyOptions, &SuitePlan),
    lakefile: &Result<toml::Table, String>,
    (gates, preparation): (&LeanGateResult, Option<Preparation>),
    oracle_path: Result<PathBuf, String>,
    parity_specs: ParityFeatures<'_>,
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
    if report.oracle_override_unmatched {
        return None;
    }
    report.proof_cache.as_ref()?.key.as_ref()?;
    let store = proof_cache::Store::choose(&opts.cache, opts.fresh, repo_root)
        .ok()??
        .results()?;
    results::StrengthResults::open(
        store,
        &gates.packages,
        oracle?,
        (repo_root, sources),
        &gates.tools,
    )
}

/// Refuses an oracle that this run did not build when the project requires suites.
fn check_override(
    oracle: &ParityOracle,
    built: &Result<OracleTarget, String>,
    plan: &SuitePlan,
    report: &mut VerifyReport,
) -> Result<(), String> {
    report.oracle_override_unmatched = !matches_built_oracle(oracle, built);
    if plan.require_suites && !plan.suites.is_empty() && report.oracle_override_unmatched {
        mark_oracle_override(report, oracle);
        return Err(unmatched_override_error(oracle, built));
    }
    Ok(())
}

/// Names the oracle that the suites asked, when it is not the one of this run.
fn note_override(oracle: Option<&ParityOracle>, report: &mut VerifyReport) {
    let Some(oracle) = oracle else {
        return;
    };
    if report.suites.is_empty() {
        report.oracle_override_unmatched = false;
    } else {
        mark_oracle_override(report, oracle);
    }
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
) -> Result<TrustedOracle, String> {
    if report.oracle_override_unmatched {
        return Err("the suites asked an oracle that this run did not build".into());
    }
    TrustedOracle::new(repo_root, path?)
}

/// Refuses a threshold for hand-written specs, before any suite runs.
fn check_threshold(min_percent: Option<u8>, specs: ParityFeatures<'_>) -> Result<(), String> {
    match (min_percent, classic_modules(specs).next()) {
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
    specs: ParityFeatures<'_>,
    report: &mut VerifyReport,
) -> i32 {
    let Some(min_percent) = min_percent else {
        return 0;
    };
    let found = crate::strength::shortfall(&report.strength, &compared_modules(specs), min_percent);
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

/// Runs the proof stages of `verify` on every spec for `prove`, and returns the exit code and what
/// they found. Nothing else than `verify` itself writes the stamp.
fn check_proofs(root: &Path, config_path: Option<&Path>) -> (i32, VerifyReport) {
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

fn unmatched_override_error(oracle: &ParityOracle, built: &Result<OracleTarget, String>) -> String {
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

/// Runs the Lean stages in the project or, with `--fresh`, in the returned copy of it.
fn lean_gates_in_place(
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
    if let (None, Some(fresh)) = (&gates, &fresh) {
        let failure = report.failure.as_mut().map(|failure| &mut failure.message);
        for text in report.failure_excerpt.iter_mut().chain(failure) {
            *text = fresh.in_project(text);
        }
    }
    let mut gates = gates?;
    gates.cache = Some(cache);
    Some((fresh, gates))
}

fn save_proofs_failed<T>(report: &mut VerifyReport, reason: &str) -> Option<T> {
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
fn matches_built_oracle(oracle: &ParityOracle, built: &Result<OracleTarget, String>) -> bool {
    let Ok(target) = built else {
        return false;
    };
    match (fs::read(&oracle.path), fs::read(&target.binary)) {
        (Ok(used), Ok(built)) => used == built,
        _ => false,
    }
}

#[derive(Clone, Copy)]
struct ClassicScope<'a> {
    selected: &'a [String],
    all: &'a [String],
    routes: &'a gherkin::compiler::MainRouteMap,
    /// Modules that only support other specs, so a suite owes them no evidence.
    support: &'a BTreeSet<String>,
}

struct LeanGateResult {
    checked: gherkin::compiler::CheckedFeatures,
    selected_classic_stems: Vec<String>,
    all_classic_stems: Vec<String>,
    route_stems: gherkin::compiler::MainRouteMap,
    support_stems: BTreeSet<String>,
    packages: Vec<lake_policy::LakePackage>,
    oracle: Result<OracleTarget, String>,
    tools: LeanTools,
    /// Holds the oracle and the modules of saved proofs until the suites are done.
    cache: Option<ProofCache>,
    /// Compiles native Lean checks in the background while suites run; dropped on early failure.
    preparation: Option<Preparation>,
}

#[derive(Clone, Copy)]
struct ParityFeatures<'a> {
    selected: &'a [FeatureSpec],
    /// The inputs every suite must compare, whatever else it generates.
    inputs: &'a ParityInputs,
    all_slugs: &'a [String],
    filtered_by_spec: bool,
    classic_scope: Option<ClassicScope<'a>>,
}

#[cfg(test)]
impl<'a> ParityFeatures<'a> {
    fn slice(selected: &'a [FeatureSpec]) -> Self {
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

/// What to say when `verify` or `doctor` runs where no project is.
fn missing_project(root: &Path) -> Option<Failure> {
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
fn discovery_failure(err: &str) -> Option<Failure> {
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

/// The checks of the suites that need no Lean, run before the proofs so that a slow build does
/// not hide them. `run_parity` checks again, since files can change in between.
fn preflight_suites(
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
    let aliases = slug_aliases(features.iter().map(|feature| feature.slug.as_str()));
    let mut covered = BTreeMap::new();
    for suite in &plan.suites {
        let targets = suite_targets(suite, features, &aliases);
        if !targets.is_empty() {
            check_cargo_lock(suite)?;
        }
        covered.extend(targets.into_iter().map(|feature| (&feature.slug, feature)));
    }
    if !covered.is_empty() {
        let covered: Vec<&FeatureSpec> = covered.into_values().collect();
        gherkin::harness::check_production_adapters(root, &covered, plan.config_path.as_deref())?;
    }
    Ok(())
}

/// `cargo test --locked` cannot write the lock file it lacks. Cargo decides again when the
/// suite runs, so this refuses only a project it is sure about.
fn check_cargo_lock(suite: &Suite) -> Result<(), String> {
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

fn empty_suite_parity(root: &Path, require_suites: bool, report: &mut VerifyReport) -> i32 {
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

fn parity_failed(report: &mut VerifyReport, reason: String) -> i32 {
    report.oracle_parity = GateStatus::Failed;
    report.failure_excerpt = Some(reason);
    1
}

fn run_parity(
    root: &Path,
    oracle_bin: Result<PathBuf, String>,
    plan: &SuitePlan,
    specs: ParityFeatures<'_>,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    report: &mut VerifyReport,
) -> i32 {
    let features = specs.selected;
    if plan.suites.is_empty() {
        return empty_suite_parity(root, plan.require_suites, report);
    }

    let aliases = slug_aliases(features.iter().map(|feature| feature.slug.as_str()));
    let suite_runs = match prepare_suites(root, plan, specs, &aliases) {
        Ok((runs, warnings)) => {
            report.warnings.extend(warnings);
            runs
        }
        Err(err) => return parity_failed(report, err),
    };
    if suite_runs.is_empty() {
        return empty_suite_parity(root, plan.require_suites, report);
    }
    let oracle = match oracle_bin.and_then(|binary| TrustedOracle::new(root, binary)) {
        Ok(oracle) => oracle,
        Err(err) => return parity_failed(report, err),
    };
    let runs = run_in_order(&suite_runs, plan.max_parallel, |(suite, requirements)| {
        run_suite(suite, &oracle, path_env, elan_home, requirements)
    });
    let tested = record_suites(root, specs, runs, report);
    report.uncompared = uncompared(specs, report);
    let all_suites_ok = report.suites.iter().all(|s| s.passed);
    if all_suites_ok
        && !plan.filtered_by_name
        && let Err(err) = check_generated_tests_ran(root, features, &tested)
    {
        return parity_failed(report, err);
    }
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

/// Each slug by itself and by its name without the number in front.
fn slug_aliases<'a>(slugs: impl Iterator<Item = &'a str>) -> BTreeMap<&'a str, &'a str> {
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
    let mut seen = BTreeSet::new();
    let covered: Vec<&FeatureSpec> = runs
        .iter()
        .flat_map(|(_, requirements)| requirements.targets.iter().copied())
        .filter(|feature| seen.insert(feature.slug.as_str()))
        .collect();
    let warnings = if covered.is_empty() {
        Vec::new()
    } else {
        gherkin::harness::check_production_adapters(root, &covered, plan.config_path.as_deref())?
    };
    Ok((runs, warnings))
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
    for (mut entry, observed) in runs {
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
        tested.extend(observed.tested);
        report.suites.push(entry);
    }
    tested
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
fn classic_modules(specs: ParityFeatures<'_>) -> impl Iterator<Item = &String> {
    specs.classic_scope.into_iter().flat_map(|classic| {
        let selected = classic.selected.iter();
        selected.filter(|stem| !classic.support.contains(*stem))
    })
}

/// The selected modules that a suite has to compare.
fn compared_modules(specs: ParityFeatures<'_>) -> BTreeSet<String> {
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
fn route_module(specs: ParityFeatures<'_>, route: &str) -> Option<String> {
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
fn run_in_order<T: Sync, R: Send>(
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
fn check_cargo_targets(root: &Path, features: &[FeatureSpec]) -> Result<(), String> {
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
        let tests = gherkin::harness::generated_tests(root, feature);
        for (_, path) in tests
            .iter()
            .filter(|(_, path)| path.extension().is_some_and(|extension| extension == "rs"))
        {
            let (Some(stem), Ok(relative)) = (path.file_stem(), path.strip_prefix(root)) else {
                continue;
            };
            let text = |target: &toml::Value, key: &str| {
                target
                    .get(key)
                    .and_then(toml::Value::as_str)
                    .map(PathBuf::from)
            };
            let named =
                |target: &toml::Value| text(target, "name").is_some_and(|name| name == stem);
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
            let off = |target: &&&toml::Value| {
                target.get("test").and_then(toml::Value::as_bool) == Some(false)
            };
            let problem = if targets
                .iter()
                .any(|target| named(target) && !runs_it(target))
            {
                "a [[test]] entry gives its name to another file"
            } else if targets.iter().filter(off).any(|target| runs_it(target)) {
                "its [[test]] entry has `test = false`"
            } else if !automatic && !targets.iter().any(|target| runs_it(target)) {
                "`autotests = false` turns it off and no [[test]] entry names it"
            } else {
                continue;
            };
            return Err(format!(
                "Cargo does not run the parity test {}: {problem}. Correct Cargo.toml.",
                relative.display()
            ));
        }
    }
    Ok(())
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
fn resolve_classic_spec_scope(
    suite_name: &str,
    spec: &str,
    classic: ClassicScope<'_>,
    filtered_by_name: bool,
) -> Result<Option<(String, BTreeSet<String>)>, String> {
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
    let Some(stem) = stem else {
        if let Some(reason) = &classic.routes.unproven {
            return Err(format!(
                "suite {suite_name:?} targets spec {spec:?}, but no oracle route can be credited to a spec: {reason}"
            ));
        }
        return Err(format!(
            "suite {suite_name:?} targets unknown spec {spec:?}"
        ));
    };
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

/// A suite without a `spec` key proves each selected classic module separately, counting only
/// evidence on routes proven to evaluate that module. Support modules are left out, unless
/// nothing else is selected.
fn unscoped_classic_groups(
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

fn plan_suite_requirements<'a>(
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
            continue;
        }
        let Some(route_groups) = suite_route_groups(
            suite,
            targets.is_empty(),
            specs,
            filtered_by_name,
            &mut covered_classic,
        )?
        else {
            continue;
        };
        covered.extend(targets.iter().map(|feature| feature.slug.as_str()));
        let min_valid_replies = if targets.is_empty() {
            CLASSIC_MIN_REPLIES
        } else {
            targets
                .iter()
                .map(|feature| comparison_minimum(feature, specs.inputs))
                .sum()
        };
        planned.push((
            suite,
            ParityRequirements {
                min_valid_replies,
                min_distinct: CLASSIC_MIN_DISTINCT,
                targets,
                inputs: specs.inputs,
                aliases,
                route_groups,
                unscoped: suite.spec.is_none(),
            },
        ));
    }
    if !filtered_by_name || specs.filtered_by_spec {
        // With no suite selected at all, `run_parity` reports the empty selection instead.
        let classic = specs.classic_scope.filter(|_| !planned.is_empty());
        check_every_spec_covered(specs.selected, &covered, classic, &covered_classic)?;
    }
    Ok(planned)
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

fn elapsed_ms(started: Instant) -> u64 {
    u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX)
}

fn env_non_empty(name: &str) -> Option<String> {
    env::var(name)
        .ok()
        .map(|value| value.trim().to_owned())
        .filter(|value| !value.is_empty())
}

fn first_env(lookup: &impl Fn(&str) -> Option<String>, names: &[&str]) -> Option<String> {
    names.iter().find_map(|name| lookup(name))
}

fn ci_commit_sha_with(lookup: &impl Fn(&str) -> Option<String>) -> Option<String> {
    first_env(
        lookup,
        &[
            "BLUFFPROOF_COMMIT_SHA",
            "LEAN_SPEC_COMMIT_SHA",
            "GITHUB_SHA",
        ],
    )
}

/// Prefer explicit override (`git rev-parse HEAD` in CI), then legacy alias, then `GITHUB_SHA`.
fn ci_commit_sha() -> Option<String> {
    ci_commit_sha_with(&env_non_empty)
}

fn ci_run_url_with(lookup: &impl Fn(&str) -> Option<String>) -> Option<String> {
    first_env(lookup, &["BLUFFPROOF_RUN_URL", "LEAN_SPEC_RUN_URL"]).or_else(|| {
        let server = lookup("GITHUB_SERVER_URL")?;
        let repository = lookup("GITHUB_REPOSITORY")?;
        let run_id = lookup("GITHUB_RUN_ID")?;
        Some(format!("{server}/{repository}/actions/runs/{run_id}"))
    })
}

fn ci_run_url() -> Option<String> {
    ci_run_url_with(&env_non_empty)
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
    (path_env, elan_home): (&OsStr, Option<&Path>),
    cache: &mut ProofCache,
    report: &mut VerifyReport,
) -> Option<LeanGateResult> {
    let spec_filter = opts.spec_filter.as_deref();
    let formal_dir = repo_root.join("formal");

    // A configuration error is reported after spec discovery, as before, but a readable
    // configuration already names the oracle entry the forbidden-token scan exempts.
    let mut oracle = lakefile
        .as_ref()
        .map_err(Clone::clone)
        .and_then(|lakefile| resolve_oracle_target(&formal_dir, lakefile));
    let main_path = oracle.as_ref().map_or_else(
        |_| formal_dir.join("Main.lean"),
        |t| repo_root.join(&t.entry),
    );
    let packages = match lakefile {
        Ok(_) => lake_policy::packages(repo_root),
        Err(err) => Err(err.clone()),
    };
    let packages_found = packages.as_deref().unwrap_or_default();
    scan_sources(&formal_dir, &main_path, packages_found, report)?;
    let checked = check_features(repo_root, opts, lakefile.as_ref().ok(), &oracle, report)?;
    if project_root != repo_root {
        check_features(project_root, opts, lakefile.as_ref().ok(), &oracle, report)?;
    }
    let configured = lakefile
        .as_ref()
        .map_err(Clone::clone)
        .and_then(|lakefile| Ok((lakefile, packages?)));
    let (lakefile, packages) = match configured {
        Ok(configured) => configured,
        Err(err) => {
            report.lake_build = GateStatus::Failed;
            report.failure_excerpt = Some(err);
            return None;
        }
    };
    let (specs_root, specs) = find_specs(&formal_dir, lakefile, spec_filter, report)?;

    if let Err(err) = preflight_suites(project_root, plan, &checked) {
        parity_failed(report, err);
        return None;
    }

    let entry = oracle.as_ref().ok().map(|target| target.module.clone());
    let check = LeanCheck {
        repo_root,
        packages: &packages,
        specs: &specs,
        blocks: &checked.blocks,
        features: &checked.features,
        feature_modules: &checked.all_modules,
        entry: entry.as_deref(),
        entry_path: &main_path,
        lakefile,
        filtered: spec_filter.is_some(),
        programs: Arc::new(Programs::new(&opts.cache, opts.fresh, project_root)),
    };
    let tool_env = (path_env, elan_home);
    let (proofs, preparation) =
        reuse_or_check_proofs(&check, (opts, plan), tool_env, &mut oracle, cache, report)?;

    replay_checked_build(&formal_dir, &oracle, &checked.features, cache, report)?;
    if let Err(err) = cache.keep(&check, opts, &proofs.0, &proofs.1) {
        return save_proofs_failed(report, &err);
    }

    let mut gates = finish_lean_gates(
        (repo_root, &specs_root),
        packages,
        checked,
        &specs,
        proofs,
        oracle,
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
) -> Option<((SpecAxioms, LeanTools), Option<Preparation>)> {
    if let Err(err) = toolchain::refuse_tracked_builds(check.packages, check.lakefile) {
        report.forbidden_scan = GateStatus::Failed;
        report.failure_excerpt = Some(format!("Forbidden Lean construct scan failed:\n{err}"));
        report.failure = Some(Failure::at(Stage::ForbiddenScan, Code::TrackedBuild)(err));
        return None;
    }
    let saved = if opts.until == Until::Build {
        Ok(None)
    } else {
        cache.find(check, opts, (path_env, elan_home), oracle)
    };
    match saved {
        Ok(Some(hit)) => {
            report.lake_build = GateStatus::Passed;
            report.kernel_check = GateStatus::Passed;
            report.axiom_audit = GateStatus::Passed;
            return Some(((hit.axioms, hit.tools), None));
        }
        Ok(None) => {}
        Err(err) => return save_proofs_failed(report, &err),
    }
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
    let built = build_modules(check, binary, path_env, elan_home);
    if let Err(err) = built {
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
) -> Vec<&'static native::Program> {
    if opts.until == Until::Build {
        return Vec::new();
    }
    let mut needed = vec![&native::MEANING, &native::AUDIT];
    if !opts.proof_only && !check.features.is_empty() {
        needed.push(&native::CONSTANTS);
    }
    if !opts.proof_only && !plan.suites.is_empty() && plan.strength.enabled != Some(false) {
        needed.push(&native::STRENGTH);
    }
    needed
}

/// Refuses compiled files that a build must not load. Each command that starts a build of the project
/// calls this first, because the build itself loads modules and runs their initializers. Returns the
/// number of outputs that Lake has to build again.
fn prepare_build(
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

/// The `Specs` directory the entrypoint preflight reads. A Lake configuration or `srcDir` error is
/// reported after discovery, so the preflight then reads the default `formal/Specs`.
fn preflight_specs_dir(formal_dir: &Path, lakefile: Option<&toml::Table>) -> PathBuf {
    lakefile
        .and_then(|lakefile| specs_source_dir(formal_dir, lakefile).ok())
        .unwrap_or_else(|| formal_dir.join("Specs"))
}

/// Why compiled features cannot pass in this layout: `bluffproof compile` writes them to
/// `formal/Main.lean` and `formal/Specs` with its own `lakefile.toml`, so a `srcDir` that moves
/// the oracle or `Specs` leaves the generated files where Lake does not build them.
fn relocated_feature_layout(
    repo_root: &Path,
    lakefile: &toml::Table,
    oracle: &Result<OracleTarget, String>,
) -> Option<String> {
    let has_features = fs::read_dir(repo_root.join("specs"))
        .into_iter()
        .flatten()
        .flatten()
        .any(|entry| gherkin::feature_stem(&entry.path()).is_some())
        || matches!(gherkin::openspec::configured(repo_root), Ok(Some(_)));
    if !has_features {
        return None;
    }
    let formal_dir = repo_root.join("formal");
    let entry = oracle.as_ref().ok().map(|target| target.entry.clone());
    let specs = specs_source_dir(&formal_dir, lakefile).ok();
    let relocated = entry
        .as_deref()
        .is_some_and(|e| e != Path::new("formal/Main.lean"))
        || specs
            .as_deref()
            .is_some_and(|s| s != formal_dir.join("Specs"));
    relocated.then(|| {
        "Compiled features need the generated layout: `bluffproof compile` writes formal/Main.lean and formal/Specs, but this Lake configuration sets `srcDir` so Lake builds the oracle or Specs from another directory. Relocated sources are supported only for hand-written specs.".to_owned()
    })
}

fn scan_dependency(package: &lake_policy::LakePackage) -> Result<(), String> {
    // A dependency has no oracle entry, so no file gets its `partial` exemption.
    scan_forbidden_tokens_with_main(&package.dir, Path::new(""))
}

struct LeanCheck<'a> {
    repo_root: &'a Path,
    packages: &'a [lake_policy::LakePackage],
    specs: &'a [DiscoveredSpec],
    blocks: &'a BTreeMap<String, gherkin::compiler::GeneratedBlocks>,
    /// The selected features.
    features: &'a [FeatureSpec],
    /// The compiled features by the name of their file in `Specs`, in lowercase.
    feature_modules: &'a BTreeSet<String>,
    entry: Option<&'a str>,
    /// The file of the oracle entry.
    entry_path: &'a Path,
    lakefile: &'a toml::Table,
    /// Whether `--spec` limits the run.
    filtered: bool,
    programs: Arc<Programs>,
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
) -> Option<(SpecAxioms, LeanTools)> {
    let audit_failed = |report: &mut VerifyReport, message: String| {
        report.axiom_audit = GateStatus::Failed;
        report.failure_excerpt = Some(message);
    };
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
    let (tools, records) = match audited {
        Ok(audited) => audited,
        Err(err) => {
            audit_failed(
                report,
                format!("Lean axiom audit invocation failed:\n{err}"),
            );
            return None;
        }
    };
    let audited = verify_audit(check.blocks, check.specs, &records);
    let needs_meaning = audited.is_ok()
        || audited
            .as_ref()
            .is_err_and(|err| err.starts_with("VACUOUS_THM:"));
    let (kernel, meaning) = thread::scope(|scope| {
        let meaning =
            needs_meaning.then(|| scope.spawn(|| check_meaning(&tools, check, sources, &records)));
        let kernel = cache.check_kernel(&records.modules, check.filtered, &tools);
        let meaning = meaning.map(|handle| {
            handle
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
        });
        (kernel, meaning)
    });
    if let Err(err) = kernel {
        report.kernel_check = GateStatus::Failed;
        report.failure_excerpt = Some(format!("leanchecker failed:\n{err}"));
        return None;
    }
    report.kernel_check = GateStatus::Passed;

    let result = match (audited, meaning) {
        (Ok(map), Some(meaning)) => meaning.map(|()| map),
        (Err(err), Some(meaning)) => Err(with_other_errors(err, meaning)),
        (result, None) => result,
    };
    match result {
        Ok(map) => {
            report.axiom_audit = GateStatus::Passed;
            let axioms = |module: &str| module_axioms(&map, module).into_iter().collect();
            let specs = check.specs.iter();
            let specs = specs.map(|spec| (spec.module_name.clone(), axioms(&spec.module_name)));
            Some((specs.collect(), tools))
        }
        Err(err) => {
            audit_failed(report, format!("Axiom audit failed:\n{err}"));
            None
        }
    }
}

/// The error about a statement that is empty by its form, with what the meaning check finds, so that
/// one run reports all empty theorems.
fn with_other_errors(err: String, meaning: Result<(), String>) -> String {
    match meaning {
        Ok(()) => err,
        Err(others) if others.contains(&err) => others,
        Err(others) => format!("{err}\n{others}"),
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

/// The Lake executable that answers oracle requests: its target name, the module file Lake
/// compiles for it (relative to the project root) and the artifact Lake writes for it.
pub(crate) struct OracleTarget {
    name: String,
    /// The root module as Lean prints it.
    module: String,
    entry: PathBuf,
    binary: PathBuf,
}

/// Names of the oracle executable, current first, then the pre-rename target.
const ORACLE_TARGETS: [&str; 2] = ["bluffproof-oracle", "spec-oracle"];

fn config_text(
    table: &toml::Value,
    key: &str,
    default: &str,
    owner: &str,
) -> Result<String, String> {
    match table.get(key) {
        None => Ok(default.to_owned()),
        Some(toml::Value::String(text)) => Ok(text.clone()),
        Some(_) => Err(format!(
            "cannot resolve `{key}` of {owner}: it is not a string"
        )),
    }
}

/// The components of a Lake target or module name, decoding `«...»` escapes the way Lake reads
/// names from its configuration. `lake translate-config` writes `«bluffproof-oracle»` for a
/// name that is not a plain identifier. `None` when a component is empty or an escape is open.
pub(crate) fn lake_name(raw: &str) -> Option<Vec<String>> {
    let mut parts = Vec::new();
    let mut rest = raw;
    loop {
        let (part, after) = if let Some(quoted) = rest.strip_prefix('«') {
            let end = quoted.find('»')?;
            (&quoted[..end], &quoted[end + '»'.len_utf8()..])
        } else {
            let end = rest.find('.').unwrap_or(rest.len());
            (&rest[..end], &rest[end..])
        };
        if part.is_empty() {
            return None;
        }
        parts.push(part.to_owned());
        if after.is_empty() {
            return Some(parts);
        }
        rest = after.strip_prefix('.')?;
    }
}

fn lake_name_is(raw: Option<&str>, wanted: &[&str]) -> bool {
    raw.and_then(lake_name)
        .is_some_and(|parts| parts.iter().map(String::as_str).eq(wanted.iter().copied()))
}

fn push_relative(path: &mut PathBuf, part: &str, owner: &str) -> Result<(), String> {
    for component in Path::new(part).components() {
        match component {
            std::path::Component::Normal(name) => path.push(name),
            std::path::Component::CurDir => {}
            _ => {
                return Err(format!(
                    "cannot resolve {owner}: `{part}` leaves the Lake package directory"
                ));
            }
        }
    }
    Ok(())
}

/// Resolves the oracle executable from the effective Lake configuration the way Lake 4 does:
/// `root` defaults to the target name, `srcDir` of the target is inside the package `srcDir`,
/// and the artifact is `<buildDir>/<binDir>/<exeName>`. Any part it cannot resolve is an error,
/// because parity must not credit replies to a module it did not read.
fn resolve_oracle_target(
    formal_dir: &Path,
    lakefile: &toml::Table,
) -> Result<OracleTarget, String> {
    let exe = declared_oracle(lakefile).ok_or(
        "the Lake configuration declares no `bluffproof-oracle` or `spec-oracle` executable",
    )?;
    let package = toml::Value::Table(lakefile.clone());
    let raw_name = config_text(exe, "name", "", "the oracle executable")?;
    let name = lake_name(&raw_name)
        .ok_or_else(|| format!("cannot resolve the oracle executable name `{raw_name}`"))?
        .join(".");
    let owner = format!("the `{name}` executable");
    let (module, entry) = oracle_entry(formal_dir, &package, exe, &raw_name, &owner)?;
    let mut bin_dir = formal_dir.to_path_buf();
    for (key, default) in [("buildDir", ".lake/build"), ("binDir", "bin")] {
        let dir = config_text(&package, key, default, "the package")?;
        push_relative(&mut bin_dir, &dir, &owner)?;
    }
    let binary = executable_path(exe, &bin_dir, &owner)?;
    refuse_shared_executable(lakefile, exe, &bin_dir, &binary, &name)?;
    let mut binary = binary.into_os_string();
    binary.push(env::consts::EXE_SUFFIX);
    Ok(OracleTarget {
        name,
        module,
        entry,
        binary: PathBuf::from(binary),
    })
}

/// The executable with the current name, or else the one with the name before the rename.
fn declared_oracle(lakefile: &toml::Table) -> Option<&toml::Value> {
    ORACLE_TARGETS.iter().find_map(|wanted| {
        lake_targets(lakefile, "lean_exe")
            .find(|exe| lake_name_is(exe.get("name").and_then(toml::Value::as_str), &[wanted]))
    })
}

/// The root module of the oracle as Lean prints it, and its file relative to the project root.
fn oracle_entry(
    formal_dir: &Path,
    package: &toml::Value,
    exe: &toml::Value,
    raw_name: &str,
    owner: &str,
) -> Result<(String, PathBuf), String> {
    let root = config_text(exe, "root", raw_name, owner)?;
    let base = source_dir(Path::new("formal"), package, owner)?;
    let mut entry = source_dir(&base, exe, owner)?;
    let in_a_file_name = |part: &String| part != "." && part != ".." && !part.contains(['/', '\\']);
    let parts = lake_name(&root)
        .filter(|parts| parts.iter().all(in_a_file_name))
        .ok_or_else(|| format!("cannot resolve the root module `{root}` of {owner}"))?;
    entry.extend(&parts);
    entry.as_mut_os_string().push(".lean");
    let on_disk = formal_dir.join(entry.strip_prefix("formal").unwrap_or(&entry));
    if !on_disk.is_file() {
        return Err(format!(
            "the root module `{root}` of {owner} has no source file at {}",
            entry.display()
        ));
    }
    let segments: Vec<String> = parts
        .iter()
        .map(|part| canonical_lean_ident_segment(part))
        .collect();
    Ok((segments.join("."), entry))
}

/// Where Lake writes an executable, without the suffix of the platform. The file is named by
/// `exeName`, or else by the parts of the target name with `-` between them.
fn executable_path(exe: &toml::Value, bin_dir: &Path, owner: &str) -> Result<PathBuf, String> {
    let raw = config_text(exe, "name", "", owner)?;
    let default = lake_name(&raw).map_or_else(|| raw.clone(), |parts| parts.join("-"));
    let file = config_text(exe, "exeName", &default, owner)?;
    let mut path = bin_dir.to_path_buf();
    push_relative(&mut path, &file, owner)?;
    Ok(path)
}

/// Lake writes two executables with one `exeName` to the same path, so the artifact could be the
/// other target. The paths are compared, because `./x` and `x` name the same file. Names that
/// differ only in case name the same file on a case-insensitive file system, the default on macOS
/// and Windows, so they collide on every host.
fn refuse_shared_executable(
    lakefile: &toml::Table,
    oracle: &toml::Value,
    bin_dir: &Path,
    binary: &Path,
    name: &str,
) -> Result<(), String> {
    let folded = |path: &Path| path.to_string_lossy().to_lowercase();
    for other in lake_targets(lakefile, "lean_exe").filter(|exe| !std::ptr::eq(*exe, oracle)) {
        let path = executable_path(other, bin_dir, "a Lake executable `exeName`")?;
        if folded(&path) == folded(binary) {
            let other = config_text(other, "name", "", "a Lake executable")?;
            let other = lake_name(&other).map_or(other, |parts| parts.join("."));
            let shared = binary.strip_prefix(bin_dir).unwrap_or(binary).display();
            return Err(format!(
                "the `{name}` and `{other}` executables share the executable name `{shared}`, so parity cannot tell which one Lake wrote to `{shared}`. Give each a distinct `exeName`."
            ));
        }
    }
    Ok(())
}

/// The `Specs` directory Lake builds: inside the package `srcDir` and the `srcDir` of the library
/// whose name, roots or globs select `Specs`. Libraries that disagree are an error, because the
/// proofs audited must be the ones Lake compiles.
fn specs_source_dir(formal_dir: &Path, lakefile: &toml::Table) -> Result<PathBuf, String> {
    let package = toml::Value::Table(lakefile.clone());
    let base = source_dir(formal_dir, &package, "the package")?;
    let mut dirs = BTreeSet::new();
    for lib in lake_targets(lakefile, "lean_lib") {
        let raw_name = lib.get("name").and_then(toml::Value::as_str);
        let name = raw_name.unwrap_or_default();
        let patterns: Vec<Vec<String>> = ["roots", "globs"]
            .into_iter()
            .filter_map(|key| lib.get(key).and_then(toml::Value::as_array))
            .flatten()
            .filter_map(toml::Value::as_str)
            .filter_map(lake_name)
            .collect();
        // `Specs.<X>` roots and `Specs.*` globs live in `<srcDir>/Specs`. A library rooted at the
        // aggregate `Specs` module only counts when that directory exists next to it.
        let names_children = patterns
            .iter()
            .any(|pat| pat.len() > 1 && pat[0] == "Specs");
        let names_aggregate = if lib.get("roots").is_some() || lib.get("globs").is_some() {
            patterns.iter().any(|pat| pat.as_slice() == ["Specs"])
        } else {
            lake_name_is(raw_name, &["Specs"])
        };
        if names_children || names_aggregate {
            let owner = format!("the `{name}` library");
            let specs = source_dir(&base, lib, &owner)?.join("Specs");
            if names_children || specs.is_dir() {
                dirs.insert(specs);
            }
        }
    }
    let mut dirs = dirs.into_iter();
    match (dirs.next(), dirs.next()) {
        (None, _) => Ok(base.join("Specs")),
        (Some(dir), None) => Ok(dir),
        (Some(first), Some(second)) => Err(format!(
            "`Specs` is split across several Lake libraries with different source directories ({} and {}). Parity supports one `Specs` source directory.",
            first.display(),
            second.display()
        )),
    }
}

/// The oracle binary parity runs: an explicit `BLUFFPROOF_ORACLE_BIN` or `LEAN_ORACLE_BIN`, or
/// the artifact of the oracle target this run just built.
fn parity_oracle_binary(
    oracle: &Result<OracleTarget, String>,
    bluffproof_bin: Option<&OsStr>,
    legacy_bin: Option<&OsStr>,
) -> Result<ParityOracle, String> {
    if let Some(found) = oracle_env_override(bluffproof_bin, legacy_bin) {
        return found;
    }
    let target = oracle.as_ref().map_err(Clone::clone)?;
    if !target.binary.is_file() {
        return Err(format!(
            "`lake build {}` succeeded but its artifact {} does not exist",
            target.name,
            target.binary.display()
        ));
    }
    Ok(ParityOracle {
        path: target.binary.clone(),
        override_var: None,
    })
}

fn finish_lean_gates(
    (repo_root, specs_root): (&Path, &Path),
    packages: Vec<lake_policy::LakePackage>,
    checked: gherkin::compiler::CheckedFeatures,
    specs: &[DiscoveredSpec],
    (mut axioms, tools): (SpecAxioms, LeanTools),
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

fn verify_bdd_scenarios(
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
            let alias = strip_numeric_prefix(slug);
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
fn oracle_request(route: &str, input_json: &str) -> String {
    format!("{{\"spec\":{},\"input\":{input_json}}}", json!(route)).replace('\u{FFFD}', "\\ufffd")
}

/// Asks one oracle process every request and returns one reply per request, in order. The
/// process gets `base` plus a little per request before it is killed.
fn query_oracle(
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
    let run = || -> std::io::Result<Result<(), String>> {
        let input_path = temp.join("stdin");
        let mut input = requests.join("\n");
        input.push('\n');
        fs::write(&input_path, input)?;
        let mut child = Command::new(binary)
            .current_dir(cwd)
            .env_remove("__BLUFFPROOF_REAL_ORACLE")
            .env_remove("__BLUFFPROOF_ORACLE_REPLIES")
            .stdin(fs::File::open(input_path)?)
            .stdout(fs::File::create(&output_path)?)
            .stderr(fs::File::create(&stderr_path)?)
            .spawn()?;
        let deadline = Instant::now() + timeout;
        let mut poll = Duration::from_micros(200);
        loop {
            match child.try_wait() {
                Ok(Some(status)) if status.success() => return Ok(Ok(())),
                Ok(Some(status)) => {
                    let stderr = fs::read(&stderr_path).unwrap_or_default();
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
    };
    let outcome = run().map_err(|err| err.to_string())?;
    let output = fs::read(&output_path).map_err(|err| err.to_string())?;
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
fn shown(text: &str) -> String {
    const MAX_CHARS: usize = 400;
    match text.char_indices().nth(MAX_CHARS) {
        Some((end, _)) => format!("{}... ({} bytes)", &text[..end], text.len()),
        None => text.to_owned(),
    }
}

fn push_unique_target(targets: &mut Vec<String>, target: &str) {
    if !targets.iter().any(|existing| existing == target) {
        targets.push(target.to_owned());
    }
}

/// Two targets that find one module in different files make Lake pick one of them, which need not
/// be the file the source checks read.
fn one_source_per_module(package_dir: &Path, lakefile: &toml::Table) -> Result<(), String> {
    let mut sources: BTreeMap<Vec<String>, PathBuf> = BTreeMap::new();
    for TargetModules { dir, modules, .. } in target_modules(package_dir, lakefile)? {
        for module in modules.under(&dir)? {
            let shown = module.join(".");
            if let Some(other) = sources.insert(module, dir.clone())
                && other != dir
            {
                return Err(format!(
                    "module `{shown}` has a source file in both {} and {}. Rename one.",
                    other.display(),
                    dir.display()
                ));
            }
        }
    }
    Ok(())
}

/// The modules of each target of a package, and where their sources are.
fn target_modules(
    package_dir: &Path,
    lakefile: &toml::Table,
) -> Result<Vec<TargetModules>, String> {
    let package = toml::Value::Table(lakefile.clone());
    let base = source_dir(package_dir, &package, "the package")?;
    let modules = |(kind, target)| {
        let raw = config_text(target, "name", "", "a Lake target")?;
        let owner = format!("the `{raw}` target");
        let dir = source_dir(&base, target, &owner)?;
        let modules = if kind == "lean_lib" {
            LibraryModules::of(target, &raw)
        } else {
            LibraryModules::of_executable(&config_text(target, "root", &raw, &owner)?)
        };
        let modules = modules.ok_or_else(|| format!("cannot resolve the modules of {owner}"))?;
        Ok(TargetModules {
            library: kind == "lean_lib",
            dir,
            modules,
        })
    };
    all_lake_targets(lakefile).map(modules).collect()
}

/// Every target the run builds: the package defaults and each declared library and executable,
/// so a broken non-default target or a stale oracle artifact cannot pass.
fn lake_build_targets(lakefile: &toml::Table) -> Vec<String> {
    let mut targets = vec![String::from("@")];
    for (_, target) in all_lake_targets(lakefile) {
        if let Some(name) = target.get("name").and_then(toml::Value::as_str) {
            push_unique_target(&mut targets, &lake_target_arg(name));
        }
    }
    targets
}

/// A target name as `lake build` must receive it. On the command line `+Name` selects the module
/// `Name`, `@` a package and `/` or `:` split a target spec, so such a component is passed as a
/// `«...»` escape, which Lake resolves to the declared target.
fn lake_target_arg(raw: &str) -> String {
    let Some(parts) = lake_name(raw) else {
        return raw.to_owned();
    };
    parts
        .iter()
        .map(|part| {
            let plain = !part.starts_with(['+', '@'])
                && part
                    .chars()
                    .all(|ch| ch.is_alphanumeric() || matches!(ch, '_' | '-' | '\'' | '!' | '?'));
            if plain {
                part.clone()
            } else {
                format!("«{part}»")
            }
        })
        .collect::<Vec<_>>()
        .join(".")
}

fn normalize_env_path(raw: &OsStr) -> Option<PathBuf> {
    if raw.is_empty() {
        return None;
    }
    if let Some(text) = raw.to_str() {
        let trimmed = text.trim();
        if trimmed.is_empty() {
            return None;
        }
        return Some(PathBuf::from(trimmed));
    }
    Some(PathBuf::from(raw))
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use super::*;

    #[test]
    fn only_a_locked_cargo_test_of_a_package_without_a_lock_file_is_refused_early() {
        let dir = tempfile::tempdir().expect("package");
        let check = |argv: &[&str]| check_cargo_lock(&Suite::new("Rust", dir.path(), argv));
        let locked = ["cargo", "test", "--locked"];
        assert_eq!(check(&locked), Ok(()), "no Cargo.toml");
        fs::write(dir.path().join("Cargo.toml"), "[package]\n").expect("manifest");
        assert!(check(&locked).is_err());
        assert!(check(&["cargo", "test", "--frozen"]).is_err());
        for argv in [
            &["cargo", "test"][..],
            &["cargo", "test", "--", "--locked"],
            &[
                "cargo",
                "test",
                "--locked",
                "--manifest-path",
                "a/Cargo.toml",
            ],
            &["cargo", "nextest", "run", "--locked"],
            &["pytest", "--locked"],
        ] {
            assert_eq!(check(argv), Ok(()), "{argv:?}");
        }
        fs::write(dir.path().join("Cargo.lock"), "").expect("lock file");
        assert_eq!(check(&locked), Ok(()));
    }

    #[test]
    fn a_lock_file_that_cargo_finds_elsewhere_is_not_missed() {
        let dir = tempfile::tempdir().expect("projects");
        let write = |path: &str, text: &str| {
            let path = dir.path().join(path);
            fs::create_dir_all(path.parent().expect("parent")).expect("directory");
            fs::write(path, text).expect("file");
        };
        let check = |cwd: &str| {
            let cwd = dir.path().join(cwd);
            check_cargo_lock(&Suite::new("Rust", &cwd, &["cargo", "test", "--locked"]))
        };
        write(
            "root/Cargo.toml",
            "[workspace]\nmembers = [\"../app\", \"member\"]\n",
        );
        write("root/Cargo.lock", "");
        write("app/Cargo.toml", "[package]\nworkspace = \"../root\"\n");
        write("root/member/Cargo.toml", "[package]\n");
        std::os::unix::fs::symlink(dir.path().join("root/member"), dir.path().join("link"))
            .expect("link");
        for cwd in ["app", "root/member", "link"] {
            assert_eq!(check(cwd), Ok(()), "{cwd}");
        }
        fs::remove_file(dir.path().join("root/Cargo.lock")).expect("remove lock");
        for cwd in ["app", "root/member", "link"] {
            assert!(check(cwd).is_err(), "{cwd}");
        }
        // Where it cannot tell, cargo decides.
        write(
            "app/.cargo/config.toml",
            "[resolver]\nlockfile-path = \"x/Cargo.lock\"\n",
        );
        assert_eq!(check("app"), Ok(()));
        write("app/.cargo/config.toml", "[build]\njobs = 1\n");
        assert!(check("app").is_err());
        write("root/Cargo.toml", "not toml [");
        assert_eq!(check("root/member"), Ok(()));
        write("app/Cargo.toml", "[package]\nworkspace = \"../gone\"\n");
        assert_eq!(check("app"), Ok(()));
    }

    #[test]
    fn a_check_module_out_of_step_is_not_blamed_on_a_feature() {
        let code = |err: &str| discovery_failure(err).map(|failure| failure.code);
        assert_eq!(
            code("A.lean: missing `#print axioms Specs.A.b`. Add that line."),
            Some(Code::StaleEdit)
        );
        assert_eq!(
            code("A.lean: missing `#print axioms Specs.A.b`. Run `bluffproof compile`."),
            Some(Code::OutOfSync)
        );
        assert_eq!(
            code("A.lean: missing paired check module"),
            Some(Code::StaleEdit)
        );
        assert_eq!(code("no matching spec modules discovered"), None);
    }

    pub(super) fn temp_test_dir(suffix: &str) -> PathBuf {
        let dir = env::temp_dir().join(format!(
            "bluffproof-verify-test-{}-{suffix}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("formal/.lake/build/bin")).expect("create test bin dir");
        dir
    }

    #[test]
    fn detect_suites_needs_a_feature_for_go_and_detects_the_other_manifests() {
        let root = tempfile::tempdir().expect("create test repo");
        fs::write(root.path().join("go.mod"), "module example.test/parity\n")
            .expect("write go.mod");
        assert!(detect_suites(root.path()).is_empty());

        for manifest in ["Cargo.toml", "package.json", "pyproject.toml"] {
            fs::write(root.path().join(manifest), "").expect("write test manifest");
        }
        let suites = detect_suites(root.path());
        let names: Vec<_> = suites.iter().map(|suite| suite.name.as_str()).collect();
        assert_eq!(names, ["Rust", "TypeScript", "Python"]);

        fs::create_dir(root.path().join("specs")).expect("create specs");
        fs::write(root.path().join("specs/limit.feature.md"), "").expect("write feature");
        let suites = detect_suites(root.path());
        assert_eq!(suites.last().expect("a suite").name, "Go");
    }

    #[test]
    fn init_language_accepts_go_and_names_the_choices() {
        assert_eq!("go".parse(), Ok(InitLanguage::Go));
        let error = "java".parse::<InitLanguage>().unwrap_err();
        assert!(
            error.contains("expected rust, ts, python, or go"),
            "{error}"
        );
    }

    #[test]
    fn configured_suites_replace_detection_and_resolve_from_config_directory() {
        let root = tempfile::tempdir().unwrap();
        let configs = root.path().join("configs");
        let work = configs.join("case with spaces");
        fs::create_dir_all(&work).unwrap();
        fs::write(root.path().join("Cargo.toml"), "").unwrap();
        fs::write(root.path().join(".bluffproof.toml"), "[suites]\n").unwrap();
        let defaults = SuitePlan::resolve(root.path(), &SuiteOptions::default(), false).unwrap();
        assert!(defaults.suites.is_empty());
        let config_path = configs.join("ci.toml");
        fs::write(
            &config_path,
            r#"
require_suites = true

[suites.selected]
command = ["./check"]
cwd = "case with spaces"
spec = "01-token-bucket"
env = { FIXTURE = "edge", BLUFFPROOF_SPEC = "from-env" }

[suites.unselected]
command = ["broken"]
"#,
        )
        .unwrap();
        let mut options = SuiteOptions {
            config_path: Some(config_path),
            names: vec!["selected".into(), "selected".into()],
            require_suites: false,
        };
        let plan = SuitePlan::resolve(root.path(), &options, false).unwrap();
        assert!(plan.require_suites);
        assert_eq!(plan.suites.len(), 1);
        let suite = &plan.suites[0];
        assert_eq!(suite.cwd, work);
        assert_eq!(suite.program(), work.join("check"));
        assert_eq!(suite.spec.as_deref(), Some("01-token-bucket"));
        assert_eq!(suite.env["FIXTURE"], "edge");

        let proofs = SuitePlan::resolve(root.path(), &options, true).unwrap();
        assert!(!proofs.require_suites);
        assert!(proofs.suites.is_empty());

        options.names.push("unknown".into());
        assert!(
            matches!(SuitePlan::resolve(root.path(), &options, false), Err(err) if err.contains("unknown suite"))
        );
        options.config_path = None;
        assert!(
            matches!(SuitePlan::resolve(root.path(), &options, false), Err(err) if err.contains("--suite requires"))
        );
    }

    #[test]
    fn suite_name_selection_allows_partial_coverage_while_full_run_requires_all_features() {
        let first = gherkin::parse_feature(
            Some("01-a"),
            "Feature: A\nScenario: S\nGiven x is 1\nThen y is 1\n",
        )
        .expect("parse first feature");
        let second = gherkin::parse_feature(
            Some("02-b"),
            "Feature: B\nScenario: S\nGiven x is 2\nThen y is 2\n",
        )
        .expect("parse second feature");
        let features = [first, second];
        let aliases = BTreeMap::from([
            ("01-a", "01-a"),
            ("a", "01-a"),
            ("02-b", "02-b"),
            ("b", "02-b"),
        ]);
        let mut suite = Suite::new("a", Path::new("."), &["true"]);
        suite.spec = Some("01-a".into());
        let suites = [suite];

        let all_slugs = vec!["01-a".into(), "02-b".into()];
        let specs = ParityFeatures {
            selected: &features,
            inputs: ParityFeatures::slice(&[]).inputs,
            all_slugs: &all_slugs,
            filtered_by_spec: false,
            classic_scope: None,
        };
        let narrowed = plan_suite_requirements(&suites, specs, &aliases, true)
            .expect("narrowed --suite run skips uncovered features");
        assert_eq!(narrowed.len(), 1);
        assert_eq!(narrowed[0].1.targets.len(), 1);

        let full = plan_suite_requirements(&suites, specs, &aliases, false)
            .err()
            .expect("full run rejects uncovered feature");
        assert!(
            full.contains("no selected parity suite covers feature \"02-b\""),
            "{full}"
        );

        let selected_only_first = &features[..1];
        let mut second_suite = Suite::new("b", Path::new("."), &["true"]);
        second_suite.spec = Some("02-b".into());
        let disjoint = plan_suite_requirements(
            &[second_suite],
            ParityFeatures {
                selected: selected_only_first,
                inputs: ParityFeatures::slice(&[]).inputs,
                all_slugs: &all_slugs,
                filtered_by_spec: true,
                classic_scope: None,
            },
            &aliases,
            true,
        )
        .err()
        .expect("disjoint --spec and --suite rejects excluded feature");
        assert!(
            disjoint.contains("suite \"b\" targets feature \"02-b\", which is excluded by --spec"),
            "{disjoint}"
        );

        let mut classic_suite = Suite::new("classic", Path::new("."), &["true"]);
        classic_suite.spec = Some("legacy-classic".into());
        let spec_uncovered = plan_suite_requirements(
            &[classic_suite],
            ParityFeatures {
                selected: selected_only_first,
                inputs: ParityFeatures::slice(&[]).inputs,
                all_slugs: &all_slugs,
                filtered_by_spec: true,
                classic_scope: None,
            },
            &aliases,
            true,
        )
        .err()
        .expect("--spec plus unrelated --suite still requires covering selected feature");
        assert!(
            spec_uncovered.contains("no selected parity suite covers feature \"01-a\""),
            "{spec_uncovered}"
        );
    }

    #[test]
    fn oracle_resolution_prefers_bluffproof_names_and_keeps_legacy_fallbacks() {
        let root = temp_test_dir("oracle-precedence");
        let custom_new = root.join("custom-new-oracle");
        let custom_legacy = root.join("custom-legacy-oracle");
        let bin_new = root.join("formal/.lake/build/bin/bluffproof-oracle");

        fs::write(&custom_new, "new").expect("write custom_new");
        fs::write(&custom_legacy, "legacy").expect("write custom_legacy");
        fs::write(&bin_new, "bin-new").expect("write bin_new");

        let abs_new = std::path::absolute(&custom_new).expect("abs new");
        let abs_legacy = std::path::absolute(&custom_legacy).expect("abs legacy");
        let missing = root.join("missing");
        let built = Ok(OracleTarget {
            name: "bluffproof-oracle".into(),
            module: "Main".into(),
            entry: PathBuf::from("formal/Main.lean"),
            binary: bin_new.clone(),
        });
        let chosen = |new: Option<&OsStr>, legacy: Option<&OsStr>| {
            parity_oracle_binary(&built, new, legacy).map(|o| (o.path, o.override_var))
        };

        assert_eq!(
            chosen(
                Some(custom_new.as_os_str()),
                Some(custom_legacy.as_os_str())
            ),
            Ok((abs_new, Some("BLUFFPROOF_ORACLE_BIN")))
        );
        assert_eq!(
            chosen(Some(OsStr::new("")), Some(custom_legacy.as_os_str())),
            Ok((abs_legacy, Some("LEAN_ORACLE_BIN")))
        );
        assert_eq!(
            chosen(Some(missing.as_os_str()), Some(custom_legacy.as_os_str())),
            Err(format!(
                "BLUFFPROOF_ORACLE_BIN does not exist: {}",
                missing.display()
            ))
        );
        assert_eq!(chosen(None, None), Ok((bin_new.clone(), None)));

        fs::remove_file(&bin_new).expect("rm new bin");
        assert!(chosen(None, None).is_err());

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn a_manifest_in_a_subfolder_is_named_when_no_suite_starts() {
        let root = temp_test_dir("nested-manifest");
        let message = || {
            let mut report = VerifyReport::default();
            assert_eq!(empty_suite_parity(&root, true, &mut report), 1);
            report.failure_excerpt.expect("message")
        };
        for ignored in ["node_modules/a", "formal", ".cache/b"] {
            fs::create_dir_all(root.join(ignored)).expect("directory");
            fs::write(root.join(ignored).join("package.json"), "{}").expect("manifest");
        }
        assert!(!message().contains("[suites."), "{}", message());
        fs::create_dir_all(root.join("svc")).expect("directory");
        fs::write(root.join("svc/go.mod"), "module x\n").expect("manifest");
        let hint = message();
        assert!(hint.starts_with("no differential test suites were selected"));
        // The folder of the manifest would be the wrong `cwd`: no generated test is in it.
        assert!(
            hint.contains("found svc/go.mod") && hint.contains("go.md#other-layouts"),
            "{hint}"
        );
        assert!(!hint.contains("cwd"), "{hint}");
        fs::write(root.join("go.mod"), "module y\n").expect("manifest");
        assert!(!message().contains("[suites."), "{}", message());
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn commit_sha_and_run_url_precedence_preserve_legacy_aliases() {
        let lookup = |entries: &[(&str, &str)]| {
            let map: HashMap<String, String> = entries
                .iter()
                .map(|(k, v)| ((*k).to_owned(), (*v).trim().to_owned()))
                .filter(|(_, v)| !v.is_empty())
                .collect();
            move |key: &str| map.get(key).cloned()
        };

        let both = lookup(&[
            ("BLUFFPROOF_COMMIT_SHA", "1111111"),
            ("LEAN_SPEC_COMMIT_SHA", "2222222"),
            ("GITHUB_SHA", "3333333"),
        ]);
        assert_eq!(ci_commit_sha_with(&both).as_deref(), Some("1111111"));

        let legacy_only = lookup(&[
            ("LEAN_SPEC_COMMIT_SHA", "2222222"),
            ("GITHUB_SHA", "3333333"),
        ]);
        assert_eq!(ci_commit_sha_with(&legacy_only).as_deref(), Some("2222222"));

        let gh_only = lookup(&[("GITHUB_SHA", "3333333")]);
        assert_eq!(ci_commit_sha_with(&gh_only).as_deref(), Some("3333333"));

        let url_primary = lookup(&[
            ("BLUFFPROOF_RUN_URL", "https://example.invalid/new"),
            ("LEAN_SPEC_RUN_URL", "https://example.invalid/old"),
            ("GITHUB_SERVER_URL", "https://github.com"),
            ("GITHUB_REPOSITORY", "minikin/bluffproof"),
            ("GITHUB_RUN_ID", "42"),
        ]);
        assert_eq!(
            ci_run_url_with(&url_primary).as_deref(),
            Some("https://example.invalid/new")
        );

        let url_legacy = lookup(&[
            ("LEAN_SPEC_RUN_URL", "https://example.invalid/old"),
            ("GITHUB_SERVER_URL", "https://github.com"),
            ("GITHUB_REPOSITORY", "minikin/bluffproof"),
            ("GITHUB_RUN_ID", "42"),
        ]);
        assert_eq!(
            ci_run_url_with(&url_legacy).as_deref(),
            Some("https://example.invalid/old")
        );

        let url_gh = lookup(&[
            ("GITHUB_SERVER_URL", "https://github.com"),
            ("GITHUB_REPOSITORY", "minikin/bluffproof"),
            ("GITHUB_RUN_ID", "42"),
        ]);
        assert_eq!(
            ci_run_url_with(&url_gh).as_deref(),
            Some("https://github.com/minikin/bluffproof/actions/runs/42")
        );
    }

    #[cfg(unix)]
    #[test]
    fn toolchain_checks_pass_only_the_version_flag_to_the_tool() {
        let root = temp_test_dir("elan-run");
        let elan = root.join("elan");
        // Like elan 4.5.0, which runs the tool with every argument after its name.
        write_script(
            &elan,
            "#!/bin/sh\n[ \"$1 $2\" = 'run stable' ] && [ $# -eq 4 ] && [ \"$4\" = --version ]\n",
        );
        assert_eq!(
            toolchain::toolchain_commands_run(&elan, None, "stable"),
            Ok(())
        );
        fs::remove_dir_all(root).expect("remove test directory");
    }

    /// Another process writes the script. A child that another test starts would inherit a file open
    /// for writing here, and Linux does not run such a file.
    pub(super) fn write_script(path: &Path, body: &str) {
        let written = Command::new("sh")
            .args(["-c", "printf %s \"$2\" > \"$1\" && chmod 755 \"$1\"", "sh"])
            .arg(path)
            .arg(body)
            .status();
        assert!(written.expect("write test script").success());
    }

    #[test]
    fn optional_empty_suite_plan_passes_without_oracle_binary() {
        let root = temp_test_dir("empty-optional-plan");
        let plan = SuitePlan {
            config_path: None,
            suites: Vec::new(),
            require_suites: false,
            filtered_by_name: false,
            left_out: Vec::new(),
            max_parallel: 1,
            strength: StrengthConfig::default(),
        };
        let mut report = VerifyReport::default();
        let exit_code = run_parity(
            &root,
            Err("oracle not built".into()),
            &plan,
            ParityFeatures::slice(&[]),
            OsStr::new(""),
            None,
            &mut report,
        );
        assert_eq!(exit_code, 0);
        assert!(report.passed);
        assert_eq!(report.oracle_parity, GateStatus::Pending);
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn slug_normalization_keeps_digits_and_rejects_digit_leading_modules() {
        assert_eq!(strip_numeric_prefix("37-base-64"), "base-64");
        assert_eq!(to_pascal_case("base-64"), "Base64");
        assert_eq!(to_pascal_case("base-32"), "Base32");
        assert!(
            to_pascal_case(strip_numeric_prefix("37-2p-set"))
                .starts_with(|c: char| c.is_ascii_digit())
        );
    }

    #[test]
    fn oracle_wire_template_matches_the_workspace_and_every_example() {
        let workspace = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        if !workspace.join("formal/Specs/OracleWire.lean").is_file() {
            // Standalone cargo package builds omit the repository formal/ directory.
            return;
        }
        let mut projects = vec![workspace.clone()];
        for example in fs::read_dir(workspace.join("examples")).expect("examples") {
            projects.push(example.expect("example").path());
        }
        assert!(projects.contains(&workspace.join("examples/openspec-shipping")));
        for project in projects.iter().filter(|project| project.is_dir()) {
            let wire = project.join("formal/Specs/OracleWire.lean");
            let copy = fs::read_to_string(&wire)
                .unwrap_or_else(|err| panic!("reading {}: {err}", wire.display()));
            assert!(copy == ORACLE_WIRE_TEMPLATE, "{} is stale", wire.display());
        }
    }

    #[test]
    fn run_init_bootstraps_fresh_repo_and_preserves_existing_entrypoints() {
        let root = env::temp_dir().join(format!("bluffproof-init-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root).expect("create init test root");

        assert_eq!(run_init(&root, "01-semver-caret", InitLanguage::Rust), 0);
        for rel in [
            "formal/lean-toolchain",
            "formal/lakefile.toml",
            "formal/lake-manifest.json",
            "formal/Specs/OracleWire.lean",
            "formal/Specs.lean",
            "formal/Main.lean",
            "specs/01-semver-caret.md",
            "formal/Specs/SemverCaret.lean",
            "formal/Specs/SemverCaretCheck.lean",
        ] {
            assert!(root.join(rel).is_file(), "missing bootstrapped file {rel}");
        }
        let main_src = fs::read_to_string(root.join("formal/Main.lean")).expect("read Main.lean");
        assert!(
            main_src.contains("| \"semver-caret\" | \"01-semver-caret\" => Specs.SemverCaret.evalWireJson inputJson"),
            "unexpected Main.lean content:\n{main_src}"
        );

        let specs_marker = "-- keep existing Specs.lean\n";
        let main_marker = "-- keep existing Main.lean\n";
        fs::write(root.join("formal/Specs.lean"), specs_marker).expect("overwrite Specs.lean");
        fs::write(root.join("formal/Main.lean"), main_marker).expect("overwrite Main.lean");

        assert_eq!(run_init(&root, "02-other-spec", InitLanguage::Python), 0);
        assert_eq!(
            fs::read_to_string(root.join("formal/Specs.lean")).expect("read Specs.lean"),
            specs_marker
        );
        assert_eq!(
            fs::read_to_string(root.join("formal/Main.lean")).expect("read Main.lean"),
            main_marker
        );
        assert!(root.join("specs/02-other-spec.md").is_file());
        assert!(root.join("formal/Specs/OtherSpec.lean").is_file());
        assert!(root.join("formal/Specs/OtherSpecCheck.lean").is_file());

        let unprefixed_root =
            env::temp_dir().join(format!("bluffproof-init-unprefixed-{}", std::process::id()));
        let _ = fs::remove_dir_all(&unprefixed_root);
        fs::create_dir_all(&unprefixed_root).expect("create unprefixed root");
        assert_eq!(
            run_init(&unprefixed_root, "semver-caret", InitLanguage::TypeScript),
            0
        );
        let unprefixed_main = fs::read_to_string(unprefixed_root.join("formal/Main.lean"))
            .expect("read unprefixed Main.lean");
        assert!(
            unprefixed_main
                .contains("| \"semver-caret\" => Specs.SemverCaret.evalWireJson inputJson"),
            "unexpected unprefixed Main.lean content:\n{unprefixed_main}"
        );

        let _ = fs::remove_dir_all(&root);
        let _ = fs::remove_dir_all(&unprefixed_root);
    }

    #[test]
    fn a_lakefile_lean_alone_marks_the_project_root() {
        let project = tempfile::tempdir().expect("project");
        let root = project.path().join("demo");
        let nested = root.join("formal/Specs");
        fs::create_dir_all(&nested).expect("create nested directory");
        fs::write(root.join("formal/lakefile.lean"), "import Lake\n").expect("write lakefile");
        assert_eq!(find_repo_root(&nested), root);
        assert_eq!(find_init_root(&root), root);
    }

    #[test]
    fn find_init_root_stops_at_subproject_manifest_or_walks_up_from_src() {
        let root = env::temp_dir().join(format!("bluffproof-init-root-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let sub = root.join("examples/rust-semver");
        let root_src = root.join("src");
        fs::create_dir_all(&sub).expect("create sub");
        fs::create_dir_all(&root_src).expect("create root_src");
        fs::create_dir_all(root.join(".git")).expect("create .git");
        fs::create_dir_all(root.join("formal")).expect("create formal");
        fs::write(root.join("formal/lakefile.toml"), LAKEFILE_TEMPLATE).expect("write lakefile");
        fs::write(sub.join("Cargo.toml"), "[package]\nname = \"ex\"\n").expect("write sub Cargo");

        assert_eq!(find_init_root(&sub), sub);
        assert_eq!(find_init_root(&root_src), root);

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn a_manifest_that_keeps_a_parity_test_from_running_is_refused() {
        let project = tempfile::tempdir().expect("project");
        let root = project.path();
        let source =
            "# Feature: A\n\n## Rule: r\n\n### Scenario: s\n\n- Given a is 1\n- Then b is 1\n";
        let feature = {
            let path = Path::new("01-a.feature.md");
            let (stem, dialect) = gherkin::dialect_and_stem(path);
            gherkin::parse_feature_with_dialect(stem, source, dialect).expect("feature")
        };
        let features = [feature];
        fs::create_dir(root.join("tests")).expect("tests");
        fs::write(root.join("tests/01_a_oracle.rs"), "").expect("test");
        let entry = "[[test]]\nname = \"01_a_oracle\"\n";
        for (settings, targets, refused) in [
            ("", String::new(), false),
            ("autotests = false", String::new(), true),
            ("autotests = false", entry.to_owned(), false),
            ("", format!("{entry}path = \"tests/fake.rs\"\n"), true),
            (
                "",
                format!("{entry}path = \"./tests/01_a_oracle.rs\"\n"),
                false,
            ),
            ("", format!("{entry}test = false\n"), true),
            (
                "autotests = false",
                "[[test]]\nname = \"all\"\npath = \"tests/01_a_oracle.rs\"\n".to_owned(),
                false,
            ),
        ] {
            let manifest = format!("[package]\nname = \"x\"\n{settings}\n{targets}");
            fs::write(root.join("Cargo.toml"), &manifest).expect("manifest");
            let checked = check_cargo_targets(root, &features);
            assert_eq!(checked.is_err(), refused, "{manifest}: {checked:?}");
        }
        fs::write(root.join("Cargo.toml"), "[workspace]\n").expect("manifest");
        assert_eq!(check_cargo_targets(root, &features), Ok(()));
    }

    #[test]
    fn resolve_elan_dirs_prefers_local_then_env_then_git_ancestor() {
        let root = env::temp_dir().join(format!("bluffproof-elan-dirs-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);

        let outer_elan = root.join("outer/.elan");
        let repo = root.join("outer/repo");
        let repo_elan = repo.join(".elan");
        let ex1 = repo.join("examples/ex1");
        let env_elan = root.join("env-elan");
        let fake_home = root.join("fake-home");
        let isolated = root.join("outer/repo_no_elan");
        let isolated_sub = isolated.join("nested");

        for dir in [
            outer_elan.join("bin"),
            repo.join(".git"),
            repo_elan.join("bin"),
            ex1.clone(),
            env_elan.join("bin"),
            fake_home.join(".elan/bin"),
            isolated.join(".git"),
            isolated_sub.clone(),
        ] {
            fs::create_dir_all(&dir).expect("create test dir");
        }

        assert_eq!(
            resolve_elan_dirs(
                &ex1,
                Some(env_elan.as_os_str()),
                Some(fake_home.as_os_str()),
            ),
            (Some(env_elan.join("bin")), Some(env_elan.clone()))
        );

        let ex1_elan = ex1.join(".elan");
        fs::create_dir_all(ex1_elan.join("bin")).expect("create ex1 .elan");
        assert_eq!(
            resolve_elan_dirs(
                &ex1,
                Some(env_elan.as_os_str()),
                Some(fake_home.as_os_str()),
            ),
            (Some(ex1_elan.join("bin")), Some(ex1_elan))
        );

        let ex2 = repo.join("examples/ex2");
        fs::create_dir_all(&ex2).expect("create ex2");
        assert_eq!(
            resolve_elan_dirs(&ex2, None, Some(fake_home.as_os_str())),
            (Some(repo_elan.join("bin")), Some(repo_elan))
        );

        // Must stop at `isolated/.git` and ignore `outer/.elan`.
        assert_eq!(
            resolve_elan_dirs(&isolated_sub, None, Some(fake_home.as_os_str())),
            (Some(fake_home.join(".elan/bin")), None)
        );

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn unresolved_exact_route_does_not_fall_back_to_its_short_alias() {
        let routes = gherkin::compiler::MainRouteMap {
            entry: "formal/Main.lean".into(),
            unproven: None,
            routes: BTreeMap::from([
                ("01-alpha".to_owned(), None),
                ("alpha".to_owned(), Some("Beta".to_owned())),
            ]),
        };
        let all = vec!["Alpha".to_owned(), "Beta".to_owned()];
        for selected in ["Alpha", "Beta"] {
            let selected = vec![selected.to_owned()];
            let scope = ClassicScope {
                selected: &selected,
                all: &all,
                routes: &routes,
                support: &BTreeSet::new(),
            };
            let err = resolve_classic_spec_scope("sample", "01-alpha", scope, true)
                .expect_err("an unresolved route must not be credited to another spec");
            assert!(
                err.contains("is not proven to evaluate exactly one spec module"),
                "{err}"
            );
        }
    }

    pub(super) fn lake_table(config: &str) -> toml::Table {
        config.parse().expect("parse lakefile")
    }

    #[test]
    fn oracle_entry_follows_lake_src_dirs_root_and_build_layout() {
        let project = tempfile::tempdir().expect("lake project");
        let formal = project.path().join("formal");
        fs::create_dir_all(formal.join("src/exe/Oracle")).expect("create sources");
        fs::write(
            formal.join("src/exe/Oracle/Entry.lean"),
            "def main : IO Unit := pure ()\n",
        )
        .expect("entry");
        let target = resolve_oracle_target(
            &formal,
            &lake_table(
                "name = \"formal\"\nsrcDir = \"src\"\nbuildDir = \"out\"\n[[lean_exe]]\nname = \"Main\"\nroot = \"Main\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Oracle.Entry\"\nsrcDir = \"./exe\"\n",
            ),
        )
        .expect("resolve oracle");
        assert_eq!(
            target.entry,
            PathBuf::from("formal/src/exe/Oracle/Entry.lean")
        );
        assert_eq!(
            target.binary,
            formal.join(format!(
                "out/bin/bluffproof-oracle{}",
                env::consts::EXE_SUFFIX
            ))
        );
    }

    #[test]
    fn quoted_lake_names_are_decoded_before_matching_and_naming_artifacts() {
        let project = tempfile::tempdir().expect("lake project");
        let formal = project.path().join("formal");
        fs::create_dir_all(formal.join("Runner")).expect("create entry dir");
        fs::create_dir_all(formal.join("models/Specs")).expect("create specs dir");
        fs::write(formal.join("Runner/Oracle.Main.lean"), "").expect("entry");
        let lakefile = lake_table(
            "name = \"f\"\n[[lean_lib]]\nname = \"«Specs»\"\nsrcDir = \"models\"\n[[lean_exe]]\nname = \"«bluffproof-oracle»\"\nroot = \"Runner.«Oracle.Main»\"\n",
        );
        let target = resolve_oracle_target(&formal, &lakefile).expect("resolve quoted oracle");
        assert_eq!(target.name, "bluffproof-oracle");
        assert_eq!(
            target.entry,
            PathBuf::from("formal/Runner/Oracle.Main.lean")
        );
        assert_eq!(
            target.binary,
            formal.join(format!(
                ".lake/build/bin/bluffproof-oracle{}",
                env::consts::EXE_SUFFIX
            ))
        );
        assert_eq!(
            specs_source_dir(&formal, &lakefile).expect("specs dir"),
            formal.join("models/Specs")
        );
    }

    #[test]
    fn legacy_oracle_target_reads_its_own_root_module() {
        let project = tempfile::tempdir().expect("lake project");
        let formal = project.path().join("formal");
        fs::create_dir_all(&formal).expect("create formal");
        fs::write(formal.join("Main.lean"), "").expect("main");
        fs::write(formal.join("LegacyOracle.lean"), "").expect("legacy entry");
        let target = resolve_oracle_target(
            &formal,
            &lake_table(
                "name = \"f\"\n[[lean_exe]]\nname = \"spec-oracle\"\nroot = \"LegacyOracle\"\n",
            ),
        )
        .expect("resolve legacy oracle");
        assert_eq!(target.name, "spec-oracle");
        assert_eq!(target.entry, PathBuf::from("formal/LegacyOracle.lean"));
    }

    #[test]
    fn unresolvable_oracle_targets_are_errors() {
        let project = tempfile::tempdir().expect("lake project");
        let formal = project.path().join("formal");
        fs::create_dir_all(&formal).expect("create formal");
        for (config, needle) in [
            ("name = \"f\"\n", "declares no `bluffproof-oracle`"),
            (
                "name = \"f\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Missing\"\n",
                "has no source file",
            ),
            (
                "name = \"f\"\nsrcDir = \"../elsewhere\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\n",
                "leaves the Lake package directory",
            ),
            (
                "name = \"f\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = [\"A\"]\n",
                "is not a string",
            ),
        ] {
            let err = resolve_oracle_target(&formal, &lake_table(config))
                .err()
                .unwrap_or_default();
            assert!(err.contains(needle), "{config}: {err}");
        }
    }

    #[test]
    fn every_declared_lake_target_is_built() {
        let targets = lake_build_targets(&lake_table(
            "name = \"f\"\ndefaultTargets = [\"Specs\"]\n[[lean_lib]]\nname = \"Specs\"\n[[lean_lib]]\nname = \"Proofs\"\nglobs = [\"Specs.+\"]\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Runner.Start\"\n",
        ));
        assert_eq!(targets, ["@", "Specs", "Proofs", "bluffproof-oracle"]);
    }

    pub(super) fn scope_with<'a>(
        selected: &'a [String],
        all: &'a [String],
        routes: &'a gherkin::compiler::MainRouteMap,
    ) -> ClassicScope<'a> {
        static NONE: BTreeSet<String> = BTreeSet::new();
        ClassicScope {
            support: &NONE,
            selected,
            all,
            routes,
        }
    }

    #[test]
    fn unproven_routes_and_unowned_specs_fail_closed() {
        let all = vec!["Alpha".to_owned(), "Beta".to_owned()];
        let selected = vec!["Alpha".to_owned()];
        let unproven = gherkin::compiler::MainRouteMap::unproven(
            Path::new("formal/Main.lean"),
            "slug transformed".into(),
        );
        let err =
            resolve_classic_spec_scope("s", "Alpha", scope_with(&selected, &all, &unproven), true)
                .expect_err("unproven routes credit nothing");
        assert!(err.contains("slug transformed"), "{err}");
        let beta_only = gherkin::compiler::MainRouteMap {
            entry: "formal/Main.lean".into(),
            routes: BTreeMap::from([("alpha".to_owned(), Some("Beta".to_owned()))]),
            unproven: None,
        };
        let err =
            resolve_classic_spec_scope("s", "Alpha", scope_with(&selected, &all, &beta_only), true)
                .expect_err("a spec without an owned route has no evidence");
        assert!(
            err.contains("no oracle route proven to evaluate it"),
            "{err}"
        );
    }

    fn two_module_routes() -> gherkin::compiler::MainRouteMap {
        gherkin::compiler::MainRouteMap {
            entry: "formal/Main.lean".into(),
            routes: BTreeMap::from([
                ("alpha".to_owned(), Some("Alpha".to_owned())),
                ("beta".to_owned(), Some("Beta".to_owned())),
                ("custom".to_owned(), None),
            ]),
            unproven: None,
        }
    }

    pub(super) fn classic_only(
        scope: ClassicScope<'_>,
        filtered_by_spec: bool,
    ) -> ParityFeatures<'_> {
        ParityFeatures {
            selected: &[],
            inputs: ParityFeatures::slice(&[]).inputs,
            all_slugs: &[],
            filtered_by_spec,
            classic_scope: Some(scope),
        }
    }

    #[test]
    fn spec_filter_needs_a_suite_for_each_selected_classic_module() {
        let all = vec!["Alpha".to_owned(), "Beta".to_owned()];
        let routes = two_module_routes();
        let aliases = BTreeMap::new();
        let mut alpha = Suite::new("alpha", Path::new("."), &["true"]);
        alpha.spec = Some("alpha".into());
        let specs = classic_only(scope_with(&all, &all, &routes), true);
        let err = plan_suite_requirements(std::slice::from_ref(&alpha), specs, &aliases, false)
            .err()
            .unwrap_or_default();
        assert!(
            err.contains("no selected parity suite covers spec \"Beta\""),
            "{err}"
        );
        let mut beta = Suite::new("beta", Path::new("."), &["true"]);
        beta.spec = Some("beta".into());
        let both = [alpha, beta];
        let planned = plan_suite_requirements(&both, specs, &aliases, false)
            .expect("each selected module has its own suite");
        assert_eq!(planned.len(), 2);
    }

    #[test]
    fn unscoped_classic_suite_needs_evidence_for_every_spec() {
        let all = vec!["Alpha".to_owned(), "Beta".to_owned()];
        let routes = two_module_routes();
        let aliases = BTreeMap::new();
        let suites = [Suite::new("all", Path::new("."), &["true"])];
        let specs = classic_only(scope_with(&all, &all, &routes), false);
        let planned =
            plan_suite_requirements(&suites, specs, &aliases, false).expect("proven routes exist");
        let [(_, requirements)] = planned.as_slice() else {
            panic!("one suite planned");
        };
        assert_eq!(
            requirements.route_groups,
            [
                ("Alpha".to_owned(), BTreeSet::from(["alpha".to_owned()])),
                ("Beta".to_owned(), BTreeSet::from(["beta".to_owned()])),
            ]
        );
        let observed = |routes: &[&str]| OracleObservations {
            counts: routes
                .iter()
                .map(|route| ((*route).to_owned(), CLASSIC_MIN_REPLIES))
                .collect(),
            by_input: BTreeMap::new(),
        };
        assert!(check_route_groups(&observed(&["custom"]), requirements).is_err());
        let only_alpha = check_route_groups(&observed(&["alpha", "custom"]), requirements)
            .expect_err("Beta has no evidence");
        assert!(
            only_alpha.contains("spec \"Beta\"") && only_alpha.contains("`spec` key"),
            "{only_alpha}"
        );
        assert_eq!(
            check_route_groups(&observed(&["alpha", "beta"]), requirements),
            Ok(2 * CLASSIC_MIN_REPLIES)
        );
        let mut scoped = Suite::new("alpha", Path::new("."), &["true"]);
        scoped.spec = Some("alpha".into());
        let err = plan_suite_requirements(std::slice::from_ref(&scoped), specs, &aliases, false)
            .err()
            .unwrap_or_default();
        assert!(
            err.contains("no selected parity suite covers spec \"Beta\""),
            "{err}"
        );
        let unproven = gherkin::compiler::MainRouteMap::unproven(
            Path::new("formal/Main.lean"),
            "slug transformed".into(),
        );
        let specs = classic_only(scope_with(&all, &all, &unproven), false);
        let err = plan_suite_requirements(&suites, specs, &aliases, false)
            .err()
            .unwrap_or_default();
        assert!(err.contains("slug transformed"), "{err}");
    }

    #[test]
    fn support_modules_need_no_evidence_but_unrouted_specs_do() {
        let dir = tempfile::tempdir().expect("specs");
        for (name, source) in [
            ("Alpha", "import Specs.Tiers\ndef evalWireJson := 1\n"),
            ("AlphaCheck", "import Specs.Alpha\n"),
            ("Tiers", "def gold := 1\n"),
            ("TiersCheck", "import Specs.Tiers\n"),
            ("Loose", "import Specs.Beta\ndef evaluate := 1\n"),
            ("LooseCheck", "import Specs.Loose\n"),
            ("Beta", "def evalWireJson := 1\n"),
        ] {
            fs::write(dir.path().join(format!("{name}.lean")), source).expect("module");
        }
        let support = gherkin::compiler::support_module_stems(dir.path());
        assert_eq!(support, BTreeSet::from(["Tiers".to_owned()]));

        let routes = two_module_routes();
        let aliases = BTreeMap::new();
        let suites = [Suite::new("all", Path::new("."), &["true"])];
        let plan = |selected: &[&str]| {
            let all: Vec<String> = selected.iter().map(|stem| (*stem).to_owned()).collect();
            let scope = ClassicScope {
                support: &support,
                ..scope_with(&all, &all, &routes)
            };
            plan_suite_requirements(&suites, classic_only(scope, false), &aliases, false).map(
                |planned| {
                    let groups = planned[0].1.route_groups.iter();
                    groups.map(|(stem, _)| stem.clone()).collect::<Vec<_>>()
                },
            )
        };
        assert_eq!(
            plan(&["Alpha", "Beta", "Tiers"]).expect("Tiers only supports Alpha"),
            ["Alpha", "Beta"]
        );
        for selected in [&["Alpha", "Loose"][..], &["Tiers"]] {
            let err = plan(selected).expect_err("no route answers for it");
            assert!(err.contains("no oracle route proven"), "{err}");
        }
    }

    #[test]
    fn unscoped_suite_under_spec_needs_evidence_for_each_selected_module() {
        let all = vec!["Alpha".to_owned(), "Beta".to_owned()];
        let selected = vec!["Alpha".to_owned()];
        let routes = gherkin::compiler::MainRouteMap {
            entry: "formal/Main.lean".into(),
            routes: BTreeMap::from([
                ("Alpha".to_owned(), Some("Alpha".to_owned())),
                ("alpha".to_owned(), Some("Beta".to_owned())),
            ]),
            unproven: None,
        };
        let groups = unscoped_classic_groups("s", false, scope_with(&selected, &all, &routes))
            .expect("Alpha has an owned route");
        assert_eq!(
            groups,
            [("Alpha".to_owned(), BTreeSet::from(["Alpha".to_owned()]))]
        );
        let aliases = BTreeMap::new();
        let requirements = ParityRequirements {
            inputs: ParityFeatures::slice(&[]).inputs,
            min_valid_replies: CLASSIC_MIN_REPLIES,
            targets: Vec::new(),
            aliases: &aliases,
            route_groups: groups,
            min_distinct: CLASSIC_MIN_DISTINCT,
            unscoped: true,
        };
        let observed = OracleObservations {
            counts: BTreeMap::from([("alpha".to_owned(), 100)]),
            by_input: BTreeMap::new(),
        };
        let err = check_route_groups(&observed, &requirements)
            .expect_err("Beta replies on the `alpha` route are not Alpha evidence");
        assert!(err.contains("spec \"Alpha\""), "{err}");
    }
}

#[cfg(test)]
mod layout_tests {
    use super::*;
    use crate::report::{render_human, render_pr_comment};

    pub(super) fn lake_table(config: &str) -> toml::Table {
        config.parse().expect("parse lakefile")
    }

    pub(super) fn write(path: &Path, source: &str) {
        create_dir_all_for(path).expect("create parent");
        fs::write(path, source).expect("write fixture");
    }

    const HEADER: &str = "import Lean.Data.Json\nimport Specs.Alpha\nopen Lean\n";
    const MAIN: &str = r#"def processPayload (j : Json) : Except String Json := do
  let specJson ← getObjField "envelope" "spec" j
  let slug ← specJson.getStr?
  let inputJson ← getObjField "envelope" "input" j
  dispatchSpec slug inputJson

private def processLine (line : String) : String :=
  let outcome : Except String Json := do
    let j ← Json.parse line
    processPayload j
  match outcome with
  | Except.ok out => out.compress
  | Except.error msg => (Json.mkObj [("error", toJson msg)]).compress

private partial def loop (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    pure ()
  else
    let trimmed := line.trimAscii.toString
    stdout.putStrLn (processLine trimmed)
    stdout.flush
    loop stdin stdout

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  loop stdin stdout
"#;
    const PUBLIC_ALPHA: &str = "namespace Specs.Alpha\ndef evalWireJson (j : Lean.Json) : Except String Lean.Json := .ok j\nend Specs.Alpha\n";

    fn dispatcher(arms: &str) -> String {
        format!(
            "private def dispatchSpec (slug : String) (inputJson : Json) : Except String Json :=\n  match slug with\n{arms}  | other => Except.error s!\"unknown '{{other}}'\"\n\n"
        )
    }

    fn alpha_entry(header: &str) -> String {
        format!(
            "{header}{}{MAIN}",
            dispatcher("  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n")
        )
    }

    /// A classic project whose package `srcDir` is `src`, with `Main`, `Specs.lean` and `Specs/`
    /// moved under it.
    fn relocated_project(alpha: &str, entry: &str) -> tempfile::TempDir {
        let dir = tempfile::tempdir().expect("relocated project");
        let src = dir.path().join("formal/src");
        write(&src.join("Specs/Alpha.lean"), alpha);
        write(
            &src.join("Specs/AlphaCheck.lean"),
            "import Specs.Alpha\n#print axioms Specs.Alpha.evalWireJson\n",
        );
        write(&src.join("Specs.lean"), "import Specs.Alpha\n");
        write(&src.join("Main.lean"), entry);
        dir
    }

    fn routes(dir: &Path, entry: &str, specs_root: &str) -> gherkin::compiler::MainRouteMap {
        gherkin::compiler::oracle_route_stems(dir, Path::new(entry), &dir.join(specs_root))
    }

    fn credited(map: &gherkin::compiler::MainRouteMap, route: &str) -> Option<String> {
        map.routes.get(route).cloned().flatten()
    }

    #[test]
    fn plus_and_escaped_target_names_are_built_as_targets_not_modules() {
        let targets = lake_build_targets(&lake_table(
            "name = \"f\"\n[[lean_lib]]\nname = \"«@Lib»\"\n[[lean_exe]]\nname = \"+Worker\"\nroot = \"Worker\"\n[[lean_exe]]\nname = \"«bluffproof-oracle»\"\nroot = \"«Oracle.Main»\"\n[[lean_exe]]\nname = \"«Odd.Name»\"\n",
        ));
        assert_eq!(
            targets,
            [
                "@",
                "«@Lib»",
                "«+Worker»",
                "bluffproof-oracle",
                "«Odd.Name»"
            ]
        );
    }

    #[test]
    fn escaped_root_module_resolves_to_its_dotted_file() {
        let project = tempfile::tempdir().expect("lake project");
        let formal = project.path().join("formal");
        write(
            &formal.join("Oracle.Main.lean"),
            "def main : IO Unit := pure ()\n",
        );
        let target = resolve_oracle_target(
            &formal,
            &lake_table(
                "name = \"f\"\n[[lean_exe]]\nname = \"+Worker\"\nroot = \"Oracle.Main\"\n[[lean_exe]]\nname = \"«bluffproof-oracle»\"\nroot = \"«Oracle.Main»\"\n",
            ),
        )
        .expect("resolve escaped root");
        assert_eq!(target.entry, PathBuf::from("formal/Oracle.Main.lean"));
    }

    #[test]
    fn the_generated_and_the_repository_oracle_entries_prove_their_reply_path() {
        let dir = tempfile::tempdir().expect("template project");
        write(&dir.path().join("formal/Specs/Alpha.lean"), PUBLIC_ALPHA);
        write(
            &dir.path().join("formal/Main.lean"),
            &render_main_lean_template(
                "| \"alpha\" => Specs.Alpha.evalWireJson inputJson",
                "Alpha",
            ),
        );
        let map = routes(dir.path(), "formal/Main.lean", "formal/Specs");
        assert_eq!(map.unproven, None);
        assert_eq!(credited(&map, "alpha").as_deref(), Some("Alpha"));

        let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        for project in [
            "",
            "examples/bdd-rate-limit",
            "examples/python-cidr-acl",
            "examples/rust-semver",
            "examples/typescript-lru-cache",
        ] {
            let map = routes(&repo.join(project), "formal/Main.lean", "formal/Specs");
            assert_eq!(map.unproven, None, "{project}");
            assert!(!map.routes.is_empty(), "{project}");
        }
    }

    #[test]
    fn executables_sharing_the_oracle_exe_name_are_rejected() {
        let project = tempfile::tempdir().expect("lake project");
        let formal = project.path().join("formal");
        write(&formal.join("Main.lean"), "");
        write(&formal.join("Worker.lean"), "");
        for other in [
            "name = \"worker\"\nroot = \"Worker\"\nexeName = \"bluffproof-oracle\"",
            "name = \"bluffproof.oracle\"\nroot = \"Worker\"",
            "name = \"worker\"\nroot = \"Worker\"\nexeName = \"./bluffproof-oracle\"",
            "name = \"worker\"\nroot = \"Worker\"\nexeName = \"././bluffproof-oracle\"",
            "name = \"worker\"\nroot = \"Worker\"\nexeName = \"Bluffproof-Oracle\"",
            "name = \"worker\"\nroot = \"Worker\"\nexeName = \"./BLUFFPROOF-ORACLE\"",
        ] {
            let config = format!(
                "name = \"f\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n[[lean_exe]]\n{other}\n"
            );
            let err = resolve_oracle_target(&formal, &lake_table(&config))
                .err()
                .unwrap_or_default();
            assert!(
                err.contains("share the executable name `bluffproof-oracle`")
                    && err.contains("`bluffproof-oracle`"),
                "{other}: {err}"
            );
        }
    }

    #[test]
    fn exe_names_are_compared_as_artifact_paths() {
        let project = tempfile::tempdir().expect("lake project");
        let formal = project.path().join("formal");
        write(&formal.join("Main.lean"), "");
        write(&formal.join("Worker.lean"), "");
        let config = "name = \"f\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\nexeName = \"./oracle\"\n[[lean_exe]]\nname = \"worker\"\nroot = \"Worker\"\nexeName = \"oracle\"\n";
        let err = resolve_oracle_target(&formal, &lake_table(config))
            .err()
            .unwrap_or_default();
        assert!(err.contains("share the executable name"), "{err}");

        let config = "name = \"f\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\nexeName = \"./oracle\"\n";
        let target = resolve_oracle_target(&formal, &lake_table(config)).expect("resolve oracle");
        assert_eq!(
            target.binary,
            formal.join(format!(".lake/build/bin/oracle{}", env::consts::EXE_SUFFIX))
        );
        let config = "name = \"f\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\nexeName = \"../oracle\"\n";
        let err = resolve_oracle_target(&formal, &lake_table(config))
            .err()
            .unwrap_or_default();
        assert!(err.contains("leaves the Lake package directory"), "{err}");
    }

    #[test]
    fn specs_split_across_libraries_is_rejected_by_name() {
        let project = tempfile::tempdir().expect("lake project");
        let formal = project.path().join("formal");
        fs::create_dir_all(formal.join("Specs")).expect("specs");
        fs::create_dir_all(formal.join("extra/Specs")).expect("extra specs");
        let err = specs_source_dir(
            &formal,
            &lake_table(
                "name = \"f\"\n[[lean_lib]]\nname = \"Specs\"\n[[lean_lib]]\nname = \"More\"\nsrcDir = \"extra\"\nroots = [\"Specs.Extra\"]\n",
            ),
        )
        .expect_err("split Specs");
        assert!(err.contains("split across several Lake libraries"), "{err}");
    }

    #[test]
    fn lake_configuration_errors_name_the_file() {
        let project = tempfile::tempdir().expect("lake project");
        let formal = project.path().join("formal");
        write(&formal.join("lakefile.toml"), "name = [\n");
        let err = lake_policy::load(project.path()).expect_err("invalid toml");
        assert!(err.contains("invalid formal/lakefile.toml"), "{err}");

        // Lake reads lakefile.lean first, so a valid lakefile.toml beside it does not count.
        write(&formal.join("lakefile.toml"), "name = \"f\"\n");
        write(&formal.join("lakefile.lean"), "import Lake\n");
        let err = lake_policy::load(project.path()).expect_err("lakefile.lean");
        assert!(
            err.contains("formal/lakefile.lean is not supported")
                && err.contains("lake translate-config toml"),
            "{err}"
        );
    }

    #[test]
    fn doctor_resolves_the_oracle_and_rejects_a_lakefile_lean() {
        let project = tempfile::tempdir().expect("lake project");
        let root = project.path();
        let formal = root.join("formal");
        write(
            &formal.join("lakefile.toml"),
            "name = \"f\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Oracle.Entry\"\n",
        );
        write(
            &formal.join("Oracle/Entry.lean"),
            "def main : IO Unit := pure ()\n",
        );
        let status = oracle_build_readiness(root, None, None).expect("ready to build");
        assert!(status.starts_with("ready to build"), "{status}");
        assert!(status.contains("Oracle/Entry.lean"), "{status}");

        fs::remove_file(formal.join("Oracle/Entry.lean")).expect("rm entry");
        let err = oracle_build_readiness(root, None, None).expect_err("missing entry");
        assert!(err.contains("has no source file"), "{err}");

        write(&formal.join("lakefile.lean"), "import Lake\n");
        let err = oracle_build_readiness(root, None, None).expect_err("lakefile.lean");
        assert!(err.contains("is not supported"), "{err}");
    }

    #[test]
    fn one_module_with_two_source_files_is_rejected() {
        let project = tempfile::tempdir().expect("lake project");
        let formal = project.path();
        write(&formal.join("a/Helper.lean"), "");
        write(&formal.join("b/Helper.lean"), "");
        let lakefile = |second: &str| {
            format!("[[lean_lib]]\nname = \"A\"\nsrcDir = \"a\"\nroots = [\"Helper\"]\n{second}")
                .parse::<toml::Table>()
                .expect("toml")
        };
        one_source_per_module(formal, &lakefile("")).expect("one library");
        for second in [
            "[[lean_lib]]\nname = \"B\"\nsrcDir = \"b\"\nroots = [\"Helper\"]\n",
            "[[lean_exe]]\nname = \"b\"\nsrcDir = \"b\"\nroot = \"Helper\"\n",
        ] {
            let err = one_source_per_module(formal, &lakefile(second)).expect_err(second);
            assert!(
                err.contains("module `Helper` has a source file in both"),
                "{err}"
            );
        }
    }

    #[test]
    fn a_virtual_environment_supplies_no_lean_tools() {
        let root = Path::new("/project");
        let path = env::join_paths(["/project/.venv/bin", "/usr/bin"]).expect("PATH");
        assert_eq!(lean_path_env(&path, root), OsString::from("/usr/bin"));

        // One under another name, which an activated shell puts on the path.
        let other = tempfile::tempdir().expect("environment");
        fs::write(other.path().join("pyvenv.cfg"), "").expect("marker");
        let path = env::join_paths([other.path().join("bin"), "/usr/bin".into()]).expect("PATH");
        assert_eq!(lean_path_env(&path, root), OsString::from("/usr/bin"));
    }

    #[test]
    fn doctor_names_an_oracle_override_as_unchecked() {
        let project = tempfile::tempdir().expect("override project");
        let oracle = project.path().join("custom-oracle");
        write(&oracle, "");
        let status = oracle_build_readiness(project.path(), None, Some(oracle.as_os_str()))
            .expect("override exists");
        assert!(
            status.contains("LEAN_ORACLE_BIN") && status.contains("not checked"),
            "{status}"
        );
    }

    #[test]
    fn oracle_overrides_keep_working_but_are_marked() {
        let project = tempfile::tempdir().expect("override project");
        let oracle = project.path().join("custom-oracle");
        write(&oracle, "");
        let unresolved: Result<OracleTarget, String> = Err("no oracle target".into());
        let chosen = parity_oracle_binary(&unresolved, Some(oracle.as_os_str()), None)
            .expect("override is used");
        assert_eq!(chosen.override_var, Some("BLUFFPROOF_ORACLE_BIN"));
        assert_eq!(chosen.path, std::path::absolute(&oracle).expect("abs"));
        let built = parity_oracle_binary(&unresolved, None, None)
            .err()
            .unwrap_or_default();
        assert_eq!(built, "no oracle target");

        let mut report = VerifyReport {
            passed: true,
            oracle_parity: GateStatus::Passed,
            ..VerifyReport::default()
        };
        mark_oracle_override(&mut report, &chosen);
        let note = report.oracle_override.clone().unwrap_or_default();
        assert!(note.contains("BLUFFPROOF_ORACLE_BIN"), "{note}");
        assert!(render_human(&report).contains("source not checked"));
        assert!(render_pr_comment(&report, "<!-- m -->").contains("BLUFFPROOF_ORACLE_BIN"));
        assert!(report.to_json().contains("\"oracleOverride\""));
        assert!(!VerifyReport::default().to_json().contains("oracleOverride"));
    }

    #[test]
    fn relocated_src_dir_main_may_hold_the_oracle_loop() {
        let project = tempfile::tempdir().expect("relocated project");
        let formal = project.path().join("formal");
        let entry = formal.join("src/Main.lean");
        write(&entry, "partial def loop : IO Unit := loop\n");
        assert!(scan_forbidden_tokens_with_main(&formal, &entry).is_ok());
        let err = scan_forbidden_tokens_with_main(&formal, &formal.join("Main.lean"))
            .expect_err("only the oracle entry may hold the loop");
        assert!(err.contains("forbidden 'partial'"), "{err}");
    }

    #[test]
    fn relocated_sources_resolve_specs_and_routes() {
        let dir = relocated_project(PUBLIC_ALPHA, &alpha_entry(HEADER));
        let formal = dir.path().join("formal");
        let lakefile = lake_table(
            "name = \"f\"\nsrcDir = \"src\"\n[[lean_lib]]\nname = \"Specs\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n",
        );
        let specs_root = specs_source_dir(&formal, &lakefile).expect("specs dir");
        assert_eq!(specs_root, formal.join("src/Specs"));
        let target = resolve_oracle_target(&formal, &lakefile).expect("oracle");
        assert_eq!(
            gherkin::compiler::classic_spec_stems(&specs_root, &BTreeSet::new()),
            ["Alpha"]
        );
        let map = gherkin::compiler::oracle_route_stems(dir.path(), &target.entry, &specs_root);
        assert_eq!(
            credited(&map, "alpha").as_deref(),
            Some("Alpha"),
            "{:?}",
            map.unproven
        );
    }

    /// The route `alpha` of a relocated entry, or why no route is credited.
    fn alpha_route(entry: &str) -> Result<Option<String>, String> {
        let dir = relocated_project(PUBLIC_ALPHA, entry);
        let map = routes(dir.path(), "formal/src/Main.lean", "formal/src/Specs");
        match map.unproven {
            Some(why) => Err(why),
            None => Ok(credited(&map, "alpha")),
        }
    }

    #[test]
    fn only_a_dispatcher_returning_the_evaluator_result_unchanged_is_credited() {
        let generated = render_main_lean_template(
            &render_dispatch_arm("alpha", "alpha", "Alpha"),
            "Alpha",
        )
        .replace("import Specs.OracleWire\n", "")
        .replace(
            "open Specs.OracleWire\n",
            "def getObjField (ctx key : String) (j : Json) : Except String Json := .error ctx\n",
        )
        .replace(
            "  checkExactKeys \"envelope\" [\"spec\", \"input\"] j\n",
            "",
        )
        .replace("    validateRawNumberTokens false line\n", "");
        assert_eq!(
            alpha_route(&generated),
            Ok(Some("Alpha".into())),
            "{generated}"
        );
        let base = alpha_entry(HEADER);
        assert_eq!(alpha_route(&base), Ok(Some("Alpha".into())));

        let call = "Specs.Alpha.evalWireJson inputJson";
        for arm in [
            "(fun _ => Json.null) <$> Specs.Alpha.evalWireJson inputJson",
            "Except.map id (Specs.Alpha.evalWireJson inputJson)",
            "(Specs.Alpha.evalWireJson inputJson).map id",
            "Specs.Alpha.evalWireJson inputJson |>.map id",
            "Specs.Alpha.evalWireJson inputJson >>= pure",
            "match Specs.Alpha.evalWireJson inputJson with\n    | .ok _ => .ok Json.null\n    | e => e",
        ] {
            let entry = base.replace(call, arm);
            assert_eq!(alpha_route(&entry).ok().flatten(), None, "{arm}");
        }

        let body = "Except String Json :=\n  match slug with\n";
        for wrapped in [
            "Except String Json :=\n  Except.map id <| match slug with\n",
            "Except String Json :=\n  (fun r => r.map id) <|\n  match slug with\n",
            "Except String Json := do\n  let r ← match slug with\n",
        ] {
            let entry = base.replacen(body, wrapped, 1);
            assert_ne!(entry, base);
            let why = alpha_route(&entry).expect_err(wrapped);
            assert!(why.contains("evaluator's result"), "{wrapped}: {why}");
        }

        let tail = "  dispatchSpec slug inputJson\n";
        for caller in [
            "  (fun r => r) <$> dispatchSpec slug inputJson\n",
            "  Except.map id <| dispatchSpec slug inputJson\n",
            "  Except.map id <|\n    dispatchSpec slug inputJson\n",
            "  let r ← dispatchSpec slug inputJson\n  pure Json.null\n",
            "  let _ ← dispatchSpec slug inputJson\n  dispatchSpec slug inputJson\n",
            "  match dispatchSpec slug inputJson with\n  | .ok _ => pure Json.null\n  | .error e => throw e\n",
            "  dispatchSpec slug inputJson |>.map id\n",
            "  dispatchSpec slug inputJson >>= pure\n",
            "  (dispatchSpec slug inputJson).map id\n",
            "  pure (← dispatchSpec slug inputJson)\n",
            "  let r ← if true then\n      dispatchSpec slug inputJson\n    else\n      Except.error \"x\"\n  pure r\n",
            "  if true then\n    dispatchSpec slug inputJson\n  else\n    Except.error \"x\"\n  pure Json.null\n",
            "  if false then return Json.null\n  dispatchSpec slug inputJson\n",
            "  dispatchSpec slug inputJson\n    |>.map id\n",
        ] {
            let entry = base.replacen(tail, caller, 1);
            assert_ne!(entry, base);
            let why = alpha_route(&entry).expect_err(caller);
            assert!(
                why.contains("evaluator's result") || why.contains("unchanged"),
                "{caller}: {why}"
            );
        }
        for same in [
            "  (dispatchSpec slug inputJson)\n",
            "  dispatchSpec (slug) inputJson\n",
            "  if true then\n    dispatchSpec slug inputJson\n  else\n    Except.error \"x\"\n",
            "  match j with\n  | .null => Except.error \"x\"\n  | _ =>\n      dispatchSpec slug inputJson\n",
        ] {
            let entry = base.replacen(tail, same, 1);
            assert_eq!(alpha_route(&entry), Ok(Some("Alpha".into())), "{same}");
        }

        // The envelope checks and the dispatch sit inside a `match` arm and an `if` branch.
        let nested = base.replacen(
            "  let specJson ← getObjField \"envelope\" \"spec\" j\n  let slug ← specJson.getStr?\n  let inputJson ← getObjField \"envelope\" \"input\" j\n  dispatchSpec slug inputJson\n",
            "  match j with\n  | .obj kvs =>\n      if kvs.contains \"spec\" then\n        let specJson ← getObjField \"envelope\" \"spec\" j\n        let slug ← specJson.getStr?\n        let inputJson ← getObjField \"envelope\" \"input\" j\n        dispatchSpec slug inputJson\n      else\n        Specs.Alpha.evalWireJson j\n  | _ => Except.error \"payload must be a JSON object\"\n",
            1,
        );
        assert_ne!(nested, base);
        assert_eq!(alpha_route(&nested), Ok(Some("Alpha".into())));
    }

    #[test]
    fn a_spec_under_another_library_src_dir_is_known_to_parity() {
        let dir = tempfile::tempdir().expect("models project");
        let formal = dir.path().join("formal");
        write(&formal.join("models/Specs/Alpha.lean"), PUBLIC_ALPHA);
        write(&formal.join("models/Specs/AlphaCheck.lean"), "");
        write(&formal.join("Main.lean"), &alpha_entry(HEADER));
        let lakefile = lake_table(
            "name = \"f\"\n[[lean_lib]]\nname = \"Models\"\nsrcDir = \"models\"\nglobs = [\"Specs.+\"]\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n",
        );
        let specs_root = specs_source_dir(&formal, &lakefile).expect("specs dir");
        let all = gherkin::compiler::classic_spec_stems(&specs_root, &BTreeSet::new());
        assert_eq!(all, ["Alpha"]);
        let map = routes(dir.path(), "formal/Main.lean", "formal/models/Specs");
        let scope = ClassicScope {
            selected: &all,
            all: &all,
            routes: &map,
            support: &BTreeSet::new(),
        };
        let (stem, owned) = resolve_classic_spec_scope("s", "alpha", scope, false)
            .expect("alpha is a known spec")
            .expect("alpha is selected");
        assert_eq!(stem, "Alpha");
        assert_eq!(owned, BTreeSet::from(["alpha".to_owned()]));
    }

    #[test]
    fn imports_through_modules_outside_specs_are_rejected_by_name() {
        let header = "import Lean.Data.Json\nimport Oracle.Bridge\nopen Lean\n";
        let dir = relocated_project(PUBLIC_ALPHA, &alpha_entry(header));
        write(
            &dir.path().join("formal/src/Oracle/Bridge.lean"),
            "import Specs.Alpha\n",
        );
        let map = routes(dir.path(), "formal/src/Main.lean", "formal/src/Specs");
        assert!(map.routes.is_empty(), "{:?}", map.routes);
        let why = map.unproven.unwrap_or_default();
        assert!(
            why.contains("Oracle.Bridge") && why.contains("outside Specs"),
            "{why}"
        );
    }

    #[test]
    fn compiled_features_in_a_relocated_layout_are_rejected_by_name() {
        let dir = relocated_project(PUBLIC_ALPHA, &alpha_entry(HEADER));
        let root = dir.path();
        let formal = root.join("formal");
        let lakefile = lake_table(
            "name = \"f\"\nsrcDir = \"src\"\n[[lean_lib]]\nname = \"Specs\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n",
        );
        let oracle = resolve_oracle_target(&formal, &lakefile);
        assert_eq!(relocated_feature_layout(root, &lakefile, &oracle), None);
        write(&root.join("specs/01-example.feature"), "Feature: x\n");
        let cause = relocated_feature_layout(root, &lakefile, &oracle).unwrap_or_default();
        assert!(
            cause.contains("srcDir") && cause.contains("hand-written"),
            "{cause}"
        );
    }

    #[test]
    fn an_unproven_route_map_names_its_cause_for_a_route_unlike_its_stem() {
        let header = "import Lean.Data.Json\nimport Oracle.Bridge\nopen Lean\n";
        let entry = alpha_entry(header).replace("\"alpha\"", "\"rate-limit\"");
        let dir = relocated_project(PUBLIC_ALPHA, &entry);
        write(
            &dir.path().join("formal/src/Oracle/Bridge.lean"),
            "import Specs.Alpha\n",
        );
        let map = routes(dir.path(), "formal/src/Main.lean", "formal/src/Specs");
        let all = vec!["Alpha".to_owned()];
        let scope = ClassicScope {
            selected: &all,
            all: &all,
            routes: &map,
            support: &BTreeSet::new(),
        };
        let err = resolve_classic_spec_scope("s", "rate-limit", scope, false)
            .expect_err("no route is credited");
        assert!(
            err.contains("Oracle.Bridge") && !err.contains("unknown spec"),
            "{err}"
        );
    }

    #[test]
    fn a_route_to_an_undeclared_eval_wire_json_is_not_credited() {
        let dir = relocated_project(
            "namespace Specs.Alpha\ndef other := 1\nend Specs.Alpha\n",
            &alpha_entry(HEADER),
        );
        let map = routes(dir.path(), "formal/src/Main.lean", "formal/src/Specs");
        assert!(map.routes.is_empty(), "{:?}", map.routes);
        assert!(
            map.unproven
                .as_deref()
                .is_some_and(|why| why.contains("Specs.Alpha.evalWireJson")),
            "{:?}",
            map.unproven
        );
    }

    #[test]
    fn private_helpers_behind_import_all_in_module_mode_are_rejected_by_name() {
        let private_alpha = "module\npublic import Lean.Data.Json\nnamespace Specs.Alpha\nprivate def evalWireJson (j : Lean.Json) : Except String Lean.Json := .ok j\nprivate def helper (j : Lean.Json) : Except String Lean.Json := .ok j\nend Specs.Alpha\n";
        let header = "module\nimport Lean.Data.Json\nimport all Specs.Alpha\nopen Lean\n";
        for arm in [
            "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n",
            "  | \"alpha\" => Specs.Alpha.helper inputJson\n",
        ] {
            let entry = format!("{header}{}{MAIN}", dispatcher(arm));
            let dir = relocated_project(private_alpha, &entry);
            let map = routes(dir.path(), "formal/src/Main.lean", "formal/src/Specs");
            assert!(map.routes.is_empty(), "{arm}: {:?}", map.routes);
            let why = map.unproven.unwrap_or_default();
            assert!(
                why.contains("import all Specs.Alpha") && why.contains("private"),
                "{arm}: {why}"
            );
        }
    }

    #[test]
    fn a_parenthesized_slug_argument_is_the_same_binding() {
        let entry = alpha_entry(HEADER);
        for call in [
            "dispatchSpec (slug) inputJson",
            "dispatchSpec ((slug)) (inputJson)",
        ] {
            let dir = relocated_project(
                PUBLIC_ALPHA,
                &entry.replace("dispatchSpec slug inputJson", call),
            );
            let map = routes(dir.path(), "formal/src/Main.lean", "formal/src/Specs");
            assert_eq!(
                credited(&map, "alpha").as_deref(),
                Some("Alpha"),
                "{call}: {:?}",
                map.unproven
            );
        }
        for call in [
            "dispatchSpec (slug.drop 0) inputJson",
            "dispatchSpec (id slug) inputJson",
        ] {
            let dir = relocated_project(
                PUBLIC_ALPHA,
                &entry.replace("dispatchSpec slug inputJson", call),
            );
            let map = routes(dir.path(), "formal/src/Main.lean", "formal/src/Specs");
            assert!(map.unproven.is_some(), "{call}: {:?}", map.routes);
        }
    }

    #[test]
    fn the_empty_lake_manifest_names_the_package() {
        let manifest: Value =
            serde_json::from_str(&empty_lake_manifest("demo").expect("manifest")).expect("JSON");
        let mut expected: Value = serde_json::from_str(EMPTY_LAKE_MANIFEST).expect("template");
        expected["name"] = Value::from("demo");
        assert_eq!(manifest, expected);
    }

    #[test]
    #[cfg(unix)]
    fn verify_bdd_scenarios_batches_features_into_primary_and_alias_runs() {
        let dir = tempfile::tempdir().expect("scenario batch dir");
        let formal = dir.path().join("formal");
        fs::create_dir_all(&formal).expect("create formal");
        let binary = formal.join("oracle");
        write(
            &binary,
            "#!/bin/sh\necho start >> \"$0.starts\"\nwhile IFS= read -r req; do\n  case \"$req\" in\n    *'\"__bluffproof_probe__\"'*) printf '{\"error\":\"bad\"}\\n' ;;\n    *) printf '{\"y\":1}\\n' ;;\n  esac\ndone\n",
        );
        fs::set_permissions(&binary, fs::Permissions::from_mode(0o755)).expect("chmod");
        let features: Vec<FeatureSpec> = ["01-a", "02-b", "plain"]
            .into_iter()
            .map(|slug| {
                gherkin::parse_feature(
                    Some(slug),
                    "Feature: F\nScenario: S\nGiven x is 1\nThen y is 1\n",
                )
                .expect("parse feature")
            })
            .collect();
        let oracle = Ok(OracleTarget {
            name: "bluffproof-oracle".into(),
            module: "Main".into(),
            entry: PathBuf::from("formal/Main.lean"),
            binary: binary.clone(),
        });
        verify_bdd_scenarios(&formal, &oracle, &features).expect("batched scenarios pass");
        let starts = fs::read_to_string(binary.with_extension("starts")).expect("starts");
        assert_eq!(starts, "start\nstart\n");
    }
}
