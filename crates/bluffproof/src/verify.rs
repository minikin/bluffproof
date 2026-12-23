mod cached;
mod fresh;
mod lean_tools;
mod source_check;
mod suite_process;

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs::{self, OpenOptions};
use std::hash::{BuildHasher as _, Hasher as _, RandomState};
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, PermissionsExt};

use serde_json::{Value, json};

use crate::agents::LakeOutputs;
use crate::config::Config;
use crate::diagnostics::{self, Code, CommandReport, DISTRUSTED_REPLY, Failure, Stage, SuiteFacts};
use crate::gherkin::FeatureSpec;
use crate::gherkin::inputs::{self, ParityInputs};
use crate::lean_audit::{
    AuditRecords, DiscoveredSpec, canonical_lean_ident_segment, discover_specs,
    format_spec_module_name, module_axioms, parse_audit, scan_forbidden_tokens_with_main,
    verify_audit, verify_meaning,
};
use crate::report::TOOLCHAIN_IN_PROJECT;
use crate::report::{
    GateStatus, OutputFormat, SpecReportEntry, SuiteReportEntry, VerifyReport,
    render_github_output, render_human, render_pr_comment, suite_failure_header,
};
use crate::repository::Repository;
use crate::{agents, gherkin, lake_policy, proof_cache};

use cached::{ProofCache, SpecAxioms};
pub(crate) use lean_tools::STOPPED;
#[cfg(test)]
pub(crate) use lean_tools::audit_fixture;
use lean_tools::{LeanTools, run_lake_build};

const CLASSIC_MIN_REPLIES: usize = 100;
/// Distinct accepted inputs a suite must report for each hand-written spec it covers.
const CLASSIC_MIN_DISTINCT: usize = 100;
const SCENARIO_TIMEOUT: Duration = Duration::from_secs(5);
const REASK_TIMEOUT: Duration = Duration::from_secs(30);
/// Added to the timeout of a batch for each request in it.
const TIMEOUT_PER_REQUEST: Duration = Duration::from_millis(10);
const DEFAULT_SUITE_TIMEOUT: Duration = Duration::from_secs(600);
const SHARED_ELAN_HOME: &str = "BLUFFPROOF_ELAN_HOME";

static NEXT_TEMP_ID: AtomicUsize = AtomicUsize::new(1);

pub(crate) struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    /// Creates a private directory. A name that exists is never reused: a run that was killed
    /// leaves its directory behind, and its process ID can come back.
    pub(crate) fn new(prefix: &str) -> Result<Self, String> {
        #[cfg_attr(not(unix), expect(unused_mut))]
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        builder.mode(0o700);
        let mut attempts = 0;
        loop {
            let id = NEXT_TEMP_ID.fetch_add(1, Ordering::Relaxed);
            let path = env::temp_dir().join(format!("{prefix}-{}-{id}", std::process::id()));
            attempts += 1;
            match builder.create(&path) {
                Ok(()) => return Ok(Self { path }),
                Err(err) if err.kind() == ErrorKind::AlreadyExists && attempts < 1000 => {}
                Err(err) => {
                    return Err(format!(
                        "failed creating temp dir {}: {err}",
                        path.display()
                    ));
                }
            }
        }
    }

    pub(crate) fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum InstallScope {
    Local,
    Global,
}

pub(crate) struct VerifyOptions {
    pub(crate) format: OutputFormat,
    pub(crate) output_path: Option<PathBuf>,
    pub(crate) json_output_path: Option<PathBuf>,
    pub(crate) github_output_path: Option<PathBuf>,
    pub(crate) comment_marker: String,
    pub(crate) spec_filter: Option<String>,
    pub(crate) proof_only: bool,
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

        if !options.names.is_empty() {
            let configured = config
                .suites
                .as_ref()
                .filter(|suites| !suites.is_empty())
                .ok_or("--suite requires at least one configured suite")?;
            for name in &options.names {
                if !configured.contains_key(name) {
                    return Err(format!(
                        "unknown suite {name:?}; configured suites: {}",
                        configured.keys().cloned().collect::<Vec<_>>().join(", ")
                    ));
                }
            }
        }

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
        })
    }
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
    suites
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
    let manifests = ["Cargo.toml", "package.json", "pyproject.toml"];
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

/// The search path for `lake` and `lean`. The project's virtual environment is for its test
/// suites: a `lake` in there must not stand in for the toolchain's.
fn lean_path_env(path_env: &OsStr, repo_root: &Path) -> OsString {
    let venv_bin = repo_root.join(".venv/bin");
    let entries = env::split_paths(path_env).filter(|entry| *entry != venv_bin);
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

fn toolchain_installed(elan: &mut Command, toolchain: &str) -> Result<bool, String> {
    let output = elan
        .args(["toolchain", "list"])
        .output()
        .map_err(|err| format!("cannot list installed Lean toolchains: {err}"))?;
    if !output.status.success() {
        return Err(format!(
            "elan toolchain list failed: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&output.stdout)
        .lines()
        .any(|line| line.split_whitespace().next() == Some(toolchain)))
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
    if let Err(err) = lake_policy::check_toolchain(&toolchain) {
        doctor.block(Code::Toolchain, err);
    }
    let ready = toolchain_tools_available(&path_env, repo_root, &mut doctor);
    if command_in_path(Path::new("elan"), &path_env, repo_root) {
        doctor_pinned_toolchain(
            repo_root,
            &path_env,
            elan_home.as_deref(),
            &toolchain,
            &mut doctor,
        );
    } else if ready {
        for tool in ["lean", "lake"] {
            if let Err(err) = direct_tool_version(tool, &path_env) {
                doctor.check(tool, &err);
                doctor.block(Code::Toolchain, err);
            }
        }
    }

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
    match oracle_build_readiness(repo_root, bluffproof_bin.as_deref(), legacy_bin.as_deref()) {
        Ok(status) => doctor.check("Oracle", &status),
        Err(err) => {
            doctor.check("Oracle", &err);
            doctor.block(Code::Setup, err);
        }
    }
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
        match suite.check(&path_env) {
            Ok(()) => doctor.check(
                &format!("Suite {}", suite.name),
                &format!("{} ({})", suite.argv.join(" "), suite.cwd.display()),
            ),
            Err(err) => {
                doctor.check(&format!("Suite {}", suite.name), &err);
                doctor.block(Code::Setup, err);
            }
        }
    }
    doctor.verdict(repo_root, &toolchain)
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

fn doctor_pinned_toolchain(
    repo_root: &Path,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    toolchain: &str,
    doctor: &mut Doctor,
) {
    let mut elan = Command::new("elan");
    elan.env("PATH", path_env).current_dir(repo_root);
    if let Some(home) = elan_home {
        elan.env("ELAN_HOME", home);
    }
    match toolchain_installed(&mut elan, toolchain) {
        Ok(true) => {
            doctor.check("Toolchain", "installed");
            let elan_program = elan_home
                .map(|home| {
                    home.join("bin")
                        .join(format!("elan{}", env::consts::EXE_SUFFIX))
                })
                .filter(|path| path.is_file())
                .unwrap_or_else(|| PathBuf::from("elan"));
            if let Err(err) = toolchain_commands_run(&elan_program, elan_home, toolchain) {
                doctor.check("Toolchain", &err);
                doctor.block(Code::Toolchain, err);
            }
        }
        Ok(false) => {
            doctor.check("Toolchain", "not installed via elan");
            doctor.block(
                Code::Toolchain,
                format!(
                    "pinned toolchain {toolchain} is not installed. Run `bluffproof toolchain --local`."
                ),
            );
        }
        Err(err) => {
            doctor.check("Toolchain", &err);
            doctor.block(Code::Toolchain, err);
        }
    }
}

fn direct_tool_version(tool: &str, path_env: &OsStr) -> Result<(), String> {
    let mut cmd = Command::new(tool);
    cmd.env("PATH", path_env)
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::piped());
    match cmd.output() {
        Ok(output) if output.status.success() => Ok(()),
        Ok(output) => Err(format!("{tool} --version failed ({})", output.status)),
        Err(err) => Err(format!("cannot run {tool}: {err}")),
    }
}

fn toolchain_tools_available(path_env: &OsStr, repo_root: &Path, doctor: &mut Doctor) -> bool {
    let mut ready = true;
    for tool in ["lean", "lake"] {
        let found = command_in_path(Path::new(tool), path_env, repo_root);
        let status = if found { "available" } else { "missing" };
        doctor.check(tool, status);
        if !found {
            ready = false;
            doctor.block(
                Code::Toolchain,
                format!("{tool} is missing. Run `bluffproof toolchain --local`."),
            );
        }
    }
    ready
}

const ELAN_INSTALL: &str = include_str!("elan-install.sh");

pub(crate) fn run_toolchain(repo_root: &Path, scope: InstallScope) -> i32 {
    let toolchain = read_toolchain(repo_root);
    if let Err(err) = lake_policy::check_toolchain(&toolchain) {
        eprintln!("error: {err}");
        return 1;
    }
    let home = match scope {
        InstallScope::Local => match shared_elan_home() {
            Ok(shared) => Some(shared.unwrap_or_else(|| repo_root.join(".elan"))),
            Err(err) => {
                eprintln!("error: {err}");
                return Code::Toolchain.exit_code();
            }
        },
        InstallScope::Global => env::var_os("ELAN_HOME").map(PathBuf::from),
    };
    let default_home = env::var_os("HOME").map(|home| PathBuf::from(home).join(".elan"));
    let installed_elan = home
        .as_ref()
        .or(default_home.as_ref())
        .map(|home| {
            home.join("bin")
                .join(format!("elan{}", env::consts::EXE_SUFFIX))
        })
        .filter(|bin| bin.is_file());
    let path_env = env::var_os("PATH").unwrap_or_default();
    let elan_bin = installed_elan.or_else(|| {
        (scope == InstallScope::Global && command_in_path(Path::new("elan"), &path_env, repo_root))
            .then(|| PathBuf::from("elan"))
    });

    let resolved_home = home.clone().or(default_home.clone());
    if let Some(bin) = elan_bin {
        return finish_toolchain(&bin, resolved_home.as_deref(), &toolchain);
    }

    let Some(install_home) = home.or(default_home) else {
        eprintln!("error: HOME is not set, so elan has no install directory");
        return Code::Toolchain.exit_code();
    };
    if let Err(err) = install_elan(&install_home, &toolchain) {
        eprintln!("error: {err}");
        return Code::Toolchain.exit_code();
    }
    let bin = install_home
        .join("bin")
        .join(format!("elan{}", env::consts::EXE_SUFFIX));
    finish_toolchain(&bin, Some(&install_home), &toolchain)
}

/// Installs elan and `toolchain` with [`ELAN_INSTALL`], which only runs a release archive whose
/// SHA-256 matches the pinned one.
fn install_elan(home: &Path, toolchain: &str) -> Result<(), String> {
    let temp_dir = TempDirGuard::new("bluffproof-elan-init")?;
    let script = temp_dir.path().join("elan-install.sh");
    fs::write(&script, ELAN_INSTALL)
        .map_err(|err| format!("cannot write the elan installer script: {err}"))?;
    let mut cmd = Command::new("sh");
    cmd.arg(&script).arg(toolchain).env("ELAN_HOME", home);
    match cmd.status() {
        Ok(status) if status.success() => Ok(()),
        Ok(status) => Err(format!("installation failed ({status})")),
        Err(err) => Err(format!("failed to install {toolchain}: {err}")),
    }
}

fn apply_elan_env(cmd: &mut Command, home: Option<&Path>) {
    let Some(home) = home else {
        return;
    };
    cmd.env("ELAN_HOME", home);
    let mut path = home.join("bin").into_os_string();
    path.push(if cfg!(windows) { ";" } else { ":" });
    if let Some(existing) = env::var_os("PATH") {
        path.push(existing);
    }
    cmd.env("PATH", path);
}

/// Downloads the pinned toolchain when elan only recorded its name, then runs `lean` and `lake`.
fn finish_toolchain(bin: &Path, home: Option<&Path>, toolchain: &str) -> i32 {
    let mut elan = Command::new(bin);
    apply_elan_env(&mut elan, home);
    let listed = match toolchain_installed(&mut elan, toolchain) {
        Ok(listed) => listed,
        Err(err) => {
            eprintln!("error: {err}");
            return Code::Toolchain.exit_code();
        }
    };
    if listed && toolchain_commands_run(bin, home, toolchain).is_ok() {
        println!("{toolchain} is already installed.");
        return 0;
    }
    let mut install = Command::new(bin);
    apply_elan_env(&mut install, home);
    match install.args(["toolchain", "install", toolchain]).status() {
        Ok(status) if status.success() => {}
        Ok(status) => {
            eprintln!("error: installation failed ({status})");
            return Code::Toolchain.exit_code();
        }
        Err(err) => {
            eprintln!("error: failed to install {toolchain}: {err}");
            return Code::Toolchain.exit_code();
        }
    }
    if let Err(err) = toolchain_commands_run(bin, home, toolchain) {
        eprintln!("error: {err}");
        return Code::Toolchain.exit_code();
    }
    println!("Installed {toolchain}.");
    0
}

fn toolchain_commands_run(bin: &Path, home: Option<&Path>, toolchain: &str) -> Result<(), String> {
    for tool in ["lean", "lake"] {
        let mut cmd = Command::new(bin);
        apply_elan_env(&mut cmd, home);
        // elan passes a `--` on to the tool, which takes it for a file name.
        cmd.args(["run", toolchain, tool, "--version"])
            .stdout(Stdio::null())
            .stderr(Stdio::piped());
        match cmd.output() {
            Ok(output) if output.status.success() => {}
            Ok(output) => {
                let detail = String::from_utf8_lossy(&output.stderr);
                let detail = detail.trim();
                return Err(if detail.is_empty() {
                    format!("{tool} --version failed ({})", output.status)
                } else {
                    format!("{tool} --version failed: {detail}")
                });
            }
            Err(err) => return Err(format!("cannot run {tool}: {err}")),
        }
    }
    Ok(())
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

pub(crate) fn write_new_file(path: &Path, content: &str) -> Result<bool, String> {
    match OpenOptions::new().write(true).create_new(true).open(path) {
        Ok(mut file) => file
            .write_all(content.as_bytes())
            .map(|()| true)
            .map_err(|err| format!("failed writing {}: {err}", path.display())),
        Err(err) if err.kind() == ErrorKind::AlreadyExists => Ok(false),
        Err(err) => Err(format!("failed creating {}: {err}", path.display())),
    }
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
}

impl std::str::FromStr for InitLanguage {
    type Err = String;

    fn from_str(lang: &str) -> Result<Self, Self::Err> {
        match lang {
            "rust" => Ok(Self::Rust),
            "ts" => Ok(Self::TypeScript),
            "python" => Ok(Self::Python),
            _ => Err(format!(
                "unknown --lang {lang:?}; expected rust, ts, or python"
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
            .recv_timeout(Duration::from_secs(5))
            .unwrap_or_else(|err| {
                let _ = oracle.kill();
                panic!("no oracle reply for input {value} within 5 seconds: {err}")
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

const ORACLE_TIMEOUT_MS = 10_000;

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

ORACLE_TIMEOUT_SECONDS = 10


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

fn scaffold_parity(repo_root: &Path, slug: &str, language: InitLanguage) -> (PathBuf, String) {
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
    };
    (repo_root.join(path), template.replace("@slug@", slug))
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
    let pascal = match init_module_name(slug) {
        Ok(pascal) => pascal,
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

    let (parity_path, parity_content) = scaffold_parity(repo_root, slug, language);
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

    let mut created = Vec::new();
    let mut existing = Vec::new();
    for (path, content) in files {
        match create_dir_all_for(path).and_then(|()| write_new_file(path, content)) {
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

#[derive(Clone, Copy)]
enum ReportOutput {
    Main,
    Json,
    GitHub,
}

impl VerifyOptions {
    fn report_outputs(&self) -> impl Iterator<Item = (ReportOutput, &Path)> {
        [
            (ReportOutput::Main, self.output_path.as_deref()),
            (ReportOutput::Json, self.json_output_path.as_deref()),
            (ReportOutput::GitHub, self.github_output_path.as_deref()),
        ]
        .into_iter()
        .filter_map(|(kind, path)| path.map(|path| (kind, path)))
    }
}

fn report_destination(path: &Path) -> Result<PathBuf, String> {
    let path = std::path::absolute(path)
        .map_err(|err| format!("resolving report path {}: {err}", path.display()))?;
    Ok(canonical_target(&path).unwrap_or(path))
}

fn report_path_has_symlink_ancestor(path: &Path) -> bool {
    path.ancestors().skip(1).any(|ancestor| {
        let metadata = match fs::symlink_metadata(ancestor) {
            Ok(metadata) => metadata,
            Err(err) => return err.kind() != ErrorKind::NotFound,
        };
        metadata.is_symlink() && !is_system_path_alias(ancestor)
    })
}

fn is_system_path_alias(path: &Path) -> bool {
    cfg!(target_os = "macos")
        && matches!(path.to_str(), Some("/tmp" | "/var" | "/etc"))
        && fs::canonicalize(path).is_ok_and(|target| {
            path.strip_prefix("/")
                .is_ok_and(|suffix| target == Path::new("/private").join(suffix))
        })
}

fn report_input_refusal(path: &Path) -> String {
    format!(
        "refusing to write report output to verification input {}",
        path.display()
    )
}

fn report_file_metadata(path: &Path) -> Result<Option<fs::Metadata>, String> {
    match fs::symlink_metadata(path) {
        Ok(metadata) if metadata.is_file() => {
            #[cfg(unix)]
            {
                use std::os::unix::fs::MetadataExt as _;
                if metadata.nlink() > 1 || metadata.permissions().mode() & 0o111 != 0 {
                    return Err(report_input_refusal(path));
                }
            }
            Ok(Some(metadata))
        }
        Err(err) if err.kind() == ErrorKind::NotFound => Ok(None),
        _ => Err(report_input_refusal(path)),
    }
}

struct ProtectedBinaries {
    paths: BTreeSet<PathBuf>,
    #[cfg(unix)]
    identities: BTreeSet<(u64, u64)>,
}

impl ProtectedBinaries {
    fn resolve(root: &Path) -> Result<Self, String> {
        let overrides = ["BLUFFPROOF_ORACLE_BIN", "LEAN_ORACLE_BIN"]
            .into_iter()
            .filter_map(env::var_os)
            .filter_map(|raw| normalize_env_path(&raw));
        let built = ["bluffproof-oracle", "spec-oracle"].map(|name| {
            root.join(format!(
                "formal/.lake/build/bin/{name}{}",
                env::consts::EXE_SUFFIX
            ))
        });
        let paths = overrides
            .chain(built)
            .chain(env::current_exe().ok())
            .map(|path| report_destination(&path))
            .collect::<Result<BTreeSet<_>, _>>()?;
        #[cfg(unix)]
        let identities = paths
            .iter()
            .filter_map(|path| {
                fs::metadata(path)
                    .ok()
                    .filter(fs::Metadata::is_file)
                    .map(|metadata| file_identity(&metadata))
            })
            .collect();
        Ok(Self {
            paths,
            #[cfg(unix)]
            identities,
        })
    }

    fn contains(&self, path: &Path, metadata: Option<&fs::Metadata>) -> bool {
        if self.paths.contains(path) {
            return true;
        }
        #[cfg(unix)]
        {
            metadata.is_some_and(|meta| self.identities.contains(&file_identity(meta)))
        }
        #[cfg(not(unix))]
        {
            let _ = metadata;
            false
        }
    }
}

#[cfg(unix)]
fn file_identity(metadata: &fs::Metadata) -> (u64, u64) {
    use std::os::unix::fs::MetadataExt as _;
    (metadata.dev(), metadata.ino())
}

fn validate_report_outputs(
    root: &Path,
    opts: &VerifyOptions,
    plan: &SuitePlan,
) -> Result<(), String> {
    if opts.report_outputs().next().is_none() {
        return Ok(());
    }
    let root =
        fs::canonicalize(root).map_err(|err| format!("resolving {}: {err}", root.display()))?;
    let inputs = agents::input_paths(&root, opts.suites.config_path.as_deref())?
        .into_iter()
        .map(|path| report_destination(&path))
        .collect::<Result<BTreeSet<_>, _>>()?;
    let config = report_destination(
        plan.config_path
            .as_deref()
            .unwrap_or(&root.join(".bluffproof.toml")),
    )?;
    let resolved_formal = report_destination(&root.join("formal"))?;
    let resolved_lake = report_destination(&root.join("formal/.lake"))?;
    let binaries = ProtectedBinaries::resolve(&root)?;
    let suite_programs = report_suite_programs(&root, opts, plan)?;
    let mut seen = BTreeSet::new();
    let mut aliases = None;
    for (kind, raw_path) in opts.report_outputs() {
        let absolute = std::path::absolute(raw_path)
            .map_err(|err| format!("resolving report path {}: {err}", raw_path.display()))?;
        let refuse = || report_input_refusal(&absolute);
        let metadata = report_file_metadata(&absolute)?;
        if report_path_has_symlink_ancestor(&absolute) {
            return Err(refuse());
        }
        let path = canonical_target(&absolute).unwrap_or_else(|| absolute.clone());
        if !seen.insert(path.clone())
            || path.starts_with(&resolved_formal)
            || path.starts_with(&resolved_lake)
            || binaries.contains(&path, metadata.as_ref())
            || path == config
            || suite_programs.contains(&path)
        {
            return Err(refuse());
        }
        let mut in_inputs = false;
        for relative in inputs
            .iter()
            .filter_map(|input| path.strip_prefix(input).ok())
        {
            if is_protected_report_input(relative) {
                return Err(refuse());
            }
            in_inputs |= !agents::ignored_path(relative);
        }
        if in_inputs && !is_safe_report_file(&path, kind, opts) {
            return Err(refuse());
        }
        if let Some(metadata) = metadata {
            let identities = match &aliases {
                Some(identities) => identities,
                None => aliases.insert(agents::report_input_aliases(
                    &root,
                    opts.suites.config_path.as_deref(),
                    &is_protected_report_input,
                )?),
            };
            if identities.contains_alias(&path, &metadata) {
                return Err(refuse());
            }
        }
    }
    Ok(())
}

fn is_protected_report_input(relative: &Path) -> bool {
    [
        "specs",
        "src",
        "tests",
        "crates",
        "formal",
        ".agents",
        ".claude",
        ".codex",
        ".git",
        ".jj",
        ".elan",
        ".venv",
        "node_modules",
    ]
    .iter()
    .any(|dir| relative.starts_with(dir))
        || [
            "AGENTS.md",
            "CLAUDE.md",
            "GEMINI.md",
            "README.md",
            "CONTRIBUTING.md",
            "LICENSE",
        ]
        .iter()
        .any(|name| relative == Path::new(name))
}

fn report_suite_programs(
    root: &Path,
    opts: &VerifyOptions,
    plan: &SuitePlan,
) -> Result<BTreeSet<PathBuf>, String> {
    let all_suites = (opts.proof_only || !opts.suites.names.is_empty())
        .then(|| {
            SuitePlan::resolve(
                root,
                &SuiteOptions {
                    config_path: opts.suites.config_path.clone(),
                    ..SuiteOptions::default()
                },
                false,
            )
            .ok()
        })
        .flatten();
    let suites = &all_suites.as_ref().unwrap_or(plan).suites;
    let (path_env, _) = augmented_env(root)?;
    let mut programs = BTreeSet::new();
    for suite in suites {
        let program = suite.program();
        if program.file_name() != Some(program.as_os_str()) {
            programs.insert(report_destination(&suite.cwd.join(&program))?);
        }
        if let Some(resolved) =
            resolve_command_in_path(&program, suite.path_env(&path_env), &suite.cwd)
        {
            programs.insert(report_destination(&resolved)?);
        }
    }
    Ok(programs)
}

fn is_safe_report_file(path: &Path, kind: ReportOutput, opts: &VerifyOptions) -> bool {
    let basename = path.file_name().and_then(OsStr::to_str).unwrap_or_default();
    if matches!(
        basename,
        "Cargo.toml"
            | "Cargo.lock"
            | "package.json"
            | "package-lock.json"
            | "pnpm-lock.yaml"
            | "yarn.lock"
            | "pyproject.toml"
            | "uv.lock"
            | "poetry.lock"
            | "tsconfig.json"
            | "justfile"
            | "Makefile"
            | "mise.toml"
    ) || !matches!(
        path.extension().and_then(OsStr::to_str),
        Some("json" | "md" | "markdown" | "txt" | "log" | "out")
    ) {
        return false;
    }
    let metadata = match fs::metadata(path) {
        Ok(metadata) => metadata,
        Err(err) => return err.kind() == ErrorKind::NotFound,
    };
    if !metadata.is_file() {
        return false;
    }
    let Ok(source) = fs::read_to_string(path) else {
        return false;
    };
    match kind {
        ReportOutput::Json => is_bluffproof_json(&source),
        ReportOutput::Main if opts.format == OutputFormat::Json => is_bluffproof_json(&source),
        ReportOutput::Main => source.lines().next().is_none_or(|first| {
            first.starts_with("bluffproof verify PASSED: ")
                || first.starts_with("bluffproof verify FAILED: ")
                || first == opts.comment_marker
        }),
        ReportOutput::GitHub => {
            source.is_empty()
                || source.starts_with("status=passed\nexit-code=")
                || source.starts_with("status=failed\nexit-code=")
        }
    }
}

fn is_bluffproof_json(source: &str) -> bool {
    serde_json::from_str::<Value>(source).is_ok_and(|value| {
        value.get("oracleParity").is_some() && serde_json::from_value::<VerifyReport>(value).is_ok()
    })
}

fn reject_report_outputs(report: &mut VerifyReport, opts: &VerifyOptions, error: String) -> i32 {
    report.passed = false;
    report.preflight_failure = Some("Output");
    eprintln!("error: {error}");
    let code = diagnostics::conclude_late(report, Stage::Output, Code::ReportPath, &error);
    report.failure_excerpt = Some(error);
    if opts.format == OutputFormat::Json {
        println!("{}", report.to_json());
    }
    code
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
    };
    if let Err(err) = validate_report_outputs(repo_root, opts, plan.as_ref().unwrap_or(&fallback)) {
        return reject_report_outputs(&mut report, opts, err);
    }
    match plan {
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
        materialize_empty_lake_manifest(root, lake_config.as_ref().ok()).and_then(|()| snapshot())
    });
    let mut code = verify_project(root, opts, plan, &lake_config, report);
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
            let final_hash =
                agents::fingerprint_with(root, config_path, &[], lake_outputs.as_ref())?;
            require_snapshot(&before, &snapshot, lake_outputs.as_ref())?;
            stamp.persist(root, config_path, lake_outputs.as_ref(), &final_hash)?;
        }
        Ok(())
    })
}

/// What Lake writes when the package `buildDir` is not under `formal/.lake`, which the
/// fingerprint already skips. Lake 4 resolves `leanLibDir`, `nativeLibDir`, `binDir` and `irDir`
/// inside `buildDir`, and rewrites the files it accounts for there on every build, so the
/// snapshots and the stamp leave those files out. Every other file stays an input. An output
/// directory that holds Lake sources is an error, because leaving it out would hide an edit to
/// those sources.
fn lake_outputs(root: &Path, lakefile: &toml::Table) -> Result<Option<LakeOutputs>, String> {
    let formal_dir = root.join("formal");
    let package = toml::Value::Table(lakefile.clone());
    let raw = config_text(&package, "buildDir", ".lake/build", "the package")?;
    let mut build = formal_dir.clone();
    push_relative(&mut build, &raw, "the package `buildDir`")?;
    if build.starts_with(formal_dir.join(".lake")) {
        return Ok(None);
    }
    let output_dir = |key: &str, default: &str| {
        let mut dir = build.clone();
        push_relative(
            &mut dir,
            &config_text(&package, key, default, "the package")?,
            &format!("the package `{key}`"),
        )?;
        Ok::<_, String>(dir)
    };
    let lean_lib_dir = output_dir("leanLibDir", "lib/lean")?;
    let native_lib_dir = output_dir("nativeLibDir", "lib")?;
    let bin_dir = output_dir("binDir", "bin")?;
    let ir_dir = output_dir("irDir", "ir")?;
    let mut base = formal_dir.clone();
    push_relative(
        &mut base,
        &config_text(&package, "srcDir", ".", "the package")?,
        "the package",
    )?;
    let mut source_roots = vec![base.clone()];
    for kind in ["lean_lib", "lean_exe"] {
        for target in lake_targets(lakefile, kind) {
            let mut dir = base.clone();
            push_relative(
                &mut dir,
                &config_text(target, "srcDir", ".", "a Lake target")?,
                "a Lake target",
            )?;
            if !source_roots.contains(&dir) {
                source_roots.push(dir);
            }
        }
    }
    let outputs = [&lean_lib_dir, &native_lib_dir, &bin_dir, &ir_dir];
    let holds_sources = outputs.iter().any(|output| {
        std::iter::once(&formal_dir)
            .chain(&source_roots)
            .any(|dir| dir.starts_with(output))
            || files_under(output).is_some_and(|files| {
                files
                    .iter()
                    .any(|file| file.extension().is_some_and(|ext| ext == "lean"))
            })
    });
    if holds_sources {
        return Err(format!(
            "the package buildDir `{raw}` holds Lake sources, so verification cannot tell build outputs from source edits. Point buildDir at a directory without sources."
        ));
    }
    let mut files = lake_executables(lakefile, &bin_dir)?;
    files.extend(lake_native_libraries(
        lakefile,
        &native_lib_dir,
        &lean_lib_dir,
        &base,
    )?);
    let relative = |path: PathBuf| {
        path.strip_prefix(root)
            .map(Path::to_path_buf)
            .map_err(|_| format!("the Lake output {} is outside the project", path.display()))
    };
    Ok(Some(LakeOutputs {
        build_dir: relative(build)?,
        lean_lib_dir: relative(lean_lib_dir)?,
        ir_dir: relative(ir_dir)?,
        bin_dir: relative(bin_dir)?,
        native_lib_dir: relative(native_lib_dir)?,
        source_roots: source_roots
            .into_iter()
            .map(relative)
            .collect::<Result<_, _>>()?,
        files: files.into_iter().map(relative).collect::<Result<_, _>>()?,
    }))
}

fn lake_targets<'a>(
    lakefile: &'a toml::Table,
    kind: &str,
) -> impl Iterator<Item = &'a toml::Value> {
    lakefile
        .get(kind)
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
}

/// Every declared executable in `bin_dir`. `lake build` in verify builds all of them, not only
/// the oracle, so each one is a build output.
fn lake_executables(lakefile: &toml::Table, bin_dir: &Path) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    for exe in lake_targets(lakefile, "lean_exe") {
        let raw = config_text(exe, "name", "", "a Lake executable")?;
        let default = lake_name(&raw).map_or_else(|| raw.clone(), |parts| parts.join("-"));
        let mut path = bin_dir.to_path_buf();
        push_relative(
            &mut path,
            &config_text(exe, "exeName", &default, "a Lake executable")?,
            "a Lake executable `exeName`",
        )?;
        let mut path = path.into_os_string();
        path.push(env::consts::EXE_SUFFIX);
        files.push(PathBuf::from(path));
    }
    Ok(files)
}

/// The static and shared library of each declared library in `native_lib_dir`, and the shared
/// library in `lean_lib_dir` of each module that belongs to a library with `precompileModules`,
/// named the way `Lake/Config/LeanLib.lean` and `Module.lean` name them. `base` is the package
/// `srcDir`. A package name Lake cannot parse accounts for none, so those files stay inputs.
fn lake_native_libraries(
    lakefile: &toml::Table,
    native_lib_dir: &Path,
    lean_lib_dir: &Path,
    base: &Path,
) -> Result<Vec<PathBuf>, String> {
    let package = toml::Value::Table(lakefile.clone());
    let raw_package = config_text(&package, "name", "", "the package")?;
    let Some(package_id) = lake_name(&raw_package).map(|parts| parts.join(".")) else {
        return Ok(Vec::new());
    };
    let prefix = format!("{}_", mangle_text(&package_id));
    let shared = env::consts::DLL_EXTENSION;
    let lib_prefixes: &[&str] = if cfg!(windows) {
        &["", "lib"]
    } else {
        &["lib"]
    };
    let mut files = Vec::new();
    // `LeanLib.precompileModules` in Lake v4.36 is the package flag or the library's own.
    let package_precompiled = package.get("precompileModules") == Some(&toml::Value::Boolean(true));
    for lib in lake_targets(lakefile, "lean_lib") {
        let raw = config_text(lib, "name", "", "a Lake library")?;
        if package_precompiled || lib.get("precompileModules") == Some(&toml::Value::Boolean(true))
        {
            let mut src_dir = base.to_path_buf();
            push_relative(
                &mut src_dir,
                &config_text(lib, "srcDir", ".", "a Lake target")?,
                "a Lake target",
            )?;
            for module in LibraryModules::of(lib, &raw)
                .map(|modules| modules.under(&src_dir))
                .unwrap_or_default()
            {
                files
                    .push(lean_lib_dir.join(format!("{}.{shared}", mangle_name(&module, &prefix))));
            }
        }
        let configured = config_text(lib, "libName", "", "a Lake library")?;
        let name = if configured.is_empty() {
            let Some(parts) = lake_name(&raw) else {
                continue;
            };
            mangle_name(&parts, &prefix)
        } else {
            configured
        };
        for lib_prefix in lib_prefixes {
            for file in [
                format!("{lib_prefix}{name}.a"),
                format!("{lib_prefix}{name}.a.export"),
                format!("{lib_prefix}{name}.{shared}"),
            ] {
                let mut path = native_lib_dir.to_path_buf();
                push_relative(&mut path, &file, "a Lake library `libName`")?;
                files.push(path);
            }
        }
    }
    Ok(files)
}

/// A Lake library's `roots` and `globs`, which decide the modules it holds: those
/// `LeanLibConfig.isBuildableModule` accepts, the predicate `LeanLib.findModule?` uses in Lake
/// v4.36.
struct LibraryModules {
    roots: Vec<Vec<String>>,
    globs: Vec<(Vec<String>, ModuleGlob)>,
}

#[derive(Clone, Copy)]
enum ModuleGlob {
    One,
    Submodules,
    AndSubmodules,
}

impl LibraryModules {
    /// The configuration of `lib`, named `raw`, or `None` when a root or glob is not a name Lake
    /// would parse, so its module libraries stay inputs.
    fn of(lib: &toml::Value, raw: &str) -> Option<Self> {
        let names = |key: &str, default: Vec<String>| match lib.get(key) {
            None => Some(default),
            Some(toml::Value::Array(items)) => items
                .iter()
                .map(|item| item.as_str().map(str::to_owned))
                .collect(),
            Some(_) => None,
        };
        let roots = names("roots", vec![raw.to_owned()])?;
        let globs = names("globs", roots.clone())?;
        Some(Self {
            roots: roots
                .iter()
                .map(|root| lake_name(root))
                .collect::<Option<_>>()?,
            globs: globs
                .iter()
                .map(|glob| {
                    let (name, kind) = if let Some(name) = glob.strip_suffix(".+") {
                        (name, ModuleGlob::Submodules)
                    } else if let Some(name) = glob.strip_suffix(".*") {
                        (name, ModuleGlob::AndSubmodules)
                    } else {
                        (glob.as_str(), ModuleGlob::One)
                    };
                    Some((lake_name(name)?, kind))
                })
                .collect::<Option<_>>()?,
        })
    }

    fn holds(&self, module: &[String]) -> bool {
        let matched = |module: &[String]| {
            self.globs.iter().any(|(name, kind)| match kind {
                ModuleGlob::One => module == name.as_slice(),
                ModuleGlob::Submodules => module.len() > name.len() && module.starts_with(name),
                ModuleGlob::AndSubmodules => module.starts_with(name),
            })
        };
        matched(module)
            || self
                .roots
                .iter()
                .any(|root| module.starts_with(root) && matched(root))
    }

    /// The modules with a source under `src_dir` that the library holds.
    fn under(&self, src_dir: &Path) -> Vec<Vec<String>> {
        let mut modules = Vec::new();
        for source in files_under(src_dir).unwrap_or_default() {
            let Ok(relative) = source.strip_prefix(src_dir) else {
                continue;
            };
            let parts = relative
                .components()
                .map(|part| part.as_os_str().to_str())
                .collect::<Option<Vec<_>>>();
            let Some(mut parts) = parts.filter(|parts| !parts.contains(&".lake")) else {
                continue;
            };
            let Some(stem) = parts.pop().and_then(|file| file.strip_suffix(".lean")) else {
                continue;
            };
            let module = parts
                .into_iter()
                .chain([stem])
                .map(str::to_owned)
                .collect::<Vec<_>>();
            if self.holds(&module) {
                modules.push(module);
            }
        }
        modules
    }
}

/// `String.Internal.mangle` in Lean 4 `Lean/Compiler/NameMangling.lean`.
fn mangle_text(text: &str) -> String {
    use std::fmt::Write as _;
    let mut mangled = String::new();
    for ch in text.chars() {
        let code = u32::from(ch);
        if ch.is_ascii_alphanumeric() {
            mangled.push(ch);
        } else if ch == '_' {
            mangled.push_str("__");
        } else if code < 0x100 {
            let _ = write!(mangled, "_x{code:02x}");
        } else if code < 0x1_0000 {
            let _ = write!(mangled, "_u{code:04x}");
        } else {
            let _ = write!(mangled, "_U{code:08x}");
        }
    }
    mangled
}

/// `checkDisambiguation` in `NameMangling.lean`: whether a mangled component could be read as
/// the escape that ends the component before it.
fn mangled_needs_disambiguation(mangled: &str) -> bool {
    let rest = mangled.trim_start_matches('_').as_bytes();
    let hex = |digits: usize| {
        rest.len() > digits
            && rest[1..=digits]
                .iter()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(byte))
    };
    match rest.first() {
        None => true,
        Some(b'x') => hex(2),
        Some(b'u') => hex(4),
        Some(b'U') => hex(8),
        Some(byte) => byte.is_ascii_digit(),
    }
}

/// `Name.mangle` in `NameMangling.lean` for a name of string components.
fn mangle_name(parts: &[String], prefix: &str) -> String {
    let mut mangled = prefix.to_owned();
    for (index, part) in parts.iter().enumerate() {
        let text = mangle_text(part);
        let ambiguous = mangled_needs_disambiguation(&text);
        match index.checked_sub(1).map(|previous| &parts[previous]) {
            None if ambiguous => mangled.push_str("00"),
            None => {}
            Some(previous) if ambiguous || previous.ends_with('_') => mangled.push_str("_00"),
            Some(_) => mangled.push('_'),
        }
        mangled.push_str(&text);
    }
    mangled
}

/// Every file under `dir`, without following symlinks. `None` when `dir` does not exist.
fn files_under(dir: &Path) -> Option<Vec<PathBuf>> {
    let mut files = Vec::new();
    let mut pending = vec![dir.to_path_buf()];
    let mut found_root = false;
    while let Some(current) = pending.pop() {
        let Ok(entries) = fs::read_dir(&current) else {
            continue;
        };
        found_root = true;
        for entry in entries.flatten() {
            match entry.file_type() {
                Ok(kind) if kind.is_dir() => pending.push(entry.path()),
                Ok(_) => files.push(entry.path()),
                Err(_) => {}
            }
        }
    }
    found_root.then_some(files)
}

fn snapshot_excluding_lake_outputs(
    root: &Path,
    config_path: Option<&Path>,
    outputs: &[PathBuf],
    lake_outputs: Option<&LakeOutputs>,
) -> Result<agents::InputSnapshot, String> {
    agents::snapshot_with(root, config_path, outputs, lake_outputs)
}

/// Fails with `INPUTS_CHANGED` and the changed inputs when `snapshot` no longer matches
/// `expected`. A file in the Lake `buildDir` gets a note, because there it is usually one Lake
/// wrote that verification does not know about, such as a Windows `.pdb`.
fn require_snapshot(
    expected: &agents::InputSnapshot,
    snapshot: &impl Fn() -> Result<agents::InputSnapshot, String>,
    lake_outputs: Option<&LakeOutputs>,
) -> Result<(), String> {
    const SHOWN: usize = 5;
    let current = snapshot()?;
    if current.fingerprint == expected.fingerprint {
        return Ok(());
    }
    let changes = expected.changes(&current);
    if changes.is_empty() {
        return Err(INPUTS_CHANGED.into());
    }
    let mut named = changes
        .iter()
        .take(SHOWN)
        .map(|path| match lake_outputs {
            Some(outputs) if path.starts_with(&outputs.build_dir) => format!(
                "`{}` (in the Lake buildDir `{}`, but not a file verification knows Lake writes)",
                path.display(),
                outputs.build_dir.display()
            ),
            _ => format!("`{}`", path.display()),
        })
        .collect::<Vec<_>>();
    if changes.len() > SHOWN {
        named.push(format!("and {} more", changes.len() - SHOWN));
    }
    Err(format!("{INPUTS_CHANGED} Changed: {}.", named.join(", ")))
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
        write_new_file(&path, &empty_lake_manifest(&name)?)?;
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
    report.toolchain_path = commands[0].as_ref().map(|path| path.display().to_string());
    report.toolchain_in_project = in_project.then_some(true);
    Ok((path_env, elan_home, lean_path))
}

/// The top of the Git repository that holds the project, or the project directory outside of one.
fn project_top(repo_root: &Path) -> PathBuf {
    Repository::find(repo_root).map_or_else(|_| repo_root.to_path_buf(), |(found, _)| found.top)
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
    let Some((_fresh, gates)) = lean_gates_in_place(
        repo_root,
        opts,
        lakefile,
        &lean_path,
        elan_home.as_deref(),
        report,
    ) else {
        return 1;
    };
    note_toolchain(repo_root, &gates.tools, report);
    if opts.proof_only {
        report.passed = true;
        return 0;
    }
    let inputs = match plan_parity_inputs(repo_root, plan, &gates) {
        Ok(inputs) => inputs,
        Err(err) => return parity_failed(report, err),
    };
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
    let bluffproof_bin = env::var_os("BLUFFPROOF_ORACLE_BIN");
    let legacy_bin = env::var_os("LEAN_ORACLE_BIN");
    let oracle = parity_oracle_binary(
        &gates.oracle,
        bluffproof_bin.as_deref(),
        legacy_bin.as_deref(),
    );
    let override_used = oracle
        .as_ref()
        .ok()
        .filter(|o| o.override_var.is_some())
        .cloned();
    if let Some(oracle) = &override_used {
        report.oracle_override_unmatched = !matches_built_oracle(oracle, &gates.oracle);
        if plan.require_suites && !plan.suites.is_empty() && report.oracle_override_unmatched {
            mark_oracle_override(report, oracle);
            return parity_failed(report, unmatched_override_error(oracle, &gates.oracle));
        }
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
    if let Some(oracle) = &override_used {
        if report.suites.is_empty() {
            report.oracle_override_unmatched = false;
        } else {
            mark_oracle_override(report, oracle);
        }
    }
    code
}

fn plan_parity_inputs(
    repo_root: &Path,
    plan: &SuitePlan,
    gates: &LeanGateResult,
) -> Result<ParityInputs, String> {
    if plan.suites.is_empty() {
        return Ok(ParityInputs::default());
    }
    ParityInputs::plan(
        repo_root,
        &gates.checked.features,
        &gates.checked.all_slugs,
        |sampled| {
            inputs::model_constants(sampled, |modules| {
                gates
                    .tools
                    .run_lean(inputs::EXTRACTOR, modules, "the model constant extractor")
            })
        },
    )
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
    opts: &VerifyOptions,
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
    let gates = run_lean_gates(
        fresh.as_ref().map_or(repo_root, fresh::FreshProject::root),
        opts,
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
    oracle: Result<OracleTarget, String>,
    tools: LeanTools,
    /// Holds the oracle and the modules of saved proofs until the suites are done.
    cache: Option<ProofCache>,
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

fn empty_suite_parity(require_suites: bool, report: &mut VerifyReport) -> i32 {
    if require_suites {
        report.oracle_parity = GateStatus::Failed;
        report.failure_excerpt = Some(
            "no differential test suites were selected (--require-suites or require_suites)".into(),
        );
        return 1;
    }
    report.oracle_parity = GateStatus::Pending;
    report.passed = true;
    0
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
        return empty_suite_parity(plan.require_suites, report);
    }

    let mut aliases = BTreeMap::new();
    for feature in features {
        let slug = feature.slug.as_str();
        aliases.insert(slug, slug);
        aliases.insert(strip_numeric_prefix(slug), slug);
    }
    if let Err(err) = check_cargo_targets(root, features) {
        return parity_failed(report, err);
    }
    let suite_runs =
        match plan_suite_requirements(&plan.suites, specs, &aliases, plan.filtered_by_name) {
            Ok(runs) => runs,
            Err(err) => {
                return parity_failed(report, err);
            }
        };
    let active_slugs: BTreeSet<&str> = specs.all_slugs.iter().map(String::as_str).collect();
    if let Err(err) = gherkin::harness::check_no_orphan_harnesses(root, &active_slugs) {
        return parity_failed(report, err);
    }
    if suite_runs.is_empty() {
        return empty_suite_parity(plan.require_suites, report);
    }
    let mut covered_features = Vec::new();
    let mut seen_covered = BTreeSet::new();
    for (_, requirements) in &suite_runs {
        for &feature in &requirements.targets {
            if seen_covered.insert(feature.slug.as_str()) {
                covered_features.push(feature);
            }
        }
    }
    if !covered_features.is_empty()
        && let Err(err) = gherkin::harness::check_production_adapters(
            root,
            &covered_features,
            plan.config_path.as_deref(),
        )
    {
        return parity_failed(report, err);
    }

    let oracle = match oracle_bin.and_then(|binary| TrustedOracle::new(root, binary)) {
        Ok(oracle) => oracle,
        Err(err) => return parity_failed(report, err),
    };
    let runs = run_in_order(&suite_runs, plan.max_parallel, |(suite, requirements)| {
        run_suite(suite, &oracle, path_env, elan_home, requirements)
    });
    let mut tested = BTreeSet::new();
    for (mut entry, observed) in runs {
        report.suite_facts.insert(
            entry.language.clone(),
            SuiteFacts {
                failing: observed.failing.clone(),
                exited_zero: observed.exited_zero,
            },
        );
        for note in save_failing_inputs(root, features, &observed.failing) {
            entry.detail.push('\n');
            entry.detail.push_str(&note);
        }
        count_comparisons(report, specs, &observed.compared);
        tested.extend(observed.tested);
        report.suites.push(entry);
    }

    report.uncompared = uncompared(specs, report);
    let all_suites_ok = report.suites.iter().all(|s| s.passed);
    if all_suites_ok
        && !plan.filtered_by_name
        && let Err(err) = check_generated_tests_ran(root, features, &tested)
    {
        return parity_failed(report, err);
    }
    report.oracle_parity = if all_suites_ok {
        GateStatus::Passed
    } else {
        GateStatus::Failed
    };
    report.passed = all_suites_ok;

    if !report.passed && report.failure_excerpt.is_none() {
        let details = report
            .suites
            .iter()
            .filter(|s| !s.passed)
            .map(|s| format!("{}\n{}", suite_failure_header(s), s.detail))
            .collect::<Vec<_>>()
            .join("\n\n");
        report.failure_excerpt = Some(details);
    }

    i32::from(!report.passed)
}

/// The specs that no passing suite compared, which `--suite` allows. A module that only supports
/// other specs needs no comparison.
fn uncompared(specs: ParityFeatures<'_>, report: &VerifyReport) -> Vec<String> {
    let classic = specs.classic_scope.into_iter().flat_map(|classic| {
        classic
            .selected
            .iter()
            .filter(|stem| !classic.support.contains(*stem))
    });
    let expected: BTreeSet<_> = specs
        .selected
        .iter()
        .map(|feature| &feature.module)
        .chain(classic)
        .map(|stem| format_spec_module_name(stem))
        .collect();
    report
        .specs
        .iter()
        .filter(|spec| spec.comparisons == 0 && expected.contains(&spec.module_name))
        .map(|spec| spec.module_name.clone())
        .collect()
}

/// Adds what a passing suite compared to the report and to the spec each route evaluates.
fn count_comparisons(
    report: &mut VerifyReport,
    specs: ParityFeatures<'_>,
    compared: &BTreeMap<String, usize>,
) {
    for (route, count) in compared {
        report.comparisons += count;
        let feature = specs.selected.iter().find(|feature| feature.slug == *route);
        let owner = feature.map(|feature| feature.module.as_str()).or_else(|| {
            let routes = &specs.classic_scope?.routes.routes;
            routes.get(route)?.as_deref()
        });
        let module = owner.map(format_spec_module_name);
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

/// Fails when a generated parity test exists that no suite ran, such as the Rust test of a
/// project whose `[suites]` table only names TypeScript.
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
    let mut all_aliases = BTreeMap::new();
    for slug in specs.all_slugs {
        all_aliases.insert(slug.as_str(), slug.as_str());
        all_aliases.insert(strip_numeric_prefix(slug.as_str()), slug.as_str());
    }
    let mut covered = BTreeSet::new();
    let mut covered_classic = BTreeSet::new();
    let mut planned = Vec::with_capacity(suites.len());
    for suite in suites {
        let targets: Vec<_> = specs
            .selected
            .iter()
            .filter(|feature| {
                suite
                    .spec
                    .as_deref()
                    .is_none_or(|spec| aliases.get(spec) == Some(&feature.slug.as_str()))
            })
            .collect();
        if let Some(spec) = suite.spec.as_deref()
            && let Some(&full_slug) = all_aliases.get(spec)
            && targets.is_empty()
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
        for feature in &targets {
            covered.insert(feature.slug.as_str());
        }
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
    if (!filtered_by_name || specs.filtered_by_spec)
        && let Some(uncovered) = specs
            .selected
            .iter()
            .find(|feature| !covered.contains(feature.slug.as_str()))
    {
        return Err(format!(
            "no selected parity suite covers feature {:?}",
            uncovered.slug
        ));
    }
    // With no suite selected at all, `run_parity` reports the empty selection instead.
    if (!filtered_by_name || specs.filtered_by_spec)
        && !planned.is_empty()
        && let Some(classic) = specs.classic_scope
        && let Some(uncovered) = classic
            .selected
            .iter()
            .find(|stem| !covered_classic.contains(*stem) && !classic.support.contains(*stem))
    {
        return Err(format!(
            "no selected parity suite covers spec {uncovered:?}"
        ));
    }
    Ok(planned)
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
    repo_root: &Path,
    opts: &VerifyOptions,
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
    let dependencies = packages.as_deref().unwrap_or_default().iter().skip(1);
    let scanned = scan_forbidden_tokens_with_main(&formal_dir, &main_path)
        .and_then(|()| dependencies.into_iter().try_for_each(scan_dependency));
    if let Err(err) = scanned {
        report.forbidden_scan = GateStatus::Failed;
        report.failure_excerpt = Some(format!("Forbidden Lean construct scan failed:\n{err}"));
        return None;
    }
    report.forbidden_scan = GateStatus::Passed;

    let preflight_specs = preflight_specs_dir(&formal_dir, lakefile.as_ref().ok());
    let checked = match gherkin::compiler::verify_features(
        repo_root,
        &preflight_specs,
        spec_filter,
        opts.suites.config_path.as_deref(),
    ) {
        Ok(features) => features,
        Err(err) => {
            let cause = lakefile
                .as_ref()
                .ok()
                .and_then(|lakefile| relocated_feature_layout(repo_root, lakefile, &oracle));
            report.failure_excerpt = Some(match cause {
                Some(cause) => format!("Spec discovery failed:\n{err}\n{cause}"),
                None => format!("Spec discovery failed:\n{err}"),
            });
            report.failure = Some(err);
            return None;
        }
    };
    report.openspec.clone_from(&checked.openspec);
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
    let discovered = specs_source_dir(&formal_dir, lakefile).and_then(|specs_root| {
        discover_specs(&formal_dir, &specs_root, spec_filter).map(|specs| (specs_root, specs))
    });
    let (specs_root, specs) = match discovered {
        Ok(found) => found,
        Err(err) => {
            report.failure_excerpt = Some(format!("Spec discovery failed:\n{err}"));
            return None;
        }
    };
    report.specs_total = specs.len();
    if spec_filter.is_some() {
        report.not_run.specs = specs_left_out(&formal_dir, &specs_root, &specs);
    }

    let entry = oracle.as_ref().ok().map(|target| target.module.clone());
    let check = LeanCheck {
        repo_root,
        packages: &packages,
        specs: &specs,
        blocks: &checked.blocks,
        entry: entry.as_deref(),
        entry_path: &main_path,
        lakefile,
        filtered: spec_filter.is_some(),
    };
    let tool_env = (path_env, elan_home);
    let proofs =
        reuse_or_check_proofs(&check, lakefile, opts, tool_env, &mut oracle, cache, report)?;

    replay_scenarios(&formal_dir, &oracle, &checked.features, report)?;
    if let Err(err) = cache.keep(&check, opts, &proofs.0, &proofs.1) {
        return save_proofs_failed(report, &err);
    }

    Some(finish_lean_gates(
        repo_root,
        &specs_root,
        checked,
        &specs,
        proofs,
        oracle,
        report,
    ))
}

/// Takes the results of the build, the kernel check and the audits from the proof cache, or runs
/// these stages.
fn reuse_or_check_proofs(
    check: &LeanCheck<'_>,
    lakefile: &toml::Table,
    opts: &VerifyOptions,
    (path_env, elan_home): (&OsStr, Option<&Path>),
    oracle: &mut Result<OracleTarget, String>,
    cache: &mut ProofCache,
    report: &mut VerifyReport,
) -> Option<(SpecAxioms, LeanTools)> {
    match cache.find(check, opts, (path_env, elan_home), oracle) {
        Ok(Some(hit)) => {
            report.lake_build = GateStatus::Passed;
            report.kernel_check = GateStatus::Passed;
            report.axiom_audit = GateStatus::Passed;
            return Some((hit.axioms, hit.tools));
        }
        Ok(None) => {}
        Err(err) => return save_proofs_failed(report, &err),
    }
    let formal_dir = check.repo_root.join("formal");
    let sources = match source_check::run(check, path_env, elan_home) {
        Ok(sources) => sources,
        Err(err) => {
            report.forbidden_scan = GateStatus::Failed;
            report.failure_excerpt = Some(format!("Forbidden Lean construct scan failed:\n{err}"));
            return None;
        }
    };
    let built = build_modules(&formal_dir, lakefile, check.specs, path_env, elan_home);
    if let Err(err) = built {
        report.lake_build = GateStatus::Failed;
        report.failure_excerpt = Some(format!("lake build --wfail failed:\n{err}"));
        return None;
    }
    report.lake_build = GateStatus::Passed;
    cache.built(check.packages, oracle);
    run_proof_checks(check, &sources, path_env, elan_home, report)
}

fn build_modules(
    formal_dir: &Path,
    lakefile: &toml::Table,
    specs: &[DiscoveredSpec],
    path_env: &OsStr,
    elan_home: Option<&Path>,
) -> Result<(), String> {
    let mut targets = lake_build_targets(lakefile);
    // Every audited module is a target of its own, so none can be read from an older build.
    for spec in specs {
        push_unique_target(&mut targets, &format!("+{}", spec.module_name));
        push_unique_target(&mut targets, &format!("+{}", spec.check_module()));
    }
    one_source_per_module(formal_dir, lakefile)?;
    run_lake_build(formal_dir, path_env, elan_home, &targets)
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
    entry: Option<&'a str>,
    /// The file of the oracle entry.
    entry_path: &'a Path,
    lakefile: &'a toml::Table,
    /// Whether `--spec` limits the run.
    filtered: bool,
}

/// Audits the built modules and replays them through the kernel. The audit runs first because it
/// lists the modules to replay.
fn run_proof_checks(
    check: &LeanCheck<'_>,
    sources: &source_check::CheckedSources,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    report: &mut VerifyReport,
) -> Option<(SpecAxioms, LeanTools)> {
    let audit_failed = |report: &mut VerifyReport, message: String| {
        report.axiom_audit = GateStatus::Failed;
        report.failure_excerpt = Some(message);
    };
    let audited = LeanTools::resolve(check.repo_root, check.packages, path_env, elan_home)
        .and_then(|tools| {
            tools.check_module_roots()?;
            let output = tools.audit(check.specs, check.entry)?;
            let records = parse_audit(&output, check.specs.len())?;
            sources.cover(&records.modules)?;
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
    if let Err(err) = tools.check_kernel(&records.modules, check.filtered) {
        report.kernel_check = GateStatus::Failed;
        report.failure_excerpt = Some(format!("leanchecker failed:\n{err}"));
        return None;
    }
    report.kernel_check = GateStatus::Passed;

    let result = verify_audit(check.blocks, check.specs, &records)
        .and_then(|map| check_meaning(&tools, check, sources, &records).map(|()| map));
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

/// The meaning check loads the project's Lean extensions, so it runs in a process of its own after
/// the main audit has passed, and its output can only fail the run.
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
    let exes = lakefile
        .get("lean_exe")
        .and_then(toml::Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or_default();
    let exe = ORACLE_TARGETS
        .iter()
        .find_map(|wanted| {
            exes.iter()
                .find(|exe| lake_name_is(exe.get("name").and_then(toml::Value::as_str), &[wanted]))
        })
        .ok_or(
            "the Lake configuration declares no `bluffproof-oracle` or `spec-oracle` executable",
        )?;
    let package = toml::Value::Table(lakefile.clone());
    let raw_name = config_text(exe, "name", "", "the oracle executable")?;
    let name_parts = lake_name(&raw_name)
        .ok_or_else(|| format!("cannot resolve the oracle executable name `{raw_name}`"))?;
    let name = name_parts.join(".");
    let owner = format!("the `{name}` executable");
    let root = config_text(exe, "root", &raw_name, &owner)?;
    let mut entry = PathBuf::from("formal");
    push_relative(
        &mut entry,
        &config_text(&package, "srcDir", ".", "the package")?,
        &owner,
    )?;
    push_relative(
        &mut entry,
        &config_text(exe, "srcDir", ".", &owner)?,
        &owner,
    )?;
    let parts = lake_name(&root)
        .filter(|parts| {
            parts
                .iter()
                .all(|part| part != "." && part != ".." && !part.contains(['/', '\\']))
        })
        .ok_or_else(|| format!("cannot resolve the root module `{root}` of {owner}"))?;
    for part in &parts[..parts.len() - 1] {
        entry.push(part);
    }
    entry.push(format!("{}.lean", parts[parts.len() - 1]));
    let on_disk = formal_dir.join(entry.strip_prefix("formal").unwrap_or(&entry));
    if !on_disk.is_file() {
        return Err(format!(
            "the root module `{root}` of {owner} has no source file at {}",
            entry.display()
        ));
    }
    let mut binary = formal_dir.to_path_buf();
    push_relative(
        &mut binary,
        &config_text(&package, "buildDir", ".lake/build", "the package")?,
        &owner,
    )?;
    push_relative(
        &mut binary,
        &config_text(&package, "binDir", "bin", "the package")?,
        &owner,
    )?;
    let exe_name = config_text(exe, "exeName", &name_parts.join("-"), &owner)?;
    let artifact = |raw: &str, owner: &str| {
        let mut path = binary.clone();
        push_relative(&mut path, raw, owner)?;
        Ok::<_, String>(path)
    };
    let exe_path = artifact(&exe_name, &owner)?;
    // Lake writes both executables to the same path, so the artifact could be the other target.
    // `./x` and `x` name the same file, so the artifact paths are compared, not the raw names.
    // Names that differ only in case name the same file on a case-insensitive filesystem, the
    // macOS and Windows default, so they collide on every host.
    let folded = |path: &Path| path.to_string_lossy().to_lowercase();
    let exe_key = folded(&exe_path);
    for other in exes.iter().filter(|other| !std::ptr::eq(*other, exe)) {
        let other_raw = config_text(other, "name", "", "a Lake executable")?;
        let other_default =
            lake_name(&other_raw).map_or_else(|| other_raw.clone(), |p| p.join("-"));
        let other_exe = config_text(other, "exeName", &other_default, "a Lake executable")?;
        if folded(&artifact(&other_exe, "a Lake executable `exeName`")?) == exe_key {
            return Err(format!(
                "the `{name}` and `{}` executables share the executable name `{exe_name}`, so parity cannot tell which one Lake wrote to `{exe_name}`. Give each a distinct `exeName`.",
                lake_name(&other_raw).map_or(other_raw.clone(), |p| p.join("."))
            ));
        }
    }
    let mut binary = exe_path.into_os_string();
    binary.push(env::consts::EXE_SUFFIX);
    Ok(OracleTarget {
        name,
        module: parts
            .iter()
            .map(|part| canonical_lean_ident_segment(part))
            .collect::<Vec<_>>()
            .join("."),
        entry,
        binary: PathBuf::from(binary),
    })
}

/// The `Specs` directory Lake builds: inside the package `srcDir` and the `srcDir` of the library
/// whose name, roots or globs select `Specs`. Libraries that disagree are an error, because the
/// proofs audited must be the ones Lake compiles.
fn specs_source_dir(formal_dir: &Path, lakefile: &toml::Table) -> Result<PathBuf, String> {
    let package = toml::Value::Table(lakefile.clone());
    let mut base = formal_dir.to_path_buf();
    push_relative(
        &mut base,
        &config_text(&package, "srcDir", ".", "the package")?,
        "the package",
    )?;
    let mut dirs = BTreeSet::new();
    for lib in lakefile
        .get("lean_lib")
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
    {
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
            let mut dir = base.clone();
            push_relative(&mut dir, &config_text(lib, "srcDir", ".", &owner)?, &owner)?;
            let specs = dir.join("Specs");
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
    repo_root: &Path,
    specs_root: &Path,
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
        oracle,
        tools,
        cache: None,
    }
}

fn render_verify(report: &VerifyReport, opts: &VerifyOptions) -> String {
    match opts.format {
        OutputFormat::Human => render_human(report),
        OutputFormat::Json => report.to_json(),
        OutputFormat::Markdown | OutputFormat::PrComment => {
            render_pr_comment(report, &opts.comment_marker)
        }
    }
}

fn write_verify_outputs(
    report: &VerifyReport,
    opts: &VerifyOptions,
    code: i32,
    rendered: &str,
    append_github: bool,
) -> Result<(), String> {
    let mut errors = Vec::new();
    for (kind, path) in opts.report_outputs() {
        let result = match kind {
            ReportOutput::Main => agents::write_atomic(path, rendered.as_bytes()),
            ReportOutput::Json => agents::write_atomic(path, report.to_json().as_bytes()),
            ReportOutput::GitHub if append_github => create_dir_all_for(path).and_then(|()| {
                let contents = render_github_output(report, code, opts.output_path.as_deref());
                OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(path)
                    .and_then(|mut file| file.write_all(contents.as_bytes()))
                    .map_err(|err| format!("failed appending to {}: {err}", path.display()))
            }),
            ReportOutput::GitHub => continue,
        };
        if let Err(err) = result {
            errors.push(err);
        }
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors.join("\n"))
    }
}

fn github_output_length(path: Option<&Path>) -> Result<Option<u64>, String> {
    let Some(path) = path else { return Ok(None) };
    match fs::metadata(path) {
        Ok(metadata) => Ok(Some(metadata.len())),
        Err(err) if err.kind() == ErrorKind::NotFound => Ok(None),
        Err(err) => Err(format!("reading {}: {err}", path.display())),
    }
}

fn restore_github_output(path: Option<&Path>, length: Option<u64>) -> Result<(), String> {
    let Some(path) = path else { return Ok(()) };
    let restored = if let Some(length) = length {
        OpenOptions::new()
            .write(true)
            .open(path)
            .and_then(|file| file.set_len(length))
    } else {
        match fs::remove_file(path) {
            Err(err) if err.kind() == ErrorKind::NotFound => Ok(()),
            result => result,
        }
    };
    restored.map_err(|err| format!("restoring {}: {err}", path.display()))
}

fn finalize_verify(
    report: &mut VerifyReport,
    opts: &VerifyOptions,
    mut code: i32,
    persist: impl FnOnce() -> Result<(), String>,
) -> i32 {
    let mut rendered = render_verify(report, opts);
    let output_path = opts.github_output_path.as_deref();
    let original_length = github_output_length(output_path);
    let write = original_length
        .as_ref()
        .map_err(Clone::clone)
        .and_then(|_| write_verify_outputs(report, opts, code, &rendered, true));
    let failure = match write {
        Err(err) => Some(("Output", Stage::Output, err)),
        Ok(()) if code == 0 => persist().err().map(|err| ("Stamp", Stage::Stamp, err)),
        Ok(()) => None,
    };
    if let Some((name, stage, err)) = failure {
        report.passed = false;
        report.preflight_failure = Some(name);
        code = diagnostics::conclude_late(report, stage, stage.code(), &err);
        report.failure_excerpt = Some(err);
        rendered = render_verify(report, opts);
        let append_github =
            original_length.is_ok_and(|length| match restore_github_output(output_path, length) {
                Ok(()) => true,
                Err(err) => {
                    eprintln!("error: {err}");
                    false
                }
            });
        if let Err(err) = write_verify_outputs(report, opts, code, &rendered, append_github) {
            eprintln!("error: {err}");
        }
    }
    print!("{rendered}");
    if !rendered.ends_with('\n') {
        println!();
    }
    code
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
    let binary = &target.binary;
    let temp = TempDirGuard::new("bluffproof-scenarios")?;
    for feature in features {
        let slug = feature.slug.as_str();
        let alias = strip_numeric_prefix(slug);
        for route in [slug].into_iter().chain((alias != slug).then_some(alias)) {
            let probe = json!({"__bluffproof_probe__": null});
            let requests: Vec<String> = feature
                .scenarios
                .iter()
                .map(|scenario| json!(scenario.input).to_string())
                .chain([probe.to_string()])
                .map(|input| oracle_request(route, &input))
                .collect();
            let mut replies =
                query_oracle(formal_dir, binary, temp.path(), &requests, SCENARIO_TIMEOUT)
                    .map_err(|err| format!("spec {slug:?}, route {route:?}: {err}"))?
                    .into_iter();
            for (scenario, actual) in feature.scenarios.iter().zip(&mut replies) {
                if actual.as_object() != Some(&scenario.output) {
                    return Err(format!(
                        "spec {slug:?}, route {route:?}, scenario {:?}: expected {}, got {actual}",
                        scenario.title,
                        json!(scenario.output)
                    ));
                }
            }
            let actual = replies.next().unwrap_or_default();
            if !is_wire_error(&actual) {
                return Err(format!(
                    "spec {slug:?}, route {route:?}, invalid-wire probe: expected a string error, got {actual}"
                ));
            }
        }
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
                Ok(None) if Instant::now() < deadline => thread::sleep(Duration::from_millis(5)),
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
fn one_source_per_module(formal_dir: &Path, lakefile: &toml::Table) -> Result<(), String> {
    let package = toml::Value::Table(lakefile.clone());
    let mut base = formal_dir.to_path_buf();
    push_relative(
        &mut base,
        &config_text(&package, "srcDir", ".", "the package")?,
        "the package",
    )?;
    let mut sources: BTreeMap<Vec<String>, PathBuf> = BTreeMap::new();
    for kind in ["lean_lib", "lean_exe"] {
        for target in lakefile
            .get(kind)
            .and_then(toml::Value::as_array)
            .into_iter()
            .flatten()
        {
            let raw = config_text(target, "name", "", "a Lake target")?;
            let owner = format!("the `{raw}` target");
            let mut dir = base.clone();
            push_relative(
                &mut dir,
                &config_text(target, "srcDir", ".", &owner)?,
                &owner,
            )?;
            let modules = if kind == "lean_lib" {
                LibraryModules::of(target, &raw)
            } else {
                let root = config_text(target, "root", &raw, &owner)?;
                LibraryModules::of(&toml::Value::Table(toml::Table::new()), &root)
            };
            let modules =
                modules.ok_or_else(|| format!("cannot resolve the modules of {owner}"))?;
            for module in modules.under(&dir) {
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
    }
    Ok(())
}

/// Every target the run builds: the package defaults and each declared library and executable,
/// so a broken non-default target or a stale oracle artifact cannot pass.
fn lake_build_targets(lakefile: &toml::Table) -> Vec<String> {
    let mut targets = vec![String::from("@")];
    for kind in ["lean_lib", "lean_exe"] {
        for target in lakefile
            .get(kind)
            .and_then(toml::Value::as_array)
            .into_iter()
            .flatten()
        {
            if let Some(name) = target.get("name").and_then(toml::Value::as_str) {
                push_unique_target(&mut targets, &lake_target_arg(name));
            }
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

/// The oracle binary parity runs, and the variable that named it when it was not built here.
#[derive(Clone, Debug)]
struct ParityOracle {
    path: PathBuf,
    override_var: Option<&'static str>,
}

impl ParityOracle {
    fn override_note(&self) -> Option<String> {
        self.override_var.map(|var| {
            format!(
                "{var}={}, source not checked: Bluffproof did not build this binary and cannot tell which source built it",
                self.path.display()
            )
        })
    }
}

fn oracle_env_override(
    bluffproof_bin: Option<&OsStr>,
    legacy_bin: Option<&OsStr>,
) -> Option<Result<ParityOracle, String>> {
    for (env_name, candidate) in [
        ("BLUFFPROOF_ORACLE_BIN", bluffproof_bin),
        ("LEAN_ORACLE_BIN", legacy_bin),
    ] {
        if let Some(raw) = candidate
            && let Some(path) = normalize_env_path(raw)
        {
            let abs = std::path::absolute(&path).unwrap_or(path);
            if abs.is_file() {
                return Some(Ok(ParityOracle {
                    path: abs,
                    override_var: Some(env_name),
                }));
            }
            return Some(Err(format!("{env_name} does not exist: {}", abs.display())));
        }
    }
    None
}

/// Records that parity replies came from an override binary, on stderr and in the report, since
/// stdout may carry the JSON or Markdown report.
fn mark_oracle_override(report: &mut VerifyReport, oracle: &ParityOracle) {
    if let Some(mut note) = oracle.override_note() {
        if report.oracle_override_unmatched {
            note.push_str(
                ". Its bytes differ from the oracle this run built, so the run is not recorded as complete verification",
            );
        }
        eprintln!("warning: Oracle Parity used {note}");
        report.oracle_override = Some(note);
    }
}

fn escape_sh_single_quote(path: &Path) -> Vec<u8> {
    let mut quoted = vec![b'\''];
    for &byte in path.as_os_str().as_encoded_bytes() {
        if byte == b'\'' {
            quoted.extend_from_slice(br#"'"'"'"#);
        } else {
            quoted.push(byte);
        }
    }
    quoted.push(b'\'');
    quoted
}

/// The scenario rows, the saved and guided inputs, and the inputs the test generates itself. Each
/// part counts on its own, so a long guide does not make up for generated inputs that are missing.
fn comparison_minimum(feature: &FeatureSpec, inputs: &ParityInputs) -> usize {
    gherkin::harness::generated_case_count(feature)
        + feature.scenarios.len()
        + inputs.required(&feature.slug).len()
}

struct ParityRequirements<'a> {
    min_valid_replies: usize,
    /// Distinct reported inputs each hand-written spec needs.
    min_distinct: usize,
    targets: Vec<&'a FeatureSpec>,
    inputs: &'a ParityInputs,
    aliases: &'a BTreeMap<&'a str, &'a str>,
    /// Labelled route sets that each need their own minimum of non-error replies.
    route_groups: Vec<(String, BTreeSet<String>)>,
    /// The suite has no `spec` key, so it has to cover every selected spec.
    unscoped: bool,
}

impl ParityRequirements<'_> {
    fn normalize<'a>(&'a self, slug: &'a str) -> &'a str {
        self.aliases.get(slug).copied().unwrap_or(slug)
    }

    fn is_target(&self, slug: &str) -> bool {
        self.targets.iter().any(|feature| feature.slug == slug)
    }

    /// Whether evidence on `route`, a normalized slug, can count for this suite.
    fn credits(&self, route: &str) -> bool {
        self.is_target(route)
            || self
                .route_groups
                .iter()
                .any(|(_, routes)| routes.contains(route))
    }

    /// Advice for a suite that must cover several hand-written specs and missed one.
    fn scope_hint(&self) -> &'static str {
        if self.unscoped && self.route_groups.len() + self.targets.len() > 1 {
            ". A suite without a `spec` key must cover every selected spec; give each spec its own [suites.<name>] entry with a `spec` key to split them"
        } else {
            ""
        }
    }
}

/// The oracle binary as it was before the suites ran.
struct TrustedOracle {
    binary: PathBuf,
    cwd: PathBuf,
    identity: OracleIdentity,
}

#[cfg(unix)]
type OracleIdentity = (u64, u64, u64, i64, i64, i64, i64);
#[cfg(not(unix))]
type OracleIdentity = (u64, Option<std::time::SystemTime>);

fn oracle_identity(binary: &Path) -> std::io::Result<OracleIdentity> {
    let metadata = fs::metadata(binary)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        // A write or a replacement always moves the change time, which a program cannot set.
        Ok((
            metadata.dev(),
            metadata.ino(),
            metadata.len(),
            metadata.mtime(),
            metadata.mtime_nsec(),
            metadata.ctime(),
            metadata.ctime_nsec(),
        ))
    }
    #[cfg(not(unix))]
    Ok((metadata.len(), metadata.modified().ok()))
}

impl TrustedOracle {
    fn new(root: &Path, binary: PathBuf) -> Result<Self, String> {
        let identity = oracle_identity(&binary)
            .map_err(|err| format!("cannot read the oracle {}: {err}", binary.display()))?;
        Ok(Self {
            binary,
            cwd: root.to_path_buf(),
            identity,
        })
    }

    fn check_unchanged(&self) -> Result<(), String> {
        if oracle_identity(&self.binary).ok() == Some(self.identity) {
            return Ok(());
        }
        Err(format!(
            "the oracle {} changed while the suites ran, so its answers cannot be trusted; keep suites from writing to formal/.lake and run verify again",
            self.binary.display()
        ))
    }

    /// Asks the oracle directly, without the shim, for each route and canonical input.
    fn answers(
        &self,
        questions: BTreeSet<(String, String)>,
    ) -> Result<BTreeMap<(String, String), Reply>, String> {
        if questions.is_empty() {
            return Ok(BTreeMap::new());
        }
        self.check_unchanged()?;
        let temp = TempDirGuard::new("bluffproof-evidence")?;
        let requests: Vec<String> = questions
            .iter()
            .map(|(route, input)| oracle_request(route, input))
            .collect();
        let replies = query_oracle(
            &self.cwd,
            &self.binary,
            temp.path(),
            &requests,
            REASK_TIMEOUT,
        )
        .map_err(|err| {
            format!("asking the oracle again for the inputs the suite reported: {err}")
        })?;
        self.check_unchanged()?;
        Ok(questions
            .into_iter()
            .zip(replies.iter().map(Reply::new))
            .collect())
    }
}

/// An output in canonical form. Two wire errors agree whatever their messages say.
struct Reply {
    json: String,
    rejected: bool,
}

impl Reply {
    fn new(value: &Value) -> Self {
        Self {
            json: canonical_json(value),
            rejected: is_wire_error(value),
        }
    }

    fn agrees(&self, other: &Self) -> bool {
        self.json == other.json || (self.rejected && other.rejected)
    }
}

struct ParityLogs {
    requests: PathBuf,
    replies: PathBuf,
    report: PathBuf,
    /// What each parity test must compare, for the suite to read.
    inputs: PathBuf,
    /// Where the suite writes the shrunk inputs that failed.
    failures: PathBuf,
    /// Names this run of the suite. Each generated parity test repeats it in its records.
    run: String,
}

#[derive(Default)]
struct OracleObservations {
    counts: BTreeMap<String, usize>,
    by_input: BTreeMap<(String, String), OracleAnswer>,
}

struct OracleAnswer {
    reply: String,
    remaining: usize,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Comparison {
    spec: String,
    /// The language of the generated parity test that wrote the row.
    harness: Option<String>,
    input: Value,
    actual: Value,
}

/// What a generated parity test writes before its first comparison and as its last step.
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct HarnessRecord {
    spec: String,
    harness: String,
    run: String,
    event: HarnessEvent,
    /// How many comparisons the test wrote, in its last record.
    comparisons: Option<usize>,
}

#[derive(Clone, Copy, PartialEq, Eq, serde::Deserialize)]
#[serde(rename_all = "lowercase")]
enum HarnessEvent {
    Started,
    Finished,
}

/// Everything the suite wrote to `BLUFFPROOF_PARITY_REPORT`.
#[derive(Default)]
struct SuiteRows {
    comparisons: Vec<ReportedRow>,
    records: Vec<HarnessRecord>,
}

struct ReportedRow {
    /// The normalized spec and the canonical input.
    key: (String, String),
    harness: Option<String>,
    actual: Reply,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct FailingInput {
    spec: String,
    input: Value,
}

/// What a suite run showed beyond pass or fail.
#[derive(Default)]
struct SuiteObservations {
    /// The slug and shrunk input of each counterexample.
    failing: Vec<(String, Value)>,
    /// The slug and language of each generated parity test with enough comparisons.
    tested: BTreeSet<(String, String)>,
    /// How often a passing suite compared each oracle route.
    compared: BTreeMap<String, usize>,
    exited_zero: bool,
}

#[derive(Default)]
struct VerifiedComparisons {
    count: usize,
    inputs: BTreeMap<String, usize>,
    harnesses: BTreeMap<String, usize>,
}

/// `value` with sorted keys. Numbers keep the digits they were written with, so integers that a
/// 64-bit float cannot tell apart stay different.
pub(crate) fn canonical_json(value: &Value) -> String {
    fn sorted(value: &Value) -> Value {
        match value {
            Value::Object(object) => {
                let ordered: BTreeMap<_, _> = object.iter().collect();
                Value::Object(
                    ordered
                        .into_iter()
                        .map(|(key, val)| (key.clone(), sorted(val)))
                        .collect(),
                )
            }
            Value::Array(values) => Value::Array(values.iter().map(sorted).collect()),
            other => other.clone(),
        }
    }
    sorted(value).to_string()
}

impl ParityLogs {
    fn new(root: &Path) -> Result<Self, String> {
        let logs = Self {
            requests: root.join("requests"),
            replies: root.join("replies"),
            report: root.join("comparisons.ndjson"),
            inputs: root.join("inputs.json"),
            failures: root.join("failures.ndjson"),
            run: run_token(),
        };
        for path in [&logs.requests, &logs.replies] {
            fs::create_dir(path)
                .map_err(|err| format!("failed creating {}: {err}", path.display()))?;
        }
        Ok(logs)
    }

    /// The counterexamples the suite reported, whether or not it then failed.
    fn failing_inputs(&self) -> Result<Vec<(String, Value)>, String> {
        let rows = match fs::read_to_string(&self.failures) {
            Ok(rows) => rows,
            Err(err) if err.kind() == ErrorKind::NotFound => return Ok(Vec::new()),
            Err(err) => return Err(format!("reading BLUFFPROOF_PARITY_FAILURES: {err}")),
        };
        rows.lines()
            .enumerate()
            .map(|(index, line)| {
                let row: FailingInput = serde_json::from_str(line).map_err(|err| {
                    format!(
                        "invalid BLUFFPROOF_PARITY_FAILURES line {}: {err}",
                        index + 1
                    )
                })?;
                Ok((row.spec, row.input))
            })
            .collect()
    }

    /// Reads the shim's logs line by line. A request the oracle rejected may be any bytes, but an
    /// accepted request and every finished reply must parse, or the suite fails with the line.
    fn observe(&self, requirements: &ParityRequirements<'_>) -> Result<OracleObservations, String> {
        let mut observed = OracleObservations::default();
        for entry in
            fs::read_dir(&self.requests).map_err(|err| format!("reading oracle requests: {err}"))?
        {
            let entry = entry.map_err(|err| format!("reading oracle requests: {err}"))?;
            let name = entry.file_name();
            let name = name.to_string_lossy();
            let read = |path: &Path, kind: &str| match fs::read(path) {
                Ok(bytes) => Ok(Some(bytes)),
                Err(err) if err.kind() == ErrorKind::NotFound => Ok(None),
                Err(err) => Err(format!("reading the {kind} log {name}: {err}")),
            };
            let (Some(requests), Some(replies)) = (
                read(&entry.path(), "oracle request")?,
                read(&self.replies.join(entry.file_name()), "oracle reply")?,
            ) else {
                continue;
            };
            let mut replies: Vec<&[u8]> = replies.split(|&byte| byte == b'\n').collect();
            // An unfinished last reply belongs to an oracle that was stopped. It is not evidence.
            replies.pop();
            for (index, (request, reply)) in requests
                .strip_suffix(b"\n")
                .unwrap_or(&requests)
                .split(|&byte| byte == b'\n')
                .zip(replies)
                .enumerate()
            {
                let line = index + 1;
                let reply: Value = serde_json::from_slice(reply)
                    .map_err(|err| format!("oracle reply log {name}, line {line}: {err}"))?;
                if reply.is_null() || is_wire_error(&reply) {
                    continue;
                }
                let request: Value = serde_json::from_slice(request).map_err(|err| {
                    format!("oracle request log {name}, line {line}: the oracle accepted a request that is not valid JSON: {err}")
                })?;
                let (Some(slug), Some(input)) = (request["spec"].as_str(), request.get("input"))
                else {
                    continue;
                };
                // Suites must exercise the canonical route. Aliases share comparison evidence.
                *observed.counts.entry(slug.to_owned()).or_default() += 1;
                let slug = requirements.normalize(slug);
                if !requirements.credits(slug) {
                    continue;
                }
                let input = canonical_json(input);
                let reply = canonical_json(&reply);
                let answer = observed
                    .by_input
                    .entry((slug.to_owned(), input.clone()))
                    .or_insert_with(|| OracleAnswer {
                        reply: reply.clone(),
                        remaining: 0,
                    });
                if answer.reply != reply {
                    return Err(format!(
                        "oracle returned inconsistent replies for spec {slug:?}, input {input}"
                    ));
                }
                answer.remaining += 1;
            }
        }
        Ok(observed)
    }

    /// The rows the suite appended to `BLUFFPROOF_PARITY_REPORT`.
    fn reported_rows(&self, requirements: &ParityRequirements<'_>) -> Result<SuiteRows, String> {
        let mut found = SuiteRows::default();
        let report = match fs::read(&self.report) {
            Ok(report) => report,
            Err(err) if err.kind() == ErrorKind::NotFound => return Ok(found),
            Err(err) => return Err(format!("reading BLUFFPROOF_PARITY_REPORT: {err}")),
        };
        let body = report.strip_suffix(b"\n").unwrap_or(&report);
        if body.is_empty() {
            return Ok(found);
        }
        for (index, line) in body.split(|&byte| byte == b'\n').enumerate() {
            let invalid = |err: serde_json::Error| {
                format!("invalid BLUFFPROOF_PARITY_REPORT line {}: {err}", index + 1)
            };
            let row: Value = serde_json::from_slice(line).map_err(invalid)?;
            if row.get("event").is_some() {
                let record: HarnessRecord = serde_json::from_value(row).map_err(invalid)?;
                let spec = requirements.normalize(&record.spec).to_owned();
                found.records.push(HarnessRecord { spec, ..record });
                continue;
            }
            let row: Comparison = serde_json::from_value(row).map_err(invalid)?;
            found.comparisons.push(ReportedRow {
                key: (
                    requirements.normalize(&row.spec).to_owned(),
                    canonical_json(&row.input),
                ),
                harness: row.harness,
                actual: Reply::new(&row.actual),
            });
        }
        Ok(found)
    }

    /// Checks that every generated parity test ran to its last step. Code under test that ends the
    /// process with status 0 would otherwise hide the inputs that were still to come.
    fn check_finished(
        &self,
        rows: &SuiteRows,
        observed: &OracleObservations,
    ) -> Result<(), String> {
        #[derive(Default)]
        struct Tally {
            started: usize,
            finished: usize,
            announced: usize,
            comparisons: usize,
        }
        let mut tests: BTreeMap<(&str, &str), Tally> = BTreeMap::new();
        for record in &rows.records {
            if record.run != self.run {
                return Err(format!(
                    "BLUFFPROOF_PARITY_REPORT has a record of the {} parity test of spec {:?} from another run",
                    record.harness, record.spec
                ));
            }
            let tally = tests.entry((&record.spec, &record.harness)).or_default();
            match record.event {
                HarnessEvent::Started => tally.started += 1,
                HarnessEvent::Finished => {
                    tally.finished += 1;
                    tally.announced += record.comparisons.unwrap_or(0);
                }
            }
        }
        let mut compared: BTreeMap<&(String, String), usize> = BTreeMap::new();
        for row in &rows.comparisons {
            *compared.entry(&row.key).or_default() += 1;
            if let Some(harness) = &row.harness {
                let tally = tests.entry((&row.key.0, harness)).or_default();
                tally.comparisons += 1;
            }
        }
        for ((slug, harness), tally) in tests {
            let name = format!("the {harness} parity test of spec {slug:?}");
            if tally.finished < tally.started {
                // The oracle answered for the input the code was given last, but no row has it.
                let last = observed
                    .by_input
                    .iter()
                    .find(|(key, answer)| {
                        let rows = compared.get(key).copied().unwrap_or(0);
                        key.0 == slug && answer.remaining > rows
                    })
                    .map_or_else(String::new, |((_, input), _)| {
                        format!(" It stopped at the input {}.", shown(input))
                    });
                return Err(format!(
                    "{name} did not finish, although the suite exited 0: it wrote {} comparisons and no final record.{last} Look for code that ends the process, such as `exit(0)`, in the implementation or in the suite's command.",
                    tally.comparisons
                ));
            }
            if tally.started == 0 || tally.finished > tally.started {
                return Err(format!(
                    "{name} wrote no start record for its final record or its comparisons. Run `bluffproof compile` to update a generated parity test, and leave `harness` out of the lines of a hand-written one."
                ));
            }
            if tally.announced != tally.comparisons {
                return Err(format!(
                    "{name} counted {} comparisons, but BLUFFPROOF_PARITY_REPORT has {} of its lines",
                    tally.announced, tally.comparisons
                ));
            }
        }
        Ok(())
    }

    /// Compares every reported output, and every logged oracle reply that could count, with the
    /// answer Bluffproof gets by asking the oracle itself. Nothing the suite wrote is taken as
    /// the oracle's word.
    fn verify_comparisons(
        rows: Vec<ReportedRow>,
        requirements: &ParityRequirements<'_>,
        observed: &mut OracleObservations,
        oracle: &TrustedOracle,
    ) -> Result<BTreeMap<String, VerifiedComparisons>, String> {
        let questions = observed
            .by_input
            .keys()
            .chain(rows.iter().map(|row| &row.key))
            .cloned()
            .collect();
        let answers = oracle.answers(questions)?;
        let mut verified = BTreeMap::<_, VerifiedComparisons>::new();
        for row in rows {
            let (slug, input) = &row.key;
            let answer = &answers[&row.key];
            if requirements.is_target(slug) {
                let logged = observed
                    .by_input
                    .get_mut(&row.key)
                    .filter(|logged| logged.remaining > 0)
                    .ok_or_else(|| format!("BLUFFPROOF_PARITY_REPORT has no matching oracle reply for spec {slug:?}, input {input}"))?;
                logged.remaining -= 1;
            }
            if !answer.agrees(&row.actual) {
                return Err(format!(
                    "spec {slug:?} disagrees with the compiled oracle\ncounterexample input: {input}\nexpected: {}\nactual: {}",
                    answer.json, row.actual.json
                ));
            }
            // A rejection both sides agree on is checked but is not evidence of the rules.
            if !answer.rejected {
                let evidence = verified.entry(row.key.0).or_default();
                evidence.count += 1;
                *evidence.inputs.entry(row.key.1).or_default() += 1;
                if let Some(harness) = row.harness {
                    *evidence.harnesses.entry(harness).or_default() += 1;
                }
            }
        }
        for (key, logged) in &observed.by_input {
            let answer = &answers[key];
            if answer.json != logged.reply {
                return Err(format!(
                    "{DISTRUSTED_REPLY} {:?} is not what the oracle answers\ncounterexample input: {}\nexpected: {}\nactual: {}",
                    key.0, key.1, answer.json, logged.reply
                ));
            }
        }
        Ok(verified)
    }
}

/// A name no earlier run had, so a record copied from one does not count.
fn run_token() -> String {
    let part = || RandomState::new().build_hasher().finish();
    format!("{:016x}{:016x}", part(), part())
}

fn is_wire_error(reply: &Value) -> bool {
    reply.as_object().is_some_and(|fields| {
        fields.len() == 1 && fields.get("error").is_some_and(Value::is_string)
    })
}

fn create_oracle_shim(
    guard: &TempDirGuard,
    oracle_bin: &Path,
    logs: &ParityLogs,
) -> Result<PathBuf, String> {
    let shim_path = guard.path().join("bluffproof-oracle");
    // The shell stays the oracle's parent and exits only after the reply copy is complete, so a
    // suite that reads its output file once the oracle exits sees every reply. Signals reach the
    // oracle through the traps, and a watchdog stops it when the shell itself is killed.
    // Asynchronous commands ignore SIGINT in a shell without job control, so INT is forwarded
    // as TERM. Request and reply logs share a name per process. A status above 128 is the shell's
    // report of a death by signal, so the shim ends by that signal, or by the one it received
    // when it forwarded INT as TERM, and a harness sees the signal, not exit code 128+N. A
    // signal that cannot end the shell, and a status `kill -l` cannot name, exits with the code.
    let oracle = escape_sh_single_quote(oracle_bin);
    let replies = escape_sh_single_quote(&logs.replies);
    let requests = escape_sh_single_quote(&logs.requests);
    let script = [
        br#"#!/bin/sh
PATH="/usr/bin:/bin${PATH:+:$PATH}"
export PATH
reply_file=$(mktemp "#
            .as_slice(),
        &replies,
        br"/oracle.XXXXXX) || exit 1
request_file=",
        &requests,
        br#"/${reply_file##*/}
in_fifo="${reply_file}.in"
out_fifo="${reply_file}.out"
mkfifo "$in_fifo" "$out_fifo" || exit 1
exec 3<&0
tee "$request_file" <&3 3<&- > "$in_fifo" &
tee "$reply_file" 3<&- < "$out_fifo" &
reply_copy=$!
"#,
        &oracle,
        br#" "$@" 3<&- < "$in_fifo" > "$out_fifo" &
oracle=$!
exec 3<&-
shim=$$
(
  while kill -0 "$shim" 2>/dev/null; do sleep 0.1 2>/dev/null || sleep 1; done
  kill -KILL "$oracle" 2>/dev/null
) </dev/null >/dev/null 2>&1 &
watchdog=$!
received=
interrupted=
trap 'received=HUP interrupted=1; kill -HUP "$oracle" 2>/dev/null' HUP
trap 'received=INT interrupted=1; kill -TERM "$oracle" 2>/dev/null' INT
trap 'received=TERM interrupted=1; kill -TERM "$oracle" 2>/dev/null' TERM
status=
while [ -z "$status" ]; do
  interrupted=
  wait "$oracle"
  code=$?
  [ -n "$interrupted" ] || status=$code
done
kill "$watchdog" 2>/dev/null
wait "$reply_copy"
if [ "$status" -gt 128 ] && sig=$(kill -l "$status" 2>/dev/null); then
  [ -z "$received" ] || sig=$received
  case $sig in
    STOP|TSTP|TTIN|TTOU|CHLD|CLD|CONT|URG|WINCH|INFO) ;;
    *)
      trap - "$sig" 2>/dev/null
      ulimit -c 0 2>/dev/null
      kill -s "$sig" "$shim" 2>/dev/null
      ;;
  esac
fi
exit "$status"
"#,
    ]
    .concat();
    fs::write(&shim_path, script)
        .map_err(|err| format!("failed writing {}: {err}", shim_path.display()))?;
    #[cfg(unix)]
    {
        let mut perms = fs::metadata(&shim_path)
            .map_err(|err| format!("failed stating {}: {err}", shim_path.display()))?
            .permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&shim_path, perms)
            .map_err(|err| format!("failed chmod {}: {err}", shim_path.display()))?;
    }
    Ok(shim_path)
}

fn run_suite(
    suite: &Suite,
    oracle: &TrustedOracle,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    requirements: &ParityRequirements<'_>,
) -> (SuiteReportEntry, SuiteObservations) {
    let start = Instant::now();
    let mut observations = SuiteObservations::default();
    let result = (|| {
        suite.check(path_env)?;
        let shim_dir = TempDirGuard::new("bluffproof-oracle-shim")?;
        let logs = ParityLogs::new(shim_dir.path())?;
        fs::write(&logs.inputs, requirements.inputs.file())
            .map_err(|err| format!("writing {}: {err}", logs.inputs.display()))?;
        let shim_bin = create_oracle_shim(&shim_dir, &oracle.binary, &logs)?;
        let mut cmd = Command::new(suite.program());
        cmd.args(&suite.argv[1..])
            .current_dir(&suite.cwd)
            .envs(&suite.env)
            .env_remove("__BLUFFPROOF_REAL_ORACLE")
            .env_remove("__BLUFFPROOF_ORACLE_REPLIES")
            .env("PATH", suite.path_env(path_env))
            .env("BLUFFPROOF_ORACLE_BIN", &shim_bin)
            .env("LEAN_ORACLE_BIN", &shim_bin)
            .env("BLUFFPROOF_PARITY_REPORT", &logs.report)
            .env("BLUFFPROOF_PARITY_INPUTS", &logs.inputs)
            .env("BLUFFPROOF_PARITY_FAILURES", &logs.failures)
            .env("BLUFFPROOF_PARITY_RUN", &logs.run);
        if let Some(eh) = elan_home.filter(|_| !suite.env.contains_key("ELAN_HOME")) {
            cmd.env("ELAN_HOME", eh);
        }
        if let Some(spec) = &suite.spec {
            cmd.env("BLUFFPROOF_SPEC", spec);
        }
        let out = suite_process::output(cmd, suite.timeout)
            .map_err(|err| format!("{}: {err}", suite.program().display()))?;
        let combined = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let failing = logs.failing_inputs();
        if let Ok(failing) = &failing {
            observations.failing.clone_from(failing);
        }
        if !out.status.success() {
            return Err(combined);
        }
        observations.exited_zero = true;
        let checked = match failing?.first() {
            None => check_parity_logs(&logs, requirements, oracle),
            Some((slug, input)) => Err(format!(
                "the suite exited 0 after its parity test for {slug:?} failed\ncounterexample input: {}",
                canonical_json(input)
            )),
        };
        checked.map_err(|mut detail| {
            if !combined.trim().is_empty() {
                detail.push_str("\n\n");
                detail.push_str(combined.trim_end());
            }
            detail
        })
    })();
    let (evidence, detail) = match result {
        Ok(mut evidence) => {
            observations.tested = std::mem::take(&mut evidence.tested);
            observations.compared = std::mem::take(&mut evidence.compared);
            (Some(evidence), String::new())
        }
        Err(err) => (None, err),
    };
    let entry = SuiteReportEntry {
        language: suite.name.clone(),
        command: suite.argv.join(" "),
        passed: evidence.is_some(),
        duration_ms: elapsed_ms(start),
        detail,
        oracle_replies: evidence.as_ref().map(|evidence| evidence.oracle_replies),
        suite_reported_comparisons: evidence.as_ref().map(|evidence| evidence.comparisons),
        comparison_mode: evidence.map(|_| "suite_reported"),
    };
    (entry, observations)
}

struct SuiteEvidence {
    oracle_replies: usize,
    comparisons: usize,
    tested: BTreeSet<(String, String)>,
    compared: BTreeMap<String, usize>,
}

/// Checks each route group's minimum and returns the replies counted across all groups.
fn check_route_groups(
    observed: &OracleObservations,
    requirements: &ParityRequirements<'_>,
) -> Result<usize, String> {
    let required = if requirements.targets.is_empty() {
        requirements.min_valid_replies
    } else {
        CLASSIC_MIN_REPLIES
    };
    let mut counted = BTreeSet::new();
    for (label, routes) in &requirements.route_groups {
        let scoped: usize = observed
            .counts
            .iter()
            .filter(|(route, _)| routes.contains(route.as_str()))
            .map(|(route, &count)| {
                counted.insert(route.as_str());
                count
            })
            .sum();
        if scoped == 0 && required > 0 {
            return Err(format!(
                "test runner exited 0 without any non-error reply for spec {label:?} from BLUFFPROOF_ORACLE_BIN{}",
                requirements.scope_hint()
            ));
        }
        if scoped < required {
            return Err(format!(
                "spec {label:?} needs at least {required} non-error oracle replies, found {scoped}{}",
                requirements.scope_hint()
            ));
        }
    }
    Ok(observed
        .counts
        .iter()
        .filter(|(route, _)| counted.contains(route.as_str()))
        .map(|(_, &count)| count)
        .sum())
}

/// Checks that each hand-written spec has its own minimum of distinct reported inputs.
fn check_classic_comparisons(
    comparisons: &BTreeMap<String, VerifiedComparisons>,
    requirements: &ParityRequirements<'_>,
) -> Result<(), String> {
    for (label, routes) in &requirements.route_groups {
        // Aliases of one spec share evidence, so an input sent on two routes counts once.
        let inputs: BTreeSet<&str> = comparisons
            .iter()
            .filter(|(route, _)| routes.contains(route.as_str()))
            .flat_map(|(_, evidence)| evidence.inputs.keys().map(String::as_str))
            .collect();
        if inputs.len() < requirements.min_distinct {
            let route = routes.first().map_or(label.as_str(), String::as_str);
            return Err(format!(
                "spec {label:?} needs at least {} distinct inputs compared with the oracle, found {}. For each input the suite tests, append one JSON line to the file named by BLUFFPROOF_PARITY_REPORT, with the output of your implementation as `actual`: {{\"spec\":{route:?},\"input\":...,\"actual\":...}}{}",
                requirements.min_distinct,
                inputs.len(),
                requirements.scope_hint()
            ));
        }
    }
    if requirements.targets.is_empty() && requirements.route_groups.is_empty() {
        let found: usize = comparisons.values().map(|found| found.inputs.len()).sum();
        if found < requirements.min_distinct {
            return Err(format!(
                "suite needs at least {} distinct inputs compared with the oracle in BLUFFPROOF_PARITY_REPORT, found {found}",
                requirements.min_distinct
            ));
        }
    }
    Ok(())
}

/// Every exhaustive cell must be compared, and each scenario needs one more
/// comparison than the cell pass already supplied.
fn check_exhaustive_coverage(
    feature: &FeatureSpec,
    evidence: &VerifiedComparisons,
) -> Result<(), String> {
    let Some(cells) = gherkin::harness::exhaustive_inputs(feature) else {
        return Ok(());
    };
    let cell_inputs: BTreeSet<String> = cells.iter().map(canonical_json).collect();
    for cell in &cell_inputs {
        if evidence.inputs.get(cell).copied().unwrap_or(0) == 0 {
            return Err(format!(
                "spec {:?} is missing exhaustive parity input {cell}",
                feature.slug
            ));
        }
    }
    for scenario in &feature.scenarios {
        let input = canonical_json(&Value::Object(scenario.input.clone()));
        let need = 1 + usize::from(cell_inputs.contains(&input));
        let got = evidence.inputs.get(&input).copied().unwrap_or(0);
        if got < need {
            return Err(format!(
                "spec {:?} needs {need} comparisons for scenario {:?}, found {got}",
                feature.slug, scenario.title
            ));
        }
    }
    Ok(())
}

fn check_parity_logs(
    logs: &ParityLogs,
    requirements: &ParityRequirements<'_>,
    oracle: &TrustedOracle,
) -> Result<SuiteEvidence, String> {
    if !fs::read_dir(&logs.replies).is_ok_and(|mut entries| entries.next().is_some()) {
        return Err("test runner exited 0 without invoking BLUFFPROOF_ORACLE_BIN; ordinary unit tests do not establish Oracle Parity".into());
    }
    let mut observed = logs.observe(requirements)?;
    let rows = logs.reported_rows(requirements)?;
    logs.check_finished(&rows, &observed)?;
    let total: usize = observed.counts.values().sum();
    for feature in &requirements.targets {
        let slug = &feature.slug;
        let minimum = comparison_minimum(feature, requirements.inputs);
        let count = observed.counts.get(slug).copied().unwrap_or_default();
        if count < minimum {
            return Err(format!(
                "spec {slug:?} needs at least {minimum} non-error oracle replies, found {count}"
            ));
        }
    }
    let required = requirements.min_valid_replies;
    let scoped_total = check_route_groups(&observed, requirements)?;
    if total == 0 && required > 0 {
        return Err("test runner exited 0 without any non-error reply from BLUFFPROOF_ORACLE_BIN; wire-rejection checks or idle oracle processes do not establish Oracle Parity".into());
    }
    if total < required {
        return Err(format!(
            "suite needs at least {required} non-error oracle replies, found {total}"
        ));
    }

    let comparisons =
        ParityLogs::verify_comparisons(rows.comparisons, requirements, &mut observed, oracle)?;
    check_classic_comparisons(&comparisons, requirements)?;
    let empty = VerifiedComparisons::default();
    let mut tested = BTreeSet::new();
    for feature in &requirements.targets {
        let slug = &feature.slug;
        let evidence = comparisons.get(slug).unwrap_or(&empty);
        let minimum = comparison_minimum(feature, requirements.inputs);
        if evidence.count < minimum {
            return Err(format!(
                "spec {slug:?} needs at least {minimum} suite-reported comparisons matching the oracle in BLUFFPROOF_PARITY_REPORT, found {}",
                evidence.count
            ));
        }
        for scenario in &feature.scenarios {
            let input = canonical_json(&Value::Object(scenario.input.clone()));
            if !evidence.inputs.contains_key(&input) {
                return Err(format!(
                    "spec {slug:?} is missing the implementation comparison for scenario {:?}",
                    scenario.title
                ));
            }
        }
        check_exhaustive_coverage(feature, evidence)?;
        if let Some(missing) = requirements
            .inputs
            .required(slug)
            .iter()
            .find(|input| !evidence.inputs.contains_key(*input))
        {
            return Err(format!(
                "spec {slug:?} has no comparison for the guided input {missing}. A suite must compare every input listed for its spec in the file BLUFFPROOF_PARITY_INPUTS names. Run `bluffproof compile` to update a generated parity test."
            ));
        }
        for (harness, &count) in &evidence.harnesses {
            if count >= minimum {
                tested.insert((slug.clone(), harness.clone()));
            }
        }
        let minimum = gherkin::harness::min_distinct_bdd_inputs(feature);
        if evidence.inputs.len() < minimum {
            return Err(format!(
                "spec {slug:?} needs at least {minimum} distinct parity inputs, found {}",
                evidence.inputs.len()
            ));
        }
    }
    Ok(SuiteEvidence {
        oracle_replies: if requirements.targets.is_empty() {
            scoped_total
        } else {
            total
        },
        comparisons: comparisons.values().map(|evidence| evidence.count).sum(),
        tested,
        compared: comparisons
            .into_iter()
            .map(|(route, found)| (route, found.count))
            .collect(),
    })
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use super::*;

    fn temp_test_dir(suffix: &str) -> PathBuf {
        let dir = env::temp_dir().join(format!(
            "bluffproof-verify-test-{}-{suffix}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("formal/.lake/build/bin")).expect("create test bin dir");
        dir
    }

    #[test]
    fn late_stamp_failure_replaces_all_provisional_reports() {
        for existing in [false, true] {
            let project = tempfile::tempdir().expect("create report fixture");
            let root = project.path();
            let opts = VerifyOptions {
                format: OutputFormat::Json,
                output_path: Some(root.join("output.json")),
                json_output_path: Some(root.join("report.json")),
                github_output_path: Some(root.join("github.txt")),
                comment_marker: String::new(),
                spec_filter: None,
                proof_only: false,
                github_annotations: false,
                fresh: false,
                cache: proof_cache::CacheOptions::default(),
                save_proofs: None,
                suites: SuiteOptions::default(),
            };
            let github = root.join("github.txt");
            let prior = if existing {
                "status=passed\nexit-code=0\n"
            } else {
                ""
            };
            if existing {
                fs::write(&github, prior).expect("write previous GitHub output");
            }
            let mut report = VerifyReport {
                passed: true,
                ..VerifyReport::default()
            };
            let code = finalize_verify(&mut report, &opts, 0, || {
                let provisional =
                    fs::read_to_string(&github).expect("write provisional GitHub output");
                assert!(provisional[prior.len()..].starts_with("status=passed\nexit-code=0\n"));
                Err("could not persist fixture stamp".into())
            });
            assert_eq!(code, 1);
            assert!(!report.passed);
            assert_eq!(report.preflight_failure, Some("Stamp"));
            for path in ["output.json", "report.json"] {
                let body = fs::read(root.join(path)).expect("read final report");
                let recorded: Value = serde_json::from_slice(&body).expect("parse final report");
                assert_eq!(recorded["passed"], false);
                assert_eq!(
                    recorded["failureExcerpt"],
                    "could not persist fixture stamp"
                );
            }
            let written = fs::read_to_string(github).expect("read final GitHub output");
            assert!(written.starts_with(prior));
            assert!(
                written[prior.len()..]
                    .starts_with("status=failed\nexit-code=1\nfailed-stage=Stamp\n")
            );
            assert_eq!(
                written.matches("status=passed").count(),
                usize::from(existing)
            );
        }
    }

    #[test]
    fn detect_suites_ignores_go_and_detects_supported_manifests() {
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
    }

    #[test]
    fn init_language_rejects_go() {
        let error = "go".parse::<InitLanguage>().unwrap_err();
        assert!(error.contains("expected rust, ts, or python"), "{error}");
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
    fn directories_of_a_killed_run_are_passed_over() {
        let prefix = "bluffproof-left-behind";
        let next = NEXT_TEMP_ID.load(Ordering::Relaxed);
        let left: Vec<PathBuf> = (next..next + 50)
            .map(|id| env::temp_dir().join(format!("{prefix}-{}-{id}", std::process::id())))
            .collect();
        for path in &left {
            fs::create_dir(path).expect("left behind");
        }
        let fresh = TempDirGuard::new(prefix);
        for path in &left {
            fs::remove_dir(path).expect("clean up");
        }
        assert!(!left.contains(&fresh.expect("a new directory").path().to_path_buf()));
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
        assert_eq!(toolchain_commands_run(&elan, None, "stable"), Ok(()));
        fs::remove_dir_all(root).expect("remove test directory");
    }

    fn write_script(path: &Path, body: &str) {
        fs::write(path, body).expect("write test script");
        #[cfg(unix)]
        {
            let mut perms = fs::metadata(path).unwrap().permissions();
            perms.set_mode(0o755);
            fs::set_permissions(path, perms).unwrap();
        }
    }

    fn run_suite_cmd(
        suite: &Suite,
        oracle: &TrustedOracle,
        path_env: &OsStr,
        elan_home: Option<&Path>,
        requirements: &ParityRequirements<'_>,
    ) -> SuiteReportEntry {
        run_suite(suite, oracle, path_env, elan_home, requirements).0
    }

    fn single_reply() -> ParityRequirements<'static> {
        ParityRequirements {
            min_valid_replies: 1,
            min_distinct: 0,
            targets: Vec::new(),
            inputs: ParityFeatures::slice(&[]).inputs,
            aliases: &EMPTY_ALIASES,
            route_groups: Vec::new(),
            unscoped: true,
        }
    }

    fn trusted(binary: &Path) -> TrustedOracle {
        TrustedOracle::new(Path::new("/"), binary.to_path_buf()).expect("stat oracle")
    }

    static EMPTY_ALIASES: BTreeMap<&str, &str> = BTreeMap::new();

    const ONE_ORACLE_REQUEST: &str =
        r#"printf '%s\n' '{"spec":"example","input":{}}' | "$BLUFFPROOF_ORACLE_BIN""#;

    #[test]
    fn suite_runner_rejects_passing_ordinary_tests_that_skip_the_oracle() {
        let root = temp_test_dir("oracle-shim");
        let fake_oracle = root.join("formal/.lake/build/bin/bluffproof-oracle");
        let idle_oracle = root.join("formal/.lake/build/bin/idle-oracle");
        let error_only_oracle = root.join("formal/.lake/build/bin/error-only-oracle");
        write_script(
            &fake_oracle,
            "#!/bin/sh\nIFS= read -r request\nprintf '{\"result\":0}\\n'\n",
        );
        write_script(&idle_oracle, "#!/bin/sh\nexit 0\n");
        write_script(
            &error_only_oracle,
            "#!/bin/sh\nprintf '{\"error\":\"bad\"}\\n'\n",
        );
        let path_env = env::var_os("PATH").unwrap_or_default();

        let no_oracle_call = run_suite_cmd(
            &Suite::new("Rust", &root, &["sh", "-c", "echo ordinary unit tests ok"]),
            &trusted(&fake_oracle),
            &path_env,
            None,
            &single_reply(),
        );
        assert!(!no_oracle_call.passed);
        assert!(
            no_oracle_call
                .detail
                .contains("without invoking BLUFFPROOF_ORACLE_BIN"),
            "unexpected detail: {}",
            no_oracle_call.detail
        );

        for silent_bin in [&idle_oracle, &error_only_oracle] {
            let no_valid_reply = run_suite_cmd(
                &Suite::new("Rust", &root, &["sh", "-c", ONE_ORACLE_REQUEST]),
                &trusted(silent_bin),
                &path_env,
                None,
                &single_reply(),
            );
            assert!(!no_valid_reply.passed);
            assert!(
                no_valid_reply
                    .detail
                    .contains("without any non-error reply from BLUFFPROOF_ORACLE_BIN"),
                "unexpected detail: {}",
                no_valid_reply.detail
            );
        }

        let with_oracle_call = run_suite_cmd(
            &Suite::new("Rust", &root, &["sh", "-c", ONE_ORACLE_REQUEST]),
            &trusted(&fake_oracle),
            &path_env,
            None,
            &single_reply(),
        );
        assert!(
            with_oracle_call.passed,
            "detail: {}",
            with_oracle_call.detail
        );

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn oracle_replies_are_written_before_the_oracle_exit_is_observed() {
        let root = temp_test_dir("oracle-shim-flush");
        let chatty_oracle = root.join("formal/.lake/build/bin/bluffproof-oracle");
        let replies = root.join("replies.ndjson");
        write_script(
            &chatty_oracle,
            &format!(
                "#!/bin/sh\nIFS= read -r request\nexec cat '{}'\n",
                replies.display()
            ),
        );
        // The replies fill the suite's pipe and spill into the shim's own reply pipe, so an oracle
        // writing straight to an unread pipe blocks, while a background copy lets it exit with
        // replies still unwritten. On Linux the suite's pipe is raised to the system maximum first,
        // because uutils coreutils enlarge the pipes they write.
        let probe = r#"
import os
import subprocess
import sys
import time

read_end, write_end = os.pipe()
capacity = 65536
if sys.platform == "linux":
    import fcntl
    with open("/proc/sys/fs/pipe-max-size") as limit:
        fcntl.fcntl(write_end, fcntl.F_SETPIPE_SZ, int(limit.read()))
    capacity = fcntl.fcntl(write_end, fcntl.F_GETPIPE_SZ)
count = (capacity + 32768) // len(b'{"result":0}\n') + 1
with open("REPLIES", "wb") as replies:
    replies.write(b'{"result":0}\n' * count)
child = subprocess.Popen([os.environ["BLUFFPROOF_ORACLE_BIN"]],
                         stdin=subprocess.PIPE, stdout=write_end)
os.close(write_end)
child.stdin.write(b'{"spec":"example","input":{}}\n')
child.stdin.close()
time.sleep(0.5)
exited = child.poll() is not None
with os.fdopen(read_end, "rb") as out:
    lines = out.read().count(b"\n")
assert child.wait(timeout=5) == 0
assert lines == count, (lines, count)
assert not exited, "the oracle exit was observed before its replies were written"
"#
        .replace("REPLIES", &replies.display().to_string());
        let path_env = env::var_os("PATH").unwrap_or_default();
        let entry = run_suite_cmd(
            &Suite::new("Python", &root, &["python3", "-c", &probe]),
            &trusted(&chatty_oracle),
            &path_env,
            None,
            &single_reply(),
        );
        assert!(entry.passed, "detail: {}", entry.detail);

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn oracle_shim_handles_restricted_path_and_signals() {
        let root = temp_test_dir("oracle-shim-signals");
        let fake_oracle = root.join("formal/.lake/build/bin/bluffproof-oracle");
        let sleeping_oracle = root.join("formal/.lake/build/bin/sleeping-oracle");
        write_script(
            &fake_oracle,
            "#!/bin/sh\nIFS= read -r request\nprintf '{\"result\":0}\\n'\n",
        );
        write_script(
            &sleeping_oracle,
            "#!/bin/sh\nIFS= read -r request\nprintf '{\"result\":1}\\n'\nexec /bin/sleep 10\n",
        );
        let path_env = env::var_os("PATH").unwrap_or_default();

        let mut restricted_path_suite =
            Suite::new("Rust", &root, &["/bin/sh", "-c", ONE_ORACLE_REQUEST]);
        restricted_path_suite
            .env
            .insert("PATH".into(), String::new());
        let restricted_path = run_suite_cmd(
            &restricted_path_suite,
            &trusted(&fake_oracle),
            &path_env,
            None,
            &single_reply(),
        );
        assert!(restricted_path.passed, "detail: {}", restricted_path.detail);

        let signal_probe = r#"
import os
import select
import signal
import subprocess

for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP, signal.SIGKILL):
    child = subprocess.Popen([os.environ["BLUFFPROOF_ORACLE_BIN"]],
                             stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    try:
        child.stdin.write('{"spec":"example","input":{}}\n')
        child.stdin.flush()
        assert select.select([child.stdout], [], [], 2)[0], "no oracle reply"
        assert child.stdout.readline().strip() == '{"result":1}'
        child.send_signal(sig)
        assert child.wait(timeout=2) == -sig
    finally:
        if child.poll() is None:
            child.kill()
            child.wait(timeout=2)
        child.stdin.close()
"#;
        let hung_killed = run_suite_cmd(
            &Suite::new("Python", &root, &["python3", "-c", signal_probe]),
            &trusted(&sleeping_oracle),
            &path_env,
            None,
            &single_reply(),
        );
        assert!(hung_killed.passed, "detail: {}", hung_killed.detail);
        assert!(
            hung_killed.duration_ms < 4_000,
            "hung oracle waited {}ms instead of terminating immediately",
            hung_killed.duration_ms
        );

        let failing_oracle = root.join("formal/.lake/build/bin/failing-oracle");
        write_script(
            &failing_oracle,
            "#!/bin/sh\nIFS= read -r request\nprintf '{\"result\":2}\\n'\nexit 3\n",
        );
        let status = run_suite_cmd(
            &Suite::new(
                "Shell",
                &root,
                &["sh", "-c", &format!("{ONE_ORACLE_REQUEST}; test $? -eq 3")],
            ),
            &trusted(&failing_oracle),
            &path_env,
            None,
            &single_reply(),
        );
        assert!(
            status.passed,
            "the oracle exit status passes through: {}",
            status.detail
        );

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    #[cfg(unix)]
    fn suite_timeout_bounds_a_runner_and_a_descendant_holding_its_pipes() {
        let project = tempfile::tempdir().expect("project");
        let root = project.path();
        let oracle = root.join("oracle");
        write_script(&oracle, "#!/bin/sh\nexit 0\n");
        let path_env = env::var_os("PATH").unwrap_or_default();
        let script = root.join("suite.sh");
        fs::write(
            root.join(".bluffproof.toml"),
            "[suites.shell]\ncommand = [\"./suite.sh\"]\ntimeout_seconds = 1\n",
        )
        .expect("write config");
        let plan = SuitePlan::resolve(root, &SuiteOptions::default(), false).expect("suite plan");
        for action in ["exec sleep 6", "sleep 6 & exit 0"] {
            write_script(
                &script,
                &format!(
                    "#!/bin/sh\nprintf 'stdout marker\\n'\nprintf 'stderr marker\\n' >&2\n{action}\n"
                ),
            );
            let entry = run_suite_cmd(
                &plan.suites[0],
                &trusted(&oracle),
                &path_env,
                None,
                &single_reply(),
            );
            assert!(!entry.passed);
            assert!(
                entry.detail.contains("suite timed out (1s limit)"),
                "{}",
                entry.detail
            );
            assert!(entry.detail.contains("stdout marker"), "{}", entry.detail);
            assert!(entry.detail.contains("stderr marker"), "{}", entry.detail);
            assert!(
                entry.duration_ms < 5_000,
                "{action}: {}ms",
                entry.duration_ms
            );
            assert_eq!(entry.oracle_replies, None);
        }
    }

    #[test]
    fn oracle_shim_reports_the_signal_that_ended_the_oracle() {
        let root = temp_test_dir("oracle-shim-death");
        let oracle = root.join("formal/.lake/build/bin/bluffproof-oracle");
        write_script(
            &oracle,
            r#"#!/bin/sh
IFS= read -r request
case "$request" in *'"handled-'*) trap 'exit 7' TERM ;; esac
printf '{"result":1}\n'
case "$request" in
  *'"handled-self-term"'*) kill -TERM $$ ;;
  *'"handled-term"'*) while :; do sleep 0.05; done ;;
  *'"self-term"'*) kill -TERM $$ ;;
  *'"self-kill"'*) kill -KILL $$ ;;
  *'"self-segv"'*) kill -SEGV $$ ;;
  *'"exit-seven"'*) exit 7 ;;
  *'"exit-fallback"'*) exit 200 ;;
esac
exit 0
"#,
        );
        let probe = r#"
import os
import select
import signal
import subprocess

cases = [
    ("self-term", False, -signal.SIGTERM),
    ("self-segv", False, -signal.SIGSEGV),
    ("self-kill", False, -signal.SIGKILL),
    ("exit-seven", False, 7),
    ("exit-fallback", False, 200),
    ("handled-self-term", False, 7),
    ("handled-term", True, 7),
]
for mode, signal_shim, expected in cases:
    child = subprocess.Popen([os.environ["BLUFFPROOF_ORACLE_BIN"]],
                             stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    try:
        child.stdin.write('{"spec":"example","input":{"mode":"%s"}}\n' % mode)
        child.stdin.flush()
        assert select.select([child.stdout], [], [], 2)[0], "no oracle reply"
        assert child.stdout.readline().strip() == '{"result":1}'
        if signal_shim:
            child.send_signal(signal.SIGTERM)
        status = child.wait(timeout=3)
        assert status == expected, (mode, status, expected)
    finally:
        if child.poll() is None:
            child.kill()
            child.wait(timeout=2)
        child.stdin.close()
"#;
        let path_env = env::var_os("PATH").unwrap_or_default();
        let mut suite = Suite::new("Python", &root, &["python3", "-c", probe]);
        suite.timeout = Duration::from_secs(15);
        let entry = run_suite_cmd(&suite, &trusted(&oracle), &path_env, None, &single_reply());
        assert!(entry.passed, "detail: {}", entry.detail);

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn run_parity_rejects_classic_one_request_smoke_suite() {
        let root = temp_test_dir("classic-smoke");
        let binary = root.join("formal/.lake/build/bin/bluffproof-oracle");
        write_script(
            &binary,
            "#!/bin/sh\nIFS= read -r request\nprintf '{\"result\":0}\\n'\n",
        );
        let plan = SuitePlan {
            config_path: None,
            require_suites: true,
            filtered_by_name: false,
            left_out: Vec::new(),
            max_parallel: 1,
            suites: vec![Suite::new(
                "smoke",
                &root,
                &["sh", "-c", ONE_ORACLE_REQUEST],
            )],
        };
        let path_env = env::var_os("PATH").unwrap_or_default();
        let mut report = VerifyReport::default();
        assert_eq!(
            run_parity(
                &root,
                Ok(binary),
                &plan,
                ParityFeatures::slice(&[]),
                &path_env,
                None,
                &mut report
            ),
            1
        );
        assert!(
            report.suites[0]
                .detail
                .contains("100 non-error oracle replies, found 1")
        );
        fs::remove_dir_all(root).expect("remove smoke test directory");
    }

    fn parity_feature() -> FeatureSpec {
        gherkin::parse_feature(
            Some("01-example"),
            "\
Feature: Example
  Rule: Zero
    Scenario: Still zero
      Given value is 0
      Then result is 0
",
        )
        .expect("parse BDD fixture")
    }

    fn bdd_parity_runner(route: &str, requests: usize, unique: usize, mode: &str) -> String {
        format!(
            r#"
                i=0
                offset=0
                if [ {mode} = no-scenario ]; then offset=1; fi
                while [ "$i" -lt {requests} ]; do
                    printf '{{"spec":"{route}","input":{{"value":%d}}}}\n' "$((i % {unique} + offset))"
                    i=$((i + 1))
                done | "$BLUFFPROOF_ORACLE_BIN" || exit 1
                [ {mode} = empty ] && exit 0
                i=0
                while [ "$i" -lt {requests} ]; do
                    input=$((i % {unique} + offset))
                    actual=0
                    if [ "$i" = 0 ] && [ {mode} = fabricated ]; then input=9001; fi
                    if [ "$i" = 0 ] && [ {mode} = wrong ]; then actual=7; fi
                    printf '{{"spec":"example","input":{{"value":%d}},"actual":{{"result":%d}}}}\n' "$input" "$actual"
                    i=$((i + 1))
                done >> "$BLUFFPROOF_PARITY_REPORT"
            "#
        )
    }

    #[test]
    fn run_parity_needs_bdd_comparisons_and_matching_route_replies() {
        let root = temp_test_dir("bdd-comparisons");
        let binary = root.join("formal/.lake/build/bin/bluffproof-oracle");
        write_script(
            &binary,
            "#!/bin/sh\nwhile IFS= read -r request; do printf '{\"result\":0}\\n'; done\n",
        );
        let features = [parity_feature()];
        let path_env = env::var_os("PATH").unwrap_or_default();
        for (route, requests, unique, mode, failure) in [
            (
                "01-example",
                1,
                200,
                "valid",
                Some("non-error oracle replies, found 1"),
            ),
            (
                "example",
                1_001,
                200,
                "valid",
                Some("non-error oracle replies, found 0"),
            ),
            (
                "01-example",
                1_001,
                200,
                "empty",
                Some("BLUFFPROOF_PARITY_REPORT, found 0"),
            ),
            (
                "01-example",
                1_001,
                199,
                "valid",
                Some("200 distinct parity inputs, found 199"),
            ),
            (
                "01-example",
                1_001,
                200,
                "fabricated",
                Some("no matching oracle reply"),
            ),
            (
                "01-example",
                1_001,
                200,
                "wrong",
                Some("actual: {\"result\":7}"),
            ),
            (
                "01-example",
                1_001,
                200,
                "no-scenario",
                Some("scenario \"Still zero\""),
            ),
            ("01-example", 1_001, 200, "valid", None),
        ] {
            let runner = bdd_parity_runner(route, requests, unique, mode);
            let plan = SuitePlan {
                config_path: None,
                require_suites: true,
                filtered_by_name: false,
                left_out: Vec::new(),
                max_parallel: 1,
                suites: vec![Suite::new("BDD", &root, &["sh", "-c", &runner])],
            };
            let mut report = VerifyReport::default();
            let code = run_parity(
                &root,
                Ok(binary.clone()),
                &plan,
                ParityFeatures::slice(&features),
                &path_env,
                None,
                &mut report,
            );
            assert_eq!(code, i32::from(failure.is_some()), "{report:?}");
            if let Some(expected) = failure {
                assert!(report.suites[0].detail.contains(expected), "{report:?}");
            } else {
                let human = render_human(&report);
                assert!(
                    human.contains("1001 suite-reported comparisons matched oracle"),
                    "{human}"
                );
            }
        }
        fs::remove_dir_all(root).expect("remove parity test directory");
    }

    /// Runs `suite` as the only suite of a project whose one hand-written spec answers on `alpha`.
    /// The oracle doubles `value` and rejects 13.
    fn run_classic_suite(root: &Path, suite: &str) -> VerifyReport {
        let binary = root.join("formal/.lake/build/bin/bluffproof-oracle");
        write_script(
            &binary,
            r#"#!/usr/bin/env python3
import json, sys
for line in sys.stdin:
    try:
        value = json.loads(line)["input"]["value"]
        reply = {"error": "unlucky"} if value == 13 else {"result": 2 * value}
    except Exception:
        reply = {"error": "bad request"}
    print(json.dumps(reply), flush=True)
"#,
        );
        let all = vec!["Alpha".to_owned()];
        let routes = gherkin::compiler::MainRouteMap {
            entry: "formal/Main.lean".into(),
            routes: BTreeMap::from([("alpha".to_owned(), Some("Alpha".to_owned()))]),
            unproven: None,
        };
        let script = format!(
            r#"
import json, os, subprocess, sys
def ask(lines):
    data = b"".join(line if isinstance(line, bytes) else line.encode() for line in lines)
    return subprocess.run([os.environ["BLUFFPROOF_ORACLE_BIN"]], input=data, stdout=subprocess.PIPE, check=True).stdout
def request(value): return json.dumps({{"spec": "alpha", "input": {{"value": value}}}}) + "\n"
def report(value, actual):
    with open(os.environ["BLUFFPROOF_PARITY_REPORT"], "a") as file:
        file.write(json.dumps({{"spec": "alpha", "input": {{"value": value}}, "actual": actual}}) + "\n")
logs = os.path.dirname(os.environ["BLUFFPROOF_ORACLE_BIN"])
values = [value for value in range(120) if value != 13]
{suite}
"#
        );
        let plan = SuitePlan {
            config_path: None,
            require_suites: true,
            filtered_by_name: false,
            left_out: Vec::new(),
            max_parallel: 1,
            suites: vec![Suite::new("s", root, &["python3", "-c", &script])],
        };
        let mut report = VerifyReport::default();
        let code = run_parity(
            root,
            Ok(binary),
            &plan,
            classic_only(scope_with(&all, &all, &routes), false),
            &env::var_os("PATH").unwrap_or_default(),
            None,
            &mut report,
        );
        assert_eq!(code, i32::from(!report.passed), "{report:?}");
        report
    }

    #[test]
    fn hand_written_suites_need_distinct_comparisons_that_verify_checks_itself() {
        for (name, suite, failure) in [
            (
                "honest",
                "ask(map(request, values))\nfor v in values: report(v, {'result': 2 * v})",
                None,
            ),
            (
                "agreed rejection",
                "ask(map(request, values + [13]))\nreport(13, {'error': 'my own words'})\nfor v in values: report(v, {'result': 2 * v})",
                None,
            ),
            (
                "accepts what the oracle rejects",
                "ask(map(request, values))\nreport(13, {'result': 26})\nfor v in values: report(v, {'result': 2 * v})",
                Some("expected: {\"error\":\"unlucky\"}\nactual: {\"result\":26}"),
            ),
            (
                "rejections are not evidence",
                "ask(map(request, values))\nfor v in values[:99]: report(v, {'result': 2 * v})\nfor _ in range(50): report(13, {'error': 'x'})",
                Some("at least 100 distinct inputs compared with the oracle, found 99"),
            ),
            (
                "one input sent many times",
                "ask([request(1)] * 100)\nfor _ in range(100): report(1, {'result': 2})",
                Some("at least 100 distinct inputs compared with the oracle, found 1."),
            ),
            (
                "no report",
                "ask(map(request, values))",
                Some("append one JSON line to the file named by BLUFFPROOF_PARITY_REPORT"),
            ),
            (
                "mismatch behind exit status 0",
                "ask(map(request, values))\nfor v in values: report(v, {'result': 2 * v if v != 77 else 0})",
                Some(
                    "counterexample input: {\"value\":77}\nexpected: {\"result\":154}\nactual: {\"result\":0}",
                ),
            ),
            (
                "forged logs",
                "q = open(logs + '/requests/x', 'w'); a = open(logs + '/replies/x', 'w')\nfor v in values: q.write(request(v)); a.write('{\"result\":0}\\n'); report(v, {'result': 0})",
                Some("expected: {\"result\":2}\nactual: {\"result\":0}"),
            ),
            (
                "replaced oracle",
                "ask(map(request, values))\nopen('formal/.lake/build/bin/bluffproof-oracle', 'a').write('#')\nfor v in values: report(v, {'result': 2 * v})",
                Some("changed while the suites ran"),
            ),
            (
                "bytes the oracle rejects",
                "ask([b'\\xff\\n', b'not json\\n'] + list(map(request, values)))\nfor v in values: report(v, {'result': 2 * v})",
                None,
            ),
            (
                "unreadable reply",
                "ask(map(request, values))\nname = os.listdir(logs + '/requests')[0]\nfor d in ('/requests/', '/replies/'): open(logs + d + name, 'ab').write(b'\\xff\\n')\nfor v in values: report(v, {'result': 2 * v})",
                Some(", line 120: "),
            ),
            (
                "unreadable row",
                "ask(map(request, values))\nfor v in values: report(v, {'result': 2 * v})\nopen(os.environ['BLUFFPROOF_PARITY_REPORT'], 'ab').write(b'\\xff\\n')",
                Some("invalid BLUFFPROOF_PARITY_REPORT line 120"),
            ),
        ] {
            let root = temp_test_dir("classic-evidence");
            let report = run_classic_suite(&root, suite);
            let detail = &report.suites[0].detail;
            match failure {
                Some(expected) => assert!(
                    !report.passed && detail.contains(expected),
                    "{name}: {detail}"
                ),
                None => assert!(report.passed, "{name}: {detail}"),
            }
            fs::remove_dir_all(root).expect("remove evidence test directory");
        }
    }

    #[test]
    fn canonical_json_keeps_large_integers_apart() {
        let canonical = |text: &str| canonical_json(&serde_json::from_str(text).expect("JSON"));
        assert_ne!(
            canonical(r#"{"n":18446744073709551616}"#),
            canonical(r#"{"n":18446744073709551617}"#)
        );
        assert_eq!(canonical(r#"{"b":1,"a":2}"#), r#"{"a":2,"b":1}"#);
    }

    #[test]
    fn requests_escape_a_literal_replacement_character() {
        let request = oracle_request("a", &canonical_json(&json!({"s": "x\u{FFFD}"})));
        assert_eq!(request, r#"{"spec":"a","input":{"s":"x\ufffd"}}"#);
    }

    #[test]
    fn suites_run_side_by_side_and_report_in_order() {
        let running = AtomicUsize::new(0);
        let most = AtomicUsize::new(0);
        let items: Vec<u64> = (0..6).collect();
        let results = run_in_order(&items, 3, |&item| {
            let now = running.fetch_add(1, Ordering::SeqCst) + 1;
            most.fetch_max(now, Ordering::SeqCst);
            thread::sleep(Duration::from_millis(60 - 10 * item));
            running.fetch_sub(1, Ordering::SeqCst);
            item
        });
        assert_eq!(results, items);
        assert_eq!(most.load(Ordering::SeqCst), 3);
        assert_eq!(run_in_order(&items, 1, |&item| item), items);
        assert!(run_in_order(&[], 4, |&item: &u64| item).is_empty());
    }

    #[test]
    fn a_suite_that_hides_a_failure_or_skips_a_guided_input_fails() {
        let root = temp_test_dir("guided-inputs");
        let binary = root.join("formal/.lake/build/bin/bluffproof-oracle");
        write_script(
            &binary,
            "#!/bin/sh\nwhile IFS= read -r request; do printf '{\"result\":0}\\n'; done\n",
        );
        let corpus = root.join("specs/corpus/01-example.jsonl");
        fs::create_dir_all(corpus.parent().expect("corpus parent")).expect("corpus directory");
        fs::write(&corpus, "{\"value\":123456}\n").expect("saved input");
        let features = [parity_feature()];
        let slugs = ["01-example".to_owned()];
        let inputs = ParityInputs::plan(&root, &features, &slugs, |sampled| {
            Ok(sampled
                .iter()
                .map(|feature| (feature.module.clone(), inputs::Constants::default()))
                .collect())
        })
        .expect("plan inputs");
        let path_env = env::var_os("PATH").unwrap_or_default();
        let minimum = comparison_minimum(&features[0], &inputs);
        let guided = inputs.required("01-example").len();
        assert_eq!(minimum, 1_000 + features[0].scenarios.len() + guided);
        let too_few = bdd_parity_runner("01-example", minimum - 1, 200, "valid");
        let compare = bdd_parity_runner("01-example", minimum, 200, "valid");
        let few_message = format!("needs at least {minimum} non-error oracle replies");
        let hidden = format!(
            "{compare}\nprintf '{{\"spec\":\"01-example\",\"input\":{{\"value\":7}}}}\\n' >> \"$BLUFFPROOF_PARITY_FAILURES\""
        );
        for (runner, expected, saved) in [
            // Guided inputs do not stand in for generated ones.
            (&too_few, few_message.as_str(), 1),
            (
                &compare,
                "no comparison for the guided input {\"value\":123456}",
                1,
            ),
            (
                &hidden,
                "exited 0 after its parity test for \"01-example\" failed",
                2,
            ),
        ] {
            let plan = SuitePlan {
                config_path: None,
                require_suites: true,
                filtered_by_name: false,
                left_out: Vec::new(),
                max_parallel: 1,
                suites: vec![Suite::new("BDD", &root, &["sh", "-c", runner])],
            };
            let mut report = VerifyReport::default();
            let specs = ParityFeatures {
                inputs: &inputs,
                ..ParityFeatures::slice(&features)
            };
            let oracle = Ok(binary.clone());
            let code = run_parity(&root, oracle, &plan, specs, &path_env, None, &mut report);
            assert_eq!(code, 1, "{report:?}");
            assert!(report.suites[0].detail.contains(expected), "{report:?}");
            let lines = fs::read_to_string(&corpus).expect("corpus");
            assert_eq!(lines.lines().count(), saved, "{lines}");
        }
        fs::remove_dir_all(root).expect("remove parity test directory");
    }

    #[test]
    fn a_generated_test_must_record_that_it_finished() {
        let root = temp_test_dir("harness-records");
        let binary = root.join("formal/.lake/build/bin/bluffproof-oracle");
        write_script(
            &binary,
            "#!/bin/sh\nwhile IFS= read -r request; do printf '{\"result\":0}\\n'; done\n",
        );
        let features = [parity_feature()];
        let path_env = env::var_os("PATH").unwrap_or_default();
        let row = |input: usize| {
            format!(
                r#"{{"spec":"01-example","harness":"rust","input":{{"value":{input}}},"actual":{{"result":0}}}}"#
            )
        };
        let started = r#"{"spec":"01-example","harness":"rust","run":"$BLUFFPROOF_PARITY_RUN","event":"started"}"#;
        let finished = |count: usize| {
            format!(
                r#"{{"spec":"01-example","harness":"rust","run":"$BLUFFPROOF_PARITY_RUN","event":"finished","comparisons":{count}}}"#
            )
        };
        let rows: Vec<String> = (0..1_001).map(row).collect();
        let rows = rows.join("\n");
        let lines = |parts: &[&str]| parts.join("\n");
        let twice = lines(&[started, started, &rows, &finished(1_000), &finished(1)]);
        for (written, problem) in [
            (lines(&[started, &rows, &finished(1_001)]), None),
            // Two runs of one test at the same time mix their lines.
            (twice, None),
            (
                lines(&[started, &rows]),
                Some(
                    "did not finish, although the suite exited 0: it wrote 1001 comparisons and no final record. It stopped at the input {\"value\":1001}",
                ),
            ),
            (rows.clone(), Some("wrote no start record")),
            (
                lines(&[started, &rows, &finished(1_001), &finished(0)]),
                Some("wrote no start record for its final record"),
            ),
            (
                lines(&[started, &rows, &finished(1_002)]),
                Some("counted 1002 comparisons, but BLUFFPROOF_PARITY_REPORT has 1001"),
            ),
            (
                lines(&[started, &rows, &finished(1_001)]).replace("$BLUFFPROOF_PARITY_RUN", "0"),
                Some("from another run"),
            ),
        ] {
            let runner = format!(
                "i=0; while [ $i -le 1001 ]; do echo \"{{\\\"spec\\\":\\\"01-example\\\",\\\"input\\\":{{\\\"value\\\":$i}}}}\"; i=$((i + 1)); done | \"$BLUFFPROOF_ORACLE_BIN\" >/dev/null\nsed \"s/[$]BLUFFPROOF_PARITY_RUN/$BLUFFPROOF_PARITY_RUN/\" >> \"$BLUFFPROOF_PARITY_REPORT\" <<'ROWS'\n{written}\nROWS\n"
            );
            let plan = SuitePlan {
                config_path: None,
                require_suites: true,
                filtered_by_name: false,
                left_out: Vec::new(),
                max_parallel: 1,
                suites: vec![Suite::new("BDD", &root, &["sh", "-c", &runner])],
            };
            let mut report = VerifyReport::default();
            let specs = ParityFeatures::slice(&features);
            let oracle = Ok(binary.clone());
            let code = run_parity(&root, oracle, &plan, specs, &path_env, None, &mut report);
            let detail = &report.suites[0].detail;
            match problem {
                None => assert_eq!(code, 0, "{detail}"),
                Some(problem) => {
                    assert_eq!(code, 1, "{problem}: {detail}");
                    assert!(detail.contains(problem), "{problem}: {detail}");
                }
            }
        }
        fs::remove_dir_all(root).expect("remove parity test directory");
    }

    const FLAGS_FEATURE: &str = r#"
@slug(01-flags)
Feature: Flags
  Rule: Accept
    Scenario: All clear
      Given an input
        """json
        {"a":false,"b":false,"c":false,"d":false,"e":false,"f":false,"g":false}
        """
      When evaluated
      Then an output
        """json
        {"ok":true}
        """
    Scenario: All set
      Given an input
        """json
        {"a":true,"b":true,"c":true,"d":true,"e":true,"f":true,"g":true}
        """
      When evaluated
      Then an output
        """json
        {"ok":true}
        """
"#;

    fn exhaustive_case_rows(
        cells: &[Value],
    ) -> Vec<(&'static str, Vec<Value>, Option<&'static str>)> {
        let mut duplicated = cells.to_vec();
        duplicated.remove(1);
        while duplicated.len() < cells.len() + 2 {
            duplicated.push(cells[0].clone());
        }
        let mut covered = cells.to_vec();
        covered.push(cells[0].clone());
        covered.push(cells[127].clone());
        let mut repeated_scenario = cells.to_vec();
        repeated_scenario.push(cells[0].clone());
        repeated_scenario.push(cells[0].clone());
        let mut outside = cells.to_vec();
        outside[1] = json!({"outside": true});
        outside.push(cells[0].clone());
        outside.push(cells[127].clone());
        vec![
            (
                "duplicate",
                duplicated,
                Some("missing exhaustive parity input"),
            ),
            ("outside", outside, Some("missing exhaustive parity input")),
            (
                "repeated-scenario",
                repeated_scenario,
                Some("needs 2 comparisons for scenario \"All set\""),
            ),
            ("covered", covered, None),
        ]
    }

    #[test]
    fn exhaustive_parity_requires_every_cell_and_keeps_scenario_rows() {
        let root = temp_test_dir("exhaustive-cells");
        let binary = root.join("formal/.lake/build/bin/bluffproof-oracle");
        write_script(
            &binary,
            "#!/bin/sh\nwhile IFS= read -r _; do printf '%s\\n' '{\"ok\":true}'; done\n",
        );
        let feature = gherkin::parse_feature(Some("01-flags"), FLAGS_FEATURE)
            .expect("parse 128-cell feature");
        let cells = gherkin::harness::exhaustive_inputs(&feature).expect("128 cells");
        assert_eq!(cells.len(), 128);
        assert_eq!(cells.len() + feature.scenarios.len(), 130);
        let features = [feature];
        let suite = root.join("suite.sh");
        write_script(
            &suite,
            r#"#!/bin/sh
while IFS= read -r input; do
  printf '%s\n' "{\"spec\":\"01-flags\",\"input\":${input}}"
done < "$1" | "$BLUFFPROOF_ORACLE_BIN" || exit 1
while IFS= read -r input; do
  printf '%s\n' "{\"spec\":\"01-flags\",\"input\":${input},\"actual\":{\"ok\":true}}"
done < "$1" >> "$BLUFFPROOF_PARITY_REPORT"
"#,
        );
        let path_env = env::var_os("PATH").unwrap_or_default();
        for (name, rows, failure) in exhaustive_case_rows(&cells) {
            let rows_path = root.join(format!("{name}.ndjson"));
            let body = rows
                .iter()
                .map(|row| serde_json::to_string(row).expect("row"))
                .collect::<Vec<_>>()
                .join("\n")
                + "\n";
            fs::write(&rows_path, body).expect("write rows");
            let plan = SuitePlan {
                config_path: None,
                require_suites: true,
                filtered_by_name: false,
                left_out: Vec::new(),
                max_parallel: 1,
                suites: vec![Suite::new(
                    "BDD",
                    &root,
                    &[
                        "sh",
                        suite.to_str().expect("suite path"),
                        rows_path.to_str().expect("rows path"),
                    ],
                )],
            };
            let mut report = VerifyReport::default();
            let code = run_parity(
                &root,
                Ok(binary.clone()),
                &plan,
                ParityFeatures::slice(&features),
                &path_env,
                None,
                &mut report,
            );
            assert_eq!(code, i32::from(failure.is_some()), "{name}: {report:?}");
            if let Some(expected) = failure {
                assert!(
                    report.suites[0].detail.contains(expected),
                    "{name}: {report:?}"
                );
            } else {
                let human = render_human(&report);
                assert!(
                    human.contains("130 suite-reported comparisons matched oracle"),
                    "{human}"
                );
            }
        }
        fs::remove_dir_all(root).expect("remove exhaustive parity directory");
    }

    #[test]
    fn run_parity_requires_coverage_for_every_selected_feature() {
        let root = temp_test_dir("bdd-coverage");
        let binary = root.join("formal/.lake/build/bin/bluffproof-oracle");
        write_script(
            &binary,
            "#!/bin/sh\nwhile IFS= read -r request; do printf '{\"result\":0}\\n'; done\n",
        );
        let first = parity_feature();
        let second = gherkin::parse_feature(
            Some("02-other"),
            "\
Feature: Other
  Rule: Zero
    Scenario: Still zero
      Given value is 0
      Then result is 0
",
        )
        .expect("parse second BDD fixture");
        let features = [first, second];
        let mut only_first = Suite::new("FirstOnly", &root, &["sh", "-c", "exit 0"]);
        only_first.spec = Some("01-example".into());
        let plan = SuitePlan {
            config_path: None,
            require_suites: true,
            filtered_by_name: false,
            left_out: Vec::new(),
            max_parallel: 1,
            suites: vec![only_first],
        };
        let path_env = env::var_os("PATH").unwrap_or_default();
        let mut report = VerifyReport::default();
        let code = run_parity(
            &root,
            Ok(binary),
            &plan,
            ParityFeatures::slice(&features),
            &path_env,
            None,
            &mut report,
        );
        assert_eq!(code, 1);
        assert_eq!(report.oracle_parity, GateStatus::Failed);
        assert!(
            report
                .failure_excerpt
                .as_deref()
                .is_some_and(|text| text.contains("02-other")),
            "{report:?}"
        );
        fs::remove_dir_all(root).expect("remove coverage test directory");
    }

    #[test]
    fn built_oracle_checks_the_stripped_alias_even_without_a_parity_suite() {
        let root = temp_test_dir("scenario-alias");
        let formal = root.join("formal");
        let binary = formal.join(".lake/build/bin/bluffproof-oracle");
        write_script(
            &binary,
            r#"#!/bin/sh
echo start >> "$0.starts"
while IFS= read -r request; do
    case "$request" in
        *'"__bluffproof_probe__"'*) printf '{"error":"invalid input"}\n' ;;
        *'"01-example"'*) printf '{"result":0}\n' ;;
        *) printf '{"error":"unknown route"}\n' ;;
    esac
done
"#,
        );
        let starts = binary.with_extension("starts");
        let oracle = Ok(OracleTarget {
            name: "bluffproof-oracle".into(),
            module: "Main".into(),
            entry: PathBuf::from("formal/Main.lean"),
            binary,
        });
        let error = verify_bdd_scenarios(&formal, &oracle, &[parity_feature()])
            .expect_err("reject missing alias");
        assert!(
            error.contains("route \"example\"") && error.contains("Still zero"),
            "{error}"
        );
        assert_eq!(
            fs::read_to_string(starts).expect("start log"),
            "start\nstart\n",
            "each route needs one oracle process for its scenarios and its probe"
        );
        fs::remove_dir_all(root).expect("remove alias test directory");
    }

    #[test]
    fn built_oracle_query_checks_clean_eof_status_and_deadline() {
        let temp = TempDirGuard::new("scenario-query-test").expect("create query directory");
        let binary = temp.path().join("oracle");
        let request = [oracle_request("example", "{}")];
        let query = || {
            query_oracle(
                temp.path(),
                &binary,
                temp.path(),
                &request,
                SCENARIO_TIMEOUT,
            )
        };
        write_script(
            &binary,
            "#!/bin/sh\nIFS= read -r request; if IFS= read -r extra; then exit 7; fi\nprintf '{\"result\":0}\\n'\n",
        );
        assert_eq!(query().expect("clean EOF"), [json!({"result": 0})]);
        for (script, expected) in [
            ("printf '{}\\n{}\\n'", "2 replies to 1 requests"),
            ("printf '{}\\n'; exit 7", "exit status: 7"),
            (
                "exec /bin/sleep 9",
                "did not exit within 5 seconds; first request without a reply: {\"spec\":\"example\"",
            ),
        ] {
            write_script(&binary, &format!("#!/bin/sh\n{script}\n"));
            let error = query().expect_err("query must reject malformed execution");
            assert!(error.contains(expected), "{error}");
        }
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

    fn lake_table(config: &str) -> toml::Table {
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

    fn scope_with<'a>(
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

    fn classic_only(scope: ClassicScope<'_>, filtered_by_spec: bool) -> ParityFeatures<'_> {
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

    fn lake_table(config: &str) -> toml::Table {
        config.parse().expect("parse lakefile")
    }

    fn write(path: &Path, source: &str) {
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
    fn lake_outputs_follow_the_package_layout() {
        let project = tempfile::tempdir().expect("build dir project");
        let root = project.path();
        let formal = root.join("formal");
        let lakefile = lake_table(
            "name = \"f\"\nbuildDir = \"out\"\n[[lean_lib]]\nname = \"Specs\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n[[lean_exe]]\nname = \"«+Worker»\"\nroot = \"Main\"\n",
        );
        let outputs = lake_outputs(root, &lakefile)
            .expect("output directories")
            .expect("a custom buildDir");
        let exe =
            |name: &str| PathBuf::from(format!("formal/out/bin/{name}{}", env::consts::EXE_SUFFIX));
        let shared = env::consts::DLL_EXTENSION;
        let mut files = vec![exe("bluffproof-oracle"), exe("+Worker")];
        let prefixes: &[&str] = if cfg!(windows) {
            &["", "lib"]
        } else {
            &["lib"]
        };
        for prefix in prefixes {
            for name in [
                format!("{prefix}f_Specs.a"),
                format!("{prefix}f_Specs.a.export"),
                format!("{prefix}f_Specs.{shared}"),
            ] {
                files.push(PathBuf::from("formal/out/lib").join(name));
            }
        }
        assert_eq!(
            outputs,
            LakeOutputs {
                build_dir: PathBuf::from("formal/out"),
                lean_lib_dir: PathBuf::from("formal/out/lib/lean"),
                ir_dir: PathBuf::from("formal/out/ir"),
                bin_dir: PathBuf::from("formal/out/bin"),
                native_lib_dir: PathBuf::from("formal/out/lib"),
                source_roots: vec![PathBuf::from("formal")],
                files,
            }
        );
        for default in [
            "name = \"f\"\n",
            "name = \"f\"\nbuildDir = \".lake/build\"\n",
        ] {
            assert_eq!(lake_outputs(root, &lake_table(default)), Ok(None));
        }
        write(&formal.join("src/models/Specs/Alpha.lean"), "");
        let relocated = lake_outputs(
            root,
            &lake_table(
                "name = \"f\"\nbuildDir = \"out\"\nbinDir = \"exe\"\nirDir = \"c\"\nsrcDir = \"src\"\n[[lean_lib]]\nname = \"Specs\"\nsrcDir = \"models\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\nexeName = \"./oracle\"\n",
            ),
        )
        .expect("relocated outputs")
        .expect("a custom buildDir");
        let precompiled = lake_outputs(
            root,
            &lake_table(
                "name = \"f\"\nbuildDir = \"out\"\nirDir = \"c\"\nsrcDir = \"src\"\n[[lean_lib]]\nname = \"Specs\"\nsrcDir = \"models\"\nprecompileModules = true\n",
            ),
        )
        .expect("precompiled outputs")
        .expect("a custom buildDir");
        assert_eq!(relocated.ir_dir, PathBuf::from("formal/out/c"));
        assert_eq!(
            relocated.source_roots,
            [
                PathBuf::from("formal/src"),
                PathBuf::from("formal/src/models")
            ]
        );
        let renamed = PathBuf::from(format!("formal/out/exe/oracle{}", env::consts::EXE_SUFFIX));
        assert!(relocated.files.contains(&renamed), "{:?}", relocated.files);
        let module_library = PathBuf::from(format!("formal/out/lib/lean/f_Specs_Alpha.{shared}"));
        assert!(
            precompiled.files.contains(&module_library),
            "{:?}",
            precompiled.files
        );
        let shared_module = PathBuf::from(format!("formal/out/lib/lean/f_Specs_Alpha.{shared}"));
        assert!(
            !relocated.files.contains(&shared_module),
            "{:?}",
            relocated.files
        );
    }

    #[test]
    fn precompiled_module_libraries_belong_to_their_library() {
        let project = tempfile::tempdir().expect("build dir project");
        let root = project.path();
        let formal = root.join("formal");
        for module in [
            "Specs",
            "Specs/Alpha",
            "Worker",
            "Other",
            "Tools/Gen",
            "D",
            "D/Sub",
            "E",
            "E/Sub",
            "F",
            "F/Sub",
            "B/C/Deep",
            "B/Other",
        ] {
            write(&formal.join(format!("src/{module}.lean")), "");
        }
        let shared = env::consts::DLL_EXTENSION;
        let module_libraries = |config: &str| {
            let outputs = lake_outputs(root, &lake_table(config))
                .expect("output directories")
                .expect("a custom buildDir");
            outputs
                .files
                .iter()
                .filter_map(|file| file.strip_prefix("formal/out/lib/lean").ok())
                .filter_map(|file| file.to_str()?.strip_suffix(&format!(".{shared}")))
                .map(str::to_owned)
                .collect::<BTreeSet<_>>()
        };
        let names = |names: &[&str]| {
            names
                .iter()
                .map(|name| (*name).to_owned())
                .collect::<BTreeSet<_>>()
        };
        let layout = "name = \"f\"\nbuildDir = \"out\"\nsrcDir = \"src\"\n";
        let others = "[[lean_lib]]\nname = \"Other\"\n[[lean_exe]]\nname = \"«+Worker»\"\nroot = \"Worker\"\n";
        assert_eq!(
            module_libraries(&format!(
                "{layout}[[lean_lib]]\nname = \"Specs\"\nprecompileModules = true\n{others}"
            )),
            names(&["f_Specs", "f_Specs_Alpha"])
        );
        assert_eq!(
            module_libraries(&format!(
                "{layout}precompileModules = true\n[[lean_lib]]\nname = \"Specs\"\n{others}"
            )),
            names(&["f_Specs", "f_Specs_Alpha", "f_Other"])
        );
        assert_eq!(
            module_libraries(&format!(
                "{layout}[[lean_lib]]\nname = \"Globbed\"\nroots = [\"A\", \"B.C\"]\nglobs = [\"D.+\", \"E.*\", \"F\"]\nprecompileModules = true\n{others}"
            )),
            names(&["f_D_Sub", "f_E", "f_E_Sub", "f_F"]),
            "a root counts only when a glob matches it, as in `isBuildableModule`"
        );
        write(&formal.join("src/tools/Tools/Gen.lean"), "");
        assert_eq!(
            module_libraries(&format!(
                "{layout}[[lean_lib]]\nname = \"Tools\"\nsrcDir = \"tools\"\nglobs = [\"Tools.*\"]\nprecompileModules = true\n{others}"
            )),
            names(&["f_Tools_Gen"]),
            "only modules under the library's own srcDir"
        );
        assert_eq!(
            module_libraries(&format!(
                "{layout}[[lean_lib]]\nname = \"Specs\"\nglobs = 3\nprecompileModules = true\n{others}"
            )),
            names(&[]),
            "an unreadable glob accounts for no module libraries"
        );
    }

    #[test]
    fn every_accepted_layout_survives_the_stamp() {
        let project = tempfile::tempdir().expect("build dir project");
        let root = project.path();
        write(&root.join("formal/src/Specs/Alpha.lean"), "");
        let targets = "[[lean_lib]]\nname = \"Specs\"\nprecompileModules = true\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n";
        for layout in [
            "buildDir = \"out\"",
            "buildDir = \".\"",
            "buildDir = \"target\"\nsrcDir = \"src\"",
            "buildDir = \"out\"\nsrcDir = \"out\"",
            "buildDir = \"out\"\nsrcDir = \"out/src\"",
            "buildDir = \"out\"\nbinDir = \"exe/bin\"\nleanLibDir = \"lean\"\nnativeLibDir = \"native\"\nirDir = \"c\"",
        ] {
            for extra in ["", "exeName = \"sub/oracle\"\n"] {
                let config = format!("name = \"f\"\n{layout}\n{targets}{extra}");
                let outputs = lake_outputs(root, &lake_table(&config))
                    .expect("an accepted layout")
                    .expect("a custom buildDir");
                assert_eq!(
                    agents::stamp_round_trip(root, &outputs).as_ref(),
                    Some(&outputs),
                    "{config}"
                );
            }
        }
    }

    #[test]
    fn inputs_changed_during_verification_are_named() {
        let project = tempfile::tempdir().expect("build dir project");
        let root = project.path();
        let formal = root.join("formal");
        write(&formal.join("Main.lean"), "");
        write(&formal.join("out/bin/bluffproof-oracle.pdb"), "[1]");
        let lakefile = lake_table(
            "name = \"f\"\nbuildDir = \"out\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n",
        );
        let outputs = lake_outputs(root, &lakefile)
            .expect("output directories")
            .expect("a custom buildDir");
        let snapshot = || snapshot_excluding_lake_outputs(root, None, &[], Some(&outputs));
        let before = snapshot().expect("snapshot");
        require_snapshot(&before, &snapshot, Some(&outputs)).expect("unchanged inputs");
        write(&formal.join("out/bin/bluffproof-oracle.pdb"), "[2]");
        write(&root.join("model.rs"), "changed");
        let err = require_snapshot(&before, &snapshot, Some(&outputs)).expect_err("changed");
        assert_eq!(
            err,
            "verification inputs changed during verification. Run `bluffproof verify` again. Changed: `formal/out/bin/bluffproof-oracle.pdb` (in the Lake buildDir `formal/out`, but not a file verification knows Lake writes), `model.rs`."
        );
    }

    #[test]
    fn a_custom_build_dir_snapshot_leaves_out_only_what_lake_accounts_for() {
        let project = tempfile::tempdir().expect("build dir project");
        let root = project.path();
        let formal = root.join("formal");
        write(&formal.join("Main.lean"), "");
        write(&formal.join("out/lib/lean/Main.olean"), "built");
        write(&formal.join("out/cases.json"), "[1]");
        let lakefile = lake_table(
            "name = \"f\"\nbuildDir = \"out\"\n[[lean_lib]]\nname = \"Specs\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n",
        );
        let outputs = lake_outputs(root, &lakefile)
            .expect("output directories")
            .expect("a custom buildDir");
        let snapshot =
            || snapshot_excluding_lake_outputs(root, None, &[], Some(&outputs)).expect("snapshot");
        write(&formal.join("out/lib/cases.json"), "[1]");
        let before = snapshot();
        write(
            &formal.join("out/bin/bluffproof-oracle"),
            "\u{7f}ELF binary",
        );
        write(&formal.join("out/ir/Main.c"), "code");
        write(&formal.join("out/ir/Main.c.o.export.trace"), "{}");
        write(&formal.join("out/lib/lean/Main.olean"), "rebuilt");
        write(&formal.join("out/lib/libf_Specs.a"), "archive");
        assert_eq!(snapshot(), before);
        write(&formal.join("out/cases.json"), "[2]");
        assert_ne!(snapshot(), before, "a data file under buildDir is an input");
        for data in [
            "out/lib/cases.json",
            "out/lib/cases.olean",
            "out/lib/lean/Cases.olean",
            "out/lib/lean/cases.json.trace",
            "out/bin/table",
        ] {
            write(&formal.join(data), "\u{7f}ELF [1]");
            let before = snapshot();
            write(&formal.join(data), "\u{7f}ELF [2]");
            assert_ne!(snapshot(), before, "{data} is an input");
        }

        for layout in ["buildDir = \".\"", "srcDir = \"out\"\nbuildDir = \"out\""] {
            let table = lake_table(&format!("name = \"f\"\n{layout}\n"));
            assert!(lake_outputs(root, &table).is_ok(), "{layout}");
        }
        for overlapping in [
            "srcDir = \"out/bin\"\nbuildDir = \"out\"",
            "buildDir = \"src\"\nsrcDir = \"src/lib\"",
            "buildDir = \"out\"\nbinDir = \".\"\nsrcDir = \"out/src\"",
        ] {
            let err = lake_outputs(root, &lake_table(&format!("name = \"f\"\n{overlapping}\n")))
                .expect_err("output directory holding sources");
            assert!(err.contains("buildDir"), "{overlapping}: {err}");
        }
        write(&formal.join("out/ir/Stray.lean"), "");
        let err = lake_outputs(root, &lakefile).expect_err("Lean source in an output");
        assert!(err.contains("holds Lake sources"), "{err}");
    }

    #[test]
    fn lake_library_names_are_mangled_like_lean() {
        // Expected values from `mkModuleInitializationStem` in Lean v4.36.0.
        let name = |parts: &[&str]| {
            mangle_name(
                &parts
                    .iter()
                    .map(|part| (*part).to_owned())
                    .collect::<Vec<_>>(),
                "formal_",
            )
        };
        assert_eq!(name(&["Specs", "Alpha"]), "formal_Specs_Alpha");
        assert_eq!(name(&["Oracle.Main"]), "formal_Oracle_x2eMain");
        assert_eq!(name(&["my_lib"]), "formal_my__lib");
        assert_eq!(name(&["A", "1b"]), "formal_A_001b");
        assert_eq!(name(&["a_", "b"]), "formal_a___00b");
        assert_eq!(name(&["x", "_x41"]), "formal_x_00__x41");
        assert_eq!(name(&["λ"]), "formal_00_u03bb");
        assert_eq!(mangle_text("my-pkg"), "my_x2dpkg");
    }

    #[test]
    fn the_empty_lake_manifest_names_the_package() {
        let manifest: Value =
            serde_json::from_str(&empty_lake_manifest("demo").expect("manifest")).expect("JSON");
        let mut expected: Value = serde_json::from_str(EMPTY_LAKE_MANIFEST).expect("template");
        expected["name"] = Value::from("demo");
        assert_eq!(manifest, expected);
    }
}
