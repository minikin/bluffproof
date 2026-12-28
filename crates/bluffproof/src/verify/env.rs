//! Lean toolchain discovery, environment resolution, `doctor`, and CI metadata.

use std::env;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;

use serde_json::{Value, json};

use super::lean_tools::LeanTools;
use super::parity::oracle_env_override;
use super::suites::{SuiteOptions, SuitePlan};
use super::targets::resolve_oracle_target;
use super::{missing_project, toolchain};
use crate::diagnostics::{Code, CommandReport, Failure, Stage};
use crate::report::{TOOLCHAIN_IN_PROJECT, VerifyReport};
use crate::repository::Repository;
use crate::{gherkin, lake_policy};

const SHARED_ELAN_HOME: &str = "BLUFFPROOF_ELAN_HOME";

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

fn elan_dir_at(dir: PathBuf) -> Option<(Option<PathBuf>, Option<PathBuf>)> {
    let bin = dir.join("bin");
    bin.is_dir().then_some((Some(bin), Some(dir)))
}

// Stop at `.git` so monorepo examples can share the parent checkout's `.elan` without escaping the repo.
fn find_ancestor_elan(repo_root: &Path) -> Option<(Option<PathBuf>, Option<PathBuf>)> {
    for anc in repo_root.ancestors().skip(1) {
        if let Some(found) = elan_dir_at(anc.join(".elan")) {
            return Some(found);
        }
        if anc.join(".git").exists() {
            break;
        }
    }
    None
}

pub(super) fn resolve_elan_dirs(
    repo_root: &Path,
    explicit_elan: Option<&OsStr>,
    home: Option<&OsStr>,
) -> (Option<PathBuf>, Option<PathBuf>) {
    if let Some(found) = elan_dir_at(repo_root.join(".elan")) {
        return found;
    }
    if let Some(found) = explicit_elan
        .and_then(normalize_env_path)
        .and_then(elan_dir_at)
    {
        return found;
    }
    if let Some(found) = find_ancestor_elan(repo_root) {
        return found;
    }
    if let Some(home_dir) = home.and_then(normalize_env_path) {
        let home_bin = home_dir.join(".elan/bin");
        if home_bin.is_dir() {
            return (Some(home_bin), None);
        }
    }
    (None, None)
}

pub(super) fn augmented_env(repo_root: &Path) -> Result<(OsString, Option<PathBuf>), String> {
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
pub(super) fn lean_path_env(path_env: &OsStr, repo_root: &Path) -> OsString {
    let project_venv = repo_root.join(".venv/bin");
    let entries = env::split_paths(path_env).filter(|entry| {
        let is_venv = entry
            .parent()
            .is_some_and(|dir| repo_root.join(dir).join("pyvenv.cfg").exists());
        *entry != project_venv && !is_venv
    });
    env::join_paths(entries).unwrap_or_else(|_| path_env.to_owned())
}

pub(super) fn shared_elan_home() -> Result<Option<PathBuf>, String> {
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

pub(super) fn read_toolchain(repo_root: &Path) -> String {
    let tc_path = repo_root.join("formal/lean-toolchain");
    fs::read_to_string(tc_path)
        .map(|s| s.trim().to_owned())
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| String::from("leanprover/lean4:stable"))
}

pub(super) fn command_in_path(program: &Path, path_env: &OsStr, cwd: &Path) -> bool {
    resolve_command_in_path(program, path_env, cwd).is_some()
}

pub(super) fn resolve_command_in_path(
    program: &Path,
    path_env: &OsStr,
    cwd: &Path,
) -> Option<PathBuf> {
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

pub(super) fn normalize_env_path(raw: &OsStr) -> Option<PathBuf> {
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

/// The oracle `doctor` reports, resolved from the Lake configuration the same way `verify`
/// resolves it.
pub(super) fn oracle_build_readiness(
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
pub(super) struct Doctor {
    json: bool,
    checks: Vec<Value>,
    blockers: Vec<Failure>,
}

impl Doctor {
    pub(super) fn check(&mut self, name: &str, status: &str) {
        if self.json {
            self.checks.push(json!({"name": name, "status": status}));
        } else {
            println!("  {name}: {status}");
        }
    }

    pub(super) fn block(&mut self, code: Code, reason: impl Into<String>) {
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
    let toolchain = read_toolchain(repo_root);
    let (path_env, elan_home) = match augmented_env(repo_root) {
        Ok(env_pair) => env_pair,
        Err(err) => {
            doctor.block(Code::Toolchain, err);
            return doctor.verdict(repo_root, &toolchain);
        }
    };
    if !json {
        println!("Repository: {}", repo_root.display());
        println!("Pinned Lean toolchain: {toolchain}");
    }
    run_doctor_checks(
        repo_root,
        options,
        &path_env,
        elan_home.as_deref(),
        &toolchain,
        &mut doctor,
    );
    doctor.verdict(repo_root, &toolchain)
}

fn run_doctor_checks(
    repo_root: &Path,
    options: &SuiteOptions,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    toolchain_version: &str,
    doctor: &mut Doctor,
) {
    let missing = missing_project(repo_root);
    if let Some(failure) = &missing {
        doctor.check("Project", &failure.message);
        doctor.block(failure.code, failure.message.clone());
    }
    toolchain::check(repo_root, path_env, elan_home, toolchain_version, doctor);
    let plan = match SuitePlan::resolve(repo_root, options, false) {
        Ok(plan) => plan,
        Err(err) => {
            doctor.block(Code::Config, err);
            return;
        }
    };
    let config_status = plan.config_path.as_ref().map_or_else(
        || "no .bluffproof.toml".to_owned(),
        |p| format!("{} (valid)", p.display()),
    );
    doctor.check("Config", &config_status);
    doctor_openspec(repo_root, options, doctor);
    if missing.is_none() {
        let bluffproof_bin = env::var_os("BLUFFPROOF_ORACLE_BIN");
        let legacy_bin = env::var_os("LEAN_ORACLE_BIN");
        doctor_oracle(
            repo_root,
            bluffproof_bin.as_deref(),
            legacy_bin.as_deref(),
            doctor,
        );
    }
    doctor_suites(&plan, path_env, doctor);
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
        doctor_empty_suites(plan, doctor);
    }
    for suite in &plan.suites {
        doctor_single_suite(suite, path_env, doctor);
    }
}

fn doctor_empty_suites(plan: &SuitePlan, doctor: &mut Doctor) {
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

fn doctor_single_suite(suite: &super::suites::Suite, path_env: &OsStr, doctor: &mut Doctor) {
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

fn fail_toolchain(report: &mut VerifyReport, message: String, code: i32) -> i32 {
    report.preflight_failure = Some("Toolchain");
    report.failure_excerpt = Some(message);
    code
}

/// The search path for suites, the elan home and the search path for Lean, or the exit code of a
/// run without a usable toolchain.
pub(super) fn lean_environment(
    repo_root: &Path,
    fresh: bool,
    report: &mut VerifyReport,
) -> Result<(OsString, Option<PathBuf>, OsString), i32> {
    // A toolchain in the project is as easy to replace as the build output next to it.
    let elan_root = if fresh { Path::new("/") } else { repo_root };
    let (path_env, elan_home) =
        augmented_env_from(repo_root, elan_root).map_err(|err| fail_toolchain(report, err, 1))?;
    lake_policy::check_toolchain(&report.toolchain)
        .map_err(|err| fail_toolchain(report, err, 1))?;
    let lean_path = lean_path_env(&path_env, repo_root);
    ensure_lake_in_path(repo_root, fresh, &lean_path, report)?;
    record_toolchain_paths(repo_root, &lean_path, elan_home.as_deref(), report)?;
    Ok((path_env, elan_home, lean_path))
}

fn ensure_lake_in_path(
    repo_root: &Path,
    fresh: bool,
    lean_path: &OsStr,
    report: &mut VerifyReport,
) -> Result<(), i32> {
    if command_in_path(Path::new("lake"), lean_path, repo_root) {
        return Ok(());
    }
    let msg = format!(
        "'lake' not found. Install Lean 4 ({}) with `bluffproof toolchain{}",
        report.toolchain,
        if fresh {
            "`. --fresh does not use the project's .elan."
        } else {
            " --local`."
        }
    );
    Err(fail_toolchain(report, msg, 2))
}

fn record_toolchain_paths(
    repo_root: &Path,
    lean_path: &OsStr,
    elan_home: Option<&Path>,
    report: &mut VerifyReport,
) -> Result<(), i32> {
    let project = project_top(repo_root);
    let commands =
        ["lake", "lean"].map(|tool| resolve_command_in_path(Path::new(tool), lean_path, repo_root));
    let mut candidates: Vec<&Path> = commands.iter().flatten().map(PathBuf::as_path).collect();
    if let Some(elan) = elan_home {
        candidates.push(elan);
    }
    let in_project = candidates.iter().any(|path| leads_into(path, &project));
    if let Err(err) = toolchain::refuse_tracked_any(repo_root, &candidates) {
        return Err(fail_toolchain(report, err, 1));
    }
    report.toolchain_path = commands[0].as_ref().map(|path| path.display().to_string());
    report.toolchain_in_project = in_project.then_some(true);
    Ok(())
}

/// Whether Git tracks `path`, or cannot say so. `verify` did not write such a file here.
pub(crate) fn comes_with_a_commit(repo_root: &Path, path: &Path) -> bool {
    !matches!(toolchain::tracked_at(repo_root, &[path]), Ok(None))
}

/// The top of the Git repository that holds the project, or the project directory outside of one,
/// with its links resolved.
pub(super) fn project_top(repo_root: &Path) -> PathBuf {
    let written = || {
        repo_root
            .canonicalize()
            .unwrap_or_else(|_| repo_root.to_path_buf())
    };
    Repository::find(repo_root).map_or_else(|_| written(), |(found, _)| found.top)
}

/// Whether `path` is below `dir` as it is written or with its links followed. A link in the
/// project is as easy to change as a file.
pub(super) fn leads_into(path: &Path, dir: &Path) -> bool {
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
pub(super) fn note_toolchain(repo_root: &Path, tools: &LeanTools, report: &mut VerifyReport) {
    let sysroot = tools.sysroot();
    if leads_into(sysroot, &project_top(repo_root)) {
        report.toolchain_in_project = Some(true);
    }
    report.toolchain_path = Some(sysroot.display().to_string());
    if report.toolchain_in_project == Some(true) {
        eprintln!("warning: {TOOLCHAIN_IN_PROJECT}");
    }
}

pub(super) fn elapsed_ms(started: Instant) -> u64 {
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

pub(super) fn ci_commit_sha_with(lookup: &impl Fn(&str) -> Option<String>) -> Option<String> {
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
pub(super) fn ci_commit_sha() -> Option<String> {
    ci_commit_sha_with(&env_non_empty)
}

pub(super) fn ci_run_url_with(lookup: &impl Fn(&str) -> Option<String>) -> Option<String> {
    first_env(lookup, &["BLUFFPROOF_RUN_URL", "LEAN_SPEC_RUN_URL"]).or_else(|| {
        let server = lookup("GITHUB_SERVER_URL")?;
        let repository = lookup("GITHUB_REPOSITORY")?;
        let run_id = lookup("GITHUB_RUN_ID")?;
        Some(format!("{server}/{repository}/actions/runs/{run_id}"))
    })
}

pub(super) fn ci_run_url() -> Option<String> {
    ci_run_url_with(&env_non_empty)
}
