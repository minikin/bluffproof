//! The files `verify` writes its reports to: which paths it refuses, and how it writes them.

use std::collections::BTreeSet;
use std::env;
use std::ffi::OsStr;
use std::fs::{self, OpenOptions};
use std::io::{ErrorKind, Write as _};
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt as _;
use std::path::{Path, PathBuf};

use serde_json::Value;

use super::{
    ORACLE_TARGETS, SuiteOptions, SuitePlan, VerifyOptions, augmented_env, canonical_target,
    create_dir_all_for, normalize_env_path, resolve_command_in_path,
};
use crate::agents;
use crate::diagnostics::{self, Code, Stage};
use crate::report::{
    OutputFormat, VerifyReport, render_github_output, render_human, render_pr_comment,
};

#[derive(Clone, Copy)]
pub(super) enum ReportOutput {
    Main,
    Json,
    GitHub,
}

impl VerifyOptions {
    /// Whether an option asks for more than the text on the terminal.
    pub(crate) fn wants_report(&self) -> bool {
        self.format != OutputFormat::Human || self.report_outputs().next().is_some()
    }

    pub(super) fn report_outputs(&self) -> impl Iterator<Item = (ReportOutput, &Path)> {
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
        let built = ORACLE_TARGETS.map(|name| {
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

pub(super) fn validate_report_outputs(
    root: &Path,
    opts: &VerifyOptions,
    plan: &SuitePlan,
) -> Result<(), String> {
    if opts.report_outputs().next().is_none() {
        return Ok(());
    }
    let root =
        fs::canonicalize(root).map_err(|err| format!("resolving {}: {err}", root.display()))?;
    let protected = ProtectedPaths::resolve(&root, opts, plan)?;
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
        if !seen.insert(path.clone()) || protected.refuses(&path, metadata.as_ref(), kind, opts) {
            return Err(refuse());
        }
        let Some(metadata) = metadata else {
            continue;
        };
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
    Ok(())
}

/// What a report must not overwrite.
struct ProtectedPaths {
    /// Files and directories that decide the result of the project.
    inputs: BTreeSet<PathBuf>,
    /// `formal` and `formal/.lake`, which can be links to places outside the project.
    lean_dirs: [PathBuf; 2],
    config: PathBuf,
    binaries: ProtectedBinaries,
    suite_programs: BTreeSet<PathBuf>,
}

impl ProtectedPaths {
    fn resolve(root: &Path, opts: &VerifyOptions, plan: &SuitePlan) -> Result<Self, String> {
        let config = plan.config_path.as_deref();
        Ok(Self {
            inputs: agents::input_paths(root, opts.suites.config_path.as_deref())?
                .into_iter()
                .map(|path| report_destination(&path))
                .collect::<Result<_, _>>()?,
            config: report_destination(config.unwrap_or(&root.join(".bluffproof.toml")))?,
            lean_dirs: [
                report_destination(&root.join("formal"))?,
                report_destination(&root.join("formal/.lake"))?,
            ],
            binaries: ProtectedBinaries::resolve(root)?,
            suite_programs: report_suite_programs(root, opts, plan)?,
        })
    }

    fn refuses(
        &self,
        path: &Path,
        metadata: Option<&fs::Metadata>,
        kind: ReportOutput,
        opts: &VerifyOptions,
    ) -> bool {
        self.holds(path, metadata) || self.replaces_input(path, kind, opts)
    }

    /// Whether `path` is never a place for a report, whatever is there now.
    fn holds(&self, path: &Path, metadata: Option<&fs::Metadata>) -> bool {
        self.lean_dirs.iter().any(|dir| path.starts_with(dir))
            || self.binaries.contains(path, metadata)
            || path == self.config
            || self.suite_programs.contains(path)
    }

    /// Whether a report at `path` would replace an input. Among the inputs, only an earlier report
    /// may be replaced.
    fn replaces_input(&self, path: &Path, kind: ReportOutput, opts: &VerifyOptions) -> bool {
        let mut in_inputs = false;
        for relative in self
            .inputs
            .iter()
            .filter_map(|input| path.strip_prefix(input).ok())
        {
            if is_protected_report_input(relative) {
                return true;
            }
            in_inputs |= !agents::ignored_path(relative);
        }
        in_inputs && !is_safe_report_file(path, kind, opts)
    }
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
            | "go.mod"
            | "go.sum"
            | "go.work"
            | "go.work.sum"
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

pub(super) fn reject_report_outputs(
    report: &mut VerifyReport,
    opts: &VerifyOptions,
    error: String,
) -> i32 {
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

pub(super) fn finalize_verify(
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

#[cfg(test)]
mod tests {
    use super::super::*;
    use super::*;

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
                until: super::super::Until::End,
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
}
