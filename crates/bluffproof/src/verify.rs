use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs::{self, OpenOptions};
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, PermissionsExt};

use serde_json::{Value, json};

use crate::config::Config;
use crate::gherkin::FeatureSpec;
use crate::lean_audit::{
    DiscoveredSpec, build_combined_axiom_check_script, discover_specs, scan_forbidden_tokens,
    verify_axiom_output,
};
use crate::report::{
    GateStatus, OutputFormat, SpecReportEntry, SuiteReportEntry, VerifyReport,
    render_github_output, render_human, render_pr_comment, suite_failure_header,
};
use crate::{agents, gherkin};

const BDD_GENERATED_CASES: usize = 1_000;
const CLASSIC_MIN_REPLIES: usize = 100;
const SCENARIO_TIMEOUT: Duration = Duration::from_secs(5);

static NEXT_TEMP_ID: AtomicUsize = AtomicUsize::new(1);

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(prefix: &str) -> Result<Self, String> {
        let id = NEXT_TEMP_ID.fetch_add(1, Ordering::Relaxed);
        let path = env::temp_dir().join(format!("{prefix}-{}-{id}", std::process::id()));
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        builder.mode(0o700);
        builder
            .create(&path)
            .map_err(|err| format!("failed creating temp dir {}: {err}", path.display()))?;
        Ok(Self { path })
    }

    fn path(&self) -> &Path {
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
    suites: Vec<Suite>,
}

struct Suite {
    name: String,
    cwd: PathBuf,
    argv: Vec<String>,
    spec: Option<String>,
    env: BTreeMap<String, String>,
}

impl Suite {
    fn new(name: &str, cwd: &Path, argv: &[&str]) -> Self {
        Self {
            name: name.into(),
            cwd: cwd.into(),
            argv: argv.iter().map(|arg| (*arg).into()).collect(),
            spec: None,
            env: BTreeMap::new(),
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
                })
                .collect()
        } else {
            detect_suites(repo_root)
        };

        Ok(Self {
            config_path,
            require_suites: !proof_only
                && (options.require_suites || config.require_suites.unwrap_or(false)),
            suites,
        })
    }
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
                && gherkin::compiler::has_features(repo_root)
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

#[must_use]
pub(crate) fn find_repo_root(start: &Path) -> PathBuf {
    let mut cur = start.to_path_buf();
    loop {
        if cur.join("formal/lakefile.toml").is_file()
            || gherkin::compiler::has_features(&cur)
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
    let manifests = [
        "formal/lakefile.toml",
        "Cargo.toml",
        "package.json",
        "pyproject.toml",
    ];
    if manifests.iter().any(|name| start.join(name).is_file()) || start.join(".git").exists() {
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
    let mut entries: Vec<PathBuf> = Vec::new();
    let explicit_elan = env::var_os("ELAN_HOME");
    let home = env::var_os("HOME");
    let (elan_bin, elan_home) =
        resolve_elan_dirs(repo_root, explicit_elan.as_deref(), home.as_deref());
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

fn oracle_build_readiness(repo_root: &Path) -> Result<String, String> {
    if let Ok(binary) = resolve_oracle_binary(repo_root) {
        return Ok(format!("built ({})", binary.display()));
    }
    for key in ["BLUFFPROOF_ORACLE_BIN", "LEAN_ORACLE_BIN"] {
        if env::var_os(key)
            .as_deref()
            .and_then(normalize_env_path)
            .is_some()
        {
            return resolve_oracle_binary(repo_root).map(|p| p.display().to_string());
        }
    }
    let source = fs::read_to_string(repo_root.join("formal/lakefile.toml"))
        .map_err(|err| format!("cannot read formal/lakefile.toml: {err}"))?;
    let lakefile: toml::Table = source
        .parse()
        .map_err(|err| format!("invalid formal/lakefile.toml: {err}"))?;
    let oracle = lakefile
        .get("lean_exe")
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
        .find(|target| {
            matches!(
                target.get("name").and_then(toml::Value::as_str),
                Some("bluffproof-oracle" | "spec-oracle")
            )
        })
        .ok_or("no bluffproof-oracle or spec-oracle executable in formal/lakefile.toml")?;
    let root = oracle
        .get("root")
        .and_then(toml::Value::as_str)
        .unwrap_or("Main");
    let source = repo_root.join(format!("formal/{}.lean", root.replace('.', "/")));
    if !source.is_file() {
        return Err(format!("oracle source is missing: {}", source.display()));
    }
    Ok("ready to build".into())
}

pub(crate) fn run_doctor(repo_root: &Path, options: &SuiteOptions) -> i32 {
    let (path_env, elan_home) = match augmented_env(repo_root) {
        Ok(env_pair) => env_pair,
        Err(err) => {
            eprintln!("error: {err}");
            return 1;
        }
    };
    let toolchain = read_toolchain(repo_root);

    println!("Repository: {}", repo_root.display());
    println!("Pinned Lean toolchain: {toolchain}");
    let mut ready = true;
    for tool in ["lean", "lake"] {
        let found = command_in_path(Path::new(tool), &path_env, repo_root);
        let status = if found { "available" } else { "missing" };
        println!("  {tool}: {status}");
        ready &= found;
    }
    if command_in_path(Path::new("elan"), &path_env, repo_root) {
        let mut elan = Command::new("elan");
        elan.env("PATH", &path_env).current_dir(repo_root);
        if let Some(home) = elan_home {
            elan.env("ELAN_HOME", home);
        }
        match toolchain_installed(&mut elan, &toolchain) {
            Ok(true) => println!("  Toolchain: installed"),
            Ok(false) => {
                println!("  Toolchain: not installed via elan");
                ready = false;
            }
            Err(err) => {
                println!("  Toolchain: {err}");
                ready = false;
            }
        }
    }
    if !ready {
        eprintln!("Install Lean and Lake with `bluffproof toolchain --local`.");
    }

    let plan = match SuitePlan::resolve(repo_root, options, false) {
        Ok(plan) => plan,
        Err(err) => {
            eprintln!("error: {err}");
            return 2;
        }
    };
    if let Some(path) = &plan.config_path {
        println!("  Config: {} (valid)", path.display());
    } else {
        println!("  Config: no .bluffproof.toml");
    }

    let mut project_ready = true;
    match oracle_build_readiness(repo_root) {
        Ok(status) => println!("  Oracle: {status}"),
        Err(err) => {
            println!("  Oracle: {err}");
            project_ready = false;
        }
    }
    if plan.suites.is_empty() {
        let status = if plan.require_suites {
            "required but none selected"
        } else {
            "none selected"
        };
        println!("  Parity suites: {status}");
        project_ready &= !plan.require_suites;
    }
    for suite in &plan.suites {
        match suite.check(&path_env) {
            Ok(()) => println!(
                "  Suite {}: {} ({})",
                suite.name,
                suite.argv.join(" "),
                suite.cwd.display()
            ),
            Err(err) => {
                println!("  Suite {}: {err}", suite.name);
                project_ready = false;
            }
        }
    }
    if ready { i32::from(!project_ready) } else { 2 }
}

pub(crate) fn run_toolchain(repo_root: &Path, scope: InstallScope) -> i32 {
    let toolchain = read_toolchain(repo_root);
    let home = match scope {
        InstallScope::Local => Some(repo_root.join(".elan")),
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

    if let Some(bin) = elan_bin {
        let new_command = || {
            let mut cmd = Command::new(&bin);
            if let Some(home) = &home {
                cmd.env("ELAN_HOME", home);
            }
            cmd
        };
        match toolchain_installed(&mut new_command(), &toolchain) {
            Ok(true) => {
                println!("{toolchain} is already installed.");
                return 0;
            }
            Ok(false) => {}
            Err(err) => {
                eprintln!("error: {err}");
                return 1;
            }
        }
        return print_install_result(
            &toolchain,
            new_command()
                .args(["toolchain", "install", &toolchain])
                .status(),
        );
    }

    let temp_dir = match TempDirGuard::new("bluffproof-elan-init") {
        Ok(dir) => dir,
        Err(err) => {
            eprintln!("error: {err}");
            return 1;
        }
    };
    let tmp_script = temp_dir.path().join("elan-init.sh");

    let download = Command::new("curl")
        .args(["-fsSL", "--proto", "=https", "--tlsv1.2", "-o"])
        .arg(&tmp_script)
        .arg("https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh")
        .status();

    match download {
        Ok(status) if status.success() => {}
        Ok(status) => {
            eprintln!("error: curl failed to download elan installer ({status})");
            return 1;
        }
        Err(err) => {
            eprintln!("failed to run curl for elan installer: {err}");
            return 1;
        }
    }

    if !tmp_script.is_file() {
        eprintln!("error: elan installer script was not written");
        return 1;
    }

    let mut cmd = Command::new("sh");
    cmd.arg(&tmp_script)
        .args(["-y", "--no-modify-path", "--default-toolchain"])
        .arg(&toolchain);
    if let Some(home) = home {
        cmd.env("ELAN_HOME", home);
    }
    print_install_result(&toolchain, cmd.status())
}

fn print_install_result(toolchain: &str, result: std::io::Result<std::process::ExitStatus>) -> i32 {
    match result {
        Ok(status) if status.success() => {
            println!("Installed {toolchain}.");
            0
        }
        Ok(status) => {
            eprintln!("error: installation failed ({status})");
            1
        }
        Err(err) => {
            eprintln!("error: failed to install {toolchain}: {err}");
            1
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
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

const RUST_PARITY_TEMPLATE: &str = r##"use std::io::Write;
use std::process::{Command, Stdio};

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
    let values: Vec<_> = (0_u64..99).chain([9_007_199_254_740_991]).collect();
    for &value in &values {
        writeln!(
            oracle.stdin.as_mut().expect("oracle stdin"),
            r#"{{"spec":"@slug@","input":{{"value":{value}}}}}"#
        ).expect("write oracle request");
    }
    let output = oracle.wait_with_output().expect("read oracle responses");
    assert!(output.status.success());
    let stdout = String::from_utf8(output.stdout).expect("UTF-8 response");
    let responses: Vec<_> = stdout.lines().collect();
    assert_eq!(responses.len(), values.len());
    for (expected, value) in responses.into_iter().zip(values) {
        assert_eq!(expected, evaluate(value), "counterexample input: {value}");
    }
}
"##;

const TYPESCRIPT_PARITY_TEMPLATE: &str = r#"import { spawnSync } from "node:child_process";
import { expect, test } from "vitest";

function evaluate(value: number) {
  return { result: value };
}

test.skipIf(!process.env.BLUFFPROOF_ORACLE_BIN)("matches the Lean oracle", () => {
  const values = [...Array.from({ length: 99 }, (_, index) => index), Number.MAX_SAFE_INTEGER];
  const input = values.map(value => JSON.stringify({ spec: "@slug@", input: { value } })).join("\n");
  const oracle = spawnSync(process.env.BLUFFPROOF_ORACLE_BIN!, [], {
    input: input + "\n",
    encoding: "utf8",
  });
  expect(oracle.status, oracle.error?.message ?? oracle.stderr).toBe(0);
  const responses = oracle.stdout.trim().split("\n").map(line => JSON.parse(line));
  expect(responses).toHaveLength(values.length);
  for (const [index, value] of values.entries()) {
    expect(evaluate(value), `counterexample input: ${value}`).toEqual(responses[index]);
  }
});
"#;

const PYTHON_PARITY_TEMPLATE: &str = r#"import json
import os
import subprocess

import pytest


def evaluate(value):
    return {"result": value}


def _mismatch(value, expected, actual):
    return f"counterexample input: {value}\nexpected: {expected}\nactual: {actual}"


def test_matches_lean_oracle():
    binary = os.environ.get("BLUFFPROOF_ORACLE_BIN")
    if not binary:
        pytest.skip("run bluffproof verify to supply the Lean oracle")
    values = [*range(99), 9_007_199_254_740_991]
    requests = [json.dumps({"spec": "@slug@", "input": {"value": value}}) for value in values]
    oracle = subprocess.run(
        [binary], input="\n".join(requests) + "\n", capture_output=True, text=True, check=True
    )
    responses = [json.loads(line) for line in oracle.stdout.splitlines()]
    assert len(responses) == len(values)
    for expected, value in zip(responses, values):
        actual = evaluate(value)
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

pub(crate) fn run_init(repo_root: &Path, slug: &str, language: InitLanguage) -> i32 {
    if !is_valid_slug(slug) {
        eprintln!(
            "error: invalid spec slug '{slug}'; expected lowercase [0-9a-z][0-9a-z_-]* (not 'oracle-wire')"
        );
        return 2;
    }

    let short_slug = strip_numeric_prefix(slug);
    let pascal = to_pascal_case(short_slug);
    if pascal.is_empty()
        || pascal == "OracleWire"
        || pascal.starts_with(|c: char| c.is_ascii_digit())
    {
        eprintln!("error: slug '{slug}' does not yield a valid Lean module name");
        return 2;
    }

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
        "import Lean.Data.Json\nimport Specs.OracleWire\n\nnamespace Specs.{pascal}\n\nopen Lean (FromJson Json ToJson)\n\nstructure SpecInput where\n  value : Nat\n  deriving Repr, DecidableEq, FromJson, ToJson\n\nstructure SpecOutput where\n  result : Nat\n  deriving Repr, DecidableEq, FromJson, ToJson\n\ndef evaluate (input : SpecInput) : SpecOutput :=\n  {{ result := input.value }}\n\ndef evalWireJson (j : Json) : Except String Json := do\n  OracleWire.checkExactKeys \"payload\" [\"value\"] j\n  let input ← Lean.fromJson? (α := SpecInput) j\n  OracleWire.checkSafeNat \"payload.value\" input.value\n  pure (Lean.toJson (evaluate input))\n\nexample : evaluate {{ value := 3 }} = {{ result := 3 }} := by\n  decide\n\ntheorem evaluate_identity (x : SpecInput) : (evaluate x).result = x.value := by\n  rfl\n\nend Specs.{pascal}\n"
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

fn reject_report_outputs(report: &mut VerifyReport, error: String) -> i32 {
    report.preflight_failure = Some("Output");
    eprintln!("error: {error}");
    report.failure_excerpt = Some(error);
    2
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
        suites: Vec::new(),
    };
    if let Err(err) = validate_report_outputs(repo_root, opts, plan.as_ref().unwrap_or(&fallback)) {
        return reject_report_outputs(&mut report, err);
    }
    match plan {
        Ok(plan) => verify_and_stamp(repo_root, opts, &plan, &mut report, started),
        Err(err) => {
            report.preflight_failure = Some("Config");
            report.failure_excerpt = Some(err);
            report.total_duration_ms = Some(elapsed_ms(started));
            finalize_verify(&mut report, opts, 2, || Ok(()))
        }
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
    let snapshot = || agents::fingerprint_with(root, config_path, &outputs);
    let before =
        should_stamp.then(|| materialize_empty_lake_manifest(root).and_then(|()| snapshot()));
    let mut code = verify_project(root, opts, plan, report);
    if let Err(err) = validate_report_outputs(root, opts, plan) {
        return reject_report_outputs(report, err);
    }
    let mut pending = None;
    if code == 0
        && let Some(before) = before
    {
        let complete =
            opts.spec_filter.is_none() && opts.suites.names.is_empty() && config_path.is_none();
        let prepared = before.and_then(|before| {
            require_snapshot(&before, &snapshot)?;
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
    finalize_verify(report, opts, code, || {
        if let Some((before, stamp)) = pending {
            let final_hash = agents::fingerprint_with(root, config_path, &[])?;
            require_snapshot(&before, &snapshot)?;
            stamp.persist(root, config_path, &final_hash)?;
        }
        Ok(())
    })
}

fn require_snapshot(
    expected: &str,
    snapshot: &impl Fn() -> Result<String, String>,
) -> Result<(), String> {
    if snapshot()? == expected {
        Ok(())
    } else {
        Err(INPUTS_CHANGED.into())
    }
}

fn materialize_empty_lake_manifest(root: &Path) -> Result<(), String> {
    let formal = root.join("formal");
    let path = formal.join("lake-manifest.json");
    if !path.exists()
        && let Ok(source) = fs::read_to_string(formal.join("lakefile.toml"))
        && let Ok(lakefile) = source.parse::<toml::Table>()
        && !lakefile.contains_key("require")
    {
        write_new_file(&path, EMPTY_LAKE_MANIFEST)?;
    }
    Ok(())
}

fn verify_project(
    repo_root: &Path,
    opts: &VerifyOptions,
    plan: &SuitePlan,
    report: &mut VerifyReport,
) -> i32 {
    let (path_env, elan_home) = match augmented_env(repo_root) {
        Ok(env_pair) => env_pair,
        Err(err) => {
            report.preflight_failure = Some("Toolchain");
            report.failure_excerpt = Some(err);
            return 1;
        }
    };
    if !command_in_path(Path::new("lake"), &path_env, repo_root) {
        report.preflight_failure = Some("Toolchain");
        report.failure_excerpt = Some(format!(
            "'lake' not found. Install Lean 4 ({}) with `bluffproof toolchain --local`.",
            report.toolchain
        ));
        return 2;
    }
    let Some(features) = run_lean_gates(
        repo_root,
        opts.spec_filter.as_deref(),
        opts.suites.config_path.as_deref(),
        &path_env,
        elan_home.as_deref(),
        report,
    ) else {
        return 1;
    };
    if opts.proof_only {
        report.passed = true;
        return 0;
    }
    run_parity(
        repo_root,
        resolve_oracle_binary(repo_root),
        plan,
        &features,
        &path_env,
        elan_home.as_deref(),
        report,
    )
}

fn run_parity(
    root: &Path,
    oracle_bin: Result<PathBuf, String>,
    plan: &SuitePlan,
    features: &[FeatureSpec],
    path_env: &OsStr,
    elan_home: Option<&Path>,
    report: &mut VerifyReport,
) -> i32 {
    if plan.suites.is_empty() {
        if plan.require_suites {
            report.oracle_parity = GateStatus::Failed;
            report.failure_excerpt = Some(
                "no differential test suites were selected (--require-suites or require_suites)"
                    .into(),
            );
            return 1;
        }
        report.oracle_parity = GateStatus::Pending;
        report.passed = true;
        return 0;
    }

    if !features.is_empty()
        && let Err(err) =
            gherkin::harness::check_production_adapters(root, features, plan.config_path.as_deref())
    {
        report.oracle_parity = GateStatus::Failed;
        report.failure_excerpt = Some(err);
        return 1;
    }

    let oracle_bin = match oracle_bin {
        Ok(path) => path,
        Err(err) => {
            report.oracle_parity = GateStatus::Failed;
            report.failure_excerpt = Some(err);
            return 1;
        }
    };
    let mut aliases = BTreeMap::new();
    for feature in features {
        let slug = feature.slug.as_str();
        aliases.insert(slug, slug);
        aliases.insert(strip_numeric_prefix(slug), slug);
    }
    report.suites.extend(plan.suites.iter().map(|suite| {
        let targets: Vec<_> = features
            .iter()
            .filter(|feature| {
                suite
                    .spec
                    .as_deref()
                    .is_none_or(|spec| aliases.get(spec) == Some(&feature.slug.as_str()))
            })
            .collect();
        let requirements = ParityRequirements {
            min_valid_replies: if targets.is_empty() {
                CLASSIC_MIN_REPLIES
            } else {
                targets
                    .iter()
                    .map(|feature| comparison_minimum(feature))
                    .sum()
            },
            targets,
            aliases: &aliases,
        };
        run_suite_cmd(suite, &oracle_bin, path_env, elan_home, &requirements)
    }));

    let all_suites_ok = report.suites.iter().all(|s| s.passed);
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

fn run_lean_gates(
    repo_root: &Path,
    spec_filter: Option<&str>,
    config_path: Option<&Path>,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    report: &mut VerifyReport,
) -> Option<Vec<FeatureSpec>> {
    let formal_dir = repo_root.join("formal");

    if let Err(err) = scan_forbidden_tokens(&formal_dir) {
        report.forbidden_scan = GateStatus::Failed;
        report.failure_excerpt = Some(format!("Forbidden Lean construct scan failed:\n{err}"));
        return None;
    }
    report.forbidden_scan = GateStatus::Passed;

    let checked = match gherkin::compiler::verify_features(repo_root, spec_filter, config_path) {
        Ok(features) => features,
        Err(err) => {
            report.failure_excerpt = Some(format!("Spec discovery failed:\n{err}"));
            return None;
        }
    };
    let features = checked.features;
    let specs = match discover_specs(&formal_dir, spec_filter) {
        Ok(list) => list,
        Err(err) => {
            report.failure_excerpt = Some(format!("Spec discovery failed:\n{err}"));
            return None;
        }
    };
    report.specs_total = specs.len();

    if let Err(err) = run_lake_build(
        &formal_dir,
        path_env,
        elan_home,
        report.proof_only,
        !features.is_empty(),
    ) {
        report.lake_build = GateStatus::Failed;
        report.failure_excerpt = Some(format!("lake build --wfail failed:\n{err}"));
        return None;
    }
    report.lake_build = GateStatus::Passed;

    if let Err(err) = run_leanchecker_gate(&formal_dir, &specs, path_env, elan_home) {
        report.kernel_check = GateStatus::Failed;
        report.failure_excerpt = Some(format!("lake env leanchecker failed:\n{err}"));
        return None;
    }
    report.kernel_check = GateStatus::Passed;

    let all_theorems: Vec<String> = specs.iter().flat_map(|s| s.theorems.clone()).collect();
    let audit_script = build_combined_axiom_check_script(&specs, &checked.type_ranges);
    let axiom_out = match run_lake_lean_stdin(&formal_dir, &audit_script, path_env, elan_home) {
        Ok(out) => out,
        Err(err) => {
            report.axiom_audit = GateStatus::Failed;
            report.failure_excerpt = Some(format!("Lean axiom audit invocation failed:\n{err}"));
            return None;
        }
    };

    let axioms_map = match verify_axiom_output(&all_theorems, &axiom_out) {
        Ok(map) => map,
        Err(err) => {
            report.axiom_audit = GateStatus::Failed;
            report.failure_excerpt = Some(format!("Axiom audit failed:\n{err}\n\n{axiom_out}"));
            return None;
        }
    };
    report.axiom_audit = GateStatus::Passed;

    if !features.is_empty() {
        if let Err(err) = verify_bdd_scenarios(&formal_dir, &features) {
            report.bdd_scenarios = Some(GateStatus::Failed);
            report.failure_excerpt = Some(format!("Built-oracle scenario audit failed:\n{err}"));
            return None;
        }
        report.bdd_scenarios = Some(GateStatus::Passed);
    }

    for spec in &specs {
        let mut union = BTreeSet::new();
        for thm in &spec.theorems {
            if let Some(ax_list) = axioms_map.get(thm) {
                for ax in ax_list {
                    union.insert(ax.clone());
                }
            }
        }
        report.theorems_verified += spec.theorems.len();
        report.examples_verified += spec.example_count;
        report.specs_passed += 1;
        report.specs.push(SpecReportEntry {
            module_name: spec.module_name.clone(),
            rel_path: spec.rel_path.clone(),
            theorem_count: spec.theorems.len(),
            example_count: spec.example_count,
            axioms: union.into_iter().collect(),
            passed: true,
        });
    }

    Some(features)
}

fn render_verify(report: &VerifyReport, opts: &VerifyOptions) -> String {
    match opts.format {
        OutputFormat::Human => render_human(report),
        OutputFormat::Json => verify_json(report),
        OutputFormat::Markdown | OutputFormat::PrComment => {
            render_pr_comment(report, &opts.comment_marker)
        }
    }
}

fn verify_json(report: &VerifyReport) -> String {
    serde_json::to_string_pretty(report).expect("verification report fields serialize to JSON")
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
            ReportOutput::Json => agents::write_atomic(path, verify_json(report).as_bytes()),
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
        Err(err) => Some(("Output", err)),
        Ok(()) if code == 0 => persist().err().map(|err| ("Stamp", err)),
        Ok(()) => None,
    };
    if let Some((stage, err)) = failure {
        report.passed = false;
        report.preflight_failure = Some(stage);
        report.failure_excerpt = Some(err);
        code = 1;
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

fn built_bdd_oracle(formal_dir: &Path) -> Result<PathBuf, String> {
    let path = formal_dir.join(format!(
        ".lake/build/bin/bluffproof-oracle{}",
        env::consts::EXE_SUFFIX
    ));
    fs::canonicalize(&path)
        .map_err(|err| format!("resolving built oracle {}: {err}", path.display()))
}

fn verify_bdd_scenarios(formal_dir: &Path, features: &[FeatureSpec]) -> Result<(), String> {
    let binary = built_bdd_oracle(formal_dir)?;
    let temp = TempDirGuard::new("bluffproof-scenarios")?;
    for feature in features {
        let slug = feature.slug.as_str();
        let alias = strip_numeric_prefix(slug);
        for route in [slug].into_iter().chain((alias != slug).then_some(alias)) {
            for scenario in &feature.scenarios {
                let context = || {
                    format!(
                        "spec {slug:?}, route {route:?}, scenario {:?}",
                        scenario.title
                    )
                };
                let actual = query_built_oracle(
                    formal_dir,
                    &binary,
                    temp.path(),
                    &json!({"spec": route, "input": scenario.input}),
                )
                .map_err(|err| format!("{}: {err}", context()))?;
                if actual.as_object() != Some(&scenario.output) {
                    return Err(format!(
                        "{}: expected {}, got {actual}",
                        context(),
                        json!(scenario.output)
                    ));
                }
            }
            let actual = query_built_oracle(
                formal_dir,
                &binary,
                temp.path(),
                &json!({"spec": route, "input": {"__bluffproof_probe__": null}}),
            )
            .map_err(|err| format!("spec {slug:?}, route {route:?}, invalid-wire probe: {err}"))?;
            if !is_wire_error(&actual) {
                return Err(format!(
                    "spec {slug:?}, route {route:?}, invalid-wire probe: expected a string error, got {actual}"
                ));
            }
        }
    }
    Ok(())
}

fn query_built_oracle(
    formal_dir: &Path,
    binary: &Path,
    temp: &Path,
    request: &Value,
) -> Result<Value, String> {
    let run = || -> std::io::Result<String> {
        // Regular files give the oracle EOF and prevent pipe backpressure during a probe.
        let input_path = temp.join("stdin");
        let output_path = temp.join("stdout");
        let stderr_path = temp.join("stderr");
        fs::write(&input_path, format!("{request}\n"))?;
        let mut child = Command::new(binary)
            .current_dir(formal_dir)
            .stdin(fs::File::open(input_path)?)
            .stdout(fs::File::create(&output_path)?)
            .stderr(fs::File::create(&stderr_path)?)
            .spawn()?;
        let deadline = Instant::now() + SCENARIO_TIMEOUT;
        loop {
            match child.try_wait() {
                Ok(Some(status)) if status.success() => return fs::read_to_string(output_path),
                Ok(Some(status)) => {
                    let stderr = fs::read_to_string(stderr_path).unwrap_or_default();
                    return Err(std::io::Error::other(format!(
                        "oracle exited with {status}: {}",
                        stderr.trim()
                    )));
                }
                Ok(None) if Instant::now() < deadline => thread::sleep(Duration::from_millis(5)),
                result => {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err(result.err().unwrap_or_else(|| {
                        std::io::Error::new(
                            ErrorKind::TimedOut,
                            "oracle did not exit within 5 seconds",
                        )
                    }));
                }
            }
        }
    };
    let reply = run().map_err(|err| err.to_string())?;
    let mut lines = reply.lines();
    let line = lines.next().ok_or("oracle returned no reply")?;
    if lines.next().is_some() {
        return Err("oracle returned more than one reply".into());
    }
    serde_json::from_str(line).map_err(|err| format!("invalid JSON reply: {err}"))
}

fn run_lake_build(
    formal_dir: &Path,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    proof_only: bool,
    bdd_oracle: bool,
) -> Result<(), String> {
    let mut cmd = Command::new("lake");
    cmd.arg("build")
        .arg("--wfail")
        .current_dir(formal_dir)
        .env("PATH", path_env);
    if proof_only {
        cmd.arg("Specs");
    } else if bdd_oracle {
        cmd.arg("@");
    }
    if bdd_oracle {
        cmd.arg("bluffproof-oracle");
    }
    if let Some(eh) = elan_home {
        cmd.env("ELAN_HOME", eh);
    }
    let output = cmd
        .output()
        .map_err(|err| format!("failed executing `lake build --wfail`: {err}"))?;
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    if !output.status.success() {
        return Err(combined);
    }
    Ok(())
}

fn run_leanchecker_gate(
    formal_dir: &Path,
    specs: &[DiscoveredSpec],
    path_env: &OsStr,
    elan_home: Option<&Path>,
) -> Result<(), String> {
    if specs.is_empty() {
        return Ok(());
    }
    let next_idx = AtomicUsize::new(0);
    let failures: Mutex<Vec<String>> = Mutex::new(Vec::new());
    let worker_count = specs.len().min(8);

    thread::scope(|scope| {
        for _ in 0..worker_count {
            scope.spawn(|| {
                loop {
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    let Some(spec) = specs.get(idx) else {
                        break;
                    };
                    let mut cmd = Command::new("lake");
                    cmd.args(["env", "leanchecker", &spec.module_name])
                        .current_dir(formal_dir)
                        .env("PATH", path_env);
                    if let Some(eh) = elan_home {
                        cmd.env("ELAN_HOME", eh);
                    }
                    match cmd.output() {
                        Ok(out) if out.status.success() => {}
                        Ok(out) => {
                            let combined = format!(
                                "{}{}",
                                String::from_utf8_lossy(&out.stdout),
                                String::from_utf8_lossy(&out.stderr)
                            );
                            failures
                                .lock()
                                .expect("leanchecker worker lock poisoned")
                                .push(format!("{}:\n{}", spec.module_name, combined.trim()));
                        }
                        Err(err) => {
                            failures
                                .lock()
                                .expect("leanchecker worker lock poisoned")
                                .push(format!(
                                    "{}: failed executing leanchecker: {err}",
                                    spec.module_name
                                ));
                        }
                    }
                }
            });
        }
    });

    let collected = failures
        .into_inner()
        .expect("leanchecker worker lock poisoned");
    if collected.is_empty() {
        Ok(())
    } else {
        Err(collected.join("\n\n"))
    }
}

fn run_lake_lean_stdin(
    formal_dir: &Path,
    script: &str,
    path_env: &OsStr,
    elan_home: Option<&Path>,
) -> Result<String, String> {
    let mut cmd = Command::new("lake");
    cmd.args(["env", "lean", "--stdin"])
        .current_dir(formal_dir)
        .env("PATH", path_env)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(eh) = elan_home {
        cmd.env("ELAN_HOME", eh);
    }
    let mut child = cmd
        .spawn()
        .map_err(|err| format!("failed spawning `lake env lean --stdin`: {err}"))?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(script.as_bytes())
            .map_err(|err| format!("failed piping check script to lean: {err}"))?;
    }
    let out = child
        .wait_with_output()
        .map_err(|err| format!("failed waiting on lean axiom check: {err}"))?;
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    if !out.status.success() {
        return Err(combined);
    }
    Ok(combined)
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

fn resolve_oracle_binary_with(
    repo_root: &Path,
    bluffproof_bin: Option<&OsStr>,
    legacy_bin: Option<&OsStr>,
) -> Result<PathBuf, String> {
    for (env_name, candidate) in [
        ("BLUFFPROOF_ORACLE_BIN", bluffproof_bin),
        ("LEAN_ORACLE_BIN", legacy_bin),
    ] {
        if let Some(raw) = candidate
            && let Some(path) = normalize_env_path(raw)
        {
            let abs = std::path::absolute(&path).unwrap_or(path);
            if abs.is_file() {
                return Ok(abs);
            }
            return Err(format!("{env_name} does not exist: {}", abs.display()));
        }
    }

    let primary = repo_root.join("formal/.lake/build/bin/bluffproof-oracle");
    if primary.is_file() {
        return Ok(std::path::absolute(&primary).unwrap_or(primary));
    }

    // Fall back to pre-rename Lake output name when running against an older formal build tree.
    let legacy = repo_root.join("formal/.lake/build/bin/spec-oracle");
    if legacy.is_file() {
        return Ok(std::path::absolute(&legacy).unwrap_or(legacy));
    }

    Err(format!(
        "compiled Lean oracle binary not found at {}",
        primary.display()
    ))
}

fn resolve_oracle_binary(repo_root: &Path) -> Result<PathBuf, String> {
    let bluffproof_bin = env::var_os("BLUFFPROOF_ORACLE_BIN");
    let legacy_bin = env::var_os("LEAN_ORACLE_BIN");
    resolve_oracle_binary_with(repo_root, bluffproof_bin.as_deref(), legacy_bin.as_deref())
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

fn comparison_minimum(feature: &FeatureSpec) -> usize {
    BDD_GENERATED_CASES + feature.scenarios.len()
}

struct ParityRequirements<'a> {
    min_valid_replies: usize,
    targets: Vec<&'a FeatureSpec>,
    aliases: &'a BTreeMap<&'a str, &'a str>,
}

impl ParityRequirements<'_> {
    fn normalize<'a>(&'a self, slug: &'a str) -> &'a str {
        self.aliases.get(slug).copied().unwrap_or(slug)
    }
}

struct ParityLogs {
    requests: PathBuf,
    replies: PathBuf,
    report: PathBuf,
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
    input: Value,
    actual: Value,
}

#[derive(Default)]
struct VerifiedComparisons {
    count: usize,
    inputs: BTreeSet<String>,
}

fn canonical_json(value: &Value) -> String {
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
        };
        for path in [&logs.requests, &logs.replies] {
            fs::create_dir(path)
                .map_err(|err| format!("failed creating {}: {err}", path.display()))?;
        }
        Ok(logs)
    }

    fn observe(&self, requirements: &ParityRequirements<'_>) -> Result<OracleObservations, String> {
        let mut observed = OracleObservations::default();
        for entry in fs::read_dir(&self.requests)
            .map_err(|err| format!("reading oracle requests: {err}"))?
            .filter_map(Result::ok)
        {
            let Ok(requests) = fs::read_to_string(entry.path()) else {
                continue;
            };
            let Ok(replies) = fs::read_to_string(self.replies.join(entry.file_name())) else {
                continue;
            };
            for (request, reply) in requests.lines().zip(replies.lines()) {
                let (Ok(request), Ok(reply)) = (
                    serde_json::from_str::<Value>(request),
                    serde_json::from_str::<Value>(reply),
                ) else {
                    continue;
                };
                let (Some(slug), Some(input)) = (request["spec"].as_str(), request.get("input"))
                else {
                    continue;
                };
                if reply.is_null() || is_wire_error(&reply) {
                    continue;
                }
                // Suites must exercise the canonical route. Aliases share comparison evidence.
                *observed.counts.entry(slug.to_owned()).or_default() += 1;
                if !requirements.targets.is_empty() {
                    let slug = requirements.normalize(slug);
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
        }
        Ok(observed)
    }

    fn verify_comparisons(
        &self,
        requirements: &ParityRequirements<'_>,
        observed: &mut OracleObservations,
    ) -> Result<BTreeMap<String, VerifiedComparisons>, String> {
        let rows = match fs::read_to_string(&self.report) {
            Ok(rows) => rows,
            Err(err) if err.kind() == ErrorKind::NotFound => return Ok(BTreeMap::new()),
            Err(err) => return Err(format!("reading BLUFFPROOF_PARITY_REPORT: {err}")),
        };
        let mut verified = BTreeMap::<_, VerifiedComparisons>::new();
        for (index, line) in rows.lines().enumerate() {
            let row: Comparison = serde_json::from_str(line).map_err(|err| {
                format!("invalid BLUFFPROOF_PARITY_REPORT line {}: {err}", index + 1)
            })?;
            let slug = requirements.normalize(&row.spec);
            let input = canonical_json(&row.input);
            let key = (slug.to_owned(), input);
            let answer = observed.by_input.get_mut(&key).filter(|answer| answer.remaining > 0)
                .ok_or_else(|| format!("BLUFFPROOF_PARITY_REPORT has no matching oracle reply for spec {slug:?}, input {}", key.1))?;
            let actual = canonical_json(&row.actual);
            if actual != answer.reply {
                return Err(format!(
                    "spec {slug:?} disagrees with the compiled oracle\ncounterexample input: {}\nexpected: {}\nactual: {actual}",
                    key.1, answer.reply
                ));
            }
            answer.remaining -= 1;
            let evidence = verified.entry(key.0).or_default();
            evidence.count += 1;
            evidence.inputs.insert(key.1);
        }
        Ok(verified)
    }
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
    // Use matching log names per process and keep the oracle at the shim's PID for signals.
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
exec "#,
        &oracle,
        br#" "$@" 3<&- < "$in_fifo" > "$out_fifo"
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

fn run_suite_cmd(
    suite: &Suite,
    oracle_bin: &Path,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    requirements: &ParityRequirements<'_>,
) -> SuiteReportEntry {
    let start = Instant::now();
    let result = (|| {
        suite.check(path_env)?;
        let shim_dir = TempDirGuard::new("bluffproof-oracle-shim")?;
        let logs = ParityLogs::new(shim_dir.path())?;
        let shim_bin = create_oracle_shim(&shim_dir, oracle_bin, &logs)?;
        let mut cmd = Command::new(suite.program());
        cmd.args(&suite.argv[1..])
            .current_dir(&suite.cwd)
            .envs(&suite.env)
            .env_remove("__BLUFFPROOF_REAL_ORACLE")
            .env_remove("__BLUFFPROOF_ORACLE_REPLIES")
            .env("PATH", suite.path_env(path_env))
            .env("BLUFFPROOF_ORACLE_BIN", &shim_bin)
            .env("LEAN_ORACLE_BIN", &shim_bin)
            .env("BLUFFPROOF_PARITY_REPORT", &logs.report);
        if let Some(eh) = elan_home.filter(|_| !suite.env.contains_key("ELAN_HOME")) {
            cmd.env("ELAN_HOME", eh);
        }
        if let Some(spec) = &suite.spec {
            cmd.env("BLUFFPROOF_SPEC", spec);
        }
        let out = cmd
            .output()
            .map_err(|err| format!("failed spawning {}: {err}", suite.program().display()))?;
        let combined = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        if !out.status.success() {
            return Err(combined);
        }
        check_parity_logs(&logs, requirements).map_err(|mut detail| {
            if !combined.trim().is_empty() {
                detail.push_str("\n\n");
                detail.push_str(combined.trim_end());
            }
            detail
        })
    })();
    let (evidence, detail) = match result {
        Ok(evidence) => (Some(evidence), String::new()),
        Err(err) => (None, err),
    };
    SuiteReportEntry {
        language: suite.name.clone(),
        command: suite.argv.join(" "),
        passed: evidence.is_some(),
        duration_ms: elapsed_ms(start),
        detail,
        oracle_replies: evidence.as_ref().map(|evidence| evidence.oracle_replies),
        suite_reported_comparisons: evidence
            .as_ref()
            .and_then(|evidence| evidence.suite_reported_comparisons),
        comparison_mode: evidence.map(|evidence| {
            if evidence.suite_reported_comparisons.is_some() {
                "suite_reported"
            } else {
                "suite_assertions"
            }
        }),
    }
}

struct SuiteEvidence {
    oracle_replies: usize,
    suite_reported_comparisons: Option<usize>,
}

fn check_parity_logs(
    logs: &ParityLogs,
    requirements: &ParityRequirements<'_>,
) -> Result<SuiteEvidence, String> {
    if !fs::read_dir(&logs.replies).is_ok_and(|mut entries| entries.next().is_some()) {
        return Err("test runner exited 0 without invoking BLUFFPROOF_ORACLE_BIN; ordinary unit tests do not establish Oracle Parity".into());
    }
    let mut observed = logs.observe(requirements)?;
    let total: usize = observed.counts.values().sum();
    for feature in &requirements.targets {
        let slug = &feature.slug;
        let minimum = comparison_minimum(feature);
        let count = observed.counts.get(slug).copied().unwrap_or_default();
        if count < minimum {
            return Err(format!(
                "spec {slug:?} needs at least {minimum} non-error oracle replies, found {count}"
            ));
        }
    }
    let required = requirements.min_valid_replies;
    if total == 0 && required > 0 {
        return Err("test runner exited 0 without any non-error reply from BLUFFPROOF_ORACLE_BIN; wire-rejection checks or idle oracle processes do not establish Oracle Parity".into());
    }
    if total < required {
        return Err(format!(
            "suite needs at least {required} non-error oracle replies, found {total}"
        ));
    }
    if requirements.targets.is_empty() {
        return Ok(SuiteEvidence {
            oracle_replies: total,
            suite_reported_comparisons: None,
        });
    }

    let comparisons = logs.verify_comparisons(requirements, &mut observed)?;
    let empty = VerifiedComparisons::default();
    for feature in &requirements.targets {
        let slug = &feature.slug;
        let evidence = comparisons.get(slug).unwrap_or(&empty);
        let minimum = comparison_minimum(feature);
        if evidence.count < minimum {
            return Err(format!(
                "spec {slug:?} needs at least {minimum} suite-reported comparisons matching the oracle in BLUFFPROOF_PARITY_REPORT, found {}",
                evidence.count
            ));
        }
        for scenario in &feature.scenarios {
            let input = canonical_json(&Value::Object(scenario.input.clone()));
            if !evidence.inputs.contains(&input) {
                return Err(format!(
                    "spec {slug:?} is missing the implementation comparison for scenario {:?}",
                    scenario.title
                ));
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
        oracle_replies: total,
        suite_reported_comparisons: Some(comparisons.values().map(|evidence| evidence.count).sum()),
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
    fn oracle_resolution_prefers_bluffproof_names_and_keeps_legacy_fallbacks() {
        let root = temp_test_dir("oracle-precedence");
        let custom_new = root.join("custom-new-oracle");
        let custom_legacy = root.join("custom-legacy-oracle");
        let bin_new = root.join("formal/.lake/build/bin/bluffproof-oracle");
        let bin_legacy = root.join("formal/.lake/build/bin/spec-oracle");

        fs::write(&custom_new, "new").expect("write custom_new");
        fs::write(&custom_legacy, "legacy").expect("write custom_legacy");
        fs::write(&bin_new, "bin-new").expect("write bin_new");
        fs::write(&bin_legacy, "bin-legacy").expect("write bin_legacy");

        let abs_new = std::path::absolute(&custom_new).expect("abs new");
        let abs_legacy = std::path::absolute(&custom_legacy).expect("abs legacy");
        let abs_bin_new = std::path::absolute(&bin_new).expect("abs bin new");
        let abs_bin_legacy = std::path::absolute(&bin_legacy).expect("abs bin legacy");
        let missing = root.join("missing");

        assert_eq!(
            resolve_oracle_binary_with(
                &root,
                Some(custom_new.as_os_str()),
                Some(custom_legacy.as_os_str())
            ),
            Ok(abs_new)
        );
        assert_eq!(
            resolve_oracle_binary_with(
                &root,
                Some(OsStr::new("")),
                Some(custom_legacy.as_os_str())
            ),
            Ok(abs_legacy)
        );
        assert_eq!(
            resolve_oracle_binary_with(
                &root,
                Some(missing.as_os_str()),
                Some(custom_legacy.as_os_str())
            ),
            Err(format!(
                "BLUFFPROOF_ORACLE_BIN does not exist: {}",
                missing.display()
            ))
        );
        assert_eq!(
            resolve_oracle_binary_with(&root, None, None),
            Ok(abs_bin_new)
        );

        fs::remove_file(&bin_new).expect("rm new bin");
        assert_eq!(
            resolve_oracle_binary_with(&root, None, None),
            Ok(abs_bin_legacy)
        );

        fs::remove_file(&bin_legacy).expect("rm legacy bin");
        assert!(resolve_oracle_binary_with(&root, None, None).is_err());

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

    fn write_script(path: &Path, body: &str) {
        fs::write(path, body).expect("write test script");
        #[cfg(unix)]
        {
            let mut perms = fs::metadata(path).unwrap().permissions();
            perms.set_mode(0o755);
            fs::set_permissions(path, perms).unwrap();
        }
    }

    fn single_reply() -> ParityRequirements<'static> {
        ParityRequirements {
            min_valid_replies: 1,
            targets: Vec::new(),
            aliases: &EMPTY_ALIASES,
        }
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
            &fake_oracle,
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
                silent_bin,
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
            &fake_oracle,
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
            &fake_oracle,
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

for sig in (signal.SIGTERM, signal.SIGKILL):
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
            &sleeping_oracle,
            &path_env,
            None,
            &single_reply(),
        );
        assert!(hung_killed.passed, "detail: {}", hung_killed.detail);
        assert!(
            hung_killed.duration_ms < 2_000,
            "hung oracle waited {}ms instead of terminating immediately",
            hung_killed.duration_ms
        );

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
            suites: vec![Suite::new(
                "smoke",
                &root,
                &["sh", "-c", ONE_ORACLE_REQUEST],
            )],
        };
        let path_env = env::var_os("PATH").unwrap_or_default();
        let mut report = VerifyReport::default();
        assert_eq!(
            run_parity(&root, Ok(binary), &plan, &[], &path_env, None, &mut report),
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
                16,
                "valid",
                Some("non-error oracle replies, found 1"),
            ),
            (
                "example",
                1_001,
                16,
                "valid",
                Some("non-error oracle replies, found 0"),
            ),
            (
                "01-example",
                1_001,
                16,
                "empty",
                Some("BLUFFPROOF_PARITY_REPORT, found 0"),
            ),
            (
                "01-example",
                1_001,
                1,
                "valid",
                Some("16 distinct parity inputs, found 1"),
            ),
            (
                "01-example",
                1_001,
                16,
                "fabricated",
                Some("no matching oracle reply"),
            ),
            (
                "01-example",
                1_001,
                16,
                "wrong",
                Some("actual: {\"result\":7}"),
            ),
            (
                "01-example",
                1_001,
                16,
                "no-scenario",
                Some("scenario \"Still zero\""),
            ),
            ("01-example", 1_001, 16, "valid", None),
        ] {
            let runner = bdd_parity_runner(route, requests, unique, mode);
            let plan = SuitePlan {
                config_path: None,
                require_suites: true,
                suites: vec![Suite::new("BDD", &root, &["sh", "-c", &runner])],
            };
            let mut report = VerifyReport::default();
            let code = run_parity(
                &root,
                Ok(binary.clone()),
                &plan,
                &features,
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

    #[test]
    fn built_oracle_checks_the_stripped_alias_even_without_a_parity_suite() {
        let root = temp_test_dir("scenario-alias");
        let formal = root.join("formal");
        let binary = formal.join(".lake/build/bin/bluffproof-oracle");
        write_script(
            &binary,
            r#"#!/bin/sh
IFS= read -r request
case "$request" in
    *'"__bluffproof_probe__"'*) printf '{"error":"invalid input"}\n' ;;
    *'"01-example"'*) printf '{"result":0}\n' ;;
    *) printf '{"error":"unknown route"}\n' ;;
esac
"#,
        );
        let error =
            verify_bdd_scenarios(&formal, &[parity_feature()]).expect_err("reject missing alias");
        assert!(
            error.contains("route \"example\"") && error.contains("Still zero"),
            "{error}"
        );
        fs::remove_dir_all(root).expect("remove alias test directory");
    }

    #[test]
    fn built_oracle_query_checks_clean_eof_status_and_deadline() {
        let temp = TempDirGuard::new("scenario-query-test").expect("create query directory");
        let binary = temp.path().join("oracle");
        let request = json!({"spec": "example", "input": {}});
        write_script(
            &binary,
            "#!/bin/sh\nIFS= read -r request; if IFS= read -r extra; then exit 7; fi\nprintf '{\"result\":0}\\n'\n",
        );
        assert_eq!(
            query_built_oracle(temp.path(), &binary, temp.path(), &request).expect("clean EOF"),
            json!({"result": 0})
        );
        for (script, expected) in [
            ("printf '{}\\n{}\\n'", "more than one reply"),
            ("printf '{}\\n'; exit 7", "exit status: 7"),
            ("exec /bin/sleep 9", "did not exit within 5 seconds"),
        ] {
            write_script(&binary, &format!("#!/bin/sh\n{script}\n"));
            let error = query_built_oracle(temp.path(), &binary, temp.path(), &request)
                .expect_err("query must reject malformed execution");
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
        };
        let mut report = VerifyReport::default();
        let exit_code = run_parity(
            &root,
            Err("oracle not built".into()),
            &plan,
            &[],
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
    fn oracle_wire_template_matches_workspace_oracle_wire() {
        let workspace_wire =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../formal/Specs/OracleWire.lean");
        let Ok(expected) = fs::read_to_string(&workspace_wire) else {
            // Standalone cargo package builds omit the repository formal/ directory.
            return;
        };
        assert_eq!(ORACLE_WIRE_TEMPLATE, expected);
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
}
