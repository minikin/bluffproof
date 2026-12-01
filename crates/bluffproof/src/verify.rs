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

use crate::config::Config;
use crate::lean_audit::{
    DiscoveredSpec, build_combined_axiom_check_script, discover_specs, scan_forbidden_tokens,
    verify_axiom_output,
};
use crate::report::{
    GateStatus, OutputFormat, SpecReportEntry, SuiteReportEntry, VerifyReport,
    render_github_output, render_human, render_pr_comment, suite_failure_header,
};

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
            suites.push(Suite::new(name, repo_root, argv));
        }
    }
    suites
}

const DEFAULT_LEAN_TOOLCHAIN: &str = "leanprover/lean4:v4.36.0\n";
const ORACLE_WIRE_TEMPLATE: &str = include_str!("oracle_wire_template.lean");
const LAKEFILE_TEMPLATE: &str = "\
name = \"formal\"
defaultTargets = [\"Specs\", \"bluffproof-oracle\"]

[[lean_lib]]
name = \"Specs\"

[[lean_exe]]
name = \"bluffproof-oracle\"
root = \"Main\"
";

#[must_use]
pub(crate) fn find_repo_root(start: &Path) -> PathBuf {
    let mut cur = start.to_path_buf();
    loop {
        if cur.join("formal/lakefile.toml").is_file() || cur.join(".git").exists() {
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

    let available = |path: &Path| {
        executable(path)
            || (cfg!(windows)
                && path.extension().is_none()
                && ["exe", "cmd", "bat", "com"]
                    .iter()
                    .any(|ext| executable(&path.with_extension(ext))))
    };
    if program.file_name() != Some(program.as_os_str()) {
        return available(&cwd.join(program));
    }
    env::split_paths(path_env).any(|dir| available(&cwd.join(dir).join(program)))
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

fn write_new_file(path: &Path, content: &str) -> Result<bool, String> {
    match OpenOptions::new().write(true).create_new(true).open(path) {
        Ok(mut file) => file
            .write_all(content.as_bytes())
            .map(|()| true)
            .map_err(|err| format!("failed writing {}: {err}", path.display())),
        Err(err) if err.kind() == ErrorKind::AlreadyExists => Ok(false),
        Err(err) => Err(format!("failed creating {}: {err}", path.display())),
    }
}

fn render_dispatch_arm(slug: &str, short_slug: &str, pascal: &str) -> String {
    if short_slug == slug {
        format!("| \"{slug}\" => Specs.{pascal}.evalWireJson inputJson")
    } else {
        format!("| \"{short_slug}\" | \"{slug}\" => Specs.{pascal}.evalWireJson inputJson")
    }
}

fn render_main_lean_template(dispatch_arm: &str, pascal: &str) -> String {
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
    for value in [0_u64, 3, 9_007_199_254_740_991] {
        writeln!(
            oracle.stdin.as_mut().expect("oracle stdin"),
            r#"{{"spec":"@slug@","input":{{"value":{value}}}}}"#
        ).expect("write oracle request");
    }
    let output = oracle.wait_with_output().expect("read oracle responses");
    assert!(output.status.success());
    let stdout = String::from_utf8(output.stdout).expect("UTF-8 response");
    let responses: Vec<_> = stdout.lines().collect();
    assert_eq!(responses.len(), 3);
    for (expected, value) in responses.into_iter().zip([0, 3, 9_007_199_254_740_991]) {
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
  const values = [0, 3, Number.MAX_SAFE_INTEGER];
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
    values = (0, 3, 9_007_199_254_740_991)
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

    let files: [(&Path, &str); 9] = [
        (&toolchain_path, DEFAULT_LEAN_TOOLCHAIN),
        (&lakefile_path, LAKEFILE_TEMPLATE),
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

fn strip_numeric_prefix(slug: &str) -> &str {
    if let Some((prefix, rest)) = slug.split_once(['-', '_'])
        && !prefix.is_empty()
        && prefix.chars().all(|c| c.is_ascii_digit())
        && !rest.is_empty()
    {
        return rest;
    }
    slug
}

fn create_dir_all_for(file_path: &Path) -> Result<(), String> {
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
    let code = match SuitePlan::resolve(repo_root, &opts.suites, opts.proof_only) {
        Ok(plan) => verify_project(repo_root, opts, &plan, &mut report),
        Err(err) => {
            report.preflight_failure = Some("Config");
            report.failure_excerpt = Some(err);
            2
        }
    };
    report.total_duration_ms = Some(elapsed_ms(started));
    finalize_verify(&report, opts, code)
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
    if !run_lean_gates(
        repo_root,
        opts.spec_filter.as_deref(),
        &path_env,
        elan_home.as_deref(),
        report,
    ) {
        return 1;
    }
    if opts.proof_only {
        report.passed = true;
        return 0;
    }
    run_parity(repo_root, plan, &path_env, elan_home.as_deref(), report)
}

fn run_parity(
    repo_root: &Path,
    plan: &SuitePlan,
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

    let oracle_bin = match resolve_oracle_binary(repo_root) {
        Ok(path) => path,
        Err(err) => {
            report.oracle_parity = GateStatus::Failed;
            report.failure_excerpt = Some(err);
            return 1;
        }
    };
    report.suites.extend(
        plan.suites
            .iter()
            .map(|suite| run_suite_cmd(suite, &oracle_bin, path_env, elan_home)),
    );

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
    path_env: &OsStr,
    elan_home: Option<&Path>,
    report: &mut VerifyReport,
) -> bool {
    let formal_dir = repo_root.join("formal");

    if let Err(err) = scan_forbidden_tokens(&formal_dir) {
        report.forbidden_scan = GateStatus::Failed;
        report.failure_excerpt = Some(format!("Forbidden Lean construct scan failed:\n{err}"));
        return false;
    }
    report.forbidden_scan = GateStatus::Passed;

    let specs = match discover_specs(&formal_dir, spec_filter) {
        Ok(list) => list,
        Err(err) => {
            report.failure_excerpt = Some(format!("Spec discovery failed:\n{err}"));
            return false;
        }
    };
    report.specs_total = specs.len();

    if let Err(err) = run_lake_build(&formal_dir, path_env, elan_home, report.proof_only) {
        report.lake_build = GateStatus::Failed;
        report.failure_excerpt = Some(format!("lake build --wfail failed:\n{err}"));
        return false;
    }
    report.lake_build = GateStatus::Passed;

    if let Err(err) = run_leanchecker_gate(&formal_dir, &specs, path_env, elan_home) {
        report.kernel_check = GateStatus::Failed;
        report.failure_excerpt = Some(format!("lake env leanchecker failed:\n{err}"));
        return false;
    }
    report.kernel_check = GateStatus::Passed;

    let all_theorems: Vec<String> = specs.iter().flat_map(|s| s.theorems.clone()).collect();
    let audit_script = build_combined_axiom_check_script(&specs);
    let axiom_out = match run_lake_lean_stdin(&formal_dir, &audit_script, path_env, elan_home) {
        Ok(out) => out,
        Err(err) => {
            report.axiom_audit = GateStatus::Failed;
            report.failure_excerpt = Some(format!("Lean axiom audit invocation failed:\n{err}"));
            return false;
        }
    };

    let axioms_map = match verify_axiom_output(&all_theorems, &axiom_out) {
        Ok(map) => map,
        Err(err) => {
            report.axiom_audit = GateStatus::Failed;
            report.failure_excerpt = Some(format!("Axiom audit failed:\n{err}\n\n{axiom_out}"));
            return false;
        }
    };
    report.axiom_audit = GateStatus::Passed;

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

    true
}

fn finalize_verify(report: &VerifyReport, opts: &VerifyOptions, code: i32) -> i32 {
    let rendered = match opts.format {
        OutputFormat::Human => render_human(report),
        OutputFormat::Json => serde_json::to_string_pretty(report)
            .unwrap_or_else(|e| serde_json::json!({ "error": e.to_string() }).to_string()),
        OutputFormat::Markdown | OutputFormat::PrComment => {
            render_pr_comment(report, &opts.comment_marker)
        }
    };

    let mut final_code = code;

    if let Some(path) = &opts.output_path
        && let Err(err) = create_dir_all_for(path).and_then(|()| {
            fs::write(path, &rendered)
                .map_err(|e| format!("failed writing {}: {e}", path.display()))
        })
    {
        eprintln!("{err}");
        final_code = 1;
    }

    if let Some(json_path) = &opts.json_output_path {
        let json_str = serde_json::to_string_pretty(report)
            .unwrap_or_else(|e| serde_json::json!({ "error": e.to_string() }).to_string());
        if let Err(err) = create_dir_all_for(json_path).and_then(|()| {
            fs::write(json_path, json_str)
                .map_err(|e| format!("failed writing {}: {e}", json_path.display()))
        }) {
            eprintln!("{err}");
            final_code = 1;
        }
    }

    if let Some(path) = &opts.github_output_path
        && let Err(err) = create_dir_all_for(path).and_then(|()| {
            let contents = render_github_output(report, final_code, opts.output_path.as_deref());
            OpenOptions::new()
                .create(true)
                .append(true)
                .open(path)
                .and_then(|mut file| file.write_all(contents.as_bytes()))
                .map_err(|err| format!("failed appending to {}: {err}", path.display()))
        })
    {
        eprintln!("{err}");
        final_code = 1;
    }

    print!("{rendered}");
    if !rendered.ends_with('\n') {
        println!();
    }
    final_code
}

fn run_lake_build(
    formal_dir: &Path,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    proof_only: bool,
) -> Result<(), String> {
    let mut cmd = Command::new("lake");
    cmd.arg("build")
        .arg("--wfail")
        .current_dir(formal_dir)
        .env("PATH", path_env);
    if proof_only {
        cmd.arg("Specs");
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

fn create_oracle_shim(guard: &TempDirGuard) -> Result<(PathBuf, PathBuf), String> {
    let replies_dir = guard.path().join("replies");
    fs::create_dir_all(&replies_dir)
        .map_err(|err| format!("failed creating {}: {err}", replies_dir.display()))?;
    let shim_path = guard.path().join("bluffproof-oracle");
    // Resolve POSIX utilities even when the suite overrides PATH, and `exec` the
    // oracle so harness signals (SIGTERM/SIGKILL) hit its PID directly.
    let script = "\
#!/bin/sh
reply_file=$(PATH=\"/usr/bin:/bin${PATH:+:$PATH}\" mktemp \"$__BLUFFPROOF_ORACLE_REPLIES/reply.XXXXXX\") || exit 1
fifo=\"${reply_file}.fifo\"
PATH=\"/usr/bin:/bin${PATH:+:$PATH}\" mkfifo \"$fifo\" || exit 1
PATH=\"/usr/bin:/bin${PATH:+:$PATH}\" tee \"$reply_file\" < \"$fifo\" &
exec \"$__BLUFFPROOF_REAL_ORACLE\" \"$@\" > \"$fifo\"
";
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
    Ok((shim_path, replies_dir))
}

fn dir_has_files(dir: &Path) -> bool {
    let Ok(entries) = fs::read_dir(dir) else {
        return false;
    };
    entries
        .filter_map(Result::ok)
        .any(|entry| entry.file_type().is_ok_and(|ft| ft.is_file()))
}

fn dir_has_non_error_reply(dir: &Path) -> bool {
    let Ok(entries) = fs::read_dir(dir) else {
        return false;
    };
    for entry in entries.filter_map(Result::ok) {
        if !entry.file_type().is_ok_and(|ft| ft.is_file()) {
            continue;
        }
        let Ok(content) = fs::read_to_string(entry.path()) else {
            continue;
        };
        for line in content.lines().map(str::trim).filter(|l| !l.is_empty()) {
            if let Ok(value) = serde_json::from_str::<serde_json::Value>(line)
                && !value.is_null()
                && value.as_object().is_none_or(|map| {
                    !(map.len() == 1 && map.get("error").is_some_and(serde_json::Value::is_string))
                })
            {
                return true;
            }
        }
    }
    false
}

fn run_suite_cmd(
    suite: &Suite,
    oracle_bin: &Path,
    path_env: &OsStr,
    elan_home: Option<&Path>,
) -> SuiteReportEntry {
    let command_str = suite.argv.join(" ");
    let start = Instant::now();

    if let Err(detail) = suite.check(path_env) {
        return SuiteReportEntry {
            language: suite.name.clone(),
            command: command_str,
            passed: false,
            duration_ms: elapsed_ms(start),
            detail,
        };
    }

    let shim_dir = match TempDirGuard::new("bluffproof-oracle-shim") {
        Ok(guard) => guard,
        Err(err) => {
            return SuiteReportEntry {
                language: suite.name.clone(),
                command: command_str,
                passed: false,
                duration_ms: elapsed_ms(start),
                detail: err,
            };
        }
    };
    let (shim_bin, replies_dir) = match create_oracle_shim(&shim_dir) {
        Ok(pair) => pair,
        Err(err) => {
            return SuiteReportEntry {
                language: suite.name.clone(),
                command: command_str,
                passed: false,
                duration_ms: elapsed_ms(start),
                detail: err,
            };
        }
    };

    let mut cmd = Command::new(suite.program());
    cmd.args(&suite.argv[1..])
        .current_dir(&suite.cwd)
        .envs(&suite.env)
        .env("PATH", suite.path_env(path_env))
        .env("BLUFFPROOF_ORACLE_BIN", &shim_bin)
        .env("LEAN_ORACLE_BIN", &shim_bin)
        .env("__BLUFFPROOF_REAL_ORACLE", oracle_bin)
        .env("__BLUFFPROOF_ORACLE_REPLIES", &replies_dir);
    if let Some(eh) = elan_home.filter(|_| !suite.env.contains_key("ELAN_HOME")) {
        cmd.env("ELAN_HOME", eh);
    }
    if let Some(spec) = &suite.spec {
        cmd.env("BLUFFPROOF_SPEC", spec);
    }

    match cmd.output() {
        Ok(out) => suite_outcome(suite, command_str, &out, elapsed_ms(start), &replies_dir),
        Err(err) => SuiteReportEntry {
            language: suite.name.clone(),
            command: command_str,
            passed: false,
            duration_ms: elapsed_ms(start),
            detail: format!("failed spawning {}: {err}", suite.program().display()),
        },
    }
}

fn suite_outcome(
    suite: &Suite,
    command_str: String,
    out: &std::process::Output,
    duration_ms: u64,
    replies_dir: &Path,
) -> SuiteReportEntry {
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let (passed, detail) = if out.status.success() {
        let oracle_invoked = dir_has_files(replies_dir);
        let mut valid_reply = oracle_invoked && dir_has_non_error_reply(replies_dir);
        // tee runs in the background after exec and can flush its reply file just after the runner exits.
        if oracle_invoked && !valid_reply {
            for _ in 0..5 {
                thread::sleep(Duration::from_millis(10));
                if dir_has_non_error_reply(replies_dir) {
                    valid_reply = true;
                    break;
                }
            }
        }
        if oracle_invoked && valid_reply {
            (true, String::new())
        } else {
            let mut detail = if oracle_invoked {
                String::from(
                    "test runner exited 0 without any non-error reply from BLUFFPROOF_ORACLE_BIN; wire-rejection checks or idle oracle processes do not establish Oracle Parity",
                )
            } else {
                String::from(
                    "test runner exited 0 without invoking BLUFFPROOF_ORACLE_BIN; ordinary unit tests do not establish Oracle Parity",
                )
            };
            if !combined.trim().is_empty() {
                detail.push_str("\n\n");
                detail.push_str(combined.trim_end());
            }
            (false, detail)
        }
    } else {
        (false, combined)
    };
    SuiteReportEntry {
        language: suite.name.clone(),
        command: command_str,
        passed,
        duration_ms,
        detail,
    }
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

    #[test]
    fn suite_runner_rejects_passing_ordinary_tests_that_skip_the_oracle() {
        let root = temp_test_dir("oracle-shim");
        let fake_oracle = root.join("formal/.lake/build/bin/bluffproof-oracle");
        let idle_oracle = root.join("formal/.lake/build/bin/idle-oracle");
        let error_only_oracle = root.join("formal/.lake/build/bin/error-only-oracle");
        write_script(&fake_oracle, "#!/bin/sh\nprintf '{\"result\":0}\\n'\n");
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
                &Suite::new("Rust", &root, &["sh", "-c", "\"$BLUFFPROOF_ORACLE_BIN\""]),
                silent_bin,
                &path_env,
                None,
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
            &Suite::new("Rust", &root, &["sh", "-c", "\"$BLUFFPROOF_ORACLE_BIN\""]),
            &fake_oracle,
            &path_env,
            None,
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
        write_script(&fake_oracle, "#!/bin/sh\nprintf '{\"result\":0}\\n'\n");
        write_script(
            &sleeping_oracle,
            "#!/bin/sh\nprintf '{\"result\":1}\\n'\nexec /bin/sleep 10\n",
        );
        let path_env = env::var_os("PATH").unwrap_or_default();

        let mut restricted_path_suite = Suite::new(
            "Rust",
            &root,
            &["/bin/sh", "-c", "\"$BLUFFPROOF_ORACLE_BIN\""],
        );
        restricted_path_suite
            .env
            .insert("PATH".into(), String::new());
        let restricted_path = run_suite_cmd(&restricted_path_suite, &fake_oracle, &path_env, None);
        assert!(restricted_path.passed, "detail: {}", restricted_path.detail);

        let hung_killed = run_suite_cmd(
            &Suite::new(
                "Python",
                &root,
                &[
                    "python3",
                    "-c",
                    "import os, signal, subprocess; p = subprocess.Popen([os.environ['BLUFFPROOF_ORACLE_BIN']], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True); assert p.stdout.readline().strip() == '{\"result\":1}'; p.send_signal(signal.SIGTERM); p.wait(timeout=2); p2 = subprocess.Popen([os.environ['BLUFFPROOF_ORACLE_BIN']], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True); assert p2.stdout.readline().strip() == '{\"result\":1}'; p2.send_signal(signal.SIGKILL); p2.wait(timeout=2)",
                ],
            ),
            &sleeping_oracle,
            &path_env,
            None,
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
    fn optional_empty_suite_plan_passes_without_oracle_binary() {
        let root = temp_test_dir("empty-optional-plan");
        let plan = SuitePlan {
            config_path: None,
            suites: Vec::new(),
            require_suites: false,
        };
        let mut report = VerifyReport::default();
        let exit_code = run_parity(&root, &plan, OsStr::new(""), None, &mut report);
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
