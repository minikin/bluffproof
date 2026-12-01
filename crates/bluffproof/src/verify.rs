use std::collections::BTreeSet;
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs::{self, OpenOptions};
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::Instant;

#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, PermissionsExt};

use crate::lean_audit::{
    DiscoveredSpec, build_combined_axiom_check_script, discover_specs, scan_forbidden_tokens,
    verify_axiom_output,
};
use crate::report::{
    GateStatus, OutputFormat, SpecReportEntry, SuiteReportEntry, VerifyReport, render_human,
    render_pr_comment, suite_failure_header,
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

#[derive(Debug, Clone)]
pub(crate) struct VerifyOptions {
    pub(crate) format: OutputFormat,
    pub(crate) output_path: Option<PathBuf>,
    pub(crate) json_output_path: Option<PathBuf>,
    pub(crate) comment_marker: String,
    pub(crate) spec_filter: Option<String>,
    pub(crate) require_suites: bool,
}

struct SuiteSpec<'a> {
    language: &'a str,
    repo_root: &'a Path,
    program: &'a OsStr,
    args: &'a [&'a str],
    oracle_bin: &'a Path,
    path_env: &'a OsStr,
    elan_home: Option<&'a Path>,
    extra_env: &'a [(&'a str, &'a str)],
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
        "go.mod",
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

fn command_in_path(cmd: &str, path_env: &OsStr) -> bool {
    for dir in env::split_paths(path_env) {
        let candidate = dir.join(cmd);
        if candidate.is_file() {
            return true;
        }
    }
    false
}

pub(crate) fn run_doctor(repo_root: &Path) -> i32 {
    let (path_env, elan_home) = match augmented_env(repo_root) {
        Ok(env_pair) => env_pair,
        Err(err) => {
            eprintln!("error: {err}");
            return 1;
        }
    };
    let toolchain = read_toolchain(repo_root);

    let has_lake = command_in_path("lake", &path_env);
    let has_cargo = command_in_path("cargo", &path_env);
    let has_node = command_in_path("node", &path_env);
    let has_vitest = repo_root.join("node_modules/.bin/vitest").is_file();
    let has_pytest = command_in_path("pytest", &path_env);
    let has_go = command_in_path("go", &path_env);

    println!("Repository: {}", repo_root.display());
    println!("Pinned Lean toolchain: {toolchain}");
    if let Some(eh) = elan_home {
        println!("ELAN_HOME (workspace-local): {}", eh.display());
    }
    println!("  lake:   {}", if has_lake { "ok" } else { "MISSING" });
    println!("  cargo:  {}", if has_cargo { "ok" } else { "missing" });
    println!("  node:   {}", if has_node { "ok" } else { "missing" });
    println!(
        "  vitest: {}",
        if has_vitest {
            "ok"
        } else {
            "missing (run: npm ci)"
        }
    );
    println!(
        "  pytest: {}",
        if has_pytest {
            "ok"
        } else {
            "missing (run: uv venv .venv && uv pip install --python .venv/bin/python -e \".[dev]\")"
        }
    );
    println!("  go:     {}", if has_go { "ok" } else { "not installed" });

    if !has_lake {
        eprintln!("hint: install Lean 4 ({toolchain}) with: bluffproof toolchain --local");
        return 2;
    }
    0
}

pub(crate) fn run_toolchain(repo_root: &Path, scope: InstallScope) -> i32 {
    let toolchain = read_toolchain(repo_root);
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
            return status.code().unwrap_or(1);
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
    if scope == InstallScope::Local {
        cmd.env("ELAN_HOME", repo_root.join(".elan"));
    }
    let result = cmd.status();

    match result {
        Ok(status) if status.success() => 0,
        Ok(status) => status.code().unwrap_or(1),
        Err(err) => {
            eprintln!("failed to execute elan installer: {err}");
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

pub(crate) fn run_init(repo_root: &Path, slug: &str) -> i32 {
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

    if let Err(err) = create_dir_all_for(&spec_path)
        .and_then(|()| create_dir_all_for(&lean_spec_path))
        .and_then(|()| create_dir_all_for(&lean_check_path))
    {
        eprintln!("init error: {err}");
        return 1;
    }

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

    let files: [(&Path, &str); 8] = [
        (&toolchain_path, DEFAULT_LEAN_TOOLCHAIN),
        (&lakefile_path, LAKEFILE_TEMPLATE),
        (&oracle_wire_path, ORACLE_WIRE_TEMPLATE),
        (&specs_entry_path, &specs_entry_content),
        (&main_entry_path, &main_entry_content),
        (&spec_path, &spec_doc_content),
        (&lean_spec_path, &lean_spec_content),
        (&lean_check_path, &lean_check_content),
    ];

    let mut created = Vec::new();
    let mut existing = Vec::new();
    let mut specs_entry_created = false;
    let mut main_entry_created = false;
    for (path, content) in files {
        match write_new_file(path, content) {
            Ok(true) => {
                if path == specs_entry_path {
                    specs_entry_created = true;
                } else if path == main_entry_path {
                    main_entry_created = true;
                }
                created.push(path.display().to_string());
            }
            Ok(false) => existing.push(path.display().to_string()),
            Err(err) => {
                eprintln!("{err}");
                return 1;
            }
        }
    }

    if !created.is_empty() {
        println!("Created for {slug}: {}", created.join(", "));
    }
    if !existing.is_empty() {
        println!("Skipped existing files: {}", existing.join(", "));
    }

    let mut next_steps = Vec::new();
    if !specs_entry_created {
        next_steps.push(format!(
            "Add `import Specs.{pascal}` and `import Specs.{pascal}Check` to formal/Specs.lean"
        ));
    }
    if !main_entry_created {
        next_steps.push(format!("Register `{dispatch_arm}` in formal/Main.lean"));
    }
    next_steps.push(String::from(
        "Run `bluffproof verify` to check the Lean proofs and build formal/.lake/build/bin/bluffproof-oracle.",
    ));
    println!("Next steps:");
    for (idx, step) in next_steps.iter().enumerate() {
        println!("  {}. {step}", idx + 1);
    }
    0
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
    let (path_env, elan_home) = match augmented_env(repo_root) {
        Ok(env_pair) => env_pair,
        Err(err) => {
            eprintln!("error: {err}");
            return 1;
        }
    };
    let toolchain = read_toolchain(repo_root);

    if !command_in_path("lake", &path_env) {
        eprintln!(
            "error: 'lake' not found. Install Lean 4 ({toolchain}) with: bluffproof toolchain --local"
        );
        return 2;
    }

    let mut report = VerifyReport {
        toolchain,
        commit_sha: ci_commit_sha(),
        run_url: ci_run_url(),
        ..VerifyReport::default()
    };
    let code = run_pipeline(
        repo_root,
        opts,
        &path_env,
        elan_home.as_deref(),
        &mut report,
    );
    report.total_duration_ms = Some(elapsed_ms(started));
    finalize_verify(&report, opts, code)
}

fn run_pipeline(
    repo_root: &Path,
    opts: &VerifyOptions,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    report: &mut VerifyReport,
) -> i32 {
    if !run_lean_gates(
        repo_root,
        opts.spec_filter.as_deref(),
        path_env,
        elan_home,
        report,
    ) {
        return 1;
    }

    let oracle_bin = match resolve_oracle_binary(repo_root) {
        Ok(path) => path,
        Err(err) => {
            report.failure_excerpt = Some(err);
            return 1;
        }
    };

    run_detected_suites(repo_root, &oracle_bin, path_env, elan_home, report);

    if opts.require_suites && report.suites.is_empty() {
        report.passed = false;
        report.oracle_parity = GateStatus::Failed;
        report.failure_excerpt = Some(String::from(
            "no differential test suites were detected (--require-suites)",
        ));
        return 1;
    }

    let all_suites_ok = report.suites.iter().all(|s| s.passed);
    report.oracle_parity = if report.suites.is_empty() {
        GateStatus::Pending
    } else if all_suites_ok {
        GateStatus::Passed
    } else {
        GateStatus::Failed
    };
    report.passed = report.forbidden_scan == GateStatus::Passed
        && report.lake_build == GateStatus::Passed
        && report.kernel_check == GateStatus::Passed
        && report.axiom_audit == GateStatus::Passed
        && all_suites_ok;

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

    if let Err(err) = run_lake_build(&formal_dir, path_env, elan_home) {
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

    if let Some(path) = &opts.output_path
        && let Err(err) = create_dir_all_for(path).and_then(|()| {
            fs::write(path, &rendered)
                .map_err(|e| format!("failed writing {}: {e}", path.display()))
        })
    {
        eprintln!("{err}");
        return 1;
    }

    if let Some(json_path) = &opts.json_output_path {
        let json_str = serde_json::to_string_pretty(report)
            .unwrap_or_else(|e| serde_json::json!({ "error": e.to_string() }).to_string());
        if let Err(err) = create_dir_all_for(json_path).and_then(|()| {
            fs::write(json_path, json_str)
                .map_err(|e| format!("failed writing {}: {e}", json_path.display()))
        }) {
            eprintln!("{err}");
            return 1;
        }
    }

    println!("{rendered}");
    code
}

fn run_lake_build(
    formal_dir: &Path,
    path_env: &OsStr,
    elan_home: Option<&Path>,
) -> Result<(), String> {
    let mut cmd = Command::new("lake");
    cmd.arg("build")
        .arg("--wfail")
        .current_dir(formal_dir)
        .env("PATH", path_env);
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

fn run_detected_suites(
    repo_root: &Path,
    oracle_bin: &Path,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    report: &mut VerifyReport,
) {
    if repo_root.join("Cargo.toml").is_file() {
        report.suites.push(run_suite_cmd(&SuiteSpec {
            language: "Rust",
            repo_root,
            program: OsStr::new("cargo"),
            args: &["test", "--locked", "--workspace"],
            oracle_bin,
            path_env,
            elan_home,
            extra_env: &[],
        }));
    }

    if repo_root.join("package.json").is_file() {
        let vitest_bin = repo_root.join("node_modules/.bin/vitest");
        let suite = if vitest_bin.is_file() {
            run_suite_cmd(&SuiteSpec {
                language: "TypeScript",
                repo_root,
                program: vitest_bin.as_os_str(),
                args: &["run"],
                oracle_bin,
                path_env,
                elan_home,
                extra_env: &[],
            })
        } else {
            SuiteReportEntry {
                language: String::from("TypeScript"),
                command: String::from("./node_modules/.bin/vitest run"),
                passed: false,
                duration_ms: 0,
                detail: String::from("vitest missing under node_modules/.bin; run `npm ci`"),
            }
        };
        report.suites.push(suite);
    }

    if repo_root.join("go.mod").is_file() {
        report.suites.push(run_suite_cmd(&SuiteSpec {
            language: "Go",
            repo_root,
            program: OsStr::new("go"),
            args: &["test", "-v", "./..."],
            oracle_bin,
            path_env,
            elan_home,
            extra_env: &[("RAPID_CHECKS", "1000")],
        }));
    }

    if repo_root.join("pyproject.toml").is_file() {
        let suite = if command_in_path("pytest", path_env) {
            run_suite_cmd(&SuiteSpec {
                language: "Python",
                repo_root,
                program: OsStr::new("pytest"),
                args: &[],
                oracle_bin,
                path_env,
                elan_home,
                extra_env: &[],
            })
        } else {
            SuiteReportEntry {
                language: String::from("Python"),
                command: String::from("pytest"),
                passed: false,
                duration_ms: 0,
                detail: String::from(
                    "pytest missing in PATH or .venv/bin; run `uv venv .venv && uv pip install --python .venv/bin/python -e \".[dev]\"`",
                ),
            }
        };
        report.suites.push(suite);
    }
}

fn create_oracle_shim(guard: &TempDirGuard) -> Result<(PathBuf, PathBuf), String> {
    let hits_path = guard.path().join("oracle.hits");
    fs::write(&hits_path, b"")
        .map_err(|err| format!("failed creating {}: {err}", hits_path.display()))?;
    let shim_path = guard.path().join("bluffproof-oracle");
    let script = "#!/bin/sh\nprintf '1\\n' >> \"$__BLUFFPROOF_ORACLE_HITS\"\nexec \"$__BLUFFPROOF_REAL_ORACLE\" \"$@\"\n";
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
    Ok((shim_path, hits_path))
}

fn run_suite_cmd(spec: &SuiteSpec<'_>) -> SuiteReportEntry {
    let program_display = spec.program.to_string_lossy();
    let command_str = if spec.args.is_empty() {
        program_display.into_owned()
    } else {
        format!("{program_display} {}", spec.args.join(" "))
    };
    let start = Instant::now();

    let shim_dir = match TempDirGuard::new("bluffproof-oracle-shim") {
        Ok(guard) => guard,
        Err(err) => {
            return SuiteReportEntry {
                language: spec.language.to_owned(),
                command: command_str,
                passed: false,
                duration_ms: elapsed_ms(start),
                detail: err,
            };
        }
    };
    let (shim_bin, hits_path) = match create_oracle_shim(&shim_dir) {
        Ok(pair) => pair,
        Err(err) => {
            return SuiteReportEntry {
                language: spec.language.to_owned(),
                command: command_str,
                passed: false,
                duration_ms: elapsed_ms(start),
                detail: err,
            };
        }
    };

    let mut cmd = Command::new(spec.program);
    cmd.args(spec.args)
        .current_dir(spec.repo_root)
        .env("PATH", spec.path_env)
        .env("BLUFFPROOF_ORACLE_BIN", &shim_bin)
        .env("LEAN_ORACLE_BIN", &shim_bin)
        .env("__BLUFFPROOF_REAL_ORACLE", spec.oracle_bin)
        .env("__BLUFFPROOF_ORACLE_HITS", &hits_path);
    if let Some(eh) = spec.elan_home {
        cmd.env("ELAN_HOME", eh);
    }
    for &(k, v) in spec.extra_env {
        cmd.env(k, v);
    }

    match cmd.output() {
        Ok(out) => {
            let duration_ms = elapsed_ms(start);
            let combined = format!(
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            let oracle_invoked = fs::metadata(&hits_path).is_ok_and(|meta| meta.len() > 0);
            if out.status.success() && oracle_invoked {
                SuiteReportEntry {
                    language: spec.language.to_owned(),
                    command: command_str,
                    passed: true,
                    duration_ms,
                    detail: String::new(),
                }
            } else if out.status.success() {
                let mut detail = String::from(
                    "test runner exited 0 without invoking BLUFFPROOF_ORACLE_BIN; ordinary unit tests do not establish Oracle Parity",
                );
                if !combined.trim().is_empty() {
                    detail.push_str("\n\n");
                    detail.push_str(combined.trim_end());
                }
                SuiteReportEntry {
                    language: spec.language.to_owned(),
                    command: command_str,
                    passed: false,
                    duration_ms,
                    detail,
                }
            } else {
                SuiteReportEntry {
                    language: spec.language.to_owned(),
                    command: command_str,
                    passed: false,
                    duration_ms,
                    detail: combined,
                }
            }
        }
        Err(err) => SuiteReportEntry {
            language: spec.language.to_owned(),
            command: command_str,
            passed: false,
            duration_ms: elapsed_ms(start),
            detail: format!("failed spawning {}: {err}", spec.program.to_string_lossy()),
        },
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

    #[test]
    fn suite_runner_rejects_passing_ordinary_tests_that_skip_the_oracle() {
        let root = temp_test_dir("oracle-shim");
        let fake_oracle = root.join("formal/.lake/build/bin/bluffproof-oracle");
        fs::write(&fake_oracle, "#!/bin/sh\nexit 0\n").expect("write fake oracle");
        #[cfg(unix)]
        {
            let mut perms = fs::metadata(&fake_oracle).unwrap().permissions();
            perms.set_mode(0o755);
            fs::set_permissions(&fake_oracle, perms).unwrap();
        }
        let path_env = env::var_os("PATH").unwrap_or_default();

        let no_oracle_call = run_suite_cmd(&SuiteSpec {
            language: "Rust",
            repo_root: &root,
            program: OsStr::new("sh"),
            args: &["-c", "echo ordinary unit tests ok"],
            oracle_bin: &fake_oracle,
            path_env: &path_env,
            elan_home: None,
            extra_env: &[],
        });
        assert!(!no_oracle_call.passed);
        assert!(
            no_oracle_call
                .detail
                .contains("without invoking BLUFFPROOF_ORACLE_BIN"),
            "unexpected detail: {}",
            no_oracle_call.detail
        );

        let with_oracle_call = run_suite_cmd(&SuiteSpec {
            language: "Rust",
            repo_root: &root,
            program: OsStr::new("sh"),
            args: &["-c", "\"$BLUFFPROOF_ORACLE_BIN\""],
            oracle_bin: &fake_oracle,
            path_env: &path_env,
            elan_home: None,
            extra_env: &[],
        });
        assert!(
            with_oracle_call.passed,
            "detail: {}",
            with_oracle_call.detail
        );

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
        let expected = fs::read_to_string(&workspace_wire)
            .expect("read workspace formal/Specs/OracleWire.lean");
        assert_eq!(ORACLE_WIRE_TEMPLATE, expected);
    }

    #[test]
    fn run_init_bootstraps_fresh_repo_and_preserves_existing_entrypoints() {
        let root = env::temp_dir().join(format!("bluffproof-init-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root).expect("create init test root");

        assert_eq!(run_init(&root, "01-semver-caret"), 0);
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

        assert_eq!(run_init(&root, "02-other-spec"), 0);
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
        assert_eq!(run_init(&unprefixed_root, "semver-caret"), 0);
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
