//! Runs `lake build`, the audit programs and `leanchecker`. Only the build runs through Lake. The
//! checks run binaries from the resolved toolchain by path, with a module search path this file
//! sets, so nothing in the project can stand in for them.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread;
use std::time::Duration;

use serde_json::json;

use super::native::{self, AUDIT, MEANING, Program, Programs, SOURCE};
use super::source_check::SourceFile;
use super::{LeanCheck, TempDirGuard, lake_name, suite_process};
use crate::gherkin::compiler::GeneratedBlocks;
use crate::lake_policy::LakePackage;
use crate::lean_audit::DiscoveredSpec;
#[cfg(test)]
use crate::proof_cache::CacheOptions;

const BUILD_TIMEOUT: Duration = Duration::from_secs(30 * 60);
pub(super) const CHECK_TIMEOUT: Duration = Duration::from_secs(10 * 60);
/// For the results of a model that an error message names.
const MODEL_TIMEOUT: Duration = Duration::from_secs(60);
const TIMEOUT_VAR: &str = "BLUFFPROOF_LEAN_TIMEOUT";

/// Loads the specs with their initializers, so Lean always interprets it.
const PROVE_PROGRAM: &str = concat!(
    include_str!("../lean_audit/common.lean"),
    include_str!("../lean_audit/trivial.lean"),
    include_str!("../lean_audit/statement.lean"),
    include_str!("../lean_audit/vacuity.lean"),
    include_str!("../lean_audit/prove.lean")
);

/// The limit for one Lean process: the default, or `BLUFFPROOF_LEAN_TIMEOUT` in seconds.
fn timeout(default: Duration) -> Result<Duration, String> {
    let Some(raw) = env::var_os(TIMEOUT_VAR).filter(|raw| !raw.is_empty()) else {
        return Ok(default);
    };
    raw.to_str()
        .and_then(|raw| raw.trim().parse::<u64>().ok())
        .filter(|&seconds| seconds > 0)
        .map(Duration::from_secs)
        .ok_or_else(|| format!("{TIMEOUT_VAR} must be a whole number of seconds above 0"))
}

fn run(cmd: Command, default_timeout: Duration, what: &str) -> Result<Output, String> {
    suite_process::tool_output(cmd, timeout(default_timeout)?, what, None).map_err(|err| {
        if err.contains("timed out") {
            format!("{err}\nSet {TIMEOUT_VAR} to a number of seconds to allow more time.")
        } else {
            err
        }
    })
}

/// Starts the line about a Lean process that the system stopped.
pub(crate) const STOPPED: &str = "The process ended with signal";

/// What a failed command printed, and why it ended when it was killed or printed nothing.
pub(super) fn failure_text(output: &Output) -> String {
    use std::fmt::Write as _;

    let mut text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    if output.status.code().is_none() || text.trim().is_empty() {
        if !text.is_empty() && !text.ends_with('\n') {
            text.push('\n');
        }
        let _ = write!(text, "The process ended with {}.", output.status);
        #[cfg(unix)]
        if std::os::unix::process::ExitStatusExt::signal(&output.status) == Some(9) {
            text.push_str(
                " The system may have stopped it because memory ran out. Close other programs or use a machine with more memory, then run the command again.",
            );
        }
    }
    text
}

/// What Lake says when Lean read memory that is not its own.
const CRASHED: &str = "Lean exited with code 139";

/// Starts the line about compiled modules that make Lean crash.
pub(crate) const UNREADABLE: &str = "Lean could not read the compiled modules";

/// Lean trusts the content of a compiled module, so a damaged one makes it crash.
fn damaged_modules(text: &str) -> String {
    let crashed = [
        "Stack overflow",
        "INTERNAL PANIC",
        "object file",
        STOPPED,
        CRASHED,
    ]
    .iter()
    .any(|sign| text.contains(sign));
    // Signal 9 comes from outside, mostly because memory ran out.
    if !crashed || text.contains("signal: 9") {
        return text.to_owned();
    }
    format!(
        "{UNREADABLE}, so nothing is proved. A file in formal/.lake/build may be damaged or changed. Run `lake clean` in formal/, or `bluffproof verify --fresh`, which does not use that directory.\n{text}"
    )
}

/// The dynamic loader reads these, and some of them put other code into a program.
const LOADER_PREFIXES: [&[u8]; 2] = [b"LD_", b"DYLD_"];

/// Keeps the variables of the dynamic loader from a tool of the toolchain. An official release
/// finds its own libraries without them.
fn without_loader_variables(cmd: &mut Command, set: impl IntoIterator<Item = OsString>) {
    for name in set {
        let read_by_loader = |prefix: &&[u8]| name.as_encoded_bytes().starts_with(prefix);
        if LOADER_PREFIXES.iter().any(read_by_loader) {
            cmd.env_remove(&name);
        }
    }
}

fn variables() -> impl Iterator<Item = OsString> {
    env::vars_os().map(|(name, _)| name)
}

fn elan_command(
    program: &str,
    formal_dir: &Path,
    path_env: &OsStr,
    elan_home: Option<&Path>,
) -> Command {
    let mut cmd = Command::new(program);
    cmd.current_dir(formal_dir).env("PATH", path_env);
    if let Some(home) = elan_home {
        cmd.env("ELAN_HOME", home);
    }
    without_loader_variables(&mut cmd, variables());
    cmd
}

pub(super) fn run_lake_build(
    formal_dir: &Path,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    targets: &[String],
) -> Result<(), String> {
    lake_build(formal_dir, (path_env, elan_home), &["--wfail"], targets)
}

/// Builds modules for `prove`, in which a `sorry` may stand. Lake repeats the warning about it in
/// the build of `verify`.
pub(super) fn run_open_lake_build(
    formal_dir: &Path,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    targets: &[String],
) -> Result<(), String> {
    lake_build(formal_dir, (path_env, elan_home), &[], targets)
}

fn lake_build(
    formal_dir: &Path,
    (path_env, elan_home): (&OsStr, Option<&Path>),
    flags: &[&str],
    targets: &[String],
) -> Result<(), String> {
    let mut cmd = elan_command("lake", formal_dir, path_env, elan_home);
    cmd.arg("build").args(flags).args(targets);
    // Lake's shared artifact cache holds build files that this run did not make.
    cmd.env("LAKE_ARTIFACT_CACHE", "false")
        .env("LAKE_NO_CACHE", "true")
        .env("LAKE_CACHE_DIR", "");
    let output = run(cmd, BUILD_TIMEOUT, "`lake build --wfail`")?;
    if output.status.success() {
        Ok(())
    } else {
        let text = failure_text(&output);
        // A proof that recurses too deeply ends Lean in another way.
        if text.contains(CRASHED) {
            return Err(damaged_modules(&text));
        }
        Err(text)
    }
}

/// What the meaning check reads besides the built modules.
#[derive(Clone, Copy)]
pub(super) struct Sources<'a> {
    pub(super) files: &'a [SourceFile],
    /// The Lean options the project's lakefile sets.
    pub(super) options: &'a serde_json::Map<String, serde_json::Value>,
}

/// The toolchain that builds the project, and the directories its checks read modules from.
pub(super) struct LeanTools {
    sysroot: PathBuf,
    project_libs: Vec<PathBuf>,
    programs: Arc<Programs>,
    installed: OnceLock<Result<String, String>>,
}

fn query_lean_prefix(
    formal_dir: &Path,
    path_env: &OsStr,
    elan_home: Option<&Path>,
) -> Result<(String, PathBuf), String> {
    let mut cmd = elan_command("lean", formal_dir, path_env, elan_home);
    cmd.arg("--print-prefix").env_remove("LEAN_SYSROOT");
    let output = run(cmd, CHECK_TIMEOUT, "`lean --print-prefix`")?;
    if !output.status.success() {
        return Err(format!(
            "`lean --print-prefix` failed:\n{}",
            failure_text(&output)
        ));
    }
    let prefix = String::from_utf8_lossy(&output.stdout).trim().to_owned();
    let sysroot = Path::new(&prefix)
        .canonicalize()
        .map_err(|err| format!("cannot resolve the Lean toolchain directory `{prefix}`: {err}"))?;
    Ok((prefix, sysroot))
}

impl LeanTools {
    pub(super) fn resolve(
        check: &LeanCheck<'_>,
        packages: &[LakePackage],
        path_env: &OsStr,
        elan_home: Option<&Path>,
    ) -> Result<Self, String> {
        let repo_root = check.repo_root;
        let formal_dir = repo_root.join("formal");
        let (prefix, sysroot) = if let Some(cached) =
            check
                .programs
                .cached_sysroot(&formal_dir, path_env, elan_home)
        {
            cached
        } else {
            let resolved = query_lean_prefix(&formal_dir, path_env, elan_home)?;
            check.programs.remember_sysroot(
                (&formal_dir, path_env, elan_home),
                (&resolved.0, &resolved.1),
            );
            resolved
        };
        let tools = Self {
            sysroot,
            project_libs: packages
                .iter()
                .map(|package| package.lib_dir.clone())
                .collect(),
            programs: Arc::clone(&check.programs),
            installed: OnceLock::new(),
        };
        for tool in ["lean", "leanchecker"] {
            if !tools.tool(tool).is_file() {
                return Err(format!(
                    "the Lean toolchain at {prefix} has no `{tool}`. Install an official release with `bluffproof toolchain --local`."
                ));
            }
        }
        tools.check_location(repo_root, elan_home)?;
        Ok(tools)
    }

    pub(super) fn sysroot(&self) -> &Path {
        &self.sysroot
    }

    /// Names this installation of the toolchain on this computer. A toolchain that was installed
    /// again or replaced gets another name, also in the same place.
    pub(super) fn installation(&self) -> Result<String, String> {
        self.installed
            .get_or_init(|| native::installation(&self.sysroot))
            .clone()
    }

    /// The version, commit and platform of this Lean, as it prints them.
    pub(super) fn version(&self) -> Result<String, String> {
        let mut cmd = self.command("lean")?;
        cmd.arg("--version");
        let output = run(cmd, CHECK_TIMEOUT, "`lean --version`")?;
        if output.status.success() {
            Ok(String::from_utf8_lossy(&output.stdout).trim().to_owned())
        } else {
            Err(failure_text(&output))
        }
    }

    fn tool(&self, name: &str) -> PathBuf {
        self.sysroot
            .join("bin")
            .join(format!("{name}{}", env::consts::EXE_SUFFIX))
    }

    pub(super) fn toolchain_lib(&self) -> PathBuf {
        self.sysroot.join("lib/lean")
    }

    /// A toolchain checked into the project could hold any `lean`. Only an elan home may be there.
    fn check_location(&self, repo_root: &Path, elan_home: Option<&Path>) -> Result<(), String> {
        let resolved = |path: &Path| path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
        let in_elan = [
            Some(repo_root.join(".elan")),
            elan_home.map(Path::to_path_buf),
        ]
        .into_iter()
        .flatten()
        .any(|home| self.sysroot.starts_with(resolved(&home)));
        if self.sysroot.starts_with(resolved(repo_root)) && !in_elan {
            return Err(format!(
                "`lean` comes from {}, inside the project. Install an official release with `bluffproof toolchain --local`.",
                self.sysroot.display()
            ));
        }
        Ok(())
    }

    /// Lean picks the first search directory that holds the first part of a module name, so each
    /// may exist in one directory only. On a file system that ignores letter case, `std` is `Std`.
    pub(super) fn check_module_roots(&self) -> Result<(), String> {
        let mut owners: BTreeMap<String, PathBuf> = BTreeMap::new();
        for dir in std::iter::once(self.toolchain_lib()).chain(self.project_libs.iter().cloned()) {
            for root in module_roots(&dir)? {
                // Lowercase alone leaves `ſ` apart from `s`.
                let folded = root.to_lowercase().to_uppercase();
                if let Some(owner) = owners.insert(folded, dir.clone()) {
                    return Err(format!(
                        "module root `{root}` is built in both {} and {}, so Lean cannot tell them apart. Rename one, and delete stale build output with `lake clean`.",
                        owner.display(),
                        dir.display()
                    ));
                }
            }
        }
        Ok(())
    }

    pub(super) fn project_libs(&self) -> &[PathBuf] {
        &self.project_libs
    }

    /// A command for a tool of this toolchain that reads no environment the project can set.
    fn command(&self, tool: &str) -> Result<Command, String> {
        let mut cmd = Command::new(self.tool(tool));
        self.set_environment(&mut cmd)?;
        Ok(cmd)
    }

    fn set_environment(&self, cmd: &mut Command) -> Result<(), String> {
        let path = env::var_os("PATH").unwrap_or_default();
        let path = env::join_paths(
            std::iter::once(self.sysroot.join("bin")).chain(env::split_paths(&path)),
        )
        .map_err(|err| format!("failed constructing PATH entries: {err}"))?;
        let modules = env::join_paths(
            std::iter::once(self.toolchain_lib()).chain(self.project_libs.iter().cloned()),
        )
        .map_err(|err| format!("failed constructing LEAN_PATH entries: {err}"))?;
        cmd.env("PATH", path)
            .env("LEAN_PATH", modules)
            .env("LEAN_SYSROOT", &self.sysroot)
            .env_remove("LEAN_SRC_PATH");
        without_loader_variables(cmd, variables());
        Ok(())
    }

    /// Runs one audit program over `specs` and returns its records. The program gets its input
    /// from a file in a private directory and imports only the toolchain.
    fn run_program(
        &self,
        program: &Program,
        specs: &[DiscoveredSpec],
        blocks: &BTreeMap<String, GeneratedBlocks>,
        entry: Option<&str>,
        sources: Sources<'_>,
    ) -> Result<String, String> {
        let input = json!({
            "toolchainLib": self.toolchain_lib(),
            "projectLibs": self.project_libs,
            "specs": specs
                .iter()
                .map(|spec| json!({
                    "module": spec.module_name,
                    "blocks": blocks.get(&spec.module_name),
                }))
                .collect::<Vec<_>>(),
            "checks": specs.iter().map(DiscoveredSpec::check_module).collect::<Vec<_>>(),
            "entry": entry,
            "files": sources.files,
            "options": sources.options,
        });
        self.run_with_input(program, &input)
    }

    /// Reads `files` with Lean's own parser and refuses what may not stand in a project file. Runs
    /// before the build and loads only toolchain modules.
    pub(super) fn check_sources(&self, files: &[SourceFile]) -> Result<String, String> {
        let input = json!({"toolchainLib": self.toolchain_lib(), "files": files});
        self.run_with_input(&SOURCE, &input)
    }

    fn run_with_input(
        &self,
        program: &Program,
        input: &serde_json::Value,
    ) -> Result<String, String> {
        let dir = TempDirGuard::new("bluffproof-audit")?;
        let path = dir.path().join("input.json");
        fs::write(&path, input.to_string())
            .map_err(|err| format!("failed writing the audit input: {err}"))?;
        self.run_lean(program, [path], "the Lean audit")
    }

    /// Runs a program of Bluffproof and returns what it prints. It finds the project's modules
    /// through `LEAN_PATH`.
    pub(super) fn run_lean(
        &self,
        program: &Program,
        args: impl IntoIterator<Item = impl AsRef<OsStr>>,
        what: &str,
    ) -> Result<String, String> {
        let (mut cmd, _dir) = self.program(program)?;
        cmd.args(args);
        let output = run(cmd, CHECK_TIMEOUT, what)?;
        if output.status.success() {
            Ok(String::from_utf8_lossy(&output.stdout).into_owned())
        } else {
            Err(damaged_modules(&failure_text(&output)))
        }
    }

    /// The command that starts a program of Bluffproof, compiled or interpreted, and the private
    /// directory it runs in. The caller adds the arguments.
    pub(super) fn program(&self, program: &Program) -> Result<(Command, TempDirGuard), String> {
        let Some(compiled) = self.programs.path(&self.sysroot, program) else {
            return self.interpreted(program.text);
        };
        let dir = TempDirGuard::new("bluffproof-lean")?;
        let mut cmd = Command::new(compiled);
        self.set_environment(&mut cmd)?;
        cmd.current_dir(dir.path());
        Ok((cmd, dir))
    }

    fn interpreted(&self, text: &str) -> Result<(Command, TempDirGuard), String> {
        let dir = TempDirGuard::new("bluffproof-lean")?;
        let script = dir.path().join("program.lean");
        fs::write(&script, text)
            .map_err(|err| format!("failed writing {}: {err}", script.display()))?;
        let mut cmd = self.command("lean")?;
        cmd.arg("--run").arg(script).current_dir(dir.path());
        Ok((cmd, dir))
    }

    /// Runs a program made from a model that did not build. Its output only explains the failure.
    pub(super) fn run_model(&self, text: &str) -> Result<String, String> {
        let (cmd, _dir) = self.interpreted(text)?;
        let output = run(cmd, MODEL_TIMEOUT, "the model")?;
        if output.status.success() {
            Ok(String::from_utf8_lossy(&output.stdout).into_owned())
        } else {
            Err(failure_text(&output))
        }
    }

    /// The input of the program of `prove`. `specs` holds what it reads about each spec.
    pub(super) fn prover_input(
        &self,
        specs: &[serde_json::Value],
        library_modules: &[Vec<String>],
        options: &serde_json::Map<String, serde_json::Value>,
    ) -> serde_json::Value {
        json!({
            "toolchainLib": self.toolchain_lib(),
            "projectLibs": self.project_libs,
            "libraryModules": library_modules,
            "options": options,
            "specs": specs,
        })
    }

    /// Runs the program of `prove`, which writes its records to `records` while it works.
    pub(super) fn run_prover(&self, input: &Path, records: &Path) -> Result<Output, String> {
        let (mut cmd, _dir) = self.interpreted(PROVE_PROGRAM)?;
        cmd.args([input, records]);
        run(cmd, BUILD_TIMEOUT, "the prover")
    }

    /// What `lean` says about a file, one JSON message per line. It writes no build output.
    pub(super) fn read_file(&self, file: &Path, options: &[String]) -> Result<Output, String> {
        let mut cmd = self.command("lean")?;
        cmd.arg("--json").args(options).arg(file);
        if let Some(dir) = file.parent() {
            cmd.current_dir(dir);
        }
        run(cmd, CHECK_TIMEOUT, "`lean`")
    }

    pub(super) fn audit(
        &self,
        specs: &[DiscoveredSpec],
        entry: Option<&str>,
    ) -> Result<String, String> {
        let sources = Sources {
            files: &[],
            options: &serde_json::Map::new(),
        };
        self.run_program(&AUDIT, specs, &BTreeMap::new(), entry, sources)
    }

    /// Elaborates the statements, generated examples and decoders of `specs` again, in a program
    /// that sees only what the built modules export, and checks their instances and names.
    pub(super) fn check_meaning(
        &self,
        specs: &[DiscoveredSpec],
        blocks: &BTreeMap<String, GeneratedBlocks>,
        sources: Sources<'_>,
    ) -> Result<String, String> {
        self.run_program(&MEANING, specs, blocks, None, sources)
    }

    /// Replays each of `selected` through the kernel.
    pub(super) fn check_kernel(&self, selected: &[&str]) -> Result<(), String> {
        let workers = thread::available_parallelism()
            .map_or(1, usize::from)
            .min(selected.len());
        let next = AtomicUsize::new(0);
        let failures = Mutex::new(Vec::new());
        thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| {
                    while let Some(module) = selected.get(next.fetch_add(1, Ordering::Relaxed)) {
                        if let Err(err) = self.leanchecker(module) {
                            failures
                                .lock()
                                .expect("leanchecker worker lock poisoned")
                                .push(format!("{module}:\n{err}"));
                        }
                    }
                });
            }
        });
        let mut failures = failures
            .into_inner()
            .expect("leanchecker worker lock poisoned");
        if failures.is_empty() {
            return Ok(());
        }
        failures.sort();
        Err(failures.join("\n\n"))
    }

    fn leanchecker(&self, module: &str) -> Result<(), String> {
        let mut cmd = self.command("leanchecker")?;
        // `leanchecker A` also takes every module `A.*`, and Lean 4.36 crashes on more than one
        // module per run. `--fresh` takes exactly `A`, but replays its imports too, which is slow.
        if self.has_submodules(module) {
            cmd.arg("--fresh");
        }
        cmd.arg(module);
        let output = run(cmd, CHECK_TIMEOUT, "leanchecker")?;
        if output.status.success() {
            Ok(())
        } else {
            Err(failure_text(&output))
        }
    }

    pub(super) fn has_submodules(&self, module: &str) -> bool {
        let Some(parts) = lake_name(module) else {
            return true;
        };
        let relative: PathBuf = parts.iter().collect();
        self.project_libs
            .iter()
            .any(|dir| dir.join(&relative).is_dir())
    }
}

/// The first name components of the modules below `dir`.
fn module_roots(dir: &Path) -> Result<BTreeSet<String>, String> {
    let entries = match fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(BTreeSet::new()),
        Err(err) => return Err(format!("cannot read {}: {err}", dir.display())),
    };
    let mut roots = BTreeSet::new();
    for entry in entries {
        let path = entry
            .map_err(|err| format!("cannot read {}: {err}", dir.display()))?
            .path();
        let root = if path.is_dir() {
            path.file_name()
        } else if path.extension().is_some_and(|ext| ext == "olean") {
            path.file_stem()
        } else {
            None
        };
        roots.extend(root.map(|root| root.to_string_lossy().into_owned()));
    }
    Ok(roots)
}

#[cfg(test)]
impl LeanTools {
    pub(super) fn of(sysroot: PathBuf, project_lib: &Path, programs: Programs) -> Self {
        Self {
            sysroot,
            project_libs: vec![project_lib.to_path_buf()],
            programs: Arc::new(programs),
            installed: OnceLock::new(),
        }
    }
}

/// Runs an audit program over fixture modules compiled into `root`.
#[cfg(test)]
pub(crate) fn audit_fixture(
    root: &Path,
    print_prefix: Command,
    specs: &[DiscoveredSpec],
) -> Result<String, String> {
    let output = run(print_prefix, CHECK_TIMEOUT, "`lean --print-prefix`")?;
    let sysroot = PathBuf::from(String::from_utf8_lossy(&output.stdout).trim());
    let programs = Programs::new(&CacheOptions::default(), false, root);
    let tools = LeanTools::of(sysroot, root, programs);
    tools.audit(specs, None)
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    #[test]
    fn module_roots_that_differ_only_in_letter_case_are_refused() {
        let dir = tempfile::tempdir().expect("temp dir");
        let project = dir.path().join("project");
        for path in ["toolchain/lib/lean/Std", "project/Specs"] {
            fs::create_dir_all(dir.path().join(path)).expect("create directory");
        }
        let tools = LeanTools {
            sysroot: dir.path().join("toolchain"),
            project_libs: vec![project.clone()],
            programs: Arc::new(Programs::new(&CacheOptions::default(), true, dir.path())),
            installed: OnceLock::new(),
        };
        tools.check_module_roots().expect("different names");
        for name in ["std", "Std", "\u{17f}td"] {
            let clash = project.join(name);
            fs::create_dir(&clash).expect("create directory");
            let err = tools.check_module_roots().expect_err(name);
            assert!(err.contains(&format!("module root `{name}`")), "{err}");
            fs::remove_dir(&clash).expect("remove directory");
        }
    }

    #[test]
    fn installation_and_prefix_are_memoized_per_instance() {
        let dir = tempfile::tempdir().expect("temp dir");
        let toolchain = dir.path().join("toolchain");
        for path in ["bin/lean", "lib/lean/Init.olean", "include/lean.h"] {
            let full = toolchain.join(path);
            fs::create_dir_all(full.parent().expect("parent")).expect("dir");
            fs::write(full, path).expect("write");
        }
        let make_tools = || {
            let programs = Programs::new(&CacheOptions::default(), true, dir.path());
            LeanTools::of(toolchain.clone(), &dir.path().join("project"), programs)
        };
        let first_tools = make_tools();
        let initial = first_tools.installation().expect("installation");
        fs::write(toolchain.join("include/lean.h"), "changed").expect("mutate header");
        assert_eq!(
            first_tools.installation().expect("memoized"),
            initial,
            "same LeanTools instance reuses memoized installation digest"
        );
        let fresh_tools = make_tools();
        assert_ne!(
            fresh_tools.installation().expect("recomputed"),
            initial,
            "new LeanTools instance observes modified toolchain"
        );

        let programs = Programs::new(&CacheOptions::default(), true, dir.path());
        let formal = dir.path().join("formal");
        assert_eq!(
            programs.cached_sysroot(&formal, OsStr::new("/bin"), None),
            None
        );
        programs.remember_sysroot(
            (&formal, OsStr::new("/bin"), None),
            ("/raw/toolchain", &toolchain),
        );
        assert_eq!(
            programs.cached_sysroot(&formal, OsStr::new("/bin"), None),
            Some(("/raw/toolchain".into(), toolchain.clone()))
        );
        assert_eq!(
            programs.cached_sysroot(&formal, OsStr::new("/usr/bin"), None),
            None
        );
    }

    fn failure_of(script: &str) -> String {
        let output = Command::new("sh")
            .args(["-c", script])
            .output()
            .expect("run sh");
        failure_text(&output)
    }

    #[test]
    fn a_killed_or_silent_process_says_how_it_ended() {
        let killed = failure_of("printf partial; kill -9 $$");
        assert!(killed.starts_with("partial\n"), "{killed}");
        assert!(killed.contains("signal: 9"), "{killed}");
        assert!(killed.lines().any(|line| line.starts_with(STOPPED)));
        assert!(killed.contains("memory ran out"), "{killed}");

        let silent = failure_of("exit 3");
        assert!(silent.contains("exit status: 3"), "{silent}");
        assert!(!silent.contains("memory"), "{silent}");

        assert_eq!(failure_of("echo reason >&2; exit 1"), "reason\n");
    }
    #[test]
    fn a_crash_on_a_compiled_module_says_what_to_do() {
        for crash in ["Stack overflow detected. Aborting.", STOPPED] {
            let text = damaged_modules(crash);
            assert!(
                text.starts_with(UNREADABLE) && text.contains("--fresh"),
                "{text}"
            );
            assert!(text.ends_with(crash), "{text}");
        }
        for other in [
            "unknown constant",
            &format!("{STOPPED} signal: 9 (SIGKILL)."),
        ] {
            assert_eq!(damaged_modules(other), other);
        }
    }
}
