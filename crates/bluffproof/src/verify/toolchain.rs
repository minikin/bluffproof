//! Finds, checks and installs the Lean toolchain, for `doctor`, `toolchain` and `verify`.
//!
//! `doctor` and `toolchain` have to be safe in a repository nobody has reviewed. A program that a
//! checkout can bring along is therefore never run by them: `doctor` only looks at it, and
//! `toolchain` refuses the directory. `verify` runs the project's code anyway, but its verdict
//! must not come from a toolchain that is part of the change under review, so it refuses one that
//! Git tracks.

use std::env;
use std::ffi::OsStr;
use std::fs;
use std::os::unix::ffi::OsStrExt as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use super::{
    Doctor, InstallScope, TempDirGuard, leads_into, lean_path_env, project_top, read_toolchain,
    resolve_command_in_path, shared_elan_home,
};
use crate::diagnostics::Code;
use crate::lake_policy::{self, LakePackage};
use crate::project_fs::{Entry, ProjectRoot};
use crate::repository::{Repository, within_any_case};
use crate::spec_diff::{git_failure, records};

/// The toolchain checks of `doctor`. A program inside the project does not run.
pub(super) fn check(
    repo_root: &Path,
    path_env: &OsStr,
    elan_home: Option<&Path>,
    toolchain: &str,
    doctor: &mut Doctor,
) {
    let path = lean_path_env(path_env, repo_root);
    let project = project_top(repo_root);
    let find = |tool: &str| resolve_command_in_path(Path::new(tool), &path, repo_root);
    let tools = ["lean", "lake"].map(|tool| (tool, find(tool)));
    let elan = find("elan");
    for (tool, found) in &tools {
        let status = match found {
            Some(path) if leads_into(path, &project) => "in the project, not run",
            Some(_) => "available",
            None => "missing",
        };
        doctor.check(tool, status);
        if found.is_none() {
            doctor.block(
                Code::Toolchain,
                format!("{tool} is missing. Run `bluffproof toolchain --local`."),
            );
        }
    }
    if let Err(err) = lake_policy::check_toolchain(toolchain) {
        doctor.block(Code::Toolchain, err);
        return;
    }
    let inside = elan
        .iter()
        .chain(tools.iter().filter_map(|(_, found)| found.as_ref()))
        .find(|path| leads_into(path, &project));
    let checked = if let Some(program) = inside {
        let home = elan_home
            .or_else(|| program.parent().and_then(Path::parent))
            .unwrap_or(repo_root);
        check_files(repo_root, program, home, toolchain)
    } else if let Some(elan) = &elan {
        check_elan(elan, elan_home, toolchain)
    } else {
        let mut found = tools.iter().filter_map(|(_, found)| found.as_deref());
        match found.try_for_each(tool_runs) {
            Ok(()) => return,
            Err(err) => Err(err),
        }
    };
    let status = checked
        .as_ref()
        .map_or_else(String::as_str, |status| status);
    doctor.check("Toolchain", status);
    if let Err(err) = checked {
        doctor.block(Code::Toolchain, err);
    }
}

fn not_installed(toolchain: &str) -> String {
    format!("pinned toolchain {toolchain} is not installed. Run `bluffproof toolchain --local`.")
}

fn check_elan(elan: &Path, home: Option<&Path>, toolchain: &str) -> Result<&'static str, String> {
    if !toolchain_installed(elan, home, toolchain)? {
        return Err(not_installed(toolchain));
    }
    toolchain_commands_run(elan, home, toolchain)?;
    Ok("installed")
}

/// Judges an elan home inside the project by its files, because running it could run anything.
fn check_files(
    repo_root: &Path,
    program: &Path,
    home: &Path,
    toolchain: &str,
) -> Result<&'static str, String> {
    refuse_tracked_any(repo_root, &[program, home])?;
    // The directory elan gives a release such as `leanprover/lean4:v4.36.0`.
    let name = toolchain.replace('/', "--").replace(':', "---");
    let bin = home.join("toolchains").join(name).join("bin");
    let installed = ["lean", "lake"].iter().all(|tool| {
        bin.join(format!("{tool}{}", env::consts::EXE_SUFFIX))
            .is_file()
    });
    if installed {
        Ok("installed in the project, not run")
    } else {
        Err(not_installed(toolchain))
    }
}

fn tool_runs(program: &Path) -> Result<(), String> {
    let output = Command::new(program)
        .current_dir("/")
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .output()
        .map_err(|err| format!("cannot run {}: {err}", program.display()))?;
    if output.status.success() {
        Ok(())
    } else {
        Err(format!(
            "{} --version failed ({})",
            program.display(),
            output.status
        ))
    }
}

/// Refuses any of `paths` when Git tracks it, querying `git ls-files` at most once when none is tracked.
pub(super) fn refuse_tracked_any(repo_root: &Path, paths: &[&Path]) -> Result<(), String> {
    if tracked_at(repo_root, paths)?.is_none() {
        return Ok(());
    }
    for path in paths {
        refuse_tracked(repo_root, path)?;
    }
    Ok(())
}

/// Refuses a program or an elan home in the project when Git tracks it, a file in it, or a link on
/// the way to it: then whoever wrote the commit chose what it does.
pub(super) fn refuse_tracked(repo_root: &Path, path: &Path) -> Result<(), String> {
    let Some(tracked) = tracked_at(repo_root, &[path])? else {
        return Ok(());
    };
    Err(format!(
        "Git tracks {tracked}, so the Lean toolchain at {} comes with the repository and could accept any proof. Remove it with `git rm -r --cached {}`, delete the files, and run `bluffproof toolchain --local`.",
        path.display(),
        tracked.split('/').next().unwrap_or(&tracked)
    ))
}

/// Refuses build output of the project when Git tracks it. Lake uses a compiled file again when the
/// record beside it fits, and a commit can bring both: a proof of something else, or code that runs
/// during the build.
pub(super) fn refuse_tracked_builds(
    packages: &[LakePackage],
    lakefile: &toml::Table,
) -> Result<(), String> {
    let custom = lakefile.get("buildDir").and_then(toml::Value::as_str);
    for (index, package) in packages.iter().enumerate() {
        let mut places = vec![package.dir.join(".lake")];
        // Only the root package can have a `buildDir`.
        places.extend(
            custom
                .filter(|_| index == 0)
                .map(|dir| package.dir.join(dir)),
        );
        let places: Vec<&Path> = places.iter().map(PathBuf::as_path).collect();
        // A dependency can be a submodule, which has an index of its own.
        let tracked = tracked_at(&package.dir, &places).map_err(|err| {
            format!("{err}\nWithout Git, use `bluffproof verify --fresh`, which trusts no build output that is already there.")
        })?;
        if let Some(tracked) = tracked {
            return Err(format!(
                "Git tracks {tracked}, which is in a build directory of Lake. Compiled files that come with the repository can hold a proof of something else, so nothing is proved. Remove the directory with `git rm -r --cached`, delete it, and add it to `.gitignore`. `bluffproof verify --fresh` does not use it."
            ));
        }
    }
    Ok(())
}

/// The first path in Git's index that is one of `paths`, below it, or a link or submodule on the way
/// to it. Names are compared without regard to case, as macOS and Windows open them.
///
/// Git is not asked when none of `paths` exists, so a checkout without Git builds from its sources.
pub(super) fn tracked_at(repo_root: &Path, paths: &[&Path]) -> Result<Option<String>, String> {
    let paths = paths.iter().map(|path| repo_root.join(path));
    let absolute: Vec<PathBuf> = paths
        .filter(|path| path.symlink_metadata().is_ok())
        .collect();
    if absolute.is_empty() {
        return Ok(None);
    }
    let Some(repository) = repository(repo_root) else {
        return Ok(None);
    };
    let resolved = absolute.iter().filter_map(|path| path.canonicalize().ok());
    let resolved: Vec<PathBuf> = resolved.collect();
    let places: Vec<&[u8]> = absolute
        .iter()
        .chain(&resolved)
        .filter_map(|path| below(path, &repository.top))
        .map(|path| path.as_os_str().as_bytes())
        .collect();
    if places.is_empty() {
        return Ok(None);
    }
    let output = repository
        .git()
        .args(["ls-files", "-z", "--cached"])
        .output()
        .map_err(|err| {
            format!("cannot run git to see whether it tracks the toolchain or build output: {err}")
        })?;
    if !output.status.success() {
        return Err(git_failure("ls-files", &output));
    }
    let names = |entry: &[u8]| {
        places
            .iter()
            .any(|place| within_any_case(entry, place) || within_any_case(place, entry))
    };
    // macOS also opens `.lake` as `.la\u{212a}e`, with the Kelvin sign, so it has to say where
    // such a path leads.
    let opens = |entry: &[u8]| {
        !entry.is_ascii()
            && repository
                .top
                .join(OsStr::from_bytes(entry))
                .canonicalize()
                .is_ok_and(|entry| resolved.iter().any(|place| entry.starts_with(place)))
    };
    let tracked = records(&output.stdout).find(|entry| names(entry) || opens(entry));
    Ok(tracked.map(|entry| String::from_utf8_lossy(entry).into_owned()))
}

/// `path` relative to `top`, which has its links resolved, following links above the project.
fn below<'p>(path: &'p Path, top: &Path) -> Option<&'p Path> {
    path.ancestors()
        .filter(|dir| dir.canonicalize().is_ok_and(|dir| dir == top))
        .last()
        .and_then(|dir| path.strip_prefix(dir).ok())
        .filter(|relative| !relative.as_os_str().is_empty())
}

/// The repository that holds the project. An empty `.git` directory is not one.
fn repository(repo_root: &Path) -> Option<Repository> {
    let (repository, _) = Repository::find(repo_root).ok()?;
    let git = repository.top.join(".git");
    (!git.is_dir() || git.join("HEAD").exists()).then_some(repository)
}

/// Refuses to install into, or run elan from, a directory of the project that a checkout could
/// have brought along. Its files would otherwise stand in for the download that is checked
/// against a pinned checksum.
fn refuse_planted(repo_root: &Path, home: &Path) -> Result<(), String> {
    let project = project_top(repo_root);
    let home = std::path::absolute(home).map_err(|err| err.to_string())?;
    if !leads_into(&home, &project) {
        return Ok(());
    }
    let instead = "or keep the toolchain outside the project with BLUFFPROOF_ELAN_HOME";
    if let Some(inside) = below(&home, &project) {
        match ProjectRoot::new(&project).entry(inside) {
            Ok(Entry::Missing) => return Ok(()),
            Ok(Entry::Dir) => {}
            Ok(Entry::Link) => {
                return Err(format!(
                    "{} is a symbolic link. Remove it, {instead}.",
                    home.display()
                ));
            }
            Ok(_) => {
                return Err(format!(
                    "{} is not a directory. Remove it, {instead}.",
                    home.display()
                ));
            }
            Err(err) => {
                return Err(format!(
                    "cannot use {}: {err}. Remove the link, {instead}.",
                    home.display()
                ));
            }
        }
    }
    refuse_tracked(repo_root, &home)?;
    let is_empty = fs::read_dir(&home).is_ok_and(|mut entries| entries.next().is_none());
    if repository(repo_root).is_none() && !is_empty {
        return Err(format!(
            "{} already exists, and without a Git repository nothing shows whether it came with the project. Remove it, {instead}.",
            home.display()
        ));
    }
    Ok(())
}

const ELAN_INSTALL: &str = include_str!("../elan-install.sh");

pub(crate) fn run_toolchain(repo_root: &Path, scope: InstallScope) -> i32 {
    match install(repo_root, scope) {
        Ok(()) => 0,
        Err((code, err)) => {
            eprintln!("error: {err}");
            code
        }
    }
}

fn install(repo_root: &Path, scope: InstallScope) -> Result<(), (i32, String)> {
    let toolchain = read_toolchain(repo_root);
    lake_policy::check_toolchain(&toolchain).map_err(|err| (1, err))?;
    let failed = |err| (Code::Toolchain.exit_code(), err);
    let home = match scope {
        InstallScope::Local => Some(
            shared_elan_home()
                .map_err(failed)?
                .unwrap_or_else(|| repo_root.join(".elan")),
        ),
        InstallScope::Global => env::var_os("ELAN_HOME").map(PathBuf::from),
    };
    let home = home.or_else(|| env::var_os("HOME").map(|home| PathBuf::from(home).join(".elan")));
    if let Some(home) = &home {
        refuse_planted(repo_root, home).map_err(failed)?;
    }
    let installed = home.as_deref().map(elan_in).filter(|bin| bin.is_file());
    let elan = installed.or_else(|| {
        (scope == InstallScope::Global)
            .then(|| elan_outside(repo_root))
            .flatten()
    });
    if let Some(elan) = elan {
        return finish_toolchain(&elan, home.as_deref(), &toolchain).map_err(failed);
    }
    let home =
        home.ok_or_else(|| failed("HOME is not set, so elan has no install directory".into()))?;
    install_elan(&home, &toolchain).map_err(failed)?;
    finish_toolchain(&elan_in(&home), Some(&home), &toolchain).map_err(failed)
}

fn elan_in(home: &Path) -> PathBuf {
    home.join("bin")
        .join(format!("elan{}", env::consts::EXE_SUFFIX))
}

/// The first `elan` on the path that is neither in the project nor in a virtual environment.
fn elan_outside(repo_root: &Path) -> Option<PathBuf> {
    let path = lean_path_env(&env::var_os("PATH").unwrap_or_default(), repo_root);
    let project = project_top(repo_root);
    let outside = env::split_paths(&path)
        .filter(|dir| !leads_into(&repo_root.join(dir).join("elan"), &project));
    let path = env::join_paths(outside).ok()?;
    resolve_command_in_path(Path::new("elan"), &path, repo_root)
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
fn finish_toolchain(bin: &Path, home: Option<&Path>, toolchain: &str) -> Result<(), String> {
    if toolchain_installed(bin, home, toolchain)?
        && toolchain_commands_run(bin, home, toolchain).is_ok()
    {
        println!("{toolchain} is already installed.");
        return Ok(());
    }
    let status = elan_command(bin, home)
        .args(["toolchain", "install", toolchain])
        .status()
        .map_err(|err| format!("failed to install {toolchain}: {err}"))?;
    if !status.success() {
        return Err(format!("installation failed ({status})"));
    }
    toolchain_commands_run(bin, home, toolchain)?;
    println!("Installed {toolchain}.");
    Ok(())
}

/// `elan` from a directory that holds no files of the project.
fn elan_command(bin: &Path, home: Option<&Path>) -> Command {
    let mut cmd = Command::new(bin);
    apply_elan_env(&mut cmd, home);
    cmd.current_dir("/");
    cmd
}

fn toolchain_installed(bin: &Path, home: Option<&Path>, toolchain: &str) -> Result<bool, String> {
    let output = elan_command(bin, home)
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

pub(super) fn toolchain_commands_run(
    bin: &Path,
    home: Option<&Path>,
    toolchain: &str,
) -> Result<(), String> {
    for tool in ["lean", "lake"] {
        let mut cmd = elan_command(bin, home);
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

#[cfg(test)]
mod tests {
    use super::super::tests::write_script;

    use super::*;

    #[test]
    fn a_tracked_name_that_the_disk_opens_as_the_build_directory_counts() {
        let project = tempfile::tempdir().expect("temp dir");
        let root = project.path();
        let git = |args: &[&str]| {
            let mut git = Command::new("git");
            let status = git.current_dir(root).args(args).status();
            assert!(status.expect("run git").success(), "{args:?}");
        };
        git(&["init", "-q"]);
        let formal = root.join("formal");
        // With the Kelvin sign. Only a file system without letter case takes it for `.lake`.
        let kelvin = formal.join(".la\u{212a}e");
        fs::create_dir_all(&kelvin).expect("create directory");
        fs::write(kelvin.join("a.olean"), "").expect("write file");
        git(&["add", "-f", "."]);
        let same = formal.join(".lake").exists();
        let packages = [LakePackage {
            lib_dir: formal.join(".lake/build/lib/lean"),
            ir_dir: formal.join(".lake/build/ir"),
            dir: formal.clone(),
            config: toml::Table::new(),
        }];
        let check = || refuse_tracked_builds(&packages, &toml::Table::new());
        assert_eq!(check().is_err(), same);

        fs::create_dir_all(formal.join(".lake")).expect("create directory");
        assert_eq!(check().is_err(), same);
        // Without build output there is nothing to ask Git, which may not even work.
        fs::remove_dir_all(&formal).expect("remove directory");
        fs::write(root.join(".git/index"), "broken").expect("break the index");
        check().expect("no build output");
        fs::create_dir_all(formal.join(".lake")).expect("create directory");
        let err = check().expect_err("Git cannot answer");
        assert!(err.contains("--fresh"), "{err}");
    }

    const PINNED: &str = "leanprover/lean4:v4.36.0";

    /// An elan home whose `elan` notes its calls and knows a toolchain once it is installed.
    /// `install` and `run` are what it does for these two commands.
    fn elan_home(install: &str, run: &str) -> tempfile::TempDir {
        let home = tempfile::tempdir().expect("elan home");
        let bin = elan_in(home.path());
        fs::create_dir_all(bin.parent().expect("bin")).expect("create bin");
        let script = format!(
            "#!/bin/sh\necho \"$*\" >> \"$ELAN_HOME/calls\"\ncase \"$1 $2\" in\n\
             'toolchain list') cat \"$ELAN_HOME/list\" ;;\n\
             'toolchain install') {install} ;;\n\
             *) {run} ;;\nesac\n"
        );
        write_script(&bin, &script);
        fs::write(home.path().join("list"), "").expect("no toolchain");
        home
    }

    fn finish(home: &tempfile::TempDir) -> Result<(), String> {
        finish_toolchain(&elan_in(home.path()), Some(home.path()), PINNED)
    }

    fn installs(home: &tempfile::TempDir) -> usize {
        let calls = fs::read_to_string(home.path().join("calls")).expect("calls");
        calls.matches("toolchain install").count()
    }

    #[test]
    fn a_toolchain_is_installed_once() {
        let install = "echo \"$3 (default)\" > \"$ELAN_HOME/list\"";
        let home = elan_home(install, "true");
        finish(&home).expect("installed");
        finish(&home).expect("already there");
        assert_eq!(installs(&home), 1);
    }

    #[test]
    fn a_toolchain_that_elan_only_lists_is_downloaded() {
        let home = elan_home("touch \"$ELAN_HOME/ready\"", "test -e \"$ELAN_HOME/ready\"");
        fs::write(home.path().join("list"), PINNED).expect("list it");
        finish(&home).expect("installed");
        assert_eq!(installs(&home), 1);
    }

    #[test]
    fn a_failed_installation_says_what_failed() {
        for (install, run, expected) in [
            ("exit 3", "true", "installation failed (exit status: 3)"),
            (
                "true",
                "echo broken >&2; exit 1",
                "lean --version failed: broken",
            ),
            ("true", "exit 4", "lean --version failed (exit status: 4)"),
        ] {
            let err = finish(&elan_home(install, run)).expect_err(expected);
            assert!(err.contains(expected), "{err}");
        }
        let home = elan_home("true", "true");
        fs::remove_file(home.path().join("list")).expect("break the list");
        let err = finish(&home).expect_err("no list");
        assert!(err.contains("elan toolchain list failed"), "{err}");
        let err = finish_toolchain(&home.path().join("none"), None, PINNED).expect_err("no elan");
        assert!(err.contains("cannot list installed"), "{err}");
    }

    #[test]
    fn an_elan_home_outside_the_project_is_the_users_own() {
        let project = tempfile::tempdir().expect("project");
        let home = elan_home("true", "true");
        assert_eq!(refuse_planted(project.path(), home.path()), Ok(()));
        let inside = project.path().join(".elan");
        assert_eq!(refuse_planted(project.path(), &inside), Ok(()), "missing");
        fs::create_dir(&inside).expect("create");
        assert_eq!(refuse_planted(project.path(), &inside), Ok(()), "empty");
    }

    #[test]
    fn a_project_reached_through_a_link_is_judged_like_any_other() {
        let dir = tempfile::tempdir().expect("directory");
        let project = dir.path().join("linked");
        fs::create_dir(dir.path().join("project")).expect("project");
        std::os::unix::fs::symlink("project", &project).expect("link");
        let inside = project.join(".elan");
        assert_eq!(refuse_planted(&project, &inside), Ok(()), "missing");
        fs::create_dir(&inside).expect("create");
        assert_eq!(refuse_planted(&project, &inside), Ok(()), "empty");
        fs::write(inside.join("elan"), "").expect("plant");
        let err = refuse_planted(&project, &inside).expect_err("planted");
        assert!(err.contains("already exists"), "{err}");
    }

    #[test]
    fn refuse_tracked_any_accepts_untracked_paths_and_names_the_first_tracked_path() {
        let project = tempfile::tempdir().expect("temp dir");
        let root = project.path();
        let git = |args: &[&str]| {
            let status = Command::new("git").current_dir(root).args(args).status();
            assert!(status.expect("run git").success(), "{args:?}");
        };
        git(&["init", "-q"]);
        let untracked = root.join(".elan/bin/lean");
        let tracked = root.join("planted/bin/lake");
        fs::create_dir_all(untracked.parent().expect("parent")).expect("create .elan");
        fs::create_dir_all(tracked.parent().expect("parent")).expect("create planted");
        fs::write(&untracked, "").expect("write untracked");
        fs::write(&tracked, "").expect("write tracked");
        git(&["add", "-f", "planted"]);

        assert_eq!(refuse_tracked_any(root, &[&untracked]), Ok(()));
        assert_eq!(
            refuse_tracked_any(root, &[&untracked, &tracked]),
            refuse_tracked(root, &tracked)
        );
    }
}
