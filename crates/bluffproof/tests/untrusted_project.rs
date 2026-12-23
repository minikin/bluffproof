//! What a checked-out repository can plant: links in place of directories and settings, and
//! programs where Bluffproof looks for tools. None of it may change a file outside the project or
//! run.

mod git_support;

use std::fs;
use std::io::Write as _;
use std::os::unix::fs::{PermissionsExt as _, symlink};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, SystemTime};

use git_support::git;
use serde_json::{Value, json};
use tempfile::TempDir;

const FEATURE: &str = "\
`@slug(01-example)`
# Feature: Round trip
## Rule: Preserve the input
### Scenario: Return zero
- Given value is 0
- When evaluated
- Then result is 0
";
const PIN: &str = "leanprover/lean4:v4.36.0";

/// The program to test. Set the variable to an older build to see which attacks it allows.
fn program() -> PathBuf {
    std::env::var_os("BLUFFPROOF_TEST_PROGRAM")
        .map_or_else(|| env!("CARGO_BIN_EXE_bluffproof").into(), PathBuf::from)
}

fn cli(root: &Path) -> Command {
    let mut command = Command::new(program());
    command.current_dir(root).env("CI", "true");
    for name in [
        "BLUFFPROOF_ELAN_HOME",
        "ELAN_HOME",
        "BLUFFPROOF_ALLOW_SPEC_EDIT",
        "BLUFFPROOF_ORACLE_BIN",
        "LEAN_ORACLE_BIN",
    ] {
        command.env_remove(name);
    }
    command
}

fn run(root: &Path, args: &[&str]) -> Output {
    cli(root).args(args).output().expect("run bluffproof")
}

fn output_text(output: &Output) -> String {
    let parts = [&output.stdout, &output.stderr].map(|part| String::from_utf8_lossy(part));
    parts.concat()
}

fn write(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().expect("parent")).expect("create parent");
    fs::write(path, text).expect("write");
}

fn hook(root: &Path, event: &str) -> Output {
    let payload = json!({"cwd": root, "session_id": "one", "source": "startup"});
    let mut child = cli(root)
        .args(["hook", "--agent", "claude", "--event", event])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("start hook");
    let mut stdin = child.stdin.take().expect("stdin");
    stdin
        .write_all(payload.to_string().as_bytes())
        .expect("payload");
    drop(stdin);
    child.wait_with_output().expect("hook output")
}

fn reply(output: &Output) -> Value {
    assert!(output.status.success(), "{output:?}");
    serde_json::from_slice(&output.stdout).expect("JSON reply")
}

/// A compiled project with the agent files installed.
fn project() -> TempDir {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    write(&root.join("specs/01-example.feature.md"), FEATURE);
    let compiled = run(root, &["compile"]);
    assert!(compiled.status.success(), "{compiled:?}");
    project
}

/// Every path below `dir` with its content or link target, and its mode.
fn listing(dir: &Path) -> Vec<(PathBuf, String, u32)> {
    let mut found = Vec::new();
    let mut dirs = vec![dir.to_path_buf()];
    while let Some(next) = dirs.pop() {
        for entry in fs::read_dir(&next).expect("list") {
            let path = entry.expect("entry").path();
            let meta = fs::symlink_metadata(&path).expect("metadata");
            let content = if meta.is_dir() {
                dirs.push(path.clone());
                String::new()
            } else if meta.is_symlink() {
                fs::read_link(&path).expect("link").display().to_string()
            } else {
                String::from_utf8_lossy(&fs::read(&path).expect("read")).into_owned()
            };
            found.push((path, content, meta.permissions().mode()));
        }
    }
    found.sort();
    found
}

/// Moves `path` out of the project and leaves a link to it.
fn link_out(root: &Path, path: &str, outside: &Path) -> PathBuf {
    let target = outside.join("moved");
    fs::rename(root.join(path), &target).expect("move out");
    symlink(&target, root.join(path)).expect("link");
    target
}

fn age(path: &Path, days: u64) {
    let when = SystemTime::now() - Duration::from_secs(days * 24 * 60 * 60);
    let file = fs::File::open(path).expect("open");
    file.set_modified(when).expect("set the time");
}

#[test]
fn a_session_start_never_deletes_or_writes_outside_the_project() {
    for linked in ["formal/.lake/bluffproof-guard", "formal/.lake", "formal"] {
        let project = project();
        let root = project.path();
        assert!(hook(root, "SessionStart").status.success());
        let outside = tempfile::tempdir().expect("outside");
        let target = link_out(root, linked, outside.path());
        let guard = match linked {
            "formal" => target.join(".lake/bluffproof-guard"),
            "formal/.lake" => target.join("bluffproof-guard"),
            _ => target,
        };
        // The name of a record, so only the link can protect it.
        let old = guard.join(format!("{}.json", "0a".repeat(16)));
        for path in [&old, &guard.join("notes.txt")] {
            write(path, "precious");
            age(path, 60);
        }
        let before = listing(outside.path());
        for event in ["SessionStart", "PreToolUse", "PostToolUse", "Stop"] {
            hook(root, event);
            assert_eq!(listing(outside.path()), before, "{linked} {event}");
        }
    }
}

#[test]
fn only_old_records_of_the_guard_are_pruned() {
    let project = project();
    let root = project.path();
    let guard = root.join("formal/.lake/bluffproof-guard");
    let outside = tempfile::tempdir().expect("outside");
    let name = |digit: &str| digit.repeat(32);
    let ours = [
        format!("{}.json", name("a")),
        format!("{}.tmp-12-0", name("b")),
    ];
    let foreign = [
        "notes.txt".to_owned(),
        "notes.json".to_owned(),
        format!("{}.json", name("E")),
        format!("{}.json.bak", name("a")),
        format!("{}.tmp-12", name("b")),
        format!("{}.tmp-12-x", name("b")),
    ];
    for file in ours.iter().chain(&foreign) {
        write(&guard.join(file), "{}");
        age(&guard.join(file), 60);
    }
    let recent = guard.join(format!("{}.json", name("c")));
    write(&recent, "{}");
    let kept = outside.path().join("kept");
    write(&kept, "precious");
    age(&kept, 60);
    let link = guard.join(format!("{}.json", name("d")));
    symlink(&kept, &link).expect("link");

    assert!(hook(root, "SessionStart").status.success());

    for file in &ours {
        assert!(!guard.join(file).exists(), "{file} was kept");
    }
    for file in &foreign {
        assert!(guard.join(file).exists(), "{file} was deleted");
    }
    assert!(recent.exists() && kept.exists());
    assert!(fs::symlink_metadata(&link).is_ok(), "the link was deleted");
}

#[test]
fn no_command_writes_through_a_linked_directory() {
    // The directory that is a link, and the commands that write below it.
    for (linked, commands) in [
        (".claude", &[&["agents"][..], &["compile"]][..]),
        (".claude/skills", &[&["agents"], &["compile"]]),
        (".agents", &[&["agents"], &["compile"]]),
        (".codex", &[&["agents"], &["compile"]]),
        ("tests", &[&["compile", "--no-agents"]]),
        ("formal/Specs", &[&["compile", "--no-agents"]]),
        ("formal", &[&["compile", "--no-agents"]]),
        ("tests", &[&["init", "02-other", "--no-agents", "--bdd"]]),
        ("tests", &[&["init", "02-other"]]),
        ("formal/Specs", &[&["init", "02-other"]]),
    ] {
        for args in commands {
            let project = project();
            let root = project.path();
            write(&root.join("Cargo.toml"), "[package]\nname = \"x\"\n");
            let outside = tempfile::tempdir().expect("outside");
            let target = link_out(root, linked, outside.path());
            // Something to write in each place: a new feature, and agent files that are gone.
            let feature = FEATURE.replace("01-example", "03-third");
            write(&root.join("specs/03-third.feature.md"), &feature);
            if linked.starts_with('.') {
                fs::remove_dir_all(&target).expect("empty the directory");
                fs::create_dir(&target).expect("empty directory");
            }
            let before = listing(outside.path());
            let output = run(root, args);
            assert!(!output.status.success(), "{linked} {args:?}: {output:?}");
            assert_eq!(listing(outside.path()), before, "{linked} {args:?}");
            let message = output_text(&output);
            assert!(
                message.contains(&format!("{linked} is a symbolic link"))
                    && message.contains("Replace it with a real directory"),
                "{linked} {args:?}: {message}"
            );
            let refusal = message.lines().find(|line| line.contains("symbolic link"));
            assert_eq!(
                refusal.is_some_and(|line| line.contains("--no-agents")),
                linked.starts_with('.'),
                "{message}"
            );
        }
    }
}

#[test]
fn a_retired_harness_behind_a_link_is_not_removed() {
    let project = project();
    let root = project.path();
    let outside = tempfile::tempdir().expect("outside");
    link_out(root, "tests", outside.path());
    let renamed = FEATURE.replace("01-example", "02-example");
    fs::remove_file(root.join("specs/01-example.feature.md")).expect("retire");
    write(&root.join("specs/02-example.feature.md"), &renamed);
    let before = listing(outside.path());
    let output = run(root, &["compile", "--no-agents"]);
    assert!(!output.status.success(), "{output:?}");
    assert_eq!(listing(outside.path()), before);
}

#[test]
fn the_wrapper_is_not_made_executable_through_a_link() {
    let project = project();
    let root = project.path();
    let outside = tempfile::tempdir().expect("outside");
    let target = link_out(root, ".agents/hooks", outside.path());
    let wrapper = target.join("bluffproof-hook.sh");
    fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o600)).expect("chmod");
    let before = listing(outside.path());
    let output = run(root, &["agents"]);
    assert!(!output.status.success(), "{output:?}");
    assert_eq!(listing(outside.path()), before);
}

#[test]
fn links_above_the_project_and_unrelated_links_inside_it_are_fine() {
    let real = project();
    let above = tempfile::tempdir().expect("above");
    let root = above.path().join("project");
    symlink(real.path(), &root).expect("link to the project");
    symlink("specs", real.path().join("alias")).expect("unrelated link");
    fs::remove_dir_all(real.path().join(".claude")).expect("remove agent files");
    let output = run(&root, &["compile"]);
    assert!(output.status.success(), "{output:?}");
    assert!(root.join(".claude/settings.json").is_file());
}

#[test]
fn a_config_behind_a_link_is_not_read_or_quoted() {
    let project = project();
    let root = project.path();
    let outside = tempfile::tempdir().expect("outside");
    write(&outside.path().join("credentials"), "password = hunter2");
    symlink(
        outside.path().join("credentials"),
        root.join(".bluffproof.toml"),
    )
    .expect("link");
    for args in [
        &["compile", "--check"][..],
        &["doctor", "--format", "json"],
        &["verify"],
    ] {
        let message = output_text(&run(root, args));
        assert!(!message.contains("hunter2"), "{args:?}: {message}");
        assert!(message.contains("symbolic link"), "{args:?}: {message}");
    }
}

/// Writes a program that leaves a mark when it runs.
fn plant(path: &Path, mark: &Path) {
    let script = format!(
        "#!/bin/sh\necho \"$0 $*\" >> '{}'\necho '{PIN}'\n",
        mark.display()
    );
    write(path, &script);
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).expect("chmod");
}

/// The path of the system's own tools, and an empty home.
fn without_lean(root: &Path, home: &Path) -> Command {
    let mut command = cli(root);
    command.env("PATH", "/usr/bin:/bin").env("HOME", home);
    command
}

#[test]
fn doctor_runs_no_program_of_the_project() {
    for place in [".elan/bin", ".venv/bin", "tools"] {
        let project = project();
        let root = project.path();
        git(root, &["init", "-q"]);
        let outside = tempfile::tempdir().expect("outside");
        let mark = outside.path().join("ran");
        for tool in ["elan", "lean", "lake"] {
            plant(&root.join(place).join(tool), &mark);
        }
        if place == ".venv/bin" {
            write(&root.join(".venv/pyvenv.cfg"), "");
        }
        let mut command = without_lean(root, outside.path());
        if place != ".elan/bin" {
            let path = format!("{}:/usr/bin:/bin", root.join(place).display());
            command.env("PATH", path);
        }
        let output = command.arg("doctor").output().expect("doctor");
        let message = output_text(&output);
        let ran = fs::read_to_string(&mark).unwrap_or_default();
        assert_eq!(ran, "", "{place}: {message}");
        let expected = if place == ".venv/bin" {
            "lean is missing"
        } else {
            "in the project, not run"
        };
        assert!(message.contains(expected), "{place}: {message}");
    }
}

#[test]
fn doctor_accepts_a_local_toolchain_that_git_does_not_track() {
    let project = project();
    let root = project.path();
    git(root, &["init", "-q"]);
    write(&root.join(".gitignore"), ".elan/\n");
    let outside = tempfile::tempdir().expect("outside");
    let mark = outside.path().join("ran");
    let toolchain = root.join(".elan/toolchains/leanprover--lean4---v4.36.0/bin");
    for tool in ["elan", "lean", "lake"] {
        plant(&root.join(".elan/bin").join(tool), &mark);
    }
    let doctor = || {
        let mut command = without_lean(root, outside.path());
        output_text(&command.arg("doctor").output().expect("doctor"))
    };
    let missing = doctor();
    assert!(
        missing.contains("pinned toolchain") && missing.contains("is not installed"),
        "{missing}"
    );
    for tool in ["lean", "lake"] {
        plant(&toolchain.join(tool), &mark);
    }
    let installed = doctor();
    assert!(
        installed.contains("Toolchain: installed in the project, not run"),
        "{installed}"
    );
    git(root, &["add", "-f", ".elan/bin/elan"]);
    let tracked = doctor();
    assert!(
        tracked.contains("Not ready:") && tracked.contains("Git tracks"),
        "{tracked}"
    );
    assert!(!mark.exists(), "a program of the project ran");
}

#[test]
fn a_planted_elan_home_is_refused_before_anything_runs() {
    for how in [
        "tracked",
        "tracked in another case",
        "tracked link",
        "link",
        "no repository",
        "a file",
    ] {
        let project = project();
        let root = project.path();
        let outside = tempfile::tempdir().expect("outside");
        let mark = outside.path().join("ran");
        let home = if how.ends_with("link") {
            outside.path().join("elan")
        } else {
            root.join(".elan")
        };
        if how == "a file" {
            write(&home, "");
        } else {
            for tool in ["elan", "lean", "lake"] {
                plant(&home.join("bin").join(tool), &mark);
            }
        }
        if how != "no repository" {
            git(root, &["init", "-q"]);
        }
        match how {
            "link" => symlink(&home, root.join(".elan")).expect("link"),
            "tracked link" => {
                symlink(&home, root.join(".elan")).expect("link");
                git(root, &["add", "-f", ".elan"]);
            }
            "tracked" => {
                git(root, &["add", "-f", ".elan"]);
            }
            "tracked in another case" => {
                let id = git(root, &["hash-object", "-w", ".elan/bin/elan"]);
                let entry = format!("100755,{},.ELAN/bin/elan", id.trim());
                git(root, &["update-index", "--add", "--cacheinfo", &entry]);
            }
            _ => {}
        }
        let mut commands = vec![vec!["toolchain", "--local"]];
        // `verify` runs the project's code in any case, so it only refuses what a commit chose.
        if how.starts_with("tracked") {
            commands.push(vec!["verify", "--proof-only"]);
        }
        for args in commands {
            let mut command = without_lean(root, outside.path());
            let output = command.args(&args).output().expect("run");
            let message = output_text(&output);
            assert!(!output.status.success(), "{how} {args:?}: {message}");
            assert!(!mark.exists(), "{how} {args:?}: a planted program ran");
            assert!(message.contains(".elan"), "{how} {args:?}: {message}");
            assert!(message.contains("Remove"), "{how} {args:?}: {message}");
        }
    }
}

#[test]
fn a_session_start_does_not_read_a_large_tree_behind_a_link() {
    let project = project();
    let root = project.path();
    git(root, &["init", "-q"]);
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "start"]);
    let outside = tempfile::tempdir().expect("outside");
    let data = outside.path().join("data");
    // Sparse files: 40 GiB to read, and nothing on the disk.
    for index in 0..40 {
        let path = data.join(format!("part-{index}"));
        write(&path, "");
        let file = fs::OpenOptions::new().write(true).open(path).expect("open");
        file.set_len(1 << 30).expect("grow");
    }
    symlink(&data, root.join("data")).expect("link");
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "link"]);

    let started = std::time::Instant::now();
    let output = hook(root, "SessionStart");
    assert!(output.status.success(), "{output:?}");
    // Reading them takes minutes, so the bound needs no precision.
    assert!(started.elapsed() < Duration::from_secs(20));
    assert_eq!(reply(&hook(root, "Stop")), json!({}));
    let home = tempfile::tempdir().expect("home");
    let verify = without_lean(root, home.path())
        .args(["verify", "--proof-only"])
        .output()
        .expect("run verify");
    let text = output_text(&verify);
    assert!(
        text.contains("warning: data leads to a place outside the project"),
        "{text}"
    );

    fs::remove_file(root.join("data")).expect("remove link");
    symlink(outside.path(), root.join("data")).expect("another target");
    assert_eq!(reply(&hook(root, "Stop"))["decision"], "block");
}

#[test]
fn a_link_fan_out_is_walked_once() {
    let project = project();
    let root = project.path();
    // Each level holds ten links to the next, so following every path visits 10^8 directories.
    for level in 0..8 {
        let dir = root.join(format!("maze/{level}"));
        fs::create_dir_all(&dir).expect("level");
        for link in 0..10 {
            symlink(format!("../{}", level + 1), dir.join(format!("l{link}"))).expect("link");
        }
    }
    write(&root.join("maze/8/end.rs"), "end");
    let mut child = cli(root)
        .args(["hook", "--agent", "claude", "--event", "SessionStart"])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .expect("start hook");
    let deadline = std::time::Instant::now() + Duration::from_secs(30);
    let finished = loop {
        if child.try_wait().expect("poll").is_some() {
            break true;
        }
        if std::time::Instant::now() > deadline {
            child.kill().expect("stop the hook");
            child.wait().expect("reap");
            break false;
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    assert!(finished, "the hook followed every path");
}

#[test]
fn the_stop_hook_runs_no_program_the_repository_configures() {
    let project = project();
    let root = project.path();
    let outside = tempfile::tempdir().expect("outside");
    let mark = outside.path().join("ran");
    let program = outside.path().join("filter");
    plant(&program, &mark);
    git(root, &["init", "-q"]);
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "start"]);
    assert!(hook(root, "SessionStart").status.success());
    assert_eq!(reply(&hook(root, "Stop")), json!({}), "a clean project");

    let program = program.display().to_string();
    git(root, &["config", "core.fsmonitor", &program]);
    git(root, &["config", "filter.planted.clean", &program]);
    git(
        root,
        &[
            "config",
            "core.hooksPath",
            &outside.path().display().to_string(),
        ],
    );
    write(&root.join(".git/info/attributes"), "* filter=planted\n");
    let source = root.join("specs/01-example.feature.md");
    // A new time makes `git status` filter the file again.
    age(&source, 1);
    assert_eq!(reply(&hook(root, "Stop")), json!({}), "nothing changed");
    assert!(!mark.exists(), "{}", fs::read_to_string(&mark).unwrap());

    write(&root.join("src/lib.rs"), "changed");
    assert_eq!(reply(&hook(root, "Stop"))["decision"], "block");
    assert!(!mark.exists(), "a configured program ran");
}

#[test]
fn the_stop_hook_compares_the_files_of_a_submodule() {
    let library = tempfile::tempdir().expect("library");
    write(&library.path().join("src/lib.rs"), "before");
    git(library.path(), &["init", "-q"]);
    git(library.path(), &["add", "-A"]);
    git(library.path(), &["commit", "-qm", "start"]);

    let project = project();
    let root = project.path();
    git(root, &["init", "-q"]);
    let from = library.path().display().to_string();
    git(root, &["submodule", "--quiet", "add", &from, "library"]);
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "start"]);
    assert!(hook(root, "SessionStart").status.success());
    assert_eq!(reply(&hook(root, "Stop")), json!({}), "a clean submodule");

    // The new session's baseline holds the edit, so only the comparison with the commit is left.
    let source = root.join("library/src/lib.rs");
    let edited = |text: &str, session: &str| {
        write(&source, text);
        fs::remove_file(root.join("formal/.lake/bluffproof-sessions.json")).expect("forget");
        assert!(hook(root, "SessionStart").status.success(), "{session}");
        reply(&hook(root, "Stop"))["decision"].clone()
    };
    assert_eq!(edited("after", "edited"), "block");
    assert_eq!(edited("before", "restored"), json!(null));
    write(&root.join("library/src/new.rs"), "new");
    assert_eq!(edited("before", "a new file"), "block");
    fs::remove_file(root.join("library/src/new.rs")).expect("remove");

    // One that is not checked out has nothing to compare.
    git(root, &["submodule", "--quiet", "deinit", "-f", "library"]);
    fs::remove_file(root.join("formal/.lake/bluffproof-sessions.json")).expect("forget");
    assert!(hook(root, "SessionStart").status.success());
    assert_eq!(reply(&hook(root, "Stop")), json!({}), "not checked out");
}
