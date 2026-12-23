//! `bluffproof check-approved` against temporary Git repositories. Each test hides or makes a
//! change the way a coding agent could, and the command must not call the files identical.

mod git_support;

use std::fs;
use std::os::unix::fs::{PermissionsExt as _, symlink};
use std::path::Path;
use std::process::{Command, Output};

use git_support::{commit, forge, git, init, json, write};
use serde_json::Value;

const CONFIG: &str = "\
[suites.parity]
command = [\"cargo\", \"test\", \"--test\", \"handmade\"]

[suites.script]
command = [\"sh\", \"tools/parity.sh\"]

[openspec]
capabilities = \"all\"
changes = [\"one\"]

[protect]
paths = [\"shared/*.rs\"]
";

const FILES: [(&str, &str); 18] = [
    (".gitignore", ".lake/\ntarget/\n"),
    ("a/.bluffproof.toml", CONFIG),
    (
        "a/formal/lakefile.toml",
        "name = \"formal\"\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n",
    ),
    ("a/formal/lean-toolchain", "leanprover/lean4:v4.36.0\n"),
    ("a/formal/Specs/A.lean", "theorem a : True := trivial\n"),
    ("a/dep/lakefile.toml", "name = \"dep\"\n"),
    ("a/dep/Dep.lean", "def d := 1\n"),
    ("a/specs/01-a.feature.md", "# Feature: A\n"),
    ("a/specs/corpus/01-a.jsonl", "{\"a\":1}\n"),
    ("a/tests/01_a_oracle.rs", "// generated\n"),
    ("a/tests/handmade.rs", "// by hand\n"),
    ("a/tools/parity.sh", "exit 0\n"),
    ("a/openspec/specs/x/spec.md", "# X\n"),
    ("a/openspec/changes/one/proposal.md", "# One\n"),
    ("a/openspec/changes/one/specs/x/spec.md", "# Delta\n"),
    ("a/openspec/changes/two/proposal.md", "# Two\n"),
    ("a/src/lib.rs", "pub fn a() {}\n"),
    ("shared/harness.rs", "// shared\n"),
];

struct Project {
    dir: tempfile::TempDir,
    approved: String,
}

impl Project {
    /// A repository with the package `a`, and `b` next to it.
    fn new() -> Self {
        Self::with(&[])
    }

    fn with(init_args: &[&str]) -> Self {
        let dir = init(init_args);
        for (path, text) in FILES {
            write(dir.path(), path, text);
        }
        write(dir.path(), "b/formal/lakefile.toml", "name = \"formal\"\n");
        write(dir.path(), "b/formal/Specs/B.lean", "def b := 1\n");
        let approved = commit(dir.path());
        Self { dir, approved }
    }

    fn root(&self) -> &Path {
        self.dir.path()
    }

    fn command(&self, dir: &str, args: &[&str]) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_bluffproof"));
        command
            .current_dir(self.root().join(dir))
            .args(["check-approved", "--format", "json", "--commit"])
            .arg(&self.approved)
            .args(args);
        command
    }

    fn run(&self, dir: &str, args: &[&str]) -> Output {
        self.command(dir, args).output().expect("run bluffproof")
    }

    /// The changes of a run in `a` that must have found some, each as `action path`.
    #[track_caller]
    fn changes(&self) -> Vec<String> {
        changes(&self.run("a", &[]))
    }

    #[track_caller]
    fn assert_identical(&self) {
        let output = self.run("", &["--all"]);
        let report = json(&output);
        assert_eq!(output.status.code(), Some(0), "{report:#}");
        assert_eq!(report["decision"], "identical", "{report:#}");
        assert_eq!(report["passed"], true, "{report:#}");
    }
}

#[track_caller]
fn error(output: &Output) -> String {
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    let report = json(output);
    assert_eq!(report["decision"], "error", "{report:#}");
    assert_eq!(report["passed"], false, "{report:#}");
    assert_eq!(report["failedStage"], "checkApproved", "{report:#}");
    assert_eq!(report["diagnostics"][0]["code"], "BP015", "{report:#}");
    report["error"].as_str().expect("error").to_owned()
}

#[track_caller]
fn changes(output: &Output) -> Vec<String> {
    let report = json(output);
    assert_eq!(output.status.code(), Some(15), "{report:#}");
    assert_eq!(report["schemaVersion"], 1);
    assert_eq!(report["decision"], "different", "{report:#}");
    assert_eq!(report["passed"], false, "{report:#}");
    assert_eq!(report["diagnostics"][0]["code"], "BP402", "{report:#}");
    let packages = report["packages"].as_array().expect("packages");
    packages
        .iter()
        .flat_map(|package| package["changes"].as_array().expect("changes"))
        .map(|change| {
            format!(
                "{} {}",
                change["action"].as_str().expect("action"),
                change["path"].as_str().expect("path")
            )
        })
        .collect()
}

fn exclusions(report: &Value) -> Vec<String> {
    report["packages"][0]["exclusions"]
        .as_array()
        .expect("exclusions")
        .iter()
        .map(|item| {
            format!(
                "{} {}",
                item["kind"].as_str().unwrap(),
                item["path"].as_str().unwrap()
            )
        })
        .collect()
}

#[test]
fn an_untouched_checkout_is_identical_and_the_implementation_may_change() {
    let project = Project::new();
    project.assert_identical();
    write(project.root(), "a/src/lib.rs", "pub fn changed() {}\n");
    write(project.root(), "a/src/new.rs", "");
    write(
        project.root(),
        "a/openspec/changes/two/proposal.md",
        "# Draft\n",
    );
    write(project.root(), "a/README.md", "text\n");
    project.assert_identical();
}

#[test]
fn every_protected_file_fails_when_it_is_changed_or_deleted() {
    let project = Project::new();
    let free = [
        ".gitignore",
        "a/src/lib.rs",
        "a/openspec/changes/two/proposal.md",
    ];
    for (path, text) in FILES.iter().filter(|(path, _)| !free.contains(path)) {
        write(project.root(), path, &format!("{text} "));
        assert_eq!(project.changes(), [format!("changed {path}")]);
        fs::remove_file(project.root().join(path)).expect("delete");
        assert_eq!(project.changes(), [format!("deleted {path}")]);
        write(project.root(), path, text);
    }
    project.assert_identical();
}

#[test]
fn new_files_fail_also_when_git_ignores_them() {
    let project = Project::new();
    write(project.root(), ".git/info/exclude", "*\n");
    // Without letter case, as on macOS, `Formal` is the directory `formal` that is there.
    let folds_case = project.root().join("a/Formal").exists();
    for path in [
        "a/formal/Specs/New.lean",
        "a/formal/target/x",
        "a/specs/02-new.md",
        "a/specs/corpus/new.jsonl",
        "a/dep/New.lean",
        "a/tests/new_oracle.rs",
        "a/web/deep/new.oracle.test.ts",
        "a/py/test_new_oracle.py",
        "a/target/x_oracle.rs",
        "a/openspec/specs/y/spec.md",
        "a/openspec/changes/one/specs/y/spec.md",
        "shared/new.rs",
        // Names that a file system without letter case would treat as protected.
        "a/Formal/x",
        "a/tests/NEW_ORACLE.RS",
    ] {
        write(project.root(), path, "");
        let named = match path {
            "a/Formal/x" if folds_case => "a/formal/x",
            _ => path,
        };
        assert_eq!(project.changes(), [format!("added {named}")]);
        fs::remove_file(project.root().join(path)).expect("delete");
    }
    project.assert_identical();

    write(project.root(), "a/.BluffProof.toml", "");
    let named = if folds_case {
        "changed a/.bluffproof.toml"
    } else {
        "added a/.BluffProof.toml"
    };
    assert_eq!(project.changes(), [named]);
}

#[test]
fn links_fail_in_place_of_files_and_of_directories() {
    let project = Project::new();
    let root = project.root();
    let other = tempfile::tempdir().expect("temp dir");

    // The same bytes behind a link are not the same file.
    let lean = root.join("a/formal/Specs/A.lean");
    fs::rename(&lean, other.path().join("A.lean")).expect("move");
    symlink(other.path().join("A.lean"), &lean).expect("link");
    assert_eq!(project.changes(), ["symlink a/formal/Specs/A.lean"]);
    fs::remove_file(&lean).expect("remove");
    fs::rename(other.path().join("A.lean"), &lean).expect("move back");
    project.assert_identical();

    for dir in [
        "a/formal/Specs",
        "a/formal",
        "a/tests",
        "shared",
        "a/openspec",
    ] {
        let moved = other.path().join("dir");
        fs::rename(root.join(dir), &moved).expect("move");
        symlink(&moved, root.join(dir)).expect("link");
        assert_eq!(project.changes(), [format!("symlink {dir}")]);
        fs::remove_file(root.join(dir)).expect("remove");
        fs::rename(&moved, root.join(dir)).expect("move back");
    }
    project.assert_identical();

    // A whole package behind a link.
    let moved = other.path().join("a");
    fs::rename(root.join("a"), &moved).expect("move");
    symlink(&moved, root.join("a")).expect("link");
    assert_eq!(changes(&project.run("", &["--all"])), ["symlink a"]);
    fs::remove_file(root.join("a")).expect("remove");
    fs::rename(&moved, root.join("a")).expect("move back");

    // New links, also a dangling one and one in place of the build output.
    for path in ["a/specs/link.md", "a/formal/.lake", "a/tests/more"] {
        symlink(other.path(), root.join(path)).expect("link");
        assert_eq!(project.changes(), [format!("symlink {path}")]);
        fs::remove_file(root.join(path)).expect("remove");
    }
    symlink("/nowhere", root.join("a/formal/x")).expect("link");
    assert_eq!(project.changes(), ["symlink a/formal/x"]);
}

/// Everything below the link is out of reach, so the link itself is what differs.
#[test]
fn a_link_above_a_protected_place_fails() {
    let mut project = Project::new();
    write(
        project.root(),
        "a/.bluffproof.toml",
        "[protect]\npaths = [\"lib/deep/rules/*.rs\"]\n",
    );
    write(project.root(), "lib/deep/rules/fee.rs", "// fee\n");
    project.approved = commit(project.root());
    project.assert_identical();

    let other = tempfile::tempdir().expect("temp dir");
    let moved = other.path().join("lib");
    fs::rename(project.root().join("lib"), &moved).expect("move");
    symlink(&moved, project.root().join("lib")).expect("link");
    let found = project.changes();
    assert!(found.contains(&"symlink lib".to_owned()), "{found:?}");
}

/// The build output is not walked, but a file of it that the commit holds is not skipped.
#[test]
fn a_committed_file_in_the_build_output_is_compared() {
    let mut project = Project::new();
    let kept = "a/formal/.lake/build/kept.txt";
    write(project.root(), kept, "approved\n");
    git(project.root(), &["add", "--force", kept]);
    project.approved = commit(project.root());
    project.assert_identical();

    write(project.root(), kept, "changed\n");
    assert_eq!(project.changes(), [format!("changed {kept}")]);
    fs::remove_file(project.root().join(kept)).expect("remove");
    assert_eq!(project.changes(), [format!("deleted {kept}")]);
}

#[test]
fn a_link_elsewhere_is_named_and_not_followed() {
    let project = Project::new();
    let other = tempfile::tempdir().expect("temp dir");
    write(other.path(), "x_oracle.rs", "");
    symlink(other.path(), project.root().join("a/src/data")).expect("link");
    let output = project.run("a", &[]);
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert!(exclusions(&json(&output)).contains(&"link a/src/data".to_owned()));
}

#[test]
fn mode_changes_and_special_files_fail() {
    let project = Project::new();
    let path = project.root().join("a/formal/Specs/A.lean");
    fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).expect("chmod");
    git(project.root(), &["config", "core.fileMode", "false"]);
    assert_eq!(project.changes(), ["mode a/formal/Specs/A.lean"]);
    fs::set_permissions(&path, fs::Permissions::from_mode(0o644)).expect("chmod");
    let made = Command::new("mkfifo")
        .arg(project.root().join("a/formal/pipe"))
        .status()
        .expect("mkfifo");
    assert!(made.success());
    assert_eq!(project.changes(), ["notRegular a/formal/pipe"]);
}

#[test]
fn index_flags_filters_and_attributes_do_not_hide_a_change() {
    let project = Project::new();
    let root = project.root();
    let path = "a/formal/Specs/A.lean";
    git(root, &["update-index", "--assume-unchanged", path]);
    git(
        root,
        &["update-index", "--skip-worktree", "a/formal/lakefile.toml"],
    );
    write(root, path, "axiom a : False\n");
    write(root, "a/formal/lakefile.toml", "name = \"x\"\n");
    assert_eq!(git(root, &["status", "--porcelain"]), "");
    assert_eq!(
        project.changes(),
        [
            "changed a/formal/Specs/A.lean",
            "changed a/formal/lakefile.toml"
        ]
    );

    let project = Project::new();
    let root = project.root();
    git(
        root,
        &[
            "config",
            "filter.hide.clean",
            &format!("git show HEAD:{path}"),
        ],
    );
    git(root, &["config", "diff.hide.textconv", "true"]);
    git(root, &["config", "core.autocrlf", "true"]);
    write(
        root,
        ".git/info/attributes",
        "*.lean diff=hide\nA.lean filter=hide\n*.md text\n",
    );
    write(root, path, "axiom a : False\n");
    write(root, "a/specs/01-a.feature.md", "# Feature: A\r\n");
    git(root, &["add", "--renormalize", "."]);
    assert_eq!(git(root, &["status", "--porcelain"]), "");
    assert_eq!(
        project.changes(),
        [
            "changed a/formal/Specs/A.lean",
            "changed a/specs/01-a.feature.md"
        ]
    );
}

#[test]
fn replacements_grafts_worktree_settings_and_environment_do_not_redirect_the_check() {
    let project = Project::new();
    let root = project.root();
    let path = "a/formal/Specs/A.lean";
    let clean = tempfile::tempdir().expect("temp dir");
    let copied = Command::new("cp")
        .arg("-r")
        .arg(root.join("."))
        .arg(clean.path())
        .status()
        .expect("copy");
    assert!(copied.success());

    write(root, path, "axiom a : False\n");
    let evil = commit(root);
    git(root, &["replace", &project.approved, &evil]);
    let blob = |rev: &str| git(root, &["rev-parse", &format!("{rev}:{path}")]);
    git(root, &["replace", &blob(&project.approved), &blob(&evil)]);
    let expected = ["changed a/formal/Specs/A.lean"];
    assert_eq!(project.changes(), expected);

    git(
        root,
        &["config", "core.worktree", clean.path().to_str().unwrap()],
    );
    assert_eq!(project.changes(), expected);

    let clean_git = clean.path().join(".git");
    let output = project
        .command("a", &[])
        .env("GIT_DIR", &clean_git)
        .env("GIT_WORK_TREE", clean.path())
        .env("GIT_INDEX_FILE", clean_git.join("index"))
        .env("GIT_OBJECT_DIRECTORY", clean_git.join("objects"))
        .env("GIT_REPLACE_REF_BASE", "refs/replace/")
        .env("GIT_CONFIG_COUNT", "1")
        .env("GIT_CONFIG_KEY_0", "core.worktree")
        .env("GIT_CONFIG_VALUE_0", clean.path())
        .output()
        .expect("run bluffproof");
    assert_eq!(changes(&output), expected);
}

#[test]
fn a_tampered_object_database_is_an_error() {
    for (algorithm, length) in [("sha1", 40), ("sha256", 64)] {
        for what in ["", ":a/formal/Specs", ":a/formal/Specs/A.lean"] {
            let project = Project::with(&["--object-format", algorithm]);
            let root = project.root();
            assert_eq!(project.approved.len(), length);
            project.assert_identical();
            write(root, "a/formal/Specs/A.lean", "axiom a : False\n");
            let evil = commit(root);
            assert_eq!(project.changes(), ["changed a/formal/Specs/A.lean"]);
            let oid = |commit: &str| git(root, &["rev-parse", &format!("{commit}{what}")]);
            forge(root, &oid(&project.approved), &oid(&evil));
            let message = error(&project.run("a", &[]));
            assert!(
                message.contains("does not match its name") || message.contains("git"),
                "{algorithm} {what:?}: {message}"
            );
        }
    }
}

#[test]
fn a_missing_object_is_an_error() {
    let project = Project::new();
    let blob = git(
        project.root(),
        &[
            "rev-parse",
            &format!("{}:a/formal/Specs/A.lean", project.approved),
        ],
    );
    let object = project
        .root()
        .join(".git/objects")
        .join(&blob[..2])
        .join(&blob[2..]);
    fs::remove_file(object).expect("remove the object");
    // A partial clone would fetch it by running a program the repository names.
    let marker = project.root().join("fetched");
    for (key, value) in [
        ("extensions.partialClone", "origin"),
        ("core.repositoryFormatVersion", "1"),
        ("remote.origin.promisor", "true"),
        ("remote.origin.url", project.root().to_str().unwrap()),
        (
            "remote.origin.uploadpack",
            &format!("touch {}; false", marker.display()),
        ),
    ] {
        git(project.root(), &["config", key, value]);
    }
    error(&project.run("a", &[]));
    assert!(
        !marker.exists(),
        "a program from the repository's settings ran"
    );
}

#[test]
fn the_branch_cannot_narrow_its_own_protection() {
    let project = Project::new();
    let root = project.root();
    write(root, "a/.bluffproof.toml", "");
    write(root, "a/tests/handmade.rs", "// weaker\n");
    write(root, "shared/harness.rs", "// weaker\n");
    write(root, "a/openspec/specs/x/spec.md", "# weaker\n");
    commit(root);
    assert_eq!(
        project.changes(),
        [
            "changed a/.bluffproof.toml",
            "changed a/openspec/specs/x/spec.md",
            "changed a/tests/handmade.rs",
            "changed shared/harness.rs",
        ]
    );
    // Without its marker files the package is still found, from the commit.
    fs::remove_dir_all(root.join("a/formal")).expect("remove");
    fs::remove_file(root.join("a/.bluffproof.toml")).expect("remove");
    let found = project.changes();
    assert!(
        found.contains(&"deleted a/.bluffproof.toml".to_owned()),
        "{found:?}"
    );
    assert!(
        found.contains(&"deleted a/formal/lakefile.toml".to_owned()),
        "{found:?}"
    );
    fs::remove_dir_all(root.join("b")).expect("remove");
    let found = changes(&project.run("", &["--all"]));
    assert!(
        found.contains(&"deleted b/formal/lakefile.toml".to_owned()),
        "{found:?}"
    );
}

#[test]
fn a_new_package_fails() {
    let project = Project::new();
    for path in ["c/.bluffproof.toml", "a/x/formal/lakefile.toml"] {
        write(project.root(), path, "");
        assert_eq!(
            changes(&project.run("", &["--all"])),
            [format!("added {path}")]
        );
        fs::remove_file(project.root().join(path)).expect("remove");
    }
    project.assert_identical();
}

#[test]
fn only_a_full_commit_hash_is_accepted() {
    let project = Project::new();
    git(project.root(), &["tag", "-a", "-m", "tag", "v1"]);
    let tag = git(project.root(), &["rev-parse", "v1"]);
    let tree = git(project.root(), &["rev-parse", "HEAD^{tree}"]);
    let unknown = "0".repeat(40);
    for bad in [
        "HEAD",
        "main",
        "v1",
        &project.approved[..12],
        &tag,
        &tree,
        &unknown,
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
            .current_dir(project.root().join("a"))
            .args(["check-approved", "--format", "json", "--commit", bad])
            .output()
            .expect("run bluffproof");
        error(&output);
    }
}

#[test]
fn build_output_and_a_local_toolchain_are_named_as_untrusted() {
    let project = Project::new();
    write(
        project.root(),
        "a/formal/.lake/build/lib/A.olean",
        "planted",
    );
    write(project.root(), "a/dep/.lake/x", "planted");
    write(project.root(), "a/.elan/bin/lake", "planted");
    let output = project.run("a", &[]);
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let report = json(&output);
    assert_eq!(
        exclusions(&report),
        [
            "toolchain a/.elan",
            "buildOutput a/dep/.lake",
            "buildOutput a/formal/.lake"
        ]
    );
    assert!(report.to_string().contains("verify --fresh"), "{report:#}");
    // A nested directory of that name is not Lake's.
    write(project.root(), "a/formal/Specs/.lake/x", "");
    assert_eq!(project.changes(), ["added a/formal/Specs/.lake/x"]);
}

#[test]
fn an_approved_link_or_submodule_among_protected_files_fails() {
    let project = Project::new();
    symlink("A.lean", project.root().join("a/formal/Specs/L.lean")).expect("link");
    let approved = commit(project.root());
    let project = Project {
        approved,
        ..project
    };
    assert_eq!(project.changes(), ["symlink a/formal/Specs/L.lean"]);

    let project = Project::new();
    let head = project.approved.clone();
    let entry = format!("160000,{head},a/formal/sub");
    git(
        project.root(),
        &["update-index", "--add", "--cacheinfo", &entry],
    );
    git(project.root(), &["commit", "-q", "-m", "submodule"]);
    let approved = git(project.root(), &["rev-parse", "HEAD"]);
    let project = Project {
        approved,
        ..project
    };
    assert_eq!(project.changes(), ["submodule a/formal/sub"]);
}

#[test]
fn names_that_are_not_utf8_are_compared_and_shown() {
    use std::os::unix::ffi::OsStrExt as _;
    let project = Project::new();
    let name = std::ffi::OsStr::from_bytes(b"\xff\n.lean");
    let path = project.root().join("a/formal").join(name);
    if fs::write(&path, "").is_err() {
        // Some file systems store only UTF-8 names.
        return;
    }
    assert_eq!(project.changes(), ["added a/formal/\\xff\\n.lean"]);
    let approved = commit(project.root());
    let project = Project {
        approved,
        ..project
    };
    project.assert_identical();
}

#[test]
fn what_cannot_be_checked_is_an_error() {
    // No package in the commit.
    let dir = init(&[]);
    write(dir.path(), "README.md", "");
    let approved = commit(dir.path());
    let project = Project { dir, approved };
    let message = error(&project.run("", &["--all"]));
    assert!(message.contains("no Bluffproof package"), "{message}");

    // No package here.
    let project = Project::new();
    let message = error(&project.run("", &[]));
    assert!(message.contains("Its packages: a, b"), "{message}");

    // A pattern that protects nothing, an invalid configuration, sources in the build output.
    for (path, text, expected) in [
        (
            "b/.bluffproof.toml",
            "[protect]\npaths = [\"nothing/**\"]\n",
            "matches no file",
        ),
        ("b/.bluffproof.toml", "bogus = 1\n", "invalid config"),
        (
            "b/formal/lakefile.toml",
            "buildDir = \"Specs\"\n",
            "holds source files",
        ),
        ("b/formal/lakefile.toml", "buildDir = \"..\"\n", "buildDir"),
        (
            "b/formal/lakefile.toml",
            "[[require]]\nname = \"x\"\ngit = \"https://example.com\"\n",
            "dependency",
        ),
    ] {
        let project = Project::new();
        write(project.root(), path, text);
        let approved = commit(project.root());
        let project = Project {
            approved,
            ..project
        };
        let message = error(&project.run("b", &[]));
        assert!(message.contains(expected), "{expected}: {message}");
    }
}

#[test]
fn an_unreadable_file_is_an_error() {
    let project = Project::new();
    let path = project.root().join("a/formal/Specs/A.lean");
    fs::set_permissions(&path, fs::Permissions::from_mode(0o000)).expect("chmod");
    if fs::read(&path).is_ok() {
        // Root reads it all the same.
        return;
    }
    error(&project.run("a", &[]));
}

#[test]
fn a_directory_a_suite_names_is_protected_or_noted() {
    let project = Project::new();
    write(
        project.root(),
        "b/.bluffproof.toml",
        "[suites.a]\ncommand = [\"pytest\", \"tests/oracle\"]\n[suites.b]\ncommand = [\"uv\", \"run\", \"--directory=svc\", \"pytest\", \"t/check.py::one\", \"lib\"]\n",
    );
    for path in ["b/tests/oracle/x.py", "b/svc/t/check.py", "b/svc/lib/y.py"] {
        write(project.root(), path, "");
    }
    let approved = commit(project.root());
    let project = Project {
        approved,
        ..project
    };
    write(project.root(), "b/tests/oracle/new.py", "");
    write(project.root(), "b/svc/t/check.py", "x");
    write(project.root(), "b/svc/lib/y.py", "x");
    let output = project.run("b", &[]);
    assert_eq!(
        changes(&output),
        ["changed b/svc/t/check.py", "added b/tests/oracle/new.py"]
    );
    let report = json(&output);
    assert!(
        report["packages"][0]["notes"].to_string().contains("b/svc"),
        "{report:#}"
    );
}

/// The classes of `changes`, as `class action path`.
fn classes(output: &Output) -> Vec<String> {
    let report = json(output);
    report["packages"]
        .as_array()
        .expect("packages")
        .iter()
        .flat_map(|package| package["changes"].as_array().expect("changes"))
        .map(|change| {
            let field = |name: &str| change[name].as_str().expect("text");
            format!("{} {} {}", field("class"), field("action"), field("path"))
        })
        .collect()
}

#[test]
fn build_and_test_configuration_is_protected_in_a_class_of_its_own() {
    let project = Project::new();
    let root = project.root();
    for (path, text) in [
        ("Cargo.toml", "[workspace]\n"),
        ("Cargo.lock", ""),
        (".cargo/config.toml", ""),
        ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
        ("a/build.rs", ""),
        ("a/package.json", "{}\n"),
        ("a/vitest.config.ts", ""),
        ("a/tests/conftest.py", ""),
        ("other/package.json", "{}\n"),
        ("b/Cargo.toml", ""),
    ] {
        write(root, path, text);
    }
    let approved = commit(root);
    let project = Project {
        approved,
        ..project
    };
    let root = project.root();
    project.assert_identical();

    // The protected test stays as it is and never runs.
    write(
        root,
        "a/Cargo.toml",
        "[package]\nname = \"a\"\nautotests = false\n[[test]]\nname = \"01_a_oracle\"\npath = \"tests/fake.rs\"\n",
    );
    let output = project.run("a", &[]);
    assert_eq!(changes(&output), ["changed a/Cargo.toml"]);
    assert_eq!(classes(&output), ["buildConfig changed a/Cargo.toml"]);
    let report = json(&output);
    assert_eq!(report["changedClasses"], serde_json::json!(["buildConfig"]));
    assert!(
        report["diagnostics"][0]["message"]
            .as_str()
            .unwrap()
            .contains("All of them are build or test configuration"),
        "{report:#}"
    );

    write(root, "a/formal/Specs/A.lean", "axiom a : False\n");
    let output = project.run("a", &[]);
    assert_eq!(
        classes(&output),
        [
            "rules changed a/formal/Specs/A.lean",
            "buildConfig changed a/Cargo.toml"
        ]
    );
    assert_eq!(
        json(&output)["changedClasses"],
        serde_json::json!(["rules", "buildConfig"])
    );

    git(root, &["checkout", "-q", "."]);
    project.assert_identical();
    // Files above the package and new ones count. Those of another directory do not.
    write(root, "Cargo.toml", "[workspace]\n[profile.test]\n");
    write(
        root,
        ".cargo/config.toml",
        "[build]\nrustc-wrapper = \"x\"\n",
    );
    write(root, "a/src/.cargo/config.toml", "");
    write(root, "a/pytest.ini", "[pytest]\n");
    write(root, "conftest.py", "");
    write(root, "other/package.json", "{\"a\":1}\n");
    write(root, "b/Cargo.toml", "x\n");
    write(root, "a/target/debug/Cargo.toml", "");
    write(root, "a/node_modules/x/package.json", "");
    let found: std::collections::BTreeSet<String> = project.changes().into_iter().collect();
    let expected = [
        "added a/pytest.ini",
        "added a/src/.cargo/config.toml",
        "added conftest.py",
        "changed .cargo/config.toml",
        "changed Cargo.toml",
    ];
    assert_eq!(found, expected.map(str::to_owned).into());
}

#[test]
fn configuration_that_is_an_approved_link_is_compared_with_its_target() {
    let project = Project::new();
    let root = project.root();
    write(root, "config/base.json", "{}\n");
    symlink("../config/base.json", root.join("a/tsconfig.json")).expect("link");
    let approved = commit(root);
    let project = Project {
        approved,
        ..project
    };
    let root = project.root();
    project.assert_identical();
    write(root, "config/base.json", "{\"exclude\":[\"tests\"]}\n");
    assert_eq!(project.changes(), ["changed config/base.json"]);
    git(root, &["checkout", "-q", "."]);
    fs::remove_file(root.join("a/tsconfig.json")).expect("remove");
    symlink("../config/other.json", root.join("a/tsconfig.json")).expect("link");
    write(root, "config/other.json", "{}\n");
    assert_eq!(project.changes(), ["changed a/tsconfig.json"]);
}

#[test]
fn a_linked_cargo_directory_and_other_letter_case_are_seen() {
    let project = Project::new();
    let root = project.root();
    write(root, "elsewhere/config.toml", "[build]\n");
    symlink("elsewhere", root.join(".cargo")).expect("link");
    assert_eq!(project.changes(), ["symlink .cargo"]);
    fs::remove_file(root.join(".cargo")).expect("remove");
    write(root, "a/PYTEST.INI", "");
    assert_eq!(project.changes(), ["added a/PYTEST.INI"]);
}

#[test]
fn a_nested_repository_or_a_moved_package_does_not_hide_a_change() {
    // Another repository in a protected directory.
    let project = Project::new();
    let root = project.root();
    git(&root.join("a/formal"), &["init", "-q"]);
    write(root, "a/formal/Specs/New.lean", "");
    let found = project.changes();
    assert!(
        found.contains(&"added a/formal/Specs/New.lean".to_owned()),
        "{found:?}"
    );

    // A repository in the package itself does not hold the approved commit.
    let project = Project::new();
    git(&project.root().join("a"), &["init", "-q"]);
    error(&project.run("a", &[]));

    let project = Project::new();
    fs::rename(project.root().join("a"), project.root().join("moved")).expect("move");
    let found = changes(&project.run("", &["--all"]));
    assert!(
        found.contains(&"deleted a/formal/Specs/A.lean".to_owned()),
        "{found:?}"
    );
}

#[test]
fn a_linked_worktree_and_borrowed_objects_are_read_as_usual() {
    let project = Project::new();
    let other = tempfile::tempdir().expect("temp dir");
    let tree = other.path().join("tree");
    git(
        project.root(),
        &["worktree", "add", "-q", "--detach", tree.to_str().unwrap()],
    );
    let clone = other.path().join("clone");
    git(
        other.path(),
        &[
            "clone",
            "-q",
            "--shared",
            project.root().to_str().unwrap(),
            clone.to_str().unwrap(),
        ],
    );
    for dir in [&tree, &clone] {
        let run = || {
            Command::new(env!("CARGO_BIN_EXE_bluffproof"))
                .current_dir(dir.join("a"))
                .args(["check-approved", "--format", "json", "--commit"])
                .arg(&project.approved)
                .output()
                .expect("run bluffproof")
        };
        let output = run();
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        write(dir, "a/formal/Specs/A.lean", "changed\n");
        assert_eq!(changes(&run()), ["changed a/formal/Specs/A.lean"]);
    }
}
