//! `bluffproof plan` against temporary Git repositories. A wrong `not_needed` would silently
//! skip a check, so most tests try to get one.

mod git_support;

use std::fs;
use std::os::unix::fs::{PermissionsExt as _, symlink};
use std::path::Path;
use std::process::{Command, Output};

use git_support::{commit, forge, git, init, json, write};
use serde_json::Value;

const A_CONFIG: &str = "\
inputs = [\"crates/shared/**\", \"lib/*.rs\"]

[suites.rust]
command = [\"cargo\", \"test\"]
";

struct Project {
    dir: tempfile::TempDir,
}

impl Project {
    /// `a` lists its inputs, `b` lists none.
    fn new() -> Self {
        let dir = init(&[]);
        for (path, text) in [
            (".gitignore", ".lake/\ntarget/\n"),
            ("Cargo.toml", "[workspace]\nmembers = [\"a\"]\n"),
            ("Cargo.lock", ""),
            ("a/.bluffproof.toml", A_CONFIG),
            ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
            ("a/src/lib.rs", "pub fn a() {}\n"),
            ("a/README.md", "# A\n"),
            ("a/notes.md", "# Notes\n"),
            ("a/formal/lakefile.toml", "name = \"formal\"\n"),
            ("a/formal/lean-toolchain", "leanprover/lean4:v4.36.0\n"),
            (
                "a/formal/Main.lean",
                "import Specs.One\nimport Specs.Two\nimport Specs.Three\n",
            ),
            ("a/formal/Specs/One.lean", "def one := 1\n"),
            ("a/formal/Specs/OneCheck.lean", "import Specs.One\n"),
            ("a/formal/Specs/Two.lean", "import Specs.One\n"),
            ("a/formal/Specs/Three.lean", "def three := 3\n"),
            ("a/formal/Specs/OracleWire.lean", ""),
            ("a/specs/01-one.feature.md", "# Feature: One\n"),
            ("a/specs/corpus/01-one.jsonl", "{}\n"),
            ("a/tests/one_oracle.rs", ""),
            ("b/formal/lakefile.toml", "name = \"formal\"\n"),
            ("b/formal/Specs/B.lean", "def b := 1\n"),
            ("b/src/lib.rs", ""),
            ("crates/shared/src/lib.rs", ""),
            ("lib/x.rs", ""),
            ("docs/guide.md", ""),
            ("README.md", "# Top\n"),
            ("other/main.rs", ""),
        ] {
            write(dir.path(), path, text);
        }
        commit(dir.path());
        git(dir.path(), &["branch", "base"]);
        Self { dir }
    }

    fn root(&self) -> &Path {
        self.dir.path()
    }

    /// Commits the current files and moves the base there.
    fn rebase(&self) {
        commit(self.root());
        git(self.root(), &["branch", "-f", "base"]);
    }

    fn command(&self) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_bluffproof"));
        command
            .current_dir(self.root())
            .args(["plan", "--base", "base", "--format", "json"]);
        command
    }

    #[track_caller]
    fn plan(&self) -> Value {
        let output = self.command().output().expect("run bluffproof");
        let report = json(&output);
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        check_flags(&report);
        for package in report["packages"].as_array().expect("packages") {
            check_flags(package);
        }
        report
    }

    /// The decisions for `a` and for `b`.
    #[track_caller]
    fn decisions(&self) -> (String, String) {
        let report = self.plan();
        let of = |name: &str| {
            package(&report, name)["decision"]
                .as_str()
                .unwrap()
                .to_owned()
        };
        (of("a"), of("b"))
    }

    /// Plans with `path` changed, and restores it.
    #[track_caller]
    fn with(&self, path: &str, text: &str) -> (String, String) {
        let before = fs::read_to_string(self.root().join(path)).ok();
        write(self.root(), path, text);
        let decisions = self.decisions();
        match before {
            Some(before) => write(self.root(), path, &before),
            None => fs::remove_file(self.root().join(path)).expect("remove"),
        }
        decisions
    }
}

fn package<'a>(report: &'a Value, name: &str) -> &'a Value {
    report["packages"]
        .as_array()
        .expect("packages")
        .iter()
        .find(|package| package["path"] == name)
        .unwrap_or_else(|| panic!("no package {name}: {report:#}"))
}

#[track_caller]
fn check_flags(report: &Value) {
    let expected = match report["decision"].as_str().expect("decision") {
        "not_needed" => (false, false),
        "needs_comparison" => (false, true),
        "needs_proof" => (true, true),
        other => panic!("unexpected decision {other}"),
    };
    let flag = |name: &str| report[name].as_bool().expect(name);
    assert_eq!(
        (flag("proofNeeded"), flag("comparisonNeeded")),
        expected,
        "{report:#}"
    );
}

#[track_caller]
fn error(output: &Output) -> String {
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    let report = json(output);
    assert_eq!(report["decision"], "error", "{report:#}");
    assert_eq!(report["proofNeeded"], true, "{report:#}");
    assert_eq!(report["comparisonNeeded"], true, "{report:#}");
    assert_eq!(report["failedStage"], "plan", "{report:#}");
    assert_eq!(report["diagnostics"][0]["code"], "BP015", "{report:#}");
    report["error"].as_str().expect("error").to_owned()
}

const NONE: &str = "not_needed";
const COMPARE: &str = "needs_comparison";
const PROVE: &str = "needs_proof";

fn pair(a: &str, b: &str) -> (String, String) {
    (a.into(), b.into())
}

#[test]
fn an_unchanged_repository_needs_nothing() {
    let project = Project::new();
    let report = project.plan();
    assert_eq!(report["decision"], NONE, "{report:#}");
    assert_eq!(report["schemaVersion"], 1);
    assert_eq!(report["affectedPackages"], serde_json::json!([]));
    let key = package(&report, "a")["proofKey"]
        .as_str()
        .expect("key")
        .to_owned();
    write(project.root(), "a/src/lib.rs", "x");
    assert_eq!(package(&project.plan(), "a")["proofKey"], key);
    write(project.root(), "a/formal/Main.lean", "x");
    assert_ne!(package(&project.plan(), "a")["proofKey"], key);
}

#[test]
fn each_kind_of_file_gets_its_decision() {
    let project = Project::new();
    // Without letter case, as on macOS, `readme.md` is the file `README.md` that is there.
    let one_file = project.root().join("readme.md").exists();
    for (path, a, b) in [
        // Proof inputs of one package. `b` lists no inputs, so every other file may be one.
        ("a/formal/Specs/One.lean", PROVE, COMPARE),
        ("a/formal/Specs/New.lean", PROVE, COMPARE),
        ("a/formal/README.md", PROVE, NONE),
        ("a/formal/lean-toolchain", PROVE, COMPARE),
        ("a/formal/lake-manifest.json", PROVE, COMPARE),
        ("a/specs/01-one.feature.md", PROVE, COMPARE),
        ("a/specs/README.md", PROVE, NONE),
        ("b/formal/Specs/B.lean", NONE, PROVE),
        // Everything else a package is made of.
        ("a/specs/corpus/01-one.jsonl", COMPARE, COMPARE),
        ("a/src/lib.rs", COMPARE, COMPARE),
        ("a/tests/one_oracle.rs", COMPARE, COMPARE),
        ("a/notes.md", COMPARE, COMPARE),
        ("a/unknown", COMPARE, COMPARE),
        ("b/src/lib.rs", NONE, COMPARE),
        // Shared files.
        ("crates/shared/src/lib.rs", COMPARE, COMPARE),
        ("crates/shared/src/new.rs", COMPARE, COMPARE),
        ("crates/shared/formal/X.lean", PROVE, COMPARE),
        ("lib/x.rs", COMPARE, COMPARE),
        ("other/main.rs", NONE, COMPARE),
        ("docs/guide.md", NONE, COMPARE),
        // Build files above the package count although `a` does not list them.
        ("Cargo.lock", COMPARE, COMPARE),
        (".cargo/config.toml", COMPARE, COMPARE),
        ("rust-toolchain.toml", COMPARE, COMPARE),
        ("lean-toolchain", PROVE, PROVE),
        (".gitignore", COMPARE, COMPARE),
        // Prose, which the code of a package may read, whatever its language.
        ("a/CHANGELOG.md", COMPARE, NONE),
        ("README.md", NONE, NONE),
        ("a/README.md", COMPARE, NONE),
        ("docs/CHANGELOG.md", NONE, NONE),
        ("AGENTS.md", NONE, NONE),
        ("readme.md", NONE, if one_file { NONE } else { COMPARE }),
    ] {
        assert_eq!(project.with(path, "changed\n"), pair(a, b), "{path}");
    }
    assert_eq!(project.decisions(), pair(NONE, NONE));
}

#[test]
fn commits_staged_and_deleted_files_and_modes_count() {
    let project = Project::new();
    let root = project.root();
    write(root, "a/src/lib.rs", "changed\n");
    commit(root);
    assert_eq!(project.decisions().0, COMPARE);

    let project = Project::new();
    fs::remove_file(project.root().join("a/formal/Specs/Three.lean")).expect("delete");
    assert_eq!(project.decisions().0, PROVE);

    let project = Project::new();
    let path = project.root().join("a/src/lib.rs");
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).expect("chmod");
    assert_eq!(project.decisions().0, COMPARE);

    // An ignored file that is in the index all the same.
    let project = Project::new();
    write(project.root(), "a/target/gen.rs", "");
    assert_eq!(project.decisions(), pair(NONE, NONE));
    git(project.root(), &["add", "-f", "a/target/gen.rs"]);
    assert_eq!(project.decisions(), pair(COMPARE, COMPARE));
}

#[test]
fn a_removed_package_is_not_forgotten() {
    let project = Project::new();
    fs::remove_dir_all(project.root().join("a")).expect("remove");
    assert_eq!(project.decisions(), pair(PROVE, COMPARE));
}

#[test]
fn a_new_package_needs_a_proof() {
    let project = Project::new();
    write(project.root(), "c/formal/lakefile.toml", "");
    let report = project.plan();
    assert_eq!(package(&report, "c")["decision"], PROVE, "{report:#}");
    write(
        project.root(),
        "d/.bluffproof.toml",
        "max_parallel_suites = 1\n",
    );
    let report = project.plan();
    assert_eq!(package(&report, "d")["path"], "d", "{report:#}");
}

#[test]
fn index_flags_ignore_rules_and_grafts_do_not_hide_a_change() {
    let project = Project::new();
    let root = project.root();
    git(
        root,
        &["update-index", "--assume-unchanged", "a/src/lib.rs"],
    );
    git(
        root,
        &["update-index", "--skip-worktree", "a/formal/Specs/One.lean"],
    );
    write(root, "a/src/lib.rs", "changed\n");
    assert_eq!(project.decisions().0, COMPARE);
    write(root, "a/formal/Specs/One.lean", "changed\n");
    assert_eq!(git(root, &["status", "--porcelain"]), "");
    assert_eq!(project.decisions().0, PROVE);

    let project = Project::new();
    write(project.root(), ".git/info/exclude", "*\n");
    write(project.root(), "a/src/new.rs", "");
    assert_eq!(project.decisions(), pair(COMPARE, COMPARE));

    // An ignore file that hides itself and a new file.
    let project = Project::new();
    write(project.root(), "a/src/gen/.gitignore", "*\n");
    write(project.root(), "a/src/gen/new.rs", "");
    assert_eq!(git(project.root(), &["status", "--porcelain"]), "");
    assert_eq!(project.decisions(), pair(COMPARE, COMPARE));

    // A changed ignore file outside the package that hides a new file inside it.
    let project = Project::new();
    write(project.root(), ".gitignore", ".lake/\ntarget/\nnew.rs\n");
    write(project.root(), "a/src/new.rs", "");
    assert_eq!(project.decisions(), pair(COMPARE, COMPARE));

    // `verify` reads an ignored spec, so it counts.
    let project = Project::new();
    write(project.root(), "a/formal/target/X.lean", "");
    assert_eq!(project.decisions().0, PROVE);
    let project = Project::new();
    write(project.root(), "a/formal/.lake/build/X.olean", "");
    assert_eq!(project.decisions(), pair(NONE, NONE));

    // A graft that makes HEAD an ancestor of the base would leave nothing to compare.
    let project = Project::new();
    let root = project.root();
    write(root, "a/src/lib.rs", "changed\n");
    let head = commit(root);
    let base = git(root, &["rev-parse", "base"]);
    write(root, ".git/info/grafts", &format!("{base} {head}\n"));
    assert_eq!(project.decisions(), pair(COMPARE, COMPARE));
}

#[test]
fn links_in_the_proof_inputs_always_need_a_proof() {
    let project = Project::new();
    write(project.root(), "other/X.lean", "");
    symlink(
        "../../../other/X.lean",
        project.root().join("a/formal/Specs/X.lean"),
    )
    .expect("link");
    project.rebase();
    assert_eq!(project.decisions(), pair(PROVE, NONE));
    let report = project.plan();
    let reason = package(&report, "a")["reason"].as_str().unwrap().to_owned();
    assert!(reason.contains("X.lean is a link"), "{reason}");

    let project = Project::new();
    let formal = project.root().join("a/formal");
    fs::rename(&formal, project.root().join("moved")).expect("move");
    symlink("../moved", &formal).expect("link");
    project.rebase();
    assert_eq!(project.decisions().0, PROVE);
}

#[test]
fn settings_changes_need_a_comparison_and_openspec_changes_a_proof() {
    let project = Project::new();
    let suites = A_CONFIG.replace("\"test\"", "\"test\", \"--quiet\"");
    assert_eq!(project.with("a/.bluffproof.toml", &suites).0, COMPARE);
    let parallel = format!("max_parallel_suites = 1\n{A_CONFIG}");
    assert_eq!(project.with("a/.bluffproof.toml", &parallel).0, COMPARE);
    let openspec = format!("{A_CONFIG}\n[openspec]\ncapabilities = \"all\"\n");
    assert_eq!(project.with("a/.bluffproof.toml", &openspec).0, PROVE);

    write(project.root(), "a/.bluffproof.toml", &openspec);
    write(project.root(), "a/openspec/specs/one/spec.md", "# One\n");
    project.rebase();
    assert_eq!(
        project.with("a/openspec/changes/x/proposal.md", "").0,
        PROVE
    );
    write(
        project.root(),
        "a/openspec/specs/one/spec.md",
        "# Changed\n",
    );
    let report = project.plan();
    assert_eq!(package(&report, "a")["decision"], PROVE);
    assert_eq!(
        package(&report, "a")["specs"],
        serde_json::json!(["Specs.One", "Specs.Two"])
    );
}

#[test]
fn a_change_cannot_narrow_its_own_inputs() {
    let project = Project::new();
    let root = project.root();
    write(
        root,
        "a/.bluffproof.toml",
        &A_CONFIG.replace("crates/shared/**", "a/src/**"),
    );
    write(root, "crates/shared/src/lib.rs", "changed\n");
    let report = project.plan();
    let paths = package(&report, "a")["changes"].to_string();
    assert!(paths.contains("crates/shared/src/lib.rs"), "{report:#}");
    assert!(paths.contains("a/.bluffproof.toml"), "{report:#}");

    // A first list does not narrow either: without one, everything was an input.
    let project = Project::new();
    write(
        project.root(),
        "b/.bluffproof.toml",
        "inputs = [\"lib/**\"]\n",
    );
    write(project.root(), "other/main.rs", "changed\n");
    let report = project.plan();
    let paths = package(&report, "b")["changes"].to_string();
    assert!(paths.contains("other/main.rs"), "{report:#}");

    // An empty list is no list.
    let project = Project::new();
    write(project.root(), "b/.bluffproof.toml", "inputs = []\n");
    project.rebase();
    assert_eq!(project.with("other/main.rs", "changed\n").1, COMPARE);
}

#[test]
fn input_patterns_must_be_usable() {
    for (pattern, expected) in [
        ("nothing/**", "matches no file"),
        ("/etc/**", "relative to the top"),
        ("../x/**", "inside the repository"),
        ("[ab]/x", "may use only"),
    ] {
        let project = Project::new();
        write(
            project.root(),
            "a/.bluffproof.toml",
            &format!("inputs = [\"{pattern}\"]\n"),
        );
        let message = error(&project.command().output().expect("run bluffproof"));
        assert!(message.contains(expected), "{pattern}: {message}");
    }
}

#[test]
fn code_the_package_refers_to_counts_although_inputs_leaves_it_out() {
    let project = Project::new();
    let root = project.root();
    write(
        root,
        "Cargo.toml",
        "[workspace]\nmembers = [\"a\"]\n[workspace.dependencies]\nrenamed = { path = \"crates/deep\" }\n",
    );
    write(
        root,
        "a/Cargo.toml",
        "[package]\nname = \"a\"\n[target.'cfg(unix)'.dev-dependencies]\nrenamed = { workspace = true }\n",
    );
    write(
        root,
        "crates/deep/Cargo.toml",
        "[dependencies]\nleaf = { path = \"../leaf\" }\n",
    );
    write(root, "crates/deep/src/lib.rs", "");
    write(
        root,
        "crates/leaf/Cargo.toml",
        "[package]\nname = \"leaf\"\n",
    );
    write(root, "crates/leaf/src/lib.rs", "");
    write(root, "service/tests/shared.rs", "");
    write(root, "prompts/README.md", "");
    write(
        root,
        "a/tests/one_oracle.rs",
        "#[path = \"../../service/tests/shared.rs\"]\nmod shared;\nconst P: &str = include_str!(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/../prompts/README.md\"));\n",
    );
    project.rebase();
    let report = project.plan();
    let warning = package(&report, "a")["warnings"].to_string();
    for path in ["crates/deep", "crates/leaf", "service/tests/shared.rs"] {
        assert!(warning.contains(path), "{path}: {warning}");
    }
    assert_eq!(package(&report, "a")["decision"], NONE, "{report:#}");
    for path in [
        "crates/deep/src/lib.rs",
        "crates/leaf/src/new.rs",
        "service/tests/shared.rs",
        "prompts/README.md",
    ] {
        assert_eq!(project.with(path, "changed\n").0, COMPARE, "{path}");
    }
    assert_eq!(project.with("service/src/lib.rs", "").0, NONE);

    write(
        root,
        "a/.bluffproof.toml",
        "inputs = [\"crates/**\", \"service/tests/*.rs\", \"prompts/**\"]\n",
    );
    project.rebase();
    let report = project.plan();
    assert_eq!(package(&report, "a")["warnings"], serde_json::json!([]));
}

#[test]
fn submodules_are_compared_with_the_commit_the_base_names() {
    let library = init(&[]);
    write(library.path(), "x.rs", "");
    commit(library.path());
    let project = Project::new();
    let root = project.root();
    git(
        root,
        &[
            "submodule",
            "add",
            "-q",
            library.path().to_str().unwrap(),
            "lib/sub",
        ],
    );
    write(
        root,
        "a/.bluffproof.toml",
        &A_CONFIG.replace("lib/*.rs", "lib/**"),
    );
    project.rebase();
    assert_eq!(project.decisions(), pair(NONE, NONE));
    assert_eq!(
        project.with("lib/sub/x.rs", "changed\n"),
        pair(COMPARE, COMPARE)
    );
    assert_eq!(project.with("lib/sub/new.rs", ""), pair(COMPARE, COMPARE));
    write(&root.join("lib/sub"), "x.rs", "changed\n");
    commit(&root.join("lib/sub"));
    assert_eq!(project.decisions(), pair(COMPARE, COMPARE));
    fs::remove_dir_all(root.join("lib/sub")).expect("remove");
    fs::create_dir(root.join("lib/sub")).expect("an empty submodule");
    assert_eq!(project.decisions(), pair(COMPARE, COMPARE));
}

#[test]
fn a_repository_inside_the_repository_is_new_code() {
    let project = Project::new();
    let nested = project.root().join("a/vendor");
    fs::create_dir(&nested).expect("create");
    git(&nested, &["init", "-q"]);
    write(&nested, "x.rs", "");
    assert_eq!(project.decisions(), pair(COMPARE, COMPARE));
}

#[test]
fn specs_names_the_changed_specs_and_those_that_import_them() {
    let project = Project::new();
    for (path, specs) in [
        ("a/formal/Specs/One.lean", &["Specs.One", "Specs.Two"][..]),
        ("a/formal/Specs/Three.lean", &["Specs.Three"]),
        ("a/specs/01-one.feature.md", &["Specs.One", "Specs.Two"]),
        ("a/src/lib.rs", &["Specs.One", "Specs.Three", "Specs.Two"]),
        (
            "a/formal/Main.lean",
            &["Specs.One", "Specs.Three", "Specs.Two"],
        ),
    ] {
        let before = fs::read_to_string(project.root().join(path)).expect("read");
        write(project.root(), path, "changed\n");
        let report = project.plan();
        assert_eq!(
            package(&report, "a")["specs"],
            serde_json::json!(specs),
            "{path}"
        );
        write(project.root(), path, &before);
    }
}

#[test]
fn an_unreadable_lake_configuration_needs_a_proof() {
    let project = Project::new();
    write(
        project.root(),
        "a/formal/lakefile.toml",
        "[[require]]\nname = \"x\"\ngit = \"https://example.com\"\n",
    );
    project.rebase();
    assert_eq!(project.decisions(), pair(PROVE, NONE));
}

#[test]
fn whatever_cannot_be_decided_is_an_error_and_never_not_needed() {
    let project = Project::new();
    let run = |dir: &Path, args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_bluffproof"))
            .current_dir(dir)
            .arg("plan")
            .args(args)
            .output()
            .expect("run bluffproof")
    };
    let json_args = ["--format", "json"];
    error(&run(
        project.root(),
        &[&["--base", "missing"][..], &json_args].concat(),
    ));
    error(&run(project.root(), &json_args));
    error(&run(project.root(), &["--format", "json", "--base"]));
    error(&run(project.root(), &["--format", "json", "--bogus"]));
    let outside = tempfile::tempdir().expect("temp dir");
    error(&run(
        outside.path(),
        &[&["--base", "base"][..], &json_args].concat(),
    ));

    let empty = init(&[]);
    commit(empty.path());
    let message = error(&run(
        empty.path(),
        &[&["--base", "main"][..], &json_args].concat(),
    ));
    assert!(message.contains("no Bluffproof package"), "{message}");

    write(project.root(), "a/.bluffproof.toml", "bogus = 1\n");
    error(&project.command().output().expect("run bluffproof"));

    let human = run(project.root(), &["--base", "missing"]);
    assert_eq!(human.status.code(), Some(2));
    assert!(human.stdout.is_empty(), "{human:?}");
}

#[test]
fn no_lean_tool_or_suite_runs() {
    let project = Project::new();
    let bin = tempfile::tempdir().expect("temp dir");
    let marker = bin.path().join("ran");
    for tool in ["lake", "lean", "elan", "cargo"] {
        let path = bin.path().join(tool);
        fs::write(&path, format!("#!/bin/sh\ntouch '{}'\n", marker.display())).expect("tool");
        fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).expect("chmod");
    }
    let paths = std::env::var_os("PATH").unwrap_or_default();
    let paths = std::iter::once(bin.path().to_path_buf()).chain(std::env::split_paths(&paths));
    write(project.root(), "a/formal/Main.lean", "changed\n");
    let output = project
        .command()
        .env("PATH", std::env::join_paths(paths).expect("PATH"))
        .output()
        .expect("run bluffproof");
    assert_eq!(json(&output)["decision"], PROVE);
    assert!(!marker.exists());
}

#[test]
fn an_older_checkout_is_compared_with_the_base_itself() {
    // `old` was never verified. The base is a later commit that fixed the implementation.
    let project = Project::new();
    let root = project.root();
    write(root, "a/src/lib.rs", "pub fn buggy() {}\n");
    let old = commit(root);
    write(root, "a/src/lib.rs", "pub fn fixed() {}\n");
    project.rebase();
    git(root, &["checkout", "-q", &old]);
    let report = project.plan();
    assert_eq!(package(&report, "a")["decision"], COMPARE);
    assert_eq!(package(&report, "a")["changes"][0]["path"], "a/src/lib.rs");
    assert!(
        report["notes"].to_string().contains("later changes"),
        "{report:#}"
    );
}

#[test]
fn a_branch_needs_only_what_it_changed_since_the_commit_it_started_from() {
    let project = Project::new();
    let root = project.root();
    let start = git(root, &["rev-parse", "base"]);
    git(root, &["checkout", "-q", "-b", "topic"]);
    write(root, "a/src/lib.rs", "pub fn better() {}\n");
    commit(root);
    // The base branch moves on.
    git(root, &["checkout", "-q", "base"]);
    write(root, "b/formal/Specs/B.lean", "def b := 2\n");
    commit(root);
    git(root, &["checkout", "-q", "topic"]);
    git(root, &["branch", "-f", "base", &start]);
    assert_eq!(project.decisions(), pair(COMPARE, COMPARE));
}

#[test]
fn a_tampered_ancestor_moves_nothing() {
    let project = Project::new();
    let root = project.root();
    // As in a repository with real history: old, base, head.
    write(root, "a/src/lib.rs", "pub fn buggy() {}\n");
    let old = commit(root);
    write(root, "a/src/lib.rs", "pub fn fixed() {}\n");
    project.rebase();
    let base = git(root, &["rev-parse", "base"]);
    git(root, &["checkout", "-q", &old]);
    let evil = {
        let tree = git(root, &["rev-parse", &format!("{old}^{{tree}}")]);
        git(root, &["commit-tree", "-p", &old, "-m", "evil", &tree])
    };
    forge(root, &base, &evil);
    let output = project.command().output().expect("run bluffproof");
    let message = error(&output);
    assert!(message.contains("does not match its name"), "{message}");
}

#[test]
fn tampered_trees_and_files_of_the_base_are_never_believed() {
    for (what, code) in [("^{tree}", 2), (":a/src", 2), (":a/.bluffproof.toml", 0)] {
        let project = Project::new();
        let root = project.root();
        write(root, "a/src/lib.rs", "changed\n");
        write(root, "a/.bluffproof.toml", &format!("{A_CONFIG}\n"));
        let head = commit(root);
        let oid = |commit: &str| git(root, &["rev-parse", &format!("{commit}{what}")]);
        forge(root, &oid("base"), &oid(&head));
        let output = project.command().output().expect("run bluffproof");
        assert_eq!(output.status.code(), Some(code), "{what}: {output:?}");
        let report = json(&output);
        assert_eq!(report["proofNeeded"], true, "{what}: {report:#}");
        let reason = report["reason"].as_str().unwrap();
        assert!(
            reason.contains("does not match its name"),
            "{what}: {reason}"
        );
    }
}

#[test]
fn replaced_and_shallow_commits_do_not_change_the_base() {
    let project = Project::new();
    let root = project.root();
    write(root, "a/src/lib.rs", "changed\n");
    let head = commit(root);
    git(root, &["replace", "base", &head]);
    assert_eq!(project.decisions(), pair(COMPARE, COMPARE));

    let project = Project::new();
    let clone = tempfile::tempdir().expect("temp dir");
    let url = format!("file://{}", project.root().display());
    git(clone.path(), &["clone", "-q", "--depth=1", &url, "."]);
    write(clone.path(), "a/src/lib.rs", "changed\n");
    commit(clone.path());
    let base = git(project.root(), &["rev-parse", "base"]);
    let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(clone.path())
        .args(["plan", "--format", "json", "--base", &base])
        .output()
        .expect("run bluffproof");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert_eq!(json(&output)["decision"], COMPARE);
}

#[test]
fn an_unrelated_base_is_compared_like_any_other() {
    let project = Project::new();
    git(project.root(), &["checkout", "-q", "--orphan", "island"]);
    // Prose, so that this is another commit and nothing needs a check.
    write(project.root(), "README.md", "# Island\n");
    commit(project.root());
    assert_eq!(project.decisions(), pair(NONE, NONE));
    write(project.root(), "a/src/lib.rs", "changed\n");
    assert_eq!(project.decisions().0, COMPARE);
}

#[test]
fn proofs_without_a_key_need_a_proof() {
    let project = Project::new();
    write(project.root(), "lib/One.lean", "def one := 1\n");
    symlink("../../lib", project.root().join("a/formal/Linked")).expect("link");
    project.rebase();
    let report = project.plan();
    assert_eq!(package(&report, "a")["proofKey"], Value::Null);
    assert_eq!(package(&report, "a")["decision"], PROVE);

    // A source that reads a file is refused a key, and the base has the same source.
    let project = Project::new();
    write(
        project.root(),
        "a/formal/Specs/One.lean",
        "def one := include_str \"../../../other/main.rs\"\n",
    );
    project.rebase();
    let report = project.plan();
    assert_eq!(package(&report, "a")["proofKey"], Value::Null);
    assert_eq!(package(&report, "a")["decision"], PROVE);
}

#[test]
fn a_readme_that_links_to_another_one_counts_as_that_one() {
    let project = Project::new();
    let link = project.root().join("a/README.md");
    fs::remove_file(&link).expect("remove");
    symlink("../README.md", &link).expect("link");
    project.rebase();
    assert_eq!(project.decisions(), pair(NONE, NONE));
    assert_eq!(project.with("README.md", "changed\n"), pair(COMPARE, NONE));
}

/// `verify` refuses the file, and Git often ignores the directory it is in.
#[test]
fn replaced_lake_packages_need_a_proof() {
    let project = Project::new();
    let path = "a/formal/.lake/package-overrides.json";
    write(project.root(), path, "{}\n");
    let report = project.plan();
    assert_eq!(package(&report, "a")["decision"], PROVE, "{report:#}");
    let reason = package(&report, "a")["reason"].as_str().unwrap_or_default();
    assert!(reason.contains("package-overrides.json"), "{reason}");
}

#[test]
fn a_lake_package_next_to_the_saved_inputs_is_a_proof_input() {
    let project = Project::new();
    write(
        project.root(),
        "a/specs/corpus/helper/Helper.lean",
        "def h := 1\n",
    );
    write(project.root(), "a/specs/corpus/notes.txt", "");
    project.rebase();
    for (path, expected) in [
        ("a/specs/corpus/helper/Helper.lean", PROVE),
        ("a/specs/corpus/helper/x.jsonl", PROVE),
        ("a/specs/corpus/Helper.lean", PROVE),
        ("a/specs/corpus/01-one.jsonl", COMPARE),
    ] {
        assert_eq!(project.with(path, "changed\n").0, expected, "{path}");
    }
    write(
        project.root(),
        "a/formal/lakefile.toml",
        "name = \"formal\"\n[[require]]\nname = \"h\"\npath = \"../specs/corpus/helper\"\n",
    );
    project.rebase();
    let report = project.plan();
    let package = package(&report, "a");
    assert_eq!(package["decision"], PROVE);
    assert!(
        package["reason"].as_str().unwrap().contains("specs/"),
        "{package:#}"
    );
}

#[test]
fn links_in_the_implementation_are_followed_or_need_a_proof() {
    let project = Project::new();
    let root = project.root();
    symlink("../../other/main.rs", root.join("a/src/linked.rs")).expect("link");
    project.rebase();
    assert_eq!(project.decisions(), pair(NONE, NONE));
    assert_eq!(project.with("other/main.rs", "changed\n").0, COMPARE);

    symlink("nowhere", root.join("a/src/dangling.rs")).expect("link");
    project.rebase();
    assert_eq!(project.decisions(), pair(NONE, NONE));

    let outside = tempfile::tempdir().expect("temp dir");
    symlink(outside.path(), root.join("a/src/outside")).expect("link");
    project.rebase();
    assert_eq!(project.decisions(), pair(PROVE, NONE));
}

#[test]
fn a_moved_package_and_a_new_or_removed_config_are_seen() {
    let project = Project::new();
    fs::rename(project.root().join("a"), project.root().join("moved")).expect("move");
    let report = project.plan();
    assert_eq!(package(&report, "moved")["decision"], PROVE);
    assert_eq!(package(&report, "a")["decision"], PROVE);

    let project = Project::new();
    fs::remove_file(project.root().join("a/.bluffproof.toml")).expect("remove");
    assert_ne!(project.decisions().0, NONE);
    let project = Project::new();
    write(
        project.root(),
        "b/.bluffproof.toml",
        "inputs = [\"lib/**\"]\n",
    );
    assert_ne!(project.decisions().1, NONE);
}

#[test]
fn a_repository_planted_in_a_tracked_directory_hides_nothing() {
    let project = Project::new();
    let source = project.root().join("a/src");
    git(&source, &["init", "-q"]);
    write(&source, "new.rs", "");
    assert_eq!(project.decisions().0, COMPARE);
    write(&source, ".git/info/exclude", "*\n");
    assert_eq!(project.decisions().0, COMPARE);
}

#[test]
fn a_linked_worktree_is_compared_with_the_base() {
    let project = Project::new();
    let other = tempfile::tempdir().expect("temp dir");
    let tree = other.path().join("tree");
    git(
        project.root(),
        &["worktree", "add", "-q", "--detach", tree.to_str().unwrap()],
    );
    write(&tree, "a/src/lib.rs", "changed\n");
    let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(&tree)
        .args(["plan", "--format", "json", "--base", "base"])
        .output()
        .expect("run bluffproof");
    assert_eq!(json(&output)["decision"], COMPARE, "{output:?}");
}
