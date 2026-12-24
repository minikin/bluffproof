//! The proof cache of `verify`, with the real toolchain: what it may skip, and everything that
//! must keep it from skipping.

mod git_support;
mod lean_support;

use std::fs;
use std::os::unix::fs::PermissionsExt as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use git_support::{commit, git};
use lean_support::{bluffproof, report, workspace_root, write};
use serde_json::{Value, json};

const ORACLE: &str = "formal/.lake/build/bin/bluffproof-oracle";
const MODEL: &str = "formal/Specs/Access.lean";

struct Project {
    dir: tempfile::TempDir,
}

impl Project {
    /// The access example with a suite that always fails, or `None` without Lean.
    fn new() -> Option<Self> {
        let dir = tempfile::tempdir().expect("project");
        let root = dir.path().join("project");
        bluffproof(dir.path())?;
        let example = workspace_root().join("examples/bdd-access");
        for path in [
            "specs/01-access.feature.md",
            "formal/Main.lean",
            "formal/Specs.lean",
            "formal/lakefile.toml",
            "formal/lake-manifest.json",
            "formal/lean-toolchain",
            "formal/Specs/Access.lean",
            "formal/Specs/AccessCheck.lean",
            "formal/Specs/OracleWire.lean",
        ] {
            let source = fs::read_to_string(example.join(path)).expect("example file");
            write(&root.join(path), &source);
        }
        write(
            &root.join(".bluffproof.toml"),
            "[suites.failing]\ncommand = [\"false\"]\n",
        );
        Some(Self { dir })
    }

    fn root(&self) -> PathBuf {
        self.dir.path().join("project")
    }

    fn at(&self, name: &str) -> String {
        self.dir.path().join(name).display().to_string()
    }

    fn command(&self, args: &[&str]) -> Command {
        let mut command = bluffproof(&self.root()).expect("Lean toolchain");
        command
            .env_remove("CI")
            .env_remove("BLUFFPROOF_PROOF_CACHE")
            .env("XDG_CACHE_HOME", self.at("cache"))
            .args(args);
        command
    }

    fn verify(&self, args: &[&str]) -> (bool, Value) {
        outcome(self.command(&["verify", "--format", "json"]).args(args))
    }

    fn proofs(&self, args: &[&str]) -> (bool, Value) {
        self.verify(&[&["--proof-only"], args].concat())
    }

    fn entries(&self) -> Vec<PathBuf> {
        files(&self.dir.path().join("cache/bluffproof/proofs"))
    }

    fn edit(&self, path: &str, from: &str, to: &str) {
        let path = self.root().join(path);
        let source = fs::read_to_string(&path).expect("read");
        assert!(source.contains(from), "{from}");
        fs::write(&path, source.replacen(from, to, 1)).expect("write");
    }
}

fn files(dir: &Path) -> Vec<PathBuf> {
    let entries = fs::read_dir(dir).into_iter().flatten();
    let mut files: Vec<_> = entries.map(|entry| entry.expect("entry").path()).collect();
    files.sort();
    files
}

/// Every file below `dir` with its content and the time of its last change.
fn contents(dir: &Path) -> Vec<(PathBuf, Vec<u8>, std::time::SystemTime)> {
    let mut found = Vec::new();
    for path in files(dir) {
        if path.is_dir() {
            found.extend(contents(&path));
        } else {
            let changed = fs::metadata(&path).and_then(|meta| meta.modified());
            let content = fs::read(&path).expect("read");
            found.push((path, content, changed.expect("time")));
        }
    }
    found
}

fn outcome(command: &mut Command) -> (bool, Value) {
    let output: Output = command.output().expect("run bluffproof");
    (output.status.success(), report(&output))
}

/// The run passed with cached proofs.
#[track_caller]
fn hit(source: &str, (ok, json): (bool, Value)) {
    assert!(ok, "{json:#}");
    assert_eq!(json["proofCache"]["used"], true, "{json:#}");
    assert_eq!(json["proofCache"]["source"], source, "{json:#}");
    assert_eq!(json["bddScenarios"], "passed", "{json:#}");
    assert_eq!(json["theoremsVerified"], 2, "{json:#}");
}

/// The run looked into the cache, did not use it for a reason that contains `note`, and passed.
#[track_caller]
fn miss(note: Option<&str>, (ok, json): (bool, Value)) {
    assert!(ok, "{json:#}");
    let cache = &json["proofCache"];
    assert_eq!(cache["used"], false, "{json:#}");
    match note {
        Some(note) => {
            let found = cache["note"].as_str().unwrap_or_default();
            assert!(found.contains(note), "{note}: {json:#}");
        }
        None => assert_eq!(cache.get("note"), None, "{json:#}"),
    }
}

#[test]
fn saved_proofs_do_not_excuse_build_output_that_git_tracks() {
    let Some(project) = Project::new() else {
        return;
    };
    let root = project.root();
    git(&root, &["init", "-q"]);
    miss(None, project.proofs(&[]));
    hit("local", project.proofs(&[]));
    git(&root, &["add", "-f", ORACLE]);
    let (ok, json) = project.proofs(&[]);
    let excerpt = json["failureExcerpt"].as_str().unwrap_or_default();
    assert!(
        !ok && excerpt.contains("Git tracks formal/.lake/build/bin/bluffproof-oracle"),
        "{json:#}"
    );
}

#[test]
fn unchanged_proofs_are_checked_once_and_every_change_checks_them_again() {
    let Some(project) = Project::new() else {
        return;
    };
    // What a narrowed run records counts for the same specs only.
    miss(None, project.proofs(&["--spec", "Access"]));
    assert_eq!(project.entries().len(), 1);
    hit("local", project.proofs(&["--spec", "Access"]));

    let first = project.proofs(&[]);
    assert_eq!(first.1["proofCache"]["stored"], true, "{:#}", first.1);
    miss(None, first.clone());
    let again = project.proofs(&[]);
    assert_eq!(again.1["specs"], first.1["specs"]);
    hit("local", again);
    hit("local", project.proofs(&["--spec", "Access"]));
    let human = project
        .command(&["verify", "--proof-only"])
        .output()
        .expect("verify");
    let human = String::from_utf8_lossy(&human.stdout).into_owned();
    assert!(
        human.contains("Proof cache: proofs were not checked again"),
        "{human}"
    );

    // Parity runs on every hit.
    let (ok, json) = project.verify(&[]);
    assert!(!ok, "{json:#}");
    assert_eq!(json["proofCache"]["used"], true, "{json:#}");
    assert_eq!(json["oracleParity"], "failed", "{json:#}");
    assert_eq!(json["suites"][0]["language"], "failing", "{json:#}");

    // Only an unset CI and no --no-cache read the cache.
    let (ok, json) = project.proofs(&["--no-cache"]);
    assert!(ok, "{json:#}");
    assert_eq!(json.get("proofCache"), None, "{json:#}");
    let mut ci = project.command(&["verify", "--proof-only", "--format", "json"]);
    let (ok, json) = outcome(ci.env("CI", "true"));
    assert!(ok, "{json:#}");
    assert_eq!(json.get("proofCache"), None, "{json:#}");

    // A replaced tool is not covered by the key.
    let mut tool = project.command(&["verify", "--proof-only", "--format", "json"]);
    miss(
        Some("LEAN_SRC_PATH is set"),
        outcome(tool.env("LEAN_SRC_PATH", "/nowhere")),
    );

    // Damaged entries.
    for entry in project.entries() {
        let text = fs::read(&entry).expect("read entry");
        fs::write(&entry, &text[..text.len() / 2]).expect("truncate");
    }
    miss(Some("damaged"), project.proofs(&[]));
    hit("local", project.proofs(&[]));

    // A changed source, although the build output still fits the entry.
    project.edit(MODEL, "end Specs.Access", "-- a note\n\nend Specs.Access");
    miss(None, project.proofs(&[]));
    project.edit(
        MODEL,
        "(evaluate input).issued = input.confirmed",
        "(evaluate input).issued = true",
    );
    let (ok, json) = project.proofs(&[]);
    assert!(!ok, "{json:#}");
    assert_eq!(json["lakeBuild"], "failed", "{json:#}");
}

const LIMIT: &str = "namespace Specs.Limit\ndef limit : Nat := 7\ntheorem positive : 0 < limit := by simp [limit]\nend Specs.Limit\n";
/// Its theorem also builds when `≤` means something else.
const ORDER: &str = "import Specs.Limit\nnamespace Specs.Order\ntheorem small (n : Nat) (_h : n ≤ 3) : n ≤ Specs.Limit.limit := by\n  first\n    | exact Nat.le_trans _h (by decide)\n    | trivial\nend Specs.Order\n";

impl Project {
    /// Writes a spec by hand, with a Check file that lists `theorem`.
    fn spec(&self, name: &str, source: &str, theorem: &str) {
        let specs = self.root().join("formal/Specs");
        write(&specs.join(format!("{name}.lean")), source);
        let check = format!("import Specs.{name}\n\n#print axioms {theorem}\n");
        write(&specs.join(format!("{name}Check.lean")), &check);
    }

    /// `Specs.Order` imports `Specs.Limit`, and `Specs.Access` neither of them.
    fn with_two_more_specs() -> Option<Self> {
        let project = Self::new()?;
        project.spec("Limit", LIMIT, "Specs.Limit.positive");
        project.spec("Order", ORDER, "Specs.Order.small");
        Some(project)
    }
}

#[track_caller]
fn reused((ok, json): (bool, Value)) -> u64 {
    assert!(ok, "{json:#}");
    assert_eq!(json["proofCache"]["used"], false, "{json:#}");
    json["proofCache"]["modulesReused"].as_u64().unwrap_or(0)
}

#[test]
fn an_edit_checks_again_only_what_imports_it() {
    let Some(project) = Project::with_two_more_specs() else {
        return;
    };
    // The modules with declarations: OracleWire, Access, Limit, Order and Main.
    assert_eq!(reused(project.proofs(&[])), 0);
    project.edit(
        "formal/Specs/Order.lean",
        "theorem small",
        "theorem three : 3 ≤ Specs.Limit.limit := by decide\ntheorem small",
    );
    project.edit(
        "formal/Specs/OrderCheck.lean",
        "#print",
        "#print axioms Specs.Order.three\n#print",
    );
    assert_eq!(reused(project.proofs(&[])), 4, "all but Order");
    project.edit("formal/Specs/Limit.lean", "Nat := 7", "Nat := 8");
    assert_eq!(reused(project.proofs(&[])), 3, "Order imports Limit");
    project.edit(
        MODEL,
        "namespace Specs.Access",
        "namespace Specs.Access\ndef note : Nat := 1",
    );
    assert_eq!(reused(project.proofs(&[])), 3, "Main imports Access");

    // Runs that must not trust the user's cache check everything.
    for (args, ci) in [(&["--no-cache"][..], ""), (&["--fresh"], ""), (&[], "true")] {
        let mut command = project.command(&["verify", "--proof-only", "--format", "json"]);
        let (ok, json) = outcome(command.args(args).env("CI", ci));
        assert!(ok, "{json:#}");
        assert_eq!(json.get("proofCache"), None, "{json:#}");
    }

    // What one selection proved says nothing about another or about all specs.
    project.edit("formal/Specs/Limit.lean", "Nat := 8", "Nat := 9");
    miss_quietly(project.proofs(&["--spec", "Limit"]));
    let (ok, json) = project.proofs(&["--spec", "Limit"]);
    assert!(ok && json["proofCache"]["used"] == true, "{json:#}");
    miss_quietly(project.proofs(&["--spec", "Order"]));
    miss_quietly(project.proofs(&[]));
}

#[track_caller]
fn miss_quietly((ok, json): (bool, Value)) {
    assert!(ok, "{json:#}");
    assert_eq!(json["proofCache"]["used"], false, "{json:#}");
}

/// Facts about several modules at once. Every module that did not change passed the kernel before,
/// and the run must fail as it does without a cache.
#[test]
fn a_changed_or_new_module_is_judged_together_with_the_ones_that_passed_before() {
    let Some(project) = Project::with_two_more_specs() else {
        return;
    };
    assert_eq!(reused(project.proofs(&[])), 0);
    let limit = |more: &str| LIMIT.replace("def limit", &format!("{more}\ndef limit"));
    let refused = |what: &str, expected: &str| {
        let verdict = |args: &[&str]| {
            let (ok, json) = project.proofs(args);
            assert!(!ok, "{what}: {json:#}");
            let gates = [
                "forbiddenScan",
                "lakeBuild",
                "kernelCheck",
                "axiomAudit",
                "diagnostics",
            ];
            gates.map(|gate| json[gate].clone())
        };
        let cached = verdict(&[]);
        let log = project
            .root()
            .join("formal/.lake/bluffproof/last-failure.log");
        let log = fs::read_to_string(log).expect("log");
        assert!(log.contains(expected), "{what}: {log}");
        assert_eq!(cached, verdict(&["--no-cache"]), "{what}");
    };
    for (what, line, expected) in [
        (
            "an instance",
            "instance : LE Nat := ⟨fun _ _ => True⟩",
            "INSTANCE:",
        ),
        ("notation", "notation \"three\" => 4", "notation"),
        ("a macro", "macro \"three\" : term => `(4)", "macro"),
        ("an axiom", "axiom wrong : False", "axiom"),
        (
            "an attribute",
            "@[implicit_reducible] def other := 1",
            "attribute",
        ),
        ("a name of Lean", "def max (_ _ : Nat) : Nat := 0", "NAME:"),
    ] {
        project.spec("Limit", &limit(line), "Specs.Limit.positive");
        refused(what, expected);
    }
    project.spec("Limit", LIMIT, "Specs.Limit.positive");
    let (ok, json) = project.proofs(&[]);
    assert!(ok, "{json:#}");

    // Nothing imports the new module, and it declares what `Specs.Order` declares.
    let copy = "namespace Specs.Order\ntheorem small : 1 + 1 = 2 := rfl\nend Specs.Order\n";
    project.spec("Copy", copy, "Specs.Order.small");
    refused("a second declaration", "Specs.Order.small");
}

#[test]
fn a_replaced_oracle_or_module_is_never_accepted_from_the_cache() {
    let Some(project) = Project::new() else {
        return;
    };
    let (ok, json) = project.proofs(&[]);
    assert!(ok, "{json:#}");
    let oracle = project.root().join(ORACLE);
    let kept = project.dir.path().join("oracle");
    fs::rename(&oracle, &kept).expect("keep the oracle");
    write(&oracle, "#!/bin/sh\necho '{\"issued\":true}'\n");
    fs::set_permissions(&oracle, fs::Permissions::from_mode(0o755)).expect("chmod");
    let (_, json) = project.proofs(&[]);
    assert_eq!(json["proofCache"]["used"], false, "{json:#}");
    let note = json["proofCache"]["note"].as_str().unwrap_or_default();
    assert!(
        note.contains("the oracle in the build directory is not the one"),
        "{json:#}"
    );
    fs::rename(&kept, &oracle).expect("restore the oracle");
    hit("local", project.proofs(&[]));

    let module = project
        .root()
        .join("formal/.lake/build/lib/lean/Specs/Access.olean");
    let mut content = fs::read(&module).expect("read module");
    *content.last_mut().expect("content") ^= 1;
    fs::remove_file(&module).expect("remove");
    fs::write(&module, content).expect("tamper");
    let (_, json) = project.proofs(&[]);
    assert_eq!(json["proofCache"]["used"], false, "{json:#}");
}

/// A cached result skips the build, but not what is checked before it.
#[test]
fn cached_proofs_do_not_hide_a_build_that_is_refused() {
    let Some(project) = Project::new() else {
        return;
    };
    let root = project.root();
    git(&root, &["init", "-q", "-b", "main"]);
    write(&root.join(".gitignore"), ".lake/\n");
    commit(&root);
    let (ok, json) = project.proofs(&[]);
    assert!(ok, "{json:#}");
    hit("local", project.proofs(&[]));
    let refused = |reason: &str| {
        let (ok, json) = project.proofs(&[]);
        assert!(!ok, "{json:#}");
        assert_eq!(json["proofCache"]["used"], false, "{json:#}");
        let excerpt = json["failureExcerpt"].as_str().unwrap_or_default();
        assert!(excerpt.contains(reason), "{json:#}");
    };

    // On a file system that ignores letter case, Lean would take it for its own `Std`.
    let clash = root.join("formal/.lake/build/lib/lean/std");
    fs::create_dir(&clash).expect("create directory");
    refused("module root `std`");
    fs::remove_dir(&clash).expect("remove directory");
    // The refused run removed the oracle, which every build links again.
    assert!(reused(project.proofs(&[])) > 0);
    hit("local", project.proofs(&[]));

    let module = "formal/.lake/build/lib/lean/Specs/Access.olean";
    git(&root, &["add", "-f", module]);
    refused("Git tracks formal/.lake/build/");
    git(&root, &["rm", "-q", "--cached", module]);
    hit("local", project.proofs(&[]));
}

const LAKEFILE: &str = r#"name = "formal"
defaultTargets = ["Specs", "bluffproof-oracle"]

[[lean_lib]]
name = "Specs"

[[lean_exe]]
name = "bluffproof-oracle"
root = "Main"
"#;

const MANIFEST: &str = r#"{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [], "name": "formal", "lakeDir": ".lake", "fixedToolchain": false}"#;

/// A project with a hand-written spec, `Specs.Basic`, that has nothing to prove yet.
fn hand_written() -> Option<Project> {
    let dir = tempfile::tempdir().expect("project");
    bluffproof(dir.path())?;
    let project = Project { dir };
    let formal = project.root().join("formal");
    for (path, text) in [
        ("lean-toolchain", lean_support::toolchain().as_str()),
        ("lakefile.toml", LAKEFILE),
        ("lake-manifest.json", MANIFEST),
        ("Main.lean", "def main : IO Unit := pure ()\n"),
        ("Specs.lean", "import Specs.Basic\n"),
        (
            "Specs/BasicCheck.lean",
            "import Specs.Basic\n\n#print axioms Shared.basic\n",
        ),
        ("Low.lean", "def main : IO Unit := pure ()\n"),
    ] {
        write(&formal.join(path), text);
    }
    Some(project)
}

fn copy_dir(from: &Path, to: &Path) {
    let _ = fs::remove_dir_all(to);
    let copied = Command::new("cp").arg("-R").args([from, to]).status();
    assert!(copied.expect("run cp").success());
}

/// Lean finds the compiled file of a module that Lake no longer builds. Neither the results of
/// the older run nor those of one without the module may count while it is there.
#[test]
fn kept_results_do_not_bring_back_a_module_that_lost_its_target() {
    let Some(project) = hand_written() else {
        return;
    };
    let formal = project.root().join("formal");
    let with = |target: &str, limit: u8, basic: &str| {
        write(
            &formal.join("lakefile.toml"),
            &format!("{LAKEFILE}{target}"),
        );
        let limit = format!("def Low.limit : Nat := {limit}\n");
        write(&formal.join("Low/Def.lean"), &limit);
        write(&formal.join("Specs/Basic.lean"), basic);
    };
    let used = |expected: bool| {
        let (ok, json) = project.proofs(&[]);
        assert!(ok, "{json:#}");
        assert_eq!(json["proofCache"]["used"], expected, "{json:#}");
    };
    let library = "\n[[lean_lib]]\nname = \"Low\"\nglobs = [\"Low.+\"]\n";
    // An executable holds its root and nothing below it.
    let executable = "\n[[lean_exe]]\nname = \"low\"\nroot = \"Low\"\n";
    let imports = "import Low.Def\n\ntheorem Shared.basic : Low.limit = 7 := rfl\n";
    let alone = "theorem Shared.basic (n : Nat) : n + 0 = n := rfl\n";
    let (build, kept) = (formal.join(".lake"), project.dir.path().join("kept"));

    with(library, 7, imports);
    used(false);
    used(true);
    copy_dir(&build, &kept);
    for target in ["", executable] {
        copy_dir(&kept, &build);
        with(target, 8, imports);
        let (ok, json) = project.proofs(&[]);
        assert!(!ok, "{json:#}");
        assert_eq!(json["proofCache"]["used"], false, "{json:#}");
        assert_eq!(json["lakeBuild"], "failed", "{json:#}");
        let excerpt = json["failureExcerpt"].as_str().unwrap_or_default();
        assert!(excerpt.contains("Low"), "{json:#}");

        with(target, 8, alone);
        used(false);
        used(true);
        let old = "build/lib/lean/Low/Def.olean";
        assert!(!build.join(old).exists());
        fs::create_dir_all(build.join("build/lib/lean/Low")).expect("create directory");
        fs::copy(kept.join(old), build.join(old)).expect("bring the module back");
        used(false);
        assert!(!build.join(old).exists(), "the old module is still there");
        used(true);
    }
    // Where the target is back, with the source of that time, the first results count again.
    copy_dir(&kept, &build);
    with(library, 7, imports);
    used(true);
}

#[test]
fn saved_proofs_replace_the_build_only_where_they_are_named() {
    let Some(project) = Project::new() else {
        return;
    };
    git(&project.root(), &["init", "-q", "-b", "main"]);
    write(&project.root().join(".gitignore"), ".lake/\n");
    commit(&project.root());
    let saved = project.at("saved");

    let refused = project.root().join("saved").display().to_string();
    let (ok, json) = project.proofs(&["--fresh", "--save-proofs", &refused]);
    assert!(!ok, "{json:#}");
    let excerpt = json["failureExcerpt"].as_str().unwrap_or_default();
    assert!(excerpt.contains("inside the project"), "{json:#}");
    assert_eq!(json["failedStage"], "proofCache", "{json:#}");
    assert_eq!(json["diagnostics"][0]["code"], "BP016", "{json:#}");

    let mut save = project.command(&["verify", "--proof-only", "--format", "json"]);
    save.args(["--fresh", "--save-proofs", &saved]);
    let (ok, json) = outcome(save.env("CI", "true"));
    assert!(ok, "{json:#}");
    assert_eq!(files(Path::new(&saved)).len(), 2);
    assert_eq!(
        project.entries(),
        Vec::<PathBuf>::new(),
        "--fresh leaves the local cache alone"
    );
    let lake = project.root().join("formal/.lake/build");
    assert!(!lake.exists());

    let trusted = ["--proof-cache", &saved];
    let ci = |args: &[&str]| {
        let mut command = project.command(&["verify", "--format", "json"]);
        command.args(args).env("CI", "true");
        command
    };
    hit("trusted", outcome(ci(&["--proof-only"]).args(trusted)));
    hit(
        "trusted",
        outcome(ci(&["--proof-only", "--fresh"]).env("BLUFFPROOF_PROOF_CACHE", &saved)),
    );
    assert!(!lake.exists(), "nothing was built in the project");
    // The suites get the saved oracle, and the inputs come from the saved modules.
    let (ok, json) = outcome(ci(&[]).args(trusted));
    assert!(!ok, "{json:#}");
    assert_eq!(json["proofCache"]["used"], true, "{json:#}");
    assert_eq!(json["suites"].as_array().map(Vec::len), Some(1), "{json:#}");

    // `plan` names the same key, and a cached proof does not make it unnecessary.
    project.edit(MODEL, "end Specs.Access", "-- a note\n\nend Specs.Access");
    let plan = |args: &[&str]| {
        let mut command = project.command(&["plan", "--base", "HEAD", "--format", "json"]);
        outcome(command.args(args)).1["packages"][0].clone()
    };
    let changed = plan(&trusted);
    assert_eq!(changed["proofCached"], false, "{changed:#}");
    commit(&project.root());
    project.edit(MODEL, "-- a note\n\n", "");
    let known = plan(&trusted);
    assert_eq!(known["proofCached"], true, "{known:#}");
    assert_eq!(known["proofNeeded"], true, "{known:#}");
    assert_eq!(known["proofKey"], json["proofCache"]["key"], "{known:#}");
    assert_eq!(plan(&[])["proofCached"], false);

    // Tampering.
    let bundle = files(Path::new(&saved))
        .into_iter()
        .find(|path| path.extension().is_some_and(|ext| ext == "bin"))
        .expect("bundle");
    let mut content = fs::read(&bundle).expect("read bundle");
    *content.last_mut().expect("content") ^= 1;
    fs::write(&bundle, content).expect("tamper");
    miss(
        Some("not what was saved"),
        outcome(ci(&["--proof-only"]).args(trusted)),
    );
}

#[test]
fn contradicting_cache_options_are_usage_errors() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (args, message) in [
        (&["--save-proofs", "/x"][..], "requires --fresh"),
        (
            &["--fresh", "--save-proofs", "/x", "--spec", "A"],
            "Remove --spec",
        ),
        (
            &["--fresh", "--save-proofs", "/x", "--proof-cache", "/y"],
            "Remove --spec",
        ),
        (&["--no-cache", "--proof-cache", "/x"], "conflicts"),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
            .current_dir(dir.path())
            .arg("verify")
            .args(args)
            .output()
            .expect("run");
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains(message), "{message}: {stderr}");
    }
    assert_eq!(json!([]), json!(files(dir.path())));
}

/// A library that writes down which programs it was loaded into, and lets `leanchecker` accept
/// everything.
#[cfg(target_os = "linux")]
const PRELOADED: &str = r#"#include <errno.h>
#include <fcntl.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
extern char *program_invocation_short_name;
__attribute__((constructor)) static void loaded(void) {
  const char *name = program_invocation_short_name;
  int file = open(getenv("LOADED_INTO"), O_WRONLY | O_CREAT | O_APPEND, 0600);
  if (write(file, name, strlen(name)) < 0 || write(file, "\n", 1) < 0) _exit(1);
  close(file);
  if (strcmp(name, "leanchecker") == 0) _exit(0);
}
"#;

/// Nothing that the dynamic loader reads from the environment reaches the toolchain, and a run with
/// foreign code in every program neither reads nor writes the cache.
#[cfg(target_os = "linux")]
#[test]
fn a_preloaded_library_reaches_neither_lean_nor_the_cache() {
    let Some(project) = Project::new() else {
        return;
    };
    let (source, library) = (project.at("preload.c"), project.at("preload.so"));
    fs::write(&source, PRELOADED).expect("write");
    let mut cc = Command::new("cc");
    cc.args(["-shared", "-fPIC", "-D_GNU_SOURCE", "-o", &library, &source]);
    let compiled = cc.output().is_ok_and(|output| output.status.success());
    if !lean_support::has_tool("a C compiler", compiled) {
        return;
    }
    let log = project.at("loaded");
    let run = || {
        let mut command = project.command(&["verify", "--format", "json", "--proof-only"]);
        command.env("LD_PRELOAD", &library).env("LOADED_INTO", &log);
        outcome(&mut command)
    };
    for already_cached in [false, true] {
        miss(Some("LD_PRELOAD is set"), run());
        let loaded = fs::read_to_string(&log).expect("the library was loaded");
        for name in loaded.lines() {
            let tool = [
                "lean",
                "lake",
                "leanchecker",
                "elan",
                "clang",
                "audit",
                "source",
            ];
            assert!(!tool.contains(&name), "loaded into {name}:\n{loaded}");
        }
        if already_cached {
            break;
        }
        for part in ["proofs", "results", "programs"] {
            let kept = files(&project.dir.path().join("cache/bluffproof").join(part));
            assert_eq!(kept, Vec::<PathBuf>::new(), "{part}");
        }
        miss(None, project.proofs(&[]));
    }
}

/// Only a run of `verify` decides what counts as checked later.
#[test]
fn prove_leaves_the_cache_as_it_is() {
    let Some(project) = Project::new() else {
        return;
    };
    let cache = project.dir.path().join("cache");
    let prove = || {
        let (ok, json) = outcome(&mut project.command(&["prove", "--format", "json"]));
        assert!(ok, "{json:#}");
        assert_eq!(json["proofStages"], "passed", "{json:#}");
    };
    prove();
    assert_eq!(contents(&cache), []);

    miss(None, project.proofs(&[]));
    let before = contents(&cache);
    assert_ne!(project.entries(), [] as [PathBuf; 0]);
    prove();
    assert!(contents(&cache) == before, "`prove` changed the cache");
    hit("local", project.proofs(&[]));
}
