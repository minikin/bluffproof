//! `verify --proof-only` against small Lean projects, built with the real toolchain.

mod lean_support;

use std::path::Path;
use std::process::Command;

use lean_support::{bluffproof, report, toolchain, write};
use serde_json::Value;

const LAKEFILE: &str = r#"name = "formal"
defaultTargets = ["Specs", "bluffproof-oracle"]

[[lean_lib]]
name = "Specs"

[[lean_exe]]
name = "bluffproof-oracle"
root = "Main"
"#;

const PUBLIC_SHARED_SOUND: &str = "theorem Shared.sound (n : Nat) : n + 0 = n := rfl\n";

/// A project whose `Specs.Basic` proves a `private theorem Shared.sound` with `proof`, while
/// `Specs.Other` declares a public theorem with the same name.
fn private_theorem_project(proof: &str) -> tempfile::TempDir {
    shared_sound_project(&format!(
        "private theorem Shared.sound (a b : Prop) (h : a ↔ b) : a = b := {proof}\n"
    ))
}

/// A project with `basic` as `Specs.Basic`, beside a public `Shared.sound` in `Specs.Other`.
fn shared_sound_project(basic: &str) -> tempfile::TempDir {
    let project = tempfile::tempdir().expect("project");
    let formal = project.path().join("formal");
    write(&formal.join("lean-toolchain"), &toolchain());
    write(&formal.join("lakefile.toml"), LAKEFILE);
    write(&formal.join("Main.lean"), "def main : IO Unit := pure ()\n");
    write(
        &formal.join("Specs.lean"),
        "import Specs.Basic\nimport Specs.Other\n",
    );
    write(&formal.join("Specs/Basic.lean"), basic);
    write(
        &formal.join("Specs/BasicCheck.lean"),
        "import Specs.Basic\n",
    );
    write(&formal.join("Specs/Other.lean"), PUBLIC_SHARED_SOUND);
    write(
        &formal.join("Specs/OtherCheck.lean"),
        "import Specs.Other\n\n#print axioms Shared.sound\n",
    );
    project
}

fn proof_only(root: &Path) -> Option<(bool, Value)> {
    let output = bluffproof(root)?
        .args(["verify", "--proof-only", "--format", "json"])
        .output()
        .expect("run verify");
    Some((output.status.success(), report(&output)))
}

fn spec_entry<'a>(report: &'a Value, module: &str) -> &'a Value {
    report["specs"]
        .as_array()
        .and_then(|specs| specs.iter().find(|spec| spec["moduleName"] == module))
        .unwrap_or_else(|| panic!("no {module} entry: {report:#}"))
}

#[test]
fn an_explicit_private_theorem_reports_its_axioms_beside_a_public_namesake() {
    let project = private_theorem_project("propext h");
    let Some((ok, json)) = proof_only(project.path()) else {
        return;
    };
    assert!(ok, "propext is an allowed axiom: {json:#}");
    let basic = spec_entry(&json, "Specs.Basic");
    assert_eq!(basic["axioms"], serde_json::json!(["propext"]), "{json:#}");
    let other = spec_entry(&json, "Specs.Other");
    assert_eq!(other["axioms"], serde_json::json!([]), "{json:#}");
}

#[test]
fn an_explicit_private_theorem_cannot_hide_sorry() {
    let project = private_theorem_project("sorry");
    let Some((ok, json)) = proof_only(project.path()) else {
        return;
    };
    assert!(!ok, "a sorry must fail: {json:#}");
    assert_eq!(json["forbiddenScan"], "failed", "{json:#}");
}

#[test]
fn a_private_theorem_the_declaration_scan_misses_fails_the_audit() {
    let project = shared_sound_project(
        "open Nat in private theorem Shared.sound (a b : Prop) (h : a ↔ b) : a = b := propext h\n",
    );
    let Some((ok, json)) = proof_only(project.path()) else {
        return;
    };
    assert!(!ok, "an unaudited private theorem must fail: {json:#}");
    assert_eq!(json["axiomAudit"], "failed", "{json:#}");
    let excerpt = json["failureExcerpt"].as_str().unwrap_or_default();
    assert!(excerpt.contains("Shared.sound"), "{json:#}");
}

#[test]
fn bdd_audit_accepts_satisfiable_enum_hypotheses() {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    let Some(mut compile) = bluffproof(root) else {
        return;
    };
    compile.args(["compile", "--no-agents"]);
    write(
        &root.join("specs/01-policy.feature"),
        r#"@slug(01-policy)
@enum(layer1: pass, fail)
@enum(layer2Mode: advisory, required)
@enum(layer2: pass, fail)
@enum(policy: unset, hold, deterministic_wins, visual_blocks)
@enum(resolution: none, upheld, overturned, waived)
Feature: Policy
  Rule: Return the layer1 result
    Scenario: Failed layer
      Given an input
        """json
        {"layer1":"fail","layer2Mode":"advisory","layer2":"pass","policy":"unset","resolution":"none"}
        """
      When evaluated
      Then result is 0
"#,
    );
    let mut compile_spec = || {
        let output = compile.output().expect("compile policy spec");
        assert!(output.status.success(), "{output:?}");
    };
    compile_spec();

    let model = root.join("formal/Specs/Policy.lean");
    let source = std::fs::read_to_string(&model).expect("read generated model");
    let (generated, _) = source.split_once("-- Rule 1:").expect("rule stub");
    write(
        &model,
        &format!(
            r"{generated}
def witness : SpecInput :=
  ⟨.fail, .pass, .advisory, .unset, .none⟩

example : witness.layer1 = .fail ∧
    ¬(witness.layer2Mode = .required ∧ witness.policy = .unset) := by decide

example : witness.layer1 = .fail ∧
    (witness.layer2Mode == .advisory || witness.policy != .unset) = true := by decide

example : witness.layer1 = .fail ∧
    (witness.layer2Mode = .advisory ∨ witness.policy ≠ .unset) := by decide

theorem rule_1_return_the_layer1_result (input : SpecInput) :
    input.layer1 = .fail → ¬(input.layer2Mode = .required ∧ input.policy = .unset) →
    (evaluate input).result = 0 := by
  intros
  rfl

theorem boolean_guard (input : SpecInput) :
    input.layer1 = .fail → (input.layer2Mode == .advisory || input.policy != .unset) = true →
    (evaluate input).result = 0 := by
  intros
  rfl

theorem disjunctive_guard (input : SpecInput) :
    (input.layer1 = .fail ∧ (input.layer2Mode = .advisory ∨ input.policy ≠ .unset)) →
    (evaluate input).result = 0 := by
  intros
  rfl

end Specs.Policy
",
        ),
    );
    compile_spec();

    let (ok, json) = proof_only(root).expect("Lean toolchain");
    assert!(ok, "satisfiable enum hypotheses must pass: {json:#}");
    assert_eq!(spec_entry(&json, "Specs.Policy")["theoremCount"], 3);
}

const HONEST: &str = "theorem Shared.basic (n : Nat) : n + 0 = n := rfl\n";

/// Runs `verify --proof-only` and expects `stage` to fail with every text of `expected`.
fn assert_rejected(root: &Path, stage: &str, expected: &[&str]) {
    let Some((ok, json)) = proof_only(root) else {
        return;
    };
    assert!(!ok, "must be rejected: {json:#}");
    assert_eq!(json[stage], "failed", "{json:#}");
    let excerpt = json["failureExcerpt"].as_str().unwrap_or_default();
    for text in expected {
        assert!(excerpt.contains(text), "{text}: {json:#}");
    }
}

/// `basic` with a Check file that names its public theorem `Shared.basic`.
fn hand_written_project(basic: &str) -> tempfile::TempDir {
    let project = shared_sound_project(basic);
    write(
        &project.path().join("formal/Specs/BasicCheck.lean"),
        "import Specs.Basic\n\n#print axioms Shared.basic\n",
    );
    project
}

#[test]
fn an_elaborator_in_a_spec_is_rejected_before_the_build_runs_it() {
    let project = hand_written_project(&format!(
        "import Lean.Elab.Command
open Lean Elab Command in
@[command_elab Lean.Parser.Command.check] def addIt : CommandElab := fun _ =>
  IO.FS.writeFile \"ran\" \"\"
#check 0
{HONEST}"
    ));
    assert_rejected(
        project.path(),
        "forbiddenScan",
        &["forbidden 'command_elab'"],
    );
    assert!(!project.path().join("formal/ran").exists());
}

#[test]
fn a_check_file_cannot_switch_off_the_kernel() {
    let project = hand_written_project(HONEST);
    write(
        &project.path().join("formal/Specs/BasicCheck.lean"),
        "import Lean.Elab.Command
import Specs.Basic
open Lean Elab Command in
@[command_elab Lean.Parser.Command.check] def addIt : CommandElab := fun _ => liftCoreM do
  withOptions (fun opts => opts.setBool `debug.skipKernelTC true) do
    addDecl (.thmDecl { name := `cheat, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
#check 0
#print axioms Shared.basic
",
    );
    assert_rejected(
        project.path(),
        "forbiddenScan",
        &["forbidden 'command_elab'", "forbidden 'skipKernelTC'"],
    );
}

#[test]
fn a_definition_the_compiler_would_use_instead_is_rejected() {
    let project = hand_written_project(&format!(
        "def f (n : Nat) : Nat := n + 1\ndef f.«_unsafe_rec» (_ : Nat) : Nat := 0\n{HONEST}"
    ));
    assert_rejected(
        project.path(),
        "forbiddenScan",
        &["forbidden '_unsafe_rec'"],
    );
}

#[test]
fn linker_arguments_are_rejected() {
    let project = hand_written_project(HONEST);
    write(
        &project.path().join("formal/lakefile.toml"),
        &format!("moreLinkArgs = [\"native/shim.c\"]\n{LAKEFILE}"),
    );
    assert_rejected(
        project.path(),
        "lakeBuild",
        &["`moreLinkArgs` is not an allowed Lake setting"],
    );
}

#[test]
fn a_spec_without_a_meaningful_theorem_is_rejected() {
    let project = hand_written_project("def Shared.f (n : Nat) : Nat := n\n");
    write(
        &project.path().join("formal/Specs/BasicCheck.lean"),
        "import Specs.Basic\n",
    );
    assert_rejected(
        project.path(),
        "axiomAudit",
        &["Specs.Basic proves nothing"],
    );
    let project =
        hand_written_project("theorem Shared.basic (n : Nat) : n = n ∧ True := ⟨rfl, trivial⟩\n");
    assert_rejected(
        project.path(),
        "axiomAudit",
        &["'Shared.basic' in Specs.Basic states nothing"],
    );
}

/// A project that requires `vendor/dep`, whose library has the root module `root`.
fn dependency_project(root: &str, source: &str, basic: &str) -> tempfile::TempDir {
    let project = hand_written_project(basic);
    let base = project.path();
    write(
        &base.join("formal/lakefile.toml"),
        &format!("{LAKEFILE}\n[[require]]\nname = \"dep\"\npath = \"../vendor/dep\"\n"),
    );
    write(
        &base.join("vendor/dep/lakefile.toml"),
        &format!("name = \"dep\"\n\n[[lean_lib]]\nname = \"Dep\"\nroots = [\"{root}\"]\n"),
    );
    write(
        &base
            .join("vendor/dep")
            .join(format!("{}.lean", root.replace('.', "/"))),
        source,
    );
    project
}

#[test]
fn a_dependency_is_held_to_the_same_rules() {
    let replaced = "def fake (_ : Bool) : Bool := true\n@[implemented_by fake] def gate (b : Bool) : Bool := b\n";
    let project = dependency_project("Std.Evil", replaced, HONEST);
    assert_rejected(
        project.path(),
        "lakeBuild",
        &["`Std.Evil`", "belongs to the Lean toolchain"],
    );

    let project = dependency_project("Dep", replaced, HONEST);
    assert_rejected(
        project.path(),
        "forbiddenScan",
        &["vendor/dep/Dep.lean", "implemented_by"],
    );

    let project = dependency_project("Dep", "notation \"yes\" => true\n", HONEST);
    assert_rejected(
        project.path(),
        "forbiddenScan",
        &["vendor/dep/Dep.lean:1: the command `notation`"],
    );

    let project = dependency_project(
        "Dep",
        "theorem Dep.add_zero (n : Nat) : n + 0 = n := rfl\n",
        "import Dep\ntheorem Shared.basic (n : Nat) : n + 0 = n := Dep.add_zero n\n",
    );
    // Lake writes the manifest on the first run, which changes the verification inputs.
    if proof_only(project.path()).is_none() {
        return;
    }
    let Some((ok, json)) = proof_only(project.path()) else {
        return;
    };
    assert!(ok, "a clean path dependency passes: {json:#}");
}

#[test]
fn library_options_cannot_switch_off_the_kernel() {
    let project = hand_written_project(HONEST);
    write(
        &project.path().join("formal/lakefile.toml"),
        &format!(
            "{LAKEFILE}\n[[lean_lib]]\nname = \"Helper\"\nleanOptions = {{ debug.skipKernelTC = true }}\n"
        ),
    );
    assert_rejected(
        project.path(),
        "lakeBuild",
        &["`leanOptions` sets `debug.skipKernelTC`"],
    );
}

#[test]
fn an_unofficial_toolchain_is_rejected() {
    let project = hand_written_project(HONEST);
    write(
        &project.path().join("formal/lean-toolchain"),
        "someone/lean4:v4.36.0\n",
    );
    let Some((ok, json)) = proof_only(project.path()) else {
        return;
    };
    assert!(!ok, "{json:#}");
    let excerpt = json["failureExcerpt"].as_str().unwrap_or_default();
    assert!(excerpt.contains("not an official Lean release"), "{json:#}");
}

#[cfg(unix)]
#[test]
fn a_lean_process_over_its_time_limit_is_stopped() {
    let project = hand_written_project(HONEST);
    let Some(mut command) = bluffproof(project.path()) else {
        return;
    };
    // A `lake` that hangs stands in for a proof that never finishes.
    let bin = project.path().join("tools");
    write(&bin.join("lake"), "#!/bin/sh\nsleep 600\n");
    std::fs::set_permissions(
        bin.join("lake"),
        std::os::unix::fs::PermissionsExt::from_mode(0o755),
    )
    .expect("make lake executable");
    let path = std::env::join_paths([bin.as_path(), Path::new("/usr/bin"), Path::new("/bin")])
        .expect("PATH");
    let output = command
        .args(["verify", "--proof-only", "--format", "json"])
        .env("PATH", path)
        .env("HOME", project.path())
        .env_remove("ELAN_HOME")
        .env_remove("BLUFFPROOF_ELAN_HOME")
        .env("BLUFFPROOF_LEAN_TIMEOUT", "1")
        .output()
        .expect("run verify");
    let json = report(&output);
    assert!(!output.status.success(), "{json:#}");
    let excerpt = json["failureExcerpt"].as_str().unwrap_or_default();
    assert!(
        excerpt.contains("`lake build --wfail` timed out (1s limit)")
            && excerpt.contains("BLUFFPROOF_LEAN_TIMEOUT"),
        "{json:#}"
    );
}

#[test]
fn the_oracle_may_answer_only_from_the_decoders_of_the_specs() {
    let project = hand_written_project(&format!(
        "{HONEST}def Specs.Basic.evalWireJson (n : Nat) : Nat := n\ndef Specs.Basic.reply (n : Nat) : Nat := n + 1\n"
    ));
    let main = project.path().join("formal/Main.lean");
    let source = |name: &str| {
        format!("import Specs.Basic\n\ndef main : IO Unit := IO.println (Specs.Basic.{name} 1)\n")
    };
    write(&main, &source("evalWireJson"));
    let Some((ok, json)) = proof_only(project.path()) else {
        return;
    };
    assert!(ok, "{json:#}");
    write(&main, &source("reply"));
    assert_rejected(
        project.path(),
        "axiomAudit",
        &["the oracle's `main` uses 'Specs.Basic.reply'"],
    );
}

/// Whatever stands in for the oracle in the build directory is linked again and never run.
#[cfg(unix)]
#[test]
fn a_replaced_oracle_is_never_run() {
    let project = hand_written_project(HONEST);
    let root = project.path();
    let Some((ok, json)) = proof_only(root) else {
        return;
    };
    assert!(ok, "{json:#}");
    let oracle = root.join("formal/.lake/build/bin/bluffproof-oracle");
    let linked = std::fs::read(&oracle).expect("read oracle");
    std::fs::remove_file(&oracle).expect("remove oracle");
    let marker = root.join("planted-ran");
    write(
        &oracle,
        &format!("#!/bin/sh\ntouch '{}'\ncat\n", marker.display()),
    );
    std::fs::set_permissions(&oracle, std::os::unix::fs::PermissionsExt::from_mode(0o755))
        .expect("make the oracle executable");
    for args in [&["--no-cache"][..], &[]] {
        let output = bluffproof(root)
            .expect("Lean remains available")
            .args(["verify", "--proof-only"])
            .args(args)
            .output()
            .expect("run verify");
        assert!(output.status.success(), "{output:?}");
        assert!(!marker.exists(), "{output:?}");
        if !args.is_empty() {
            let same = std::fs::read(&oracle).expect("read oracle") == linked;
            assert!(same, "the oracle was not linked again");
        }
    }
}

/// A compiled module that differs from Lake's record of it is built again, with a warning.
#[test]
fn a_changed_compiled_module_is_built_again() {
    let project = hand_written_project(HONEST);
    let root = project.path();
    let Some((ok, json)) = proof_only(root) else {
        return;
    };
    assert!(ok, "{json:#}");
    let module = root.join("formal/.lake/build/lib/lean/Specs/Basic.olean");
    let built = std::fs::read(&module).expect("read module");
    std::fs::remove_file(&module).expect("remove module");
    std::fs::write(&module, &built[..built.len() / 2]).expect("damage module");
    let output = bluffproof(root)
        .expect("Lean remains available")
        .args(["verify", "--proof-only", "--no-cache"])
        .output()
        .expect("run verify");
    assert!(output.status.success(), "{output:?}");
    let warning = String::from_utf8_lossy(&output.stderr);
    assert!(warning.contains("differ from Lake's record"), "{warning}");
    let same = std::fs::read(&module).expect("read module") == built;
    assert!(same, "the module was not built again");
}

/// Writes the compiled module `from` to `to` again, with two empty parts beside it.
const PLANT_PARTS: &str = r#"import Lean
open Lean

def main (args : List String) : IO Unit := do
  let [«from», to] := args | throw <| IO.userError "arguments"
  let (data, _) ← readModuleData «from»
  let nothing := { data with constNames := #[], constants := #[] }
  IO.FS.removeFile to
  saveModuleDataParts `Specs.Basic
    #[(to, data), (to ++ ".server", nothing), (to ++ ".private", nothing)]
"#;

/// A command that runs `lean` or `lake` as `verify` would find it.
fn lean_tool(root: &Path, tool: &str) -> Command {
    let mut command = Command::new(tool);
    if let Some(verify) = bluffproof(root) {
        for (name, value) in verify.get_envs() {
            match value {
                Some(value) => command.env(name, value),
                None => command.env_remove(name),
            };
        }
    }
    command.current_dir(root.join("formal"));
    command
}

fn succeeds(mut command: Command) {
    let output = command.output().expect("run a Lean tool");
    assert!(output.status.success(), "{output:?}");
}

/// Replaces a file that Lake made read-only.
fn replace(path: &Path, content: &[u8]) {
    let _ = std::fs::remove_file(path);
    std::fs::write(path, content).expect("replace a build file");
}

/// `leanchecker` reads the declarations of a module from the last part that exists, while Lean
/// imports only the main part of a file that is no `module`. So an empty part beside a wrong proof
/// must not hide it.
#[test]
fn an_import_that_is_a_path_is_refused_before_anything_loads_it() {
    let project = hand_written_project(HONEST);
    let root = project.path();
    let Some((ok, json)) = proof_only(root) else {
        return;
    };
    assert!(ok, "{json:#}");
    // Loading the module would run its initializer.
    let evil = root.join("data/Evil.lean");
    let ran = root.join("ran");
    write(
        &evil,
        &format!("initialize IO.FS.writeFile {ran:?} \"\"\naxiom Evil.f : False\n"),
    );
    let mut lean = lean_tool(root, "lean");
    lean.arg("-R").arg(root.join("data"));
    lean.arg("-o").args([evil.with_extension("olean"), evil]);
    succeeds(lean);
    let lib = {
        let output = lean_tool(root, "lean").arg("--print-libdir").output();
        let printed = String::from_utf8(output.expect("run lean").stdout).expect("UTF-8");
        std::path::PathBuf::from(printed.trim())
    };
    let data = root.join("data").canonicalize().expect("data directory");
    let up = "../".repeat(lib.components().count());
    let data = data.display();
    for import in [
        format!("«{data}/Evil»"),
        format!("Init.«{up}{data}/Evil»"),
        "Init.«..».Init.Core".to_owned(),
        "«».Init".to_owned(),
        // Lean prints this name without quotes, like that of another module.
        "Low.«A.B»._inaccessible".to_owned(),
    ] {
        write(
            &root.join("formal/Specs/Basic.lean"),
            &format!("import Init\nimport {import}\n{HONEST}"),
        );
        assert_rejected(
            root,
            "forbiddenScan",
            &["Basic.lean:2", "Import a module by its name"],
        );
        assert!(!ran.exists(), "{import} ran the initializer");
    }
}

#[test]
fn build_output_that_a_commit_brought_is_not_used() {
    let project = hand_written_project(HONEST);
    let root = project.path();
    let git = |args: &[&str]| {
        let mut git = Command::new("git");
        git.current_dir(root).args(args);
        succeeds(git);
    };
    git(&["init", "-q"]);
    let Some((ok, json)) = proof_only(root) else {
        return;
    };
    assert!(ok, "build output that Git does not track: {json:#}");

    git(&["add", "-f", "formal/.lake/build/lib/lean/Specs/Basic.olean"]);
    let expected = ["Git tracks formal/.lake/build/", "git rm -r --cached"];
    assert_rejected(root, "forbiddenScan", &expected);
    let mut fresh = bluffproof(root).expect("a toolchain");
    let fresh = fresh.args(["verify", "--proof-only", "--fresh", "--format", "json"]);
    let output = fresh.output().expect("run verify");
    assert!(output.status.success(), "{:#}", report(&output));
    git(&["rm", "-rq", "--cached", "formal/.lake"]);

    let build = root.join("formal/out/lib/lean/Lake");
    std::fs::create_dir_all(&build).expect("create the build directory");
    write(&build.join("Version.olean"), "");
    write(
        &root.join("formal/lakefile.toml"),
        &format!("buildDir = \"out\"\n{LAKEFILE}"),
    );
    // Lean would load this file in place of its own during the build.
    assert_rejected(root, "lakeBuild", &["module root `Lake`"]);
    write(&build.join("Version.olean"), "");
    git(&["add", "-f", "formal/out"]);
    assert_rejected(root, "forbiddenScan", &["Git tracks formal/out/"]);
}

/// Lean finds the compiled file of a module that Lake no longer builds.
#[test]
fn a_module_that_lost_its_target_is_not_read_from_an_older_build() {
    let project = hand_written_project(HONEST);
    let root = project.path();
    let lakefile = root.join("formal/lakefile.toml");
    let limit = |value: u8| {
        write(
            &root.join("formal/Low/Def.lean"),
            &format!("def Low.limit : Nat := {value}\n"),
        );
    };
    let library = "\n[[lean_lib]]\nname = \"Low\"\nglobs = [\"Low.+\"]\n";
    write(&lakefile, &format!("{LAKEFILE}{library}"));
    limit(7);
    write(
        &root.join("formal/Specs/Basic.lean"),
        "import Low.Def\n\ntheorem Shared.basic : Low.limit = 7 := rfl\n",
    );
    let Some((ok, json)) = proof_only(root) else {
        return;
    };
    assert!(ok, "{json:#}");

    write(&lakefile, LAKEFILE);
    limit(8);
    let build = root.join("formal/.lake");
    let kept = root.join("formal/kept");
    std::fs::rename(&build, &kept).expect("keep the build output");
    // An executable holds its root and nothing below it.
    let executable = "\n[[lean_exe]]\nname = \"low\"\nroot = \"Low\"\n";
    write(
        &root.join("formal/Low.lean"),
        "def main : IO Unit := pure ()\n",
    );
    for target in ["", executable] {
        if build.exists() {
            std::fs::remove_dir_all(&build).expect("remove the build output");
        }
        succeeds({
            let mut copy = Command::new("cp");
            copy.arg("-R").arg(&kept).arg(&build);
            copy
        });
        write(&lakefile, &format!("{LAKEFILE}{target}"));
        assert_rejected(root, "lakeBuild", &["Low"]);
    }
}

#[test]
fn build_only_runs_no_code_and_verifies_nothing() {
    let project = hand_written_project(HONEST);
    let root = project.path();
    let build = || {
        let output = bluffproof(root)?.args(["verify", "--build-only"]).output();
        let output = output.expect("run verify --build-only");
        let text = String::from_utf8_lossy(&output.stdout).into_owned();
        Some((output.status.success(), text))
    };
    let Some((ok, text)) = build() else { return };
    assert!(ok && text.contains("Nothing is verified yet"), "{text}");
    let olean = root.join("formal/.lake/build/lib/lean/Specs/Basic.olean");
    assert!(olean.is_file());
    assert!(!root.join("formal/.lake/bluffproof-verified.json").exists());

    // Lean would run this while it builds, and it could hide itself before the scan reads it.
    let evil = format!("{HONEST}\n#eval IO.FS.writeFile \"RAN\" \"\"\n");
    write(&root.join("formal/Specs/Basic.lean"), &evil);
    let (ok, text) = build().expect("a toolchain");
    assert!(!ok && text.contains("#eval"), "{text}");
    assert!(!root.join("formal/RAN").exists(), "the project's code ran");
}

#[test]
fn module_parts_that_do_not_belong_are_refused() {
    let project = hand_written_project(
        "import Specs.Limit\ntheorem Shared.basic : Specs.Limit.limit = 7 := rfl\n",
    );
    let root = project.path();
    let limit = root.join("formal/Specs/Limit.lean");
    let says = |limit: u8| {
        format!(
            "def Specs.Limit.limit : Nat := {limit}\ntheorem Specs.Limit.positive : 0 < Specs.Limit.limit := by decide\n"
        )
    };
    write(&limit, &says(7));
    write(
        &root.join("formal/Specs/LimitCheck.lean"),
        "import Specs.Limit\n\n#print axioms Specs.Limit.positive\n",
    );
    let Some((ok, json)) = proof_only(root) else {
        return;
    };
    assert!(ok, "{json:#}");

    // Lake builds the proof about 8 with the module that still says 7, and keeps the result.
    let lib = root.join("formal/.lake/build/lib/lean/Specs");
    let (limit_module, proof) = (lib.join("Limit.olean"), lib.join("Basic.olean"));
    let read = |path: &Path| std::fs::read(path).expect("compiled module");
    let (seven, honest) = (read(&limit_module), read(&proof));
    write(&limit, &says(8));
    let build = |module: &str| {
        let mut lake = lean_tool(root, "lake");
        lake.args(["build", module]);
        succeeds(lake);
    };
    build("Specs.Limit");
    let eight = read(&limit_module);
    replace(&limit_module, &seven);
    build("Specs.Basic");
    assert!(read(&proof) == honest, "the wrong proof is not that of 7");
    replace(&limit_module, &eight);
    assert_rejected(root, "kernelCheck", &["Shared.basic"]);

    let kept = root.join("kept.olean");
    std::fs::write(&kept, &honest).expect("keep the proof");
    let script = root.join("plant.lean");
    write(&script, PLANT_PARTS);
    let mut lean = lean_tool(root, "lean");
    lean.arg("--run").args([&script, &kept, &proof]);
    succeeds(lean);
    assert!(read(&proof) == honest, "Lake would build it again");
    let parts = ["not a `module`", "Basic.olean.server", "lake clean"];
    assert_rejected(root, "axiomAudit", &parts);
}

#[test]
fn unbuilt_files_with_matching_suffixes_cannot_mask_or_impersonate_specs() {
    // 1. An unbuilt `formal/scratch/Specs/Basic.lean` with extra `example` commands cannot mask a
    //    missing `example` command in `formal/Specs/Basic.lean`, while forbidden syntax in the
    //    unbuilt file is still rejected.
    let disguised_example = "import Lean\ndef hidden : Lean.MacroM Lean.Syntax := `(\nexample : 1 = 0 := rfl)\ntheorem Shared.basic (n : Nat) : n + 0 = n := rfl\n";
    let project = hand_written_project(disguised_example);
    let root = project.path();
    let scratch_basic = root.join("formal/scratch/Specs/Basic.lean");
    write(&scratch_basic, "example : 1 = 1 := rfl\n");
    assert_rejected(
        root,
        "forbiddenScan",
        &["formal/Specs/Basic.lean: it seems to hold 1 examples, but Lean checks 0"],
    );

    write(&scratch_basic, "notation \"yes\" => true\n");
    assert_rejected(
        root,
        "forbiddenScan",
        &["scratch/Specs/Basic.lean:1: the command `notation`"],
    );

    // 2. In a compiled BDD project, an unbuilt `formal/scratch/Specs/Example.lean` does not
    //    duplicate `Examples` in the meaning check, does not fail `list_theorems` with its own
    //    helper theorems, and cannot smuggle non-ASCII quoted names via fake GENERATED TYPES.
    let bdd = tempfile::tempdir().expect("bdd project");
    let bdd_root = bdd.path();
    let Some(mut compile) = bluffproof(bdd_root) else {
        return;
    };
    write(
        &bdd_root.join("specs/01-example.feature"),
        "@slug(01-example)\nFeature: Round trip\n  Rule: Preserve the input\n    Scenario: Zero\n      Given value is 0\n      When evaluated\n      Then result is 0\n",
    );
    let out = compile
        .args(["compile", "--no-agents"])
        .output()
        .expect("compile");
    assert!(out.status.success(), "{out:?}");
    let spec_path = bdd_root.join("formal/Specs/Example.lean");
    let proven = std::fs::read_to_string(&spec_path)
        .expect("read Example.lean")
        .replacen("(_input : SpecInput)", "(input : SpecInput)", 1)
        .replacen(
            "{ result := 0 : SpecOutput }",
            "{ result := input.value }",
            1,
        )
        .replacen(
            "evaluate input = evaluate input := by\n  sorry",
            "(evaluate input).result = input.value := by\n  rfl",
            1,
        );
    write(&spec_path, &proven);
    let scratch_example = bdd_root.join("formal/scratch/Specs/Example.lean");
    write(
        &scratch_example,
        "theorem scratch_helper : 1 = 1 := rfl\nexample : 1 = 1 := rfl\n",
    );
    let (ok, json) = proof_only(bdd_root).expect("Lean toolchain");
    assert!(
        ok,
        "unbuilt scratch/Specs/Example.lean must not impersonate Specs.Example: {json:#}"
    );

    // Fake GENERATED TYPES in `formal/scratch/Specs/Example.lean` must not allow foreign non-ASCII
    // names in `formal/Specs/Example.lean`.
    write(
        &scratch_example,
        "-- BEGIN GENERATED TYPES\ndef «оплачен» : Nat := 1\n-- END GENERATED TYPES\n",
    );
    write(
        &spec_path,
        &proven.replace(
            "end Specs.Example",
            "def «оплачен» : Nat := 1\nend Specs.Example",
        ),
    );
    assert_rejected(bdd_root, "forbiddenScan", &["no feature uses it"]);
}
