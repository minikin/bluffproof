//! `verify --proof-only` against small Lean projects, built with the real toolchain.

mod lean_support;

use std::path::Path;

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
