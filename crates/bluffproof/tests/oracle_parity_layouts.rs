//! Oracle Parity against Lake layouts that move sources and outputs, built with the real
//! toolchain. Skipped when `lake` is unavailable, unless the `CI` variable is set.

mod lean_support;

use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use lean_support::{bluffproof, report, toolchain, write};
use serde_json::Value;

const LAKEFILE: &str = r#"import Lake
open Lake DSL

package formal where
  srcDir := "src"
  buildDir := "out"

@[default_target]
lean_lib Specs

lean_exe «bluffproof-oracle» where
  root := `«Oracle.Main»

lean_exe «+Worker» where
  root := `Worker
"#;

const ALPHA: &str = r"import Lean.Data.Json

namespace Specs.Alpha

def evaluate (n : Nat) : Nat := n

def evalWireJson (j : Lean.Json) : Except String Lean.Json := .ok j

theorem evaluate_id (n : Nat) : evaluate n = n := rfl

end Specs.Alpha
";

const ORACLE: &str = r#"import Lean.Data.Json
import Specs.Alpha
open Lean

def getObjField (ctx key : String) (j : Json) : Except String Json :=
  match j.getObjVal? key with
  | .ok v => .ok v
  | .error _ => .error s!"{ctx}: missing {key}"

private def dispatchSpec (slug : String) (inputJson : Json) : Except String Json :=
  match slug with
  | "alpha" => Specs.Alpha.evalWireJson inputJson
  | other => Except.error s!"unknown spec '{other}'"

def processPayload (j : Json) : Except String Json := do
  let specJson ← getObjField "envelope" "spec" j
  let slug ← specJson.getStr?
  let inputJson ← getObjField "envelope" "input" j
  dispatchSpec (slug) inputJson

def reply (line : String) : String :=
  match Json.parse line >>= processPayload with
  | .ok out => out.compress
  | .error msg => (Json.mkObj [("error", toJson msg)]).compress

partial def loop (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    pure ()
  else
    stdout.putStrLn (reply line.trimAscii.toString)
    stdout.flush
    loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
"#;

// Scratch files go to a fresh temp directory: a file written inside the project would change
// the verification inputs mid-run. Replies are read through a pipe because the oracle shim
// copies them with a background `tee`: a plain `> file` redirection returns when the oracle
// exits and can read the file before that copy finishes.
const PARITY_SUITE: &str = r#"set -eu
scratch=$(mktemp -d)
i=0
while [ "$i" -lt 120 ]; do
  printf '{"spec":"alpha","input":{"n":%d}}\n' "$i" >> "$scratch/requests"
  i=$((i + 1))
done
"$BLUFFPROOF_ORACLE_BIN" < "$scratch/requests" | cat > "$scratch/replies"
[ "$(wc -l < "$scratch/replies")" -eq 120 ]
if grep -q error "$scratch/replies"; then exit 1; fi
rm -r "$scratch"
"#;

const CONFIG: &str = r#"require_suites = true

[suites.parity]
command = ["sh", "parity.sh"]
spec = "alpha"
"#;

fn relocated_project() -> tempfile::TempDir {
    let project = tempfile::tempdir().expect("relocated project");
    let root = project.path();
    write(&root.join("formal/lean-toolchain"), &toolchain());
    write(&root.join("formal/lakefile.lean"), LAKEFILE);
    write(&root.join("formal/src/Specs/Alpha.lean"), ALPHA);
    write(
        &root.join("formal/src/Specs/AlphaCheck.lean"),
        "import Specs.Alpha\n\n#print axioms Specs.Alpha.evaluate_id\n",
    );
    write(
        &root.join("formal/src/Specs.lean"),
        "import Specs.Alpha\nimport Specs.AlphaCheck\n",
    );
    write(&root.join("formal/src/Oracle.Main.lean"), ORACLE);
    write(
        &root.join("formal/src/Worker.lean"),
        "def main : IO Unit := pure ()\n",
    );
    write(&root.join("parity.sh"), PARITY_SUITE);
    write(&root.join(".bluffproof.toml"), CONFIG);
    project
}

#[test]
fn relocated_lakefile_lean_project_passes_parity_on_its_first_run() {
    let project = relocated_project();
    let root = project.path();
    let Some(mut verify) = bluffproof(root) else {
        return;
    };
    let first = verify
        .args(["verify", "--require-suites", "--format", "json"])
        .output()
        .expect("run verify");
    let parsed = report(&first);
    assert!(first.status.success(), "{parsed:#}");
    assert_eq!(parsed["oracleParity"], "passed", "{parsed:#}");
    assert!(parsed.get("oracleOverride").is_none(), "{parsed:#}");
    assert!(
        root.join("formal/out/bin/bluffproof-oracle").is_file(),
        "the oracle is built in the custom buildDir"
    );
    assert!(
        root.join("formal/out/bin/+Worker").is_file(),
        "`+Worker` is built as an executable, not as the module `Worker`"
    );

    let doctor = bluffproof(root)
        .expect("toolchain")
        .arg("doctor")
        .output()
        .expect("run doctor");
    let stdout = String::from_utf8_lossy(&doctor.stdout);
    assert!(
        stdout.contains("Oracle: built") && stdout.contains("formal/out/bin/bluffproof-oracle"),
        "{stdout}"
    );

    let built = root.join("formal/out/bin/bluffproof-oracle");
    let overridden = bluffproof(root)
        .expect("toolchain")
        .env("BLUFFPROOF_ORACLE_BIN", &built)
        .args(["verify", "--require-suites", "--format", "json"])
        .output()
        .expect("run verify with an override");
    let parsed = report(&overridden);
    assert!(overridden.status.success(), "{parsed:#}");
    let note = parsed["oracleOverride"].as_str().unwrap_or_default();
    assert!(
        note.starts_with("BLUFFPROOF_ORACLE_BIN=") && note.contains("source not checked"),
        "{parsed:#}"
    );
    assert!(
        String::from_utf8_lossy(&overridden.stderr).contains("source not checked"),
        "{}",
        String::from_utf8_lossy(&overridden.stderr)
    );
    assert_eq!(
        stamp(root)["complete"],
        true,
        "an override with the built oracle's bytes keeps the stamp complete"
    );
}

const STAMP: &str = "formal/.lake/bluffproof-verified.json";

/// A `lakefile.toml` whose `Specs` library sources live in `specs_dir`, with the oracle built
/// from `formal/Main.lean`.
fn toml_lakefile(specs_dir: &str) -> String {
    format!(
        "name = \"formal\"\ndefaultTargets = [\"Specs\", \"bluffproof-oracle\"]\n\n\
         [[lean_lib]]\nname = \"Specs\"\nsrcDir = \"{specs_dir}\"\n\n\
         [[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n"
    )
}

/// A project with `formal/Main.lean` as the oracle and the `Specs` modules `specs` (stem and
/// source) under `formal/<specs_dir>`, each with a Check module that prints its axioms.
fn toml_project(specs_dir: &str, specs: &[(&str, &str)], oracle: &str) -> tempfile::TempDir {
    let project = tempfile::tempdir().expect("project");
    let formal = project.path().join("formal");
    write(&formal.join("lean-toolchain"), &toolchain());
    write(&formal.join("lakefile.toml"), &toml_lakefile(specs_dir));
    let lib = formal.join(specs_dir);
    let mut aggregate = String::new();
    for (stem, source) in specs {
        write(&lib.join(format!("Specs/{stem}.lean")), source);
        let mut check = format!("import Specs.{stem}\n\n");
        for name in source
            .lines()
            .filter_map(|line| line.strip_prefix("theorem "))
            .filter_map(|rest| rest.split_whitespace().next())
        {
            writeln!(check, "#print axioms Specs.{stem}.{name}").expect("format check");
        }
        write(&lib.join(format!("Specs/{stem}Check.lean")), &check);
        writeln!(aggregate, "import Specs.{stem}\nimport Specs.{stem}Check").expect("format");
    }
    write(&lib.join("Specs.lean"), &aggregate);
    write(&formal.join("Main.lean"), oracle);
    write(&project.path().join("parity.sh"), PARITY_SUITE);
    write(&project.path().join(".bluffproof.toml"), CONFIG);
    project
}

fn verify(root: &Path, override_bin: Option<&Path>, extra: &[&str]) -> Option<(bool, Value)> {
    let mut command = bluffproof(root)?;
    if let Some(bin) = override_bin {
        command.env("BLUFFPROOF_ORACLE_BIN", bin);
    }
    let output = command
        .args(["verify", "--require-suites", "--format", "json"])
        .args(extra)
        .output()
        .expect("run verify");
    Some((output.status.success(), report(&output)))
}

fn stamp(root: &Path) -> Value {
    let bytes = fs::read(root.join(STAMP)).expect("verification stamp");
    serde_json::from_slice(&bytes).expect("stamp JSON")
}

#[test]
fn specs_in_a_library_src_dir_beside_the_oracle_verify() {
    let project = toml_project("models", &[("Alpha", ALPHA)], ORACLE);
    let root = project.path();
    let Some((ok, json)) = verify(root, None, &[]) else {
        return;
    };
    assert!(ok, "{json:#}");
    assert_eq!(json["oracleParity"], "passed", "{json:#}");
    assert_eq!(json["specsTotal"], 1, "{json:#}");
}

#[test]
fn an_evaluator_declared_by_another_spec_module_is_not_credited() {
    let alpha = "namespace Specs.Alpha\n\ndef evaluate (n : Nat) : Nat := n\n\n\
                 theorem evaluate_id (n : Nat) : evaluate n = n := rfl\n\nend Specs.Alpha\n";
    let beta = "import Lean.Data.Json\n\nnamespace Specs.Alpha\n\n\
                def evalWireJson (j : Lean.Json) : Except String Lean.Json := .ok j\n\n\
                end Specs.Alpha\n";
    let oracle = ORACLE.replace("import Specs.Alpha\n", "import Specs.Beta\n");
    let project = toml_project(".", &[("Alpha", alpha), ("Beta", beta)], &oracle);
    let root = project.path();
    let Some((ok, json)) = verify(root, None, &["--spec", "Alpha"]) else {
        return;
    };
    assert!(!ok, "{json:#}");
    assert_eq!(json["oracleParity"], "failed", "{json:#}");
    let excerpt = json["failureExcerpt"].as_str().unwrap_or_default();
    assert!(
        excerpt.contains("Specs.Alpha.evalWireJson") && excerpt.contains("Specs.Alpha itself"),
        "{json:#}"
    );
}

#[test]
fn a_stale_oracle_override_never_earns_a_complete_stamp() {
    let project = toml_project(".", &[("Alpha", ALPHA)], ORACLE);
    let root = project.path();
    let Some((ok, json)) = verify(root, None, &[]) else {
        return;
    };
    assert!(ok, "{json:#}");
    assert_eq!(stamp(root)["complete"], true);

    let saved = tempfile::tempdir().expect("stale oracle directory");
    let built = root.join("formal/.lake/build/bin/bluffproof-oracle");
    let stale = saved.path().join("bluffproof-oracle");
    fs::copy(&built, &stale).expect("keep the stale oracle");
    let alpha = root.join("formal/Specs/Alpha.lean");
    let broken = ALPHA
        .replace("(j : Lean.Json)", "(_j : Lean.Json)")
        .replace(":= .ok j", ":= .error \"broken\"");
    write(&alpha, &broken);

    let (ok, json) = verify(root, None, &[]).expect("toolchain");
    assert!(!ok, "the rebuilt oracle fails the suite: {json:#}");

    let (ok, json) = verify(root, Some(&stale), &[]).expect("toolchain");
    assert!(ok, "an override still runs: {json:#}");
    assert!(
        json["oracleOverride"]
            .as_str()
            .is_some_and(|note| note.contains("source not checked")),
        "{json:#}"
    );
    assert_eq!(stamp(root)["complete"], false, "{json:#}");

    let (ok, json) = verify(root, None, &[]).expect("toolchain");
    assert!(!ok, "{json:#}");
    let (ok, json) = verify(root, Some(&built), &[]).expect("toolchain");
    assert!(!ok, "the fresh oracle still fails the suite: {json:#}");

    write(&alpha, ALPHA);
    let (ok, json) = verify(root, Some(&built), &[]).expect("toolchain");
    assert!(ok, "{json:#}");
    assert_eq!(stamp(root)["complete"], true, "{json:#}");
}
