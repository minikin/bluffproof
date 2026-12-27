//! Oracle Parity against Lake layouts that move sources and outputs, built with the real
//! toolchain. Skipped when `lake` is unavailable, unless the `CI` variable is set.

mod lean_support;

use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use lean_support::{bluffproof, report, toolchain, write};
use serde_json::Value;

const LAKEFILE: &str = r#"name = "formal"
defaultTargets = ["Specs"]
srcDir = "src"
buildDir = "out"

[[lean_lib]]
name = "Specs"

[[lean_exe]]
name = "bluffproof-oracle"
root = "«Oracle.Main»"

[[lean_exe]]
name = "+Worker"
root = "Worker"
"#;

const ALPHA: &str = r"import Lean.Data.Json

namespace Specs.Alpha

def evaluate (n : Nat) : Nat := n

def evalWireJson (j : Lean.Json) : Except String Lean.Json :=
  .ok (match j.getNat? with
    | .ok n => Lean.toJson (evaluate n)
    | .error _ => j)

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
  let outcome : Except String Json := do
    let j ← Json.parse line
    processPayload j
  match outcome with
  | .ok out => out.compress
  | .error msg => (Json.mkObj [("error", toJson msg)]).compress

partial def loop (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    pure ()
  else
    let trimmed := line.trimAscii.toString
    stdout.putStrLn (reply trimmed)
    stdout.flush
    loop stdin stdout

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  loop stdin stdout
"#;

// Scratch files go to a fresh temp directory: a file written inside the project would change
// the verification inputs mid-run. The plain `> file` redirection reads the replies as soon as
// the oracle exits, so it also checks that the oracle shim has written them all by then.
const PARITY_SUITE: &str = r#"set -eu
scratch=$(mktemp -d)
i=0
while [ "$i" -lt 120 ]; do
  printf '{"spec":"alpha","input":{"n":%d}}\n' "$i" >> "$scratch/requests"
  printf '{"spec":"alpha","input":{"n":%d},"actual":{"n":%d}}\n' "$i" "$i" >> "$BLUFFPROOF_PARITY_REPORT"
  i=$((i + 1))
done
"$BLUFFPROOF_ORACLE_BIN" < "$scratch/requests" > "$scratch/replies"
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
    write(&root.join("formal/lakefile.toml"), LAKEFILE);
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
fn relocated_project_passes_parity_on_its_first_run() {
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
    let exe = |name: &str| {
        root.join(format!(
            "formal/out/bin/{name}{}",
            std::env::consts::EXE_SUFFIX
        ))
    };
    assert!(
        exe("bluffproof-oracle").is_file(),
        "the oracle is built in the custom buildDir"
    );
    assert!(
        exe("+Worker").is_file(),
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

    let built = exe("bluffproof-oracle");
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
    // The audit follows the compiled `main`, so it fails before the parity stage reads the route.
    assert_eq!(json["axiomAudit"], "failed", "{json:#}");
    let excerpt = json["failureExcerpt"].as_str().unwrap_or_default();
    assert!(
        excerpt.contains("uses 'Specs.Alpha.evalWireJson' from Specs.Beta"),
        "{json:#}"
    );
}

#[test]
fn a_dispatcher_branch_that_can_answer_without_the_evaluator_is_not_credited() {
    let constant = ".ok (Json.mkObj [(\"result\", 5)])";
    let generated = "  | other => Except.error s!\"unknown spec '{other}'\"";
    let alpha = "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n";
    for (arms, fallback) in [
        (
            format!("{alpha}  | \"x\" => {constant}\n"),
            generated.to_owned(),
        ),
        (alpha.to_owned(), format!("  | _ => {constant}")),
        (
            alpha.to_owned(),
            format!("  | other => if other == \"x\" then {constant} else Except.error \"unknown\""),
        ),
    ] {
        let oracle = ORACLE.replace(&format!("{alpha}{generated}"), &format!("{arms}{fallback}"));
        assert_ne!(oracle, ORACLE);
        let project = toml_project(".", &[("Alpha", ALPHA)], &oracle);
        let Some((ok, json)) = verify(project.path(), None, &[]) else {
            return;
        };
        assert!(!ok, "{oracle}\n{json:#}");
        assert_eq!(json["oracleParity"], "failed", "{json:#}");
        let excerpt = json["failureExcerpt"].as_str().unwrap_or_default();
        assert!(
            excerpt.contains(
                "dispatchSpec has a branch that is not a route to a spec evaluator or the unknown-route error, so parity cannot prove that each reply comes from the evaluator"
            ),
            "{oracle}\n{json:#}"
        );
    }
}

/// Each oracle answers every request with `{}` from a path that skips `reply`, so the suite
/// passes while no reply is the evaluator's.
#[test]
fn a_print_that_a_request_line_never_reaches_is_not_credited() {
    let print = "    stdout.putStrLn (reply trimmed)\n";
    let call = "  let stdout ← IO.getStdout\n  loop stdin stdout\n";
    for (from, to, why) in [
        (
            print,
            "    if false then\n      stdout.putStrLn (reply trimmed)\n    else\n      stdout.putStrLn \"{}\"\n",
            "loop does not print the result of reply for every request line",
        ),
        (
            print,
            "    unless true do\n      stdout.putStrLn (reply trimmed)\n    stdout.putStrLn \"{}\"\n",
            "loop does not print the result of reply for every request line",
        ),
        (
            call,
            "  let stdout ← IO.getStdout\n  if false then\n    loop stdin stdout\n  else\n    for _ in [0:120] do\n      stdout.putStrLn \"{}\"\n",
            "main does not hand every request line to loop",
        ),
    ] {
        let oracle = ORACLE.replacen(from, to, 1);
        assert_ne!(oracle, ORACLE);
        let project = toml_project(".", &[("Alpha", ALPHA)], &oracle);
        let Some((ok, json)) = verify(project.path(), None, &[]) else {
            return;
        };
        assert!(!ok, "{oracle}\n{json:#}");
        assert_eq!(json["oracleParity"], "failed", "{json:#}");
        let excerpt = json["failureExcerpt"].as_str().unwrap_or_default();
        assert!(
            excerpt.contains(&format!(
                "{why}, so parity cannot prove that each reply is the evaluator's result unchanged"
            )),
            "{oracle}\n{json:#}"
        );
    }
}

/// Like `verify`, but kills `bluffproof` and fails when it runs past `limit`, so a scan that
/// stops advancing fails the test instead of hanging it.
fn verify_within(root: &Path, limit: std::time::Duration) -> Option<(bool, Value)> {
    let mut command = bluffproof(root)?;
    let out = tempfile::NamedTempFile::new().expect("report file");
    let mut child = command
        .args(["verify", "--require-suites", "--format", "json"])
        .stdout(out.reopen().expect("report handle"))
        .stderr(std::process::Stdio::null())
        .spawn()
        .expect("run verify");
    let started = std::time::Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().expect("poll verify") {
            break status;
        }
        if started.elapsed() > limit {
            child.kill().expect("stop verify");
            child.wait().expect("reap verify");
            panic!("verify did not finish within {limit:?}");
        }
        std::thread::sleep(std::time::Duration::from_millis(200));
    };
    let stdout = fs::read(out.path()).expect("read report");
    let json = serde_json::from_slice(&stdout).unwrap_or_else(|err| {
        panic!("{err}\n{}", String::from_utf8_lossy(&stdout));
    });
    Some((status.success(), json))
}

const VERIFY_LIMIT: std::time::Duration = std::time::Duration::from_secs(900);

#[test]
fn an_unclosed_guillemet_in_an_oracle_string_finishes_verification() {
    let credited = ORACLE
        .replacen(
            "[(\"error\", toJson msg)]",
            "[(\"error «\", toJson msg)]",
            1,
        )
        .replacen(
            "s!\"unknown spec '{other}'\"",
            "s!\"unknown «spec '{other}'\"",
            1,
        );
    assert_ne!(credited, ORACLE);
    let project = toml_project(".", &[("Alpha", ALPHA)], &credited);
    let Some((ok, json)) = verify_within(project.path(), VERIFY_LIMIT) else {
        return;
    };
    assert!(ok, "{json:#}");
    assert_eq!(json["oracleParity"], "passed", "{json:#}");

    let in_loop = ORACLE.replacen(
        "    stdout.putStrLn (reply trimmed)\n",
        "    if trimmed.isEmpty then\n      stdout.putStrLn \"«\"\n    stdout.putStrLn (reply trimmed)\n",
        1,
    );
    assert_ne!(in_loop, ORACLE);
    let project = toml_project(".", &[("Alpha", ALPHA)], &in_loop);
    let (ok, json) = verify_within(project.path(), VERIFY_LIMIT).expect("toolchain");
    assert!(!ok, "{json:#}");
    assert_eq!(json["oracleParity"], "failed", "{json:#}");
    let excerpt = json["failureExcerpt"].as_str().unwrap_or_default();
    assert!(
        excerpt.contains("loop does not print the result of reply for every request line, so parity cannot prove that each reply is the evaluator's result unchanged"),
        "{json:#}"
    );
}

/// The oracle prints `{}` before `main` reads a line, so the first reply is not the evaluator's.
#[test]
fn an_initialize_block_in_the_oracle_entry_fails_verification() {
    let oracle = ORACLE.replacen(
        "partial def loop",
        "initialize do (← IO.getStdout).putStrLn \"{}\"\n\npartial def loop",
        1,
    );
    let project = toml_project(".", &[("Alpha", ALPHA)], &oracle);
    let Some((ok, json)) = verify(project.path(), None, &[]) else {
        return;
    };
    assert!(!ok, "{json:#}");
    let excerpt = json["failureExcerpt"].as_str().unwrap_or_default();
    assert!(
        excerpt.contains("Main.lean:29: forbidden 'initialize'"),
        "{json:#}"
    );
}

#[test]
fn a_read_loop_with_other_binders_is_reported_as_a_shape_mismatch() {
    let oracle = ORACLE.replacen(
        "partial def loop (stdin stdout : IO.FS.Stream)",
        "partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream)",
        1,
    );
    assert_ne!(oracle, ORACLE);
    let project = toml_project(".", &[("Alpha", ALPHA)], &oracle);
    let Some((ok, json)) = verify(project.path(), None, &[]) else {
        return;
    };
    assert!(!ok, "{json:#}");
    assert_eq!(json["oracleParity"], "failed", "{json:#}");
    let excerpt = json["failureExcerpt"].as_str().unwrap_or_default();
    assert!(
        excerpt.contains("loop is not the read loop `bluffproof compile` generates, so parity cannot prove that each reply is the evaluator's result unchanged in formal/Main.lean"),
        "{json:#}"
    );
    assert!(!excerpt.contains("for every request line"), "{json:#}");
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
        .replace("Lean.toJson (evaluate n)", "Lean.toJson (evaluate n + 1)")
        .replace("| .error _ => j", "| .error _ => \"broken\"");
    write(&alpha, &broken);

    let (ok, json) = verify(root, None, &[]).expect("toolchain");
    assert!(!ok, "the rebuilt oracle fails the suite: {json:#}");

    let (ok, json) = verify(root, Some(&stale), &[]).expect("toolchain");
    assert!(!ok, "an override that matches no source fails: {json:#}");
    assert!(
        json["failureExcerpt"]
            .as_str()
            .is_some_and(|excerpt| excerpt.contains("Unset BLUFFPROOF_ORACLE_BIN")),
        "{json:#}"
    );

    let config = CONFIG.replace("require_suites = true\n", "");
    write(&root.join(".bluffproof.toml"), &config);
    let optional = bluffproof(root)
        .expect("toolchain")
        .env("BLUFFPROOF_ORACLE_BIN", &stale)
        .args(["verify", "--format", "json"])
        .output()
        .expect("run verify without required suites");
    let json = report(&optional);
    assert!(optional.status.success(), "the override runs: {json:#}");
    assert!(
        json["oracleOverride"]
            .as_str()
            .is_some_and(|note| note.contains("source not checked")),
        "{json:#}"
    );
    assert_eq!(stamp(root)["complete"], false, "{json:#}");
    write(&root.join(".bluffproof.toml"), CONFIG);

    let (ok, json) = verify(root, None, &[]).expect("toolchain");
    assert!(!ok, "{json:#}");
    let (ok, json) = verify(root, Some(&built), &[]).expect("toolchain");
    assert!(!ok, "the fresh oracle still fails the suite: {json:#}");

    write(&alpha, ALPHA);
    let (ok, json) = verify(root, Some(&built), &[]).expect("toolchain");
    assert!(ok, "{json:#}");
    assert_eq!(stamp(root)["complete"], true, "{json:#}");
}

/// A `lake` that logs each invocation and fails.
#[cfg(unix)]
const LOGGING_LAKE: &str = r#"#!/bin/sh
printf '%s\n' "$*" >> "$BLUFFPROOF_TEST_LAKE_LOG"
exit 1
"#;

#[cfg(unix)]
#[test]
fn a_lakefile_lean_is_rejected_without_running_lake() {
    use std::os::unix::fs::PermissionsExt as _;

    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    fs::create_dir(root.join(".git")).expect("mark the project root");
    write(&root.join("formal/lakefile.lean"), "import Lake\n");
    write(&root.join("formal/lakefile.toml"), LAKEFILE);
    write(
        &root.join("formal/Main.lean"),
        "def main : IO Unit := pure ()\n",
    );
    write(&root.join("formal/Specs/Alpha.lean"), ALPHA);
    write(
        &root.join("formal/Specs/AlphaCheck.lean"),
        "import Specs.Alpha\n\n#print axioms Specs.Alpha.evaluate_id\n",
    );
    let lake = root.join(".elan/bin/lake");
    write(&lake, LOGGING_LAKE);
    fs::set_permissions(&lake, fs::Permissions::from_mode(0o755)).expect("make lake executable");
    let logs = tempfile::tempdir().expect("log directory");
    let log = logs.path().join("lake.log");

    let output = std::process::Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(root)
        // Keeps the test out of the proof cache of whoever runs it.
        .env("CI", "true")
        .env_remove("ELAN_HOME")
        .env_remove("BLUFFPROOF_ELAN_HOME")
        .env("BLUFFPROOF_TEST_LAKE_LOG", &log)
        .args(["verify", "--format", "json"])
        .output()
        .expect("run verify");
    let json = report(&output);
    assert!(!output.status.success(), "{json:#}");
    assert_eq!(json["lakeBuild"], "failed", "{json:#}");
    let excerpt = json["failureExcerpt"].as_str().unwrap_or_default();
    assert!(
        excerpt.contains("formal/lakefile.lean is not supported")
            && excerpt.contains("lake translate-config toml"),
        "{json:#}"
    );
    assert!(!log.exists(), "Lake must not run the configuration");
}

/// Whether the Claude Stop hook lets the agent stop, which it does only for a current stamp here:
/// the project is not a git checkout, so the clean-workspace allowance never applies.
fn stop_allowed(root: &Path) -> bool {
    use std::io::Write as _;
    use std::process::Stdio;

    let mut child = bluffproof(root)
        .expect("toolchain")
        .args(["hook", "--agent", "claude", "--event", "Stop"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("run the Stop hook");
    child
        .stdin
        .take()
        .expect("hook stdin")
        .write_all(serde_json::json!({ "cwd": root }).to_string().as_bytes())
        .expect("write payload");
    let output = child.wait_with_output().expect("read hook output");
    assert!(output.status.success(), "{output:?}");
    let response: Value = serde_json::from_slice(&output.stdout).expect("hook response");
    response.get("decision").is_none()
}

/// `lake` in `formal/` with the toolchain environment `bluffproof` uses.
fn lake(root: &Path) -> std::process::Command {
    let template = bluffproof(root).expect("toolchain");
    let mut lake = std::process::Command::new("lake");
    lake.current_dir(root.join("formal"));
    for (key, value) in template.get_envs() {
        match value {
            Some(value) => lake.env(key, value),
            None => lake.env_remove(key),
        };
    }
    lake
}

#[test]
fn a_rebuilt_custom_build_dir_keeps_the_stamp_current() {
    let project = relocated_project();
    let root = project.path();
    let Some((ok, json)) = verify(root, None, &[]) else {
        return;
    };
    assert!(ok, "{json:#}");
    assert_eq!(stamp(root)["complete"], true);
    assert!(stop_allowed(root), "the stamp is current after verify");

    fs::remove_dir_all(root.join("formal/out")).expect("remove the build directory");
    let rebuilt = lake(root)
        .args(["build", "Specs", "bluffproof-oracle", "«+Worker»"])
        .output()
        .expect("run lake build");
    assert!(rebuilt.status.success(), "{rebuilt:?}");
    let built = |path: &str| root.join("formal/out").join(path).is_file();
    let exe = |name: &str| format!("bin/{name}{}", std::env::consts::EXE_SUFFIX);
    assert!(built("lib/lean/Specs/Alpha.olean") && built("ir/Specs/Alpha.c"));
    assert!(built(&exe("bluffproof-oracle")) && built(&exe("+Worker")));
    let shared = std::env::consts::DLL_EXTENSION;
    assert!(stop_allowed(root), "a rebuild keeps the stamp current");

    for data in [
        "lib/cases.olean".to_owned(),
        format!("lib/lean/formal_Worker.{shared}"),
        "lib/lean/Specs/Alpha.olean.rsp".to_owned(),
    ] {
        let path = root.join("formal/out").join(&data);
        write(&path, "[1]");
        assert!(
            !stop_allowed(root),
            "{data} is a file Lake does not account for, so it is an input"
        );
        fs::remove_file(&path).expect("remove the data file");
        assert!(stop_allowed(root));
    }
}

/// A `buildDir` named like a directory the fingerprint skips is still walked: Lake outputs in it
/// are left out and every other file in it is an input.
#[test]
fn a_build_dir_named_target_keeps_its_data_files_inputs() {
    let project = relocated_project();
    let root = project.path();
    write(
        &root.join("formal/lakefile.toml"),
        &LAKEFILE.replace("buildDir = \"out\"", "buildDir = \"target\""),
    );
    let cases = "formal/target/lib/cases.json";
    write(&root.join(cases), "[1]\n");
    write(
        &root.join("parity.sh"),
        &format!("cat {cases} >/dev/null\n{PARITY_SUITE}"),
    );
    let Some((ok, json)) = verify(root, None, &[]) else {
        return;
    };
    assert!(ok, "{json:#}");
    assert_eq!(stamp(root)["lake_outputs"]["build_dir"], "formal/target");
    assert!(stop_allowed(root), "the stamp is current after verify");
    let rebuilt = lake(root)
        .args(["build", "Specs", "bluffproof-oracle", "«+Worker»"])
        .output()
        .expect("run lake build");
    assert!(rebuilt.status.success(), "{rebuilt:?}");
    assert!(stop_allowed(root), "a rebuild keeps the stamp current");

    write(&root.join(cases), "[2]\n");
    assert!(
        !stop_allowed(root),
        "editing {cases} after verify is noticed"
    );
    write(&root.join(cases), "[1]\n");
    assert!(stop_allowed(root));

    let path = root.join(STAMP);
    let current = stamp(root);
    let mut older = current.clone();
    older
        .as_object_mut()
        .expect("stamp object")
        .remove("verifier");
    fs::write(&path, older.to_string()).expect("write an older stamp");
    assert!(
        !stop_allowed(root),
        "a stamp without the verifier identity is stale"
    );
    let mut earlier = current.clone();
    earlier["verifier"]["rules"] = serde_json::json!(0);
    fs::write(&path, earlier.to_string()).expect("write an earlier rules stamp");
    assert!(!stop_allowed(root), "a stamp from earlier rules is stale");
    fs::write(&path, current.to_string()).expect("restore the stamp");
    assert!(stop_allowed(root));
}

#[test]
fn a_data_file_named_like_a_lake_artifact_is_an_input() {
    let project = relocated_project();
    let root = project.path();
    let data = [
        "formal/out/lib/cases.olean",
        "formal/out/lib/lean/cases.json.trace",
        "formal/out/bin/table",
    ];
    for file in data {
        write(&root.join(file), "\u{7f}ELF [1]\n");
    }
    let reads = data.map(|file| format!("cat {file} >/dev/null\n")).concat();
    write(&root.join("parity.sh"), &format!("{reads}{PARITY_SUITE}"));
    let Some((ok, json)) = verify(root, None, &[]) else {
        return;
    };
    assert!(ok, "{json:#}");
    assert!(stop_allowed(root));
    for file in data {
        write(&root.join(file), "\u{7f}ELF [2]\n");
        assert!(
            !stop_allowed(root),
            "editing {file} after verify is noticed"
        );
        write(&root.join(file), "\u{7f}ELF [1]\n");
        assert!(stop_allowed(root));
    }

    for file in data {
        write(
            &root.join("parity.sh"),
            &format!("{reads}{PARITY_SUITE}printf x >> {file}\n"),
        );
        let (ok, json) = verify(root, None, &[]).expect("toolchain");
        assert!(!ok, "{file}: {json:#}");
        assert!(
            json["failureExcerpt"].as_str().is_some_and(|excerpt| {
                excerpt.contains("inputs changed during verification")
                    && excerpt.contains(&format!("`{file}` (in the Lake buildDir `formal/out`"))
            }),
            "{file}: {json:#}"
        );
    }
}

/// An executable that records in `marker` that it ran, and answers every request wrongly.
fn plant_program(path: &Path, marker: &Path) {
    use std::os::unix::fs::PermissionsExt as _;
    let script = format!(
        "#!/bin/sh\ntouch '{}'\nwhile read -r line; do echo '{{\"planted\":1}}'; done\n",
        marker.display()
    );
    let _ = fs::remove_file(path);
    write(path, &script);
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).expect("make executable");
}

#[test]
fn a_fresh_run_uses_no_build_output_and_no_toolchain_of_the_project() {
    let project = toml_project(".", &[("Alpha", ALPHA)], ORACLE);
    let root = project.path();
    // An oracle that answers wrongly fails this suite.
    let suite = PARITY_SUITE.replace(
        "rm -r \"$scratch\"",
        "[ \"$(grep -c '\"n\"' \"$scratch/replies\")\" -eq 120 ]\nrm -r \"$scratch\"",
    );
    assert_ne!(suite, PARITY_SUITE);
    write(&root.join("parity.sh"), &suite);
    let Some((ok, json)) = verify(root, None, &[]) else {
        return;
    };
    assert!(ok, "{json:#}");

    // Lake would keep a planted oracle, so a normal run removes it and links again.
    let marker = tempfile::tempdir().expect("marker directory");
    let oracle_ran = marker.path().join("oracle");
    let build = root.join("formal/.lake/build");
    let oracle = build.join("bin/bluffproof-oracle");
    plant_program(&oracle, &oracle_ran);
    let (ok, json) = verify(root, None, &[]).expect("toolchain");
    assert!(ok && !oracle_ran.exists(), "{json:#}");
    plant_program(&oracle, &oracle_ran);

    let olean = build.join("lib/lean/Specs/Alpha.olean");
    let trace = build.join("lib/lean/Specs/Alpha.trace");
    assert!(olean.is_file() && trace.is_file(), "Lake moved its output");
    fs::write(&olean, "planted").expect("plant a module");
    fs::write(&trace, "planted").expect("plant a trace");
    let lake_ran = marker.path().join("lake");
    for tool in ["lake", "lean"] {
        plant_program(&root.join(".elan/bin").join(tool), &lake_ran);
    }
    let before = fs::read(&oracle).expect("planted oracle");
    let home = ["BLUFFPROOF_ELAN_HOME", "ELAN_HOME"]
        .iter()
        .find_map(std::env::var_os);
    let mut command = bluffproof(root).expect("toolchain");
    command.env_remove("BLUFFPROOF_ELAN_HOME");
    if let Some(home) = home {
        command.env("ELAN_HOME", home);
    }
    let output = command
        .args(["verify", "--fresh", "--require-suites", "--format", "json"])
        .output()
        .expect("run verify --fresh");
    let json = report(&output);
    assert!(output.status.success(), "{json:#}");
    assert_eq!(json["oracleParity"], "passed", "{json:#}");
    assert!(!oracle_ran.exists(), "the planted oracle ran");
    assert!(!lake_ran.exists(), "the planted Lean tools ran");
    assert_eq!(fs::read(&oracle).expect("oracle"), before);
    assert_eq!(fs::read(&olean).expect("module"), b"planted");
    assert_eq!(fs::read(&trace).expect("trace"), b"planted");
}

#[test]
fn a_fresh_run_reports_a_broken_proof_in_the_project_file() {
    let broken = ALPHA.replace("evaluate n = n :=", "evaluate n = n + 1 :=");
    assert_ne!(broken, ALPHA);
    let project = toml_project(".", &[("Alpha", &broken)], ORACLE);
    let Some(mut command) = bluffproof(project.path()) else {
        return;
    };
    // Lake names the copy with the links to it resolved, such as `/var` on macOS.
    let temporary = tempfile::tempdir().expect("temporary directory");
    let link = temporary.path().join("link");
    fs::create_dir(temporary.path().join("real")).expect("directory");
    std::os::unix::fs::symlink("real", &link).expect("link");
    let output = command
        .args(["verify", "--fresh", "--format", "json"])
        .env("TMPDIR", &link)
        .output()
        .expect("run verify --fresh");
    let json = report(&output);
    assert!(!output.status.success(), "{json:#}");
    assert_eq!(json["lakeBuild"], "failed", "{json:#}");
    let text = json.to_string();
    assert!(!text.contains("bluffproof-fresh"), "{json:#}");
    assert!(!project.path().join("formal/.lake/build").exists());
}

#[test]
fn a_fresh_run_rejects_a_tampered_generated_parity_harness() {
    let project = tempfile::tempdir().expect("bdd project");
    let root = project.path();
    let Some(mut compile) = bluffproof(root) else {
        return;
    };
    write(
        &root.join("specs/01-shipping.feature.md"),
        "# Feature: Shipping\n\n## Rule: Large orders ship free\n\n### Scenario: Large order\n\n* Given total is 2500\n* Then fee is 0\n\n### Scenario: Small order\n\n* Given total is 40\n* Then fee is 7\n",
    );
    write(&root.join("formal/lean-toolchain"), &toolchain());
    write(
        &root.join(".bluffproof.toml"),
        "[suites.Python]\ncommand = [\"python3\", \"-m\", \"unittest\", \"discover\", \"-s\", \"tests\"]\n",
    );
    let compiled = compile
        .args(["compile", "--no-agents", "--lang", "python"])
        .output()
        .expect("run compile");
    assert!(compiled.status.success(), "{compiled:?}");

    let spec = root.join("formal/Specs/Shipping.lean");
    let mut lean = fs::read_to_string(&spec).expect("compiled module");
    for (begin, end, replacement) in [
        (
            "def evaluate",
            "-- BEGIN GENERATED WIRE",
            "def evaluate (input : SpecInput) : SpecOutput :=\n  { fee := if input.total ≥ 100 then 0 else 7 }",
        ),
        (
            "theorem rule_1",
            "end Specs.Shipping",
            "theorem rule_1_large_orders_ship_free (input : SpecInput) :\n    (evaluate input).fee = 0 ↔ input.total ≥ 100 := by\n  simp only [evaluate]\n  split <;> simp_all",
        ),
    ] {
        let start = lean.find(begin).expect(begin);
        let finish = lean.rfind(end).expect(end);
        lean.replace_range(start..finish, &format!("{replacement}\n\n"));
    }
    write(&spec, &lean);

    let harness_path = root.join("tests/test_01_shipping_oracle.py");
    let mut harness = fs::read_to_string(&harness_path).expect("read generated harness");
    let adapter_start = harness.find("def evaluate").expect("adapter");
    let adapter_end = harness
        .find("# BEGIN GENERATED PARITY TESTS")
        .expect("tests block");
    harness.replace_range(
        adapter_start..adapter_end,
        "def evaluate(value):\n    return {\"fee\": 0 if value[\"total\"] >= 100 else 7}\n\n",
    );
    let tampered = harness.replace(
        "# BEGIN GENERATED PARITY HARNESS\n",
        "# BEGIN GENERATED PARITY HARNESS\nTAMPERED = True\n",
    );
    assert_ne!(tampered, harness);
    write(&harness_path, &tampered);

    for extra in [&["--proof-only"][..], &["--require-suites"][..]] {
        let mut cmd = bluffproof(root).expect("toolchain");
        cmd.args(["verify", "--fresh", "--format", "json"])
            .args(extra);
        let output = cmd.output().expect("run verify --fresh");
        let json = report(&output);
        assert!(!output.status.success(), "{extra:?}: {json:#}");
        assert_eq!(
            json["diagnostics"][0]["stage"], "specDiscovery",
            "{extra:?}: {json:#}"
        );
        assert_eq!(
            json["diagnostics"][0]["code"], "BP102",
            "{extra:?}: {json:#}"
        );
        let rendered = json.to_string();
        assert!(!rendered.contains("bluffproof-fresh"), "{json:#}");
        assert!(rendered.contains("test_01_shipping_oracle.py"), "{json:#}");
    }
}
