//! Project scaffolding (`bluffproof init`), Lean templates, and slug/path helpers.

use std::fs;
use std::path::{Path, PathBuf};

use serde_json::Value;

use super::targets::lake_name;
use crate::project_fs::ProjectRoot;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum InstallScope {
    Local,
    Global,
}

pub(crate) const DEFAULT_LEAN_TOOLCHAIN: &str = "leanprover/lean4:v4.36.0\n";
pub(crate) const ORACLE_WIRE_TEMPLATE: &str = include_str!("../oracle_wire_template.lean");
pub(crate) const LAKEFILE_TEMPLATE: &str = "\
name = \"formal\"
defaultTargets = [\"Specs\", \"bluffproof-oracle\"]

[[lean_lib]]
name = \"Specs\"

[[lean_exe]]
name = \"bluffproof-oracle\"
root = \"Main\"
";

pub(crate) const EMPTY_LAKE_MANIFEST: &str = r#"{"version": "1.3.0",
 "packagesDir": ".lake/packages",
 "packages": [],
 "name": "formal",
 "lakeDir": ".lake",
 "fixedToolchain": false}
"#;

pub(crate) fn is_valid_slug(slug: &str) -> bool {
    let mut chars = slug.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_lowercase() || first.is_ascii_digit()) || slug.len() > 80 {
        return false;
    }
    chars.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-' || c == '_')
        && slug != "oracle-wire"
        && slug != "oracle_wire"
}

pub(crate) fn render_dispatch_arm(slug: &str, short_slug: &str, pascal: &str) -> String {
    if short_slug == slug {
        format!("| \"{slug}\" => Specs.{pascal}.evalWireJson inputJson")
    } else {
        format!("| \"{short_slug}\" | \"{slug}\" => Specs.{pascal}.evalWireJson inputJson")
    }
}

pub(crate) fn render_main_lean_template(dispatch_arm: &str, pascal: &str) -> String {
    format!(
        "\
import Lean.Data.Json
import Specs.OracleWire
import Specs.{pascal}

open Lean
open Specs.OracleWire

private def dispatchSpec (slug : String) (inputJson : Json) : Except String Json :=
  match slug with
  {dispatch_arm}
  | other => Except.error s!\"unknown spec '{{other}}'\"

private def processPayload (j : Json) : Except String Json := do
  checkExactKeys \"envelope\" [\"spec\", \"input\"] j
  let specJson ← getObjField \"envelope\" \"spec\" j
  let slug ← specJson.getStr?
  let inputJson ← getObjField \"envelope\" \"input\" j
  dispatchSpec slug inputJson

private def processLine (line : String) : String :=
  let outcome : Except String Json := do
    validateRawNumberTokens false line
    let j ← Json.parse line
    processPayload j
  match outcome with
  | Except.ok out => out.compress
  | Except.error msg => (Json.mkObj [(\"error\", toJson msg)]).compress

private partial def loop (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    pure ()
  else
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then
      stdout.putStrLn (Json.mkObj [(\"error\", toJson \"empty request line\")]).compress
      stdout.flush
    else
      stdout.putStrLn (processLine trimmed)
      stdout.flush
    loop stdin stdout

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  loop stdin stdout
"
    )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum InitLanguage {
    Rust,
    TypeScript,
    Python,
    /// Only for features. Its test is an adapter, which a hand-written spec cannot use.
    Go,
}

impl std::str::FromStr for InitLanguage {
    type Err = String;

    fn from_str(lang: &str) -> Result<Self, Self::Err> {
        match lang {
            "rust" => Ok(Self::Rust),
            "ts" => Ok(Self::TypeScript),
            "python" => Ok(Self::Python),
            "go" => Ok(Self::Go),
            _ => Err(format!(
                "unknown --lang {lang:?}; expected rust, ts, python, or go"
            )),
        }
    }
}

const RUST_PARITY_TEMPLATE: &str = r##"use std::fs::OpenOptions;
use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};
use std::sync::mpsc;
use std::time::Duration;

fn evaluate(value: u64) -> String {
    format!(r#"{{"result":{value}}}"#)
}

#[test]
fn matches_lean_oracle() {
    let Some(bin) = std::env::var_os("BLUFFPROOF_ORACLE_BIN") else {
        return;
    };
    let mut oracle = Command::new(bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("start Lean oracle");
    let mut requests = oracle.stdin.take().expect("oracle stdin");
    let stdout = BufReader::new(oracle.stdout.take().expect("oracle stdout"));
    let (send, replies) = mpsc::channel();
    std::thread::spawn(move || {
        for reply in stdout.lines().map_while(Result::ok) {
            if send.send(reply).is_err() {
                break;
            }
        }
    });
    // `bluffproof verify` names this file and compares every line in it with the oracle.
    let mut report = std::env::var_os("BLUFFPROOF_PARITY_REPORT").map(|path| {
        OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .expect("open parity report")
    });
    for value in (0_u64..99).chain([9_007_199_254_740_991]) {
        let input = format!(r#""spec":"@slug@","input":{{"value":{value}}}"#);
        writeln!(requests, "{{{input}}}").expect("write oracle request");
        let expected = replies
            .recv_timeout(Duration::from_secs(30))
            .unwrap_or_else(|err| {
                let _ = oracle.kill();
                panic!("no oracle reply for input {value} within 30 seconds: {err}")
            });
        let actual = evaluate(value);
        if let Some(report) = &mut report {
            writeln!(report, r#"{{{input},"actual":{actual}}}"#).expect("write parity report");
        }
        assert_eq!(expected, actual, "counterexample input: {value}");
    }
    drop(requests);
    assert!(oracle.wait().expect("wait for oracle").success());
}
"##;

const TYPESCRIPT_PARITY_TEMPLATE: &str = r#"import { spawnSync } from "node:child_process";
import { appendFileSync } from "node:fs";
import { expect, test } from "vitest";

const ORACLE_TIMEOUT_MS = 30_000;

function evaluate(value: number) {
  return { result: value };
}

// The test limit is longer than the oracle limit, so a hang names the input that caused it.
test.skipIf(!process.env.BLUFFPROOF_ORACLE_BIN)("matches the Lean oracle", { timeout: 60_000 }, () => {
  const values = [...Array.from({ length: 99 }, (_, index) => index), Number.MAX_SAFE_INTEGER];
  const input = values.map(value => JSON.stringify({ spec: "@slug@", input: { value } })).join("\n");
  const oracle = spawnSync(process.env.BLUFFPROOF_ORACLE_BIN!, [], {
    input: input + "\n",
    encoding: "utf8",
    timeout: ORACLE_TIMEOUT_MS,
  });
  const replies = (oracle.stdout ?? "").split("\n").slice(0, -1);
  if (oracle.error) {
    throw new Error(`no oracle reply for input ${values[replies.length]}: ${oracle.error.message}`);
  }
  expect(oracle.status, oracle.stderr).toBe(0);
  const responses = replies.map(line => JSON.parse(line));
  expect(responses).toHaveLength(values.length);
  for (const [index, value] of values.entries()) {
    const actual = evaluate(value);
    // `bluffproof verify` names this file and compares every line in it with the oracle.
    if (process.env.BLUFFPROOF_PARITY_REPORT) {
      const row = JSON.stringify({ spec: "@slug@", input: { value }, actual });
      appendFileSync(process.env.BLUFFPROOF_PARITY_REPORT, row + "\n");
    }
    expect(actual, `counterexample input: ${value}`).toEqual(responses[index]);
  }
});
"#;

const PYTHON_PARITY_TEMPLATE: &str = r#"import json
import os
import subprocess

import pytest

ORACLE_TIMEOUT_SECONDS = 30


def evaluate(value):
    return {"result": value}


def _mismatch(value, expected, actual):
    return f"counterexample input: {value}\nexpected: {expected}\nactual: {actual}"


def _record(value, actual):
    # `bluffproof verify` names this file and compares every line in it with the oracle.
    path = os.environ.get("BLUFFPROOF_PARITY_REPORT")
    if path:
        row = {"spec": "@slug@", "input": {"value": value}, "actual": actual}
        with open(path, "a", encoding="utf-8") as report:
            report.write(json.dumps(row) + "\n")


def test_matches_lean_oracle():
    binary = os.environ.get("BLUFFPROOF_ORACLE_BIN")
    if not binary:
        pytest.skip("run bluffproof verify to supply the Lean oracle")
    values = [*range(99), 9_007_199_254_740_991]
    requests = [json.dumps({"spec": "@slug@", "input": {"value": value}}) for value in values]
    try:
        oracle = subprocess.run(
            [binary],
            input=("\n".join(requests) + "\n").encode(),
            stdout=subprocess.PIPE,
            check=True,
            timeout=ORACLE_TIMEOUT_SECONDS,
        )
    except subprocess.TimeoutExpired as error:
        answered = (error.stdout or b"").count(b"\n")
        raise AssertionError(f"no oracle reply for input {values[answered]}: {error}") from None
    responses = [json.loads(line) for line in oracle.stdout.splitlines()]
    assert len(responses) == len(values)
    for expected, value in zip(responses, values):
        actual = evaluate(value)
        _record(value, actual)
        assert expected == actual, _mismatch(value, expected, actual)
        assert type(actual.get("result")) is int, _mismatch(value, expected, actual)
"#;

fn scaffold_parity(
    repo_root: &Path,
    slug: &str,
    language: InitLanguage,
) -> Result<(PathBuf, String), String> {
    let snake = slug.replace('-', "_");
    let (path, template) = match language {
        InitLanguage::Rust => (format!("tests/{snake}_oracle.rs"), RUST_PARITY_TEMPLATE),
        InitLanguage::TypeScript => (
            format!("tests/{snake}.oracle.test.ts"),
            TYPESCRIPT_PARITY_TEMPLATE,
        ),
        InitLanguage::Python => (
            format!("tests/test_{snake}_oracle.py"),
            PYTHON_PARITY_TEMPLATE,
        ),
        InitLanguage::Go => {
            return Err(format!(
                "error: Go needs a Gherkin feature. Run `bluffproof init {slug} --bdd --lang go`."
            ));
        }
    };
    Ok((repo_root.join(path), template.replace("@slug@", slug)))
}

/// The Lean module name `init` scaffolds for `slug`, or the usage error to print.
fn init_module_name(slug: &str) -> Result<String, String> {
    if !is_valid_slug(slug) {
        return Err(format!(
            "error: invalid spec slug '{slug}'; expected lowercase [0-9a-z][0-9a-z_-]* (not 'oracle-wire')"
        ));
    }
    let pascal = to_pascal_case(strip_numeric_prefix(slug));
    if pascal.is_empty()
        || pascal == "OracleWire"
        || pascal.starts_with(|c: char| c.is_ascii_digit())
    {
        return Err(format!(
            "error: slug '{slug}' does not yield a valid Lean module name"
        ));
    }
    Ok(pascal)
}

pub(crate) fn run_init(repo_root: &Path, slug: &str, language: InitLanguage) -> i32 {
    let planned = init_module_name(slug)
        .and_then(|pascal| Ok((pascal, scaffold_parity(repo_root, slug, language)?)));
    let (pascal, (parity_path, parity_content)) = match planned {
        Ok(planned) => planned,
        Err(err) => {
            eprintln!("{err}");
            return 2;
        }
    };
    let formal_dir = repo_root.join("formal");
    let specs_entry_path = formal_dir.join("Specs.lean");
    let main_entry_path = formal_dir.join("Main.lean");
    let dispatch_arm = render_dispatch_arm(slug, strip_numeric_prefix(slug), &pascal);
    let rendered = render_init_templates(&pascal, &dispatch_arm);
    let manifest_path = formal_dir.join("lake-manifest.json");
    let spec_path = repo_root.join(format!("specs/{slug}.md"));
    let lean_spec_path = formal_dir.join(format!("Specs/{pascal}.lean"));
    let lean_check_path = formal_dir.join(format!("Specs/{pascal}Check.lean"));
    let files: [(&Path, &str); 10] = [
        (&formal_dir.join("lean-toolchain"), DEFAULT_LEAN_TOOLCHAIN),
        (&formal_dir.join("lakefile.toml"), LAKEFILE_TEMPLATE),
        (&manifest_path, EMPTY_LAKE_MANIFEST),
        (
            &formal_dir.join("Specs/OracleWire.lean"),
            ORACLE_WIRE_TEMPLATE,
        ),
        (&specs_entry_path, &rendered.specs_entry),
        (&main_entry_path, &rendered.main_entry),
        (&spec_path, &rendered.spec_doc),
        (&lean_spec_path, &rendered.lean_spec),
        (&lean_check_path, &rendered.lean_check),
        (&parity_path, &parity_content),
    ];
    let Ok((created, existing)) = write_init_files(repo_root, &files) else {
        return 1;
    };
    report_init_outcome(
        repo_root,
        slug,
        &pascal,
        &dispatch_arm,
        (&created, &existing),
        (&specs_entry_path, &main_entry_path, &parity_path),
    );
    0
}

struct InitTemplates {
    specs_entry: String,
    main_entry: String,
    spec_doc: String,
    lean_spec: String,
    lean_check: String,
}

fn render_init_templates(pascal: &str, dispatch_arm: &str) -> InitTemplates {
    InitTemplates {
        specs_entry: format!(
            "import Specs.OracleWire\nimport Specs.{pascal}\nimport Specs.{pascal}Check\n"
        ),
        main_entry: render_main_lean_template(dispatch_arm, pascal),
        spec_doc: format!(
            "# Spec: {pascal}\n\n**Status:** Draft\n**Module:** `formal/Specs/{pascal}.lean`.\n\n## Context\n\nDescribe the state-machine problem and the boundary cases this spec pins.\n\n## Wire contract\n\nUnsigned integers in `0 .. 9007199254740991`, `camelCase` keys.\n\n- `SpecInput`: `{{\"value\": uint}}`\n- `SpecOutput`: `{{\"result\": uint}}`\n\n## Rules\n\n- **Rule 1:** Output `result` equals `value`.\n\n## Acceptance tests\n\n### Scenario: Identity round trip\n\n```text\nGiven value = 3\nWhen  evaluating SpecInput\nThen  result = 3\n```\n"
        ),
        lean_spec: format!(
            "import Lean.Data.Json\nimport Specs.OracleWire\n\nnamespace Specs.{pascal}\n\nopen Lean (FromJson Json ToJson)\n\nstructure SpecInput where\n  value : Nat\n  deriving Repr, DecidableEq, FromJson, ToJson\n\nstructure SpecOutput where\n  result : Nat\n  deriving Repr, DecidableEq, FromJson, ToJson\n\ndef evaluate (input : SpecInput) : SpecOutput :=\n  {{ result := input.value }}\n\ndef evalWireJson (j : Json) : Except String Json := do\n  OracleWire.checkExactKeys \"payload\" [\"value\"] j\n  let input ← Lean.fromJson? (α := SpecInput) j\n  OracleWire.checkSafeNat \"payload.value\" input.value\n  let output := evaluate input\n  OracleWire.checkSafeNat \"output.result\" output.result\n  pure (Lean.toJson output)\n\nexample : evaluate {{ value := 3 }} = {{ result := 3 }} := by\n  decide\n\ntheorem evaluate_identity (x : SpecInput) : (evaluate x).result = x.value := by\n  rfl\n\nend Specs.{pascal}\n"
        ),
        lean_check: format!(
            "import Specs.{pascal}\n\n#print axioms Specs.{pascal}.evaluate_identity\n"
        ),
    }
}

fn write_init_files<'a>(
    repo_root: &Path,
    files: &[(&'a Path, &str)],
) -> Result<(Vec<&'a Path>, Vec<&'a Path>), ()> {
    let project = ProjectRoot::new(repo_root);
    let mut created = Vec::new();
    let mut existing = Vec::new();
    for &(path, content) in files {
        match project.write_new(path, content) {
            Ok(true) => created.push(path),
            Ok(false) => existing.push(path),
            Err(err) => {
                eprintln!("{err}");
                return Err(());
            }
        }
    }
    Ok((created, existing))
}

fn report_init_outcome(
    repo_root: &Path,
    slug: &str,
    pascal: &str,
    dispatch_arm: &str,
    (created, existing): (&[&Path], &[&Path]),
    (specs_entry_path, main_entry_path, parity_path): (&Path, &Path, &Path),
) {
    if !created.is_empty() {
        println!("Created for {slug}: {}", display_paths(created));
    }
    if !existing.is_empty() {
        println!("Skipped existing files: {}", display_paths(existing));
    }
    let mut next_steps = Vec::new();
    if existing.contains(&specs_entry_path) {
        next_steps.push(format!(
            "Add `import Specs.{pascal}` and `import Specs.{pascal}Check` to formal/Specs.lean"
        ));
    }
    if existing.contains(&main_entry_path) {
        next_steps.push(format!("Add `import Specs.{pascal}` to formal/Main.lean."));
        next_steps.push(format!(
            "Add `{dispatch_arm}` to the dispatch in formal/Main.lean."
        ));
    }
    next_steps.push(String::from(
        "Run `bluffproof verify --proof-only` to check the Lean proofs first.",
    ));
    next_steps.push(format!(
        "Call your implementation from {} and run `bluffproof verify --require-suites`.",
        parity_path
            .strip_prefix(repo_root)
            .unwrap_or(parity_path)
            .display()
    ));
    println!("Next steps:");
    for (idx, step) in next_steps.iter().enumerate() {
        println!("  {}. {step}", idx + 1);
    }
}

fn display_paths(paths: &[&Path]) -> String {
    paths
        .iter()
        .map(|path| path.display().to_string())
        .collect::<Vec<_>>()
        .join(", ")
}

pub(crate) fn strip_numeric_prefix(slug: &str) -> &str {
    if let Some((prefix, rest)) = slug.split_once(['-', '_'])
        && !prefix.is_empty()
        && prefix.chars().all(|c| c.is_ascii_digit())
        && !rest.is_empty()
    {
        return rest;
    }
    slug
}

pub(crate) fn canonical_target(path: &Path) -> Option<PathBuf> {
    path.ancestors().find_map(|ancestor| {
        let target = fs::canonicalize(ancestor).ok()?;
        let suffix = path.strip_prefix(ancestor).ok()?;
        Some(if suffix.as_os_str().is_empty() {
            target
        } else {
            target.join(suffix)
        })
    })
}

pub(crate) fn create_dir_all_for(file_path: &Path) -> Result<(), String> {
    if let Some(parent) = file_path.parent() {
        fs::create_dir_all(parent)
            .map_err(|err| format!("failed creating {}: {err}", parent.display()))?;
    }
    Ok(())
}

pub(crate) fn to_pascal_case(slug: &str) -> String {
    slug.split(['-', '_'])
        .filter(|part| !part.is_empty())
        .map(|part| {
            let mut chars = part.chars();
            match chars.next() {
                Some(first) => {
                    let mut out = first.to_uppercase().to_string();
                    out.push_str(chars.as_str());
                    out
                }
                None => String::new(),
            }
        })
        .collect()
}

/// Writes the manifest Lake would create on its first build of a package without dependencies,
/// so that build does not change the verification inputs.
pub(super) fn materialize_empty_lake_manifest(
    root: &Path,
    lakefile: Option<&toml::Table>,
) -> Result<(), String> {
    let path = root.join("formal/lake-manifest.json");
    let Some(lakefile) = lakefile.filter(|lakefile| !lakefile.contains_key("require")) else {
        return Ok(());
    };
    let name = lakefile
        .get("name")
        .and_then(toml::Value::as_str)
        .and_then(lake_name)
        .and_then(|parts| match parts.as_slice() {
            [only]
                if only
                    .chars()
                    .all(|ch| ch.is_ascii_alphanumeric() || ch == '_') =>
            {
                Some(only.clone())
            }
            _ => None,
        });
    // How Lake records an escaped or non-identifier package name is not modelled, so such a
    // package keeps the template name.
    let name = name.unwrap_or_else(|| String::from("formal"));
    if !path.exists() {
        ProjectRoot::new(root).write_new(&path, &empty_lake_manifest(&name)?)?;
    }
    Ok(())
}

/// `EMPTY_LAKE_MANIFEST` with the package `name`, set as a JSON field so a change to the
/// template's layout cannot silently keep the template name.
pub(super) fn empty_lake_manifest(name: &str) -> Result<String, String> {
    let mut manifest: Value = serde_json::from_str(EMPTY_LAKE_MANIFEST)
        .map_err(|err| format!("invalid empty Lake manifest template: {err}"))?;
    let field = manifest
        .get_mut("name")
        .ok_or("the empty Lake manifest template has no `name` field")?;
    *field = Value::from(name);
    serde_json::to_string_pretty(&manifest)
        .map(|text| text + "\n")
        .map_err(|err| format!("serializing the empty Lake manifest: {err}"))
}
