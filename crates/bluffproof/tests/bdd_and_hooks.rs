mod lean_support;

use std::collections::BTreeSet;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Output, Stdio};

use serde_json::{Value, json};
use tempfile::TempDir;

const SIMPLE: &str = "\
@slug(01-example)
Feature: Round trip
  Rule: Preserve the input
    Scenario: Return zero
      Given value is 0
      When evaluated
      Then result is 0
";

const SIMPLE_MARKDOWN: &str = "\
`@slug(01-example)`
# Feature: Round trip
## Rule: Preserve the input
### Scenario: Return zero
- Given value is 0
- When evaluated
- Then result is 0
";

const NESTED: &str = r#"
@slug(01-example) @enum(status: ok, rate-limited)
Feature: Round trip
  Rule: Preserve the input
    Scenario Outline: Return <number>
      Given an input
        """json
        {"data":{"numbers":[[<number>]],"name":"test","status":"rate-limited"}}
        """
      When evaluated
      Then an output
        | field | value |
        | result | <number> |

      Examples:
        | number |
        | 0 |
        | 9007199254740991 |
"#;

fn cli(root: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_bluffproof"));
    command
        .current_dir(root)
        // Keeps the test out of the proof cache of whoever runs it.
        .env("CI", "true")
        .env_remove("BLUFFPROOF_ELAN_HOME")
        .env_remove("BLUFFPROOF_ORACLE_BIN")
        .env_remove("LEAN_ORACLE_BIN");
    command
}

fn run(root: &Path, args: &[&str]) -> Output {
    cli(root).args(args).output().expect("run Bluffproof")
}

fn succeeded(output: &Output) {
    assert!(
        output.status.success(),
        "status: {}, stdout: {}, stderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn error(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

fn setup(feature: &str) -> TempDir {
    let root = tempfile::tempdir().expect("create project");
    fs::create_dir(root.path().join("specs")).expect("create specs directory");
    fs::write(root.path().join("specs/01-example.feature"), feature).expect("write fixture");
    root
}

fn text(root: &Path, path: &str) -> String {
    fs::read_to_string(root.join(path)).expect("read test project file")
}

#[test]
fn compiler_checks_drift_and_preserves_models_proofs_and_tests() {
    let project = setup(NESTED);
    let root = project.path();
    let lean = "formal/Specs/Example.lean";
    let check = run(root, &["compile", "--check"]);
    assert_eq!(check.status.code(), Some(10));
    assert!(error(&check).contains("bluffproof compile"));
    assert!(!root.join("formal").exists());

    succeeded(&run(
        root,
        &["compile", "specs/01-example.feature", "--no-agents"],
    ));
    let generated = text(root, lean);
    assert!(generated.contains("OracleWire.requireStrField \"payload.data\" \"status\""));
    assert!(generated.contains("OracleWire.requireStrField \"payload.data\" \"name\""));
    assert!(generated.contains("OracleWire.getArrElems \"payload.data.numbers[]\""));
    assert!(generated.contains("OracleWire.checkSafeNat \"payload.data.numbers[][]\""));
    assert!(generated.contains("SpecInput_Data_Status_Enum.«rate-limited»"));
    assert!(generated.contains("-- Scenario: Return 9007199254740991"));
    assert!(!root.join("AGENTS.md").exists());
    succeeded(&run(root, &["compile", "--check"]));

    let custom = generated
        .replace(
            "  def evaluate",
            "  -- Keep this model note\n  def evaluate",
        )
        .replace("  sorry\n", "  -- Keep this theorem note\n  rfl\n");
    fs::write(root.join(lean), custom).expect("edit model and theorem");
    let tests = root.join("tests/01_example_oracle.rs");
    fs::write(&tests, "// Production binding\n").expect("write custom parity harness");
    let feature = format!(
        "{}\n  Rule: The output is a safe number\n",
        NESTED.replace("| 0 |", "| 1 |")
    );
    fs::write(root.join("specs/01-example.feature"), feature).expect("change scenario and rule");

    let drift = run(root, &["compile", "--check"]);
    assert_eq!(drift.status.code(), Some(10));
    assert!(error(&drift).contains("out of sync"));
    let missing_markers = run(root, &["compile", "--no-agents"]);
    assert_eq!(missing_markers.status.code(), Some(10));
    assert!(error(&missing_markers).contains("compile --force-tests"));
    assert_eq!(
        text(root, "tests/01_example_oracle.rs"),
        "// Production binding\n"
    );
    succeeded(&run(root, &["compile", "--no-agents", "--force-tests"]));
    let recompiled = text(root, lean);
    assert!(recompiled.contains("-- Scenario: Return 1\n"));
    assert!(!recompiled.contains("-- Scenario: Return 0\n"));
    assert!(recompiled.contains("  -- Keep this model note\n  def evaluate"));
    assert!(recompiled.contains("  -- Keep this theorem note\n  rfl\n"));
    assert!(recompiled.contains("theorem rule_2_the_output_is_a_safe_number"));
    assert_eq!(
        text(root, "formal/Specs/ExampleCheck.lean")
            .matches("#print axioms")
            .count(),
        2
    );
    assert!(text(root, "tests/01_example_oracle.rs").contains("for offset in 0..500"));
    let entry = text(root, "formal/Main.lean");
    assert_eq!(entry.matches("Specs.Example.evalWireJson").count(), 1);
    succeeded(&run(root, &["compile", "--check"]));
}

#[test]
fn init_bdd_and_from_install_the_selected_scaffolds() {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    succeeded(&run(
        root,
        &["init", "new-feature", "--bdd", "--lang", "python"],
    ));
    let scaffold = text(root, "specs/new-feature.feature.md");
    assert!(scaffold.starts_with("`@slug(new-feature)`\n# Feature: NewFeature\n"));
    assert!(scaffold.contains("- Given value is 3"));
    assert!(root.join("tests/test_new_feature_oracle.py").is_file());
    assert!(root.join(".claude/rules/bluffproof.md").is_file());

    let source = tempfile::tempdir().expect("source");
    let feature = source.path().join("upstream.feature");
    fs::write(&feature, SIMPLE).expect("write feature");
    succeeded(&run(
        root,
        &[
            "init",
            "--from",
            feature.to_str().expect("UTF-8 path"),
            "--lang",
            "ts",
        ],
    ));
    assert_eq!(text(root, "specs/01-example.feature"), SIMPLE);
    assert!(root.join("tests/01_example.oracle.test.ts").is_file());
    succeeded(&run(root, &["compile", "--check"]));
}

#[test]
fn init_bdd_keeps_an_existing_classic_feature() {
    let project = setup(SIMPLE);
    let root = project.path();
    succeeded(&run(root, &["init", "01-example", "--bdd", "--no-agents"]));
    assert_eq!(text(root, "specs/01-example.feature"), SIMPLE);
    assert!(!root.join("specs/01-example.feature.md").exists());
    assert!(text(root, EXAMPLE_LEAN).contains("-- Scenario: Return zero"));

    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN)
        .expect("write second dialect");
    let result = run(root, &["init", "01-example", "--bdd", "--no-agents"]);
    assert_eq!(result.status.code(), Some(2));
    assert!(error(&result).contains("two feature paths for the same slug"));
    assert_eq!(text(root, "specs/01-example.feature"), SIMPLE);
    assert_eq!(text(root, "specs/01-example.feature.md"), SIMPLE_MARKDOWN);
}

#[test]
fn init_from_keeps_the_import_dialect_and_rejects_the_opposite_extension() {
    let source = tempfile::tempdir().expect("import directory");
    for (extension, contents, opposite) in [
        ("feature.md", SIMPLE_MARKDOWN, "feature"),
        ("feature", SIMPLE, "feature.md"),
        ("md", SIMPLE_MARKDOWN, "feature"),
        ("markdown", SIMPLE_MARKDOWN, "feature"),
    ] {
        let project = tempfile::tempdir().expect("project");
        let root = project.path();
        let file = source.path().join(format!("01-example.{extension}"));
        let (_, contents) = contents.split_once('\n').expect("remove the slug tag");
        fs::write(&file, contents).expect("write import");
        let args = [
            "init",
            "--from",
            file.to_str().expect("UTF-8 path"),
            "--no-agents",
        ];
        succeeded(&run(root, &args));
        let destination = if opposite == "feature" {
            "feature.md"
        } else {
            "feature"
        };
        assert_eq!(
            text(root, &format!("specs/01-example.{destination}")),
            contents
        );
        assert!(!root.join(format!("specs/01-example.{opposite}")).exists());
        succeeded(&run(root, &args));

        fs::write(root.join(format!("specs/01-example.{opposite}")), "keep me")
            .expect("write conflicting feature");
        let result = run(root, &args);
        assert_eq!(result.status.code(), Some(2), "{extension}");
        assert!(error(&result).contains("two feature paths for the same slug"));
        assert_eq!(
            text(root, &format!("specs/01-example.{opposite}")),
            "keep me"
        );
    }
}

#[test]
fn markdown_feature_compiles_the_same_lean_as_classic_gherkin() {
    let markdown = r#"`@slug(01-example)` `@enum(mode: fast, safe)` <!-- tags -->
# Feature: Round trip ###
## Notes
- This list is prose.
<!--
### Scenario: Hidden
- Given hidden is true
-->

````gherkin
### Scenario: Markdown example
```
<!-- This is literal code.
`````

### Background:
+ Given enabled is true

## Rule: Preserve the input

### Scenario: Return zero
- Given these values
  | Field | Value |
  | :--- | ---: |
  | value | 0 |
  | mode | fast |
* When evaluated
+ Then a result
  ```json
  {"result":0,"note":"<!-- literal -->"}
  ```

##### Scenario Outline: Return <number>
- Given these values <!-- inline -->
  ~~~
  {"value":<number>,"mode":"<mode>"}
  ~~~~
- When evaluated
- Then result is <number>
- * note is "<note>"

###### Examples: Safe mode
  | number | mode | note |
  | :---: | --- | ---: |
  | 1 | safe | one |
  | 9007199254740991 | safe | max |
"#;
    let classic = r#"@slug(01-example) @enum(mode: fast, safe)
Feature: Round trip
  Background:
    Given enabled is true
  Rule: Preserve the input
    Scenario: Return zero
      Given these values
        | field | value |
        | value | 0 |
        | mode | fast |
      When evaluated
      Then a result
        """json
        {"result":0,"note":"<!-- literal -->"}
        """
    Scenario Outline: Return <number>
      Given these values
        """json
        {"value":<number>,"mode":"<mode>"}
        """
      When evaluated
      Then result is <number>
      And note is "<note>"
      Examples:
        | number | mode | note |
        | 1 | safe | one |
        | 9007199254740991 | safe | max |
"#;
    let project = tempfile::tempdir().expect("Markdown project");
    let root = project.path();
    fs::create_dir(root.join("specs")).expect("create specs directory");
    fs::write(root.join("specs/01-example.feature.md"), markdown).expect("write feature");
    fs::write(root.join("specs/01-prose.md"), "Scenario: This is prose").expect("write prose");
    let generated = compiled_spec(root);
    assert_eq!(generated, compiled_spec(setup(classic).path()));
    assert!(generated.contains("enabled : Bool\n  mode : SpecInput_Mode_Enum\n  value : Nat"));
    assert!(generated.contains("note : String\n  result : Nat"));
    assert!(generated.contains("OracleWire.requireStrField \"payload\" \"mode\""));
    assert!(generated.contains("Lean.fromJson? (α := SpecInput)"));
    assert!(generated.contains("-- Scenario: Return 9007199254740991"));
    assert_eq!(generated.matches("example : evaluate").count(), 3);
    succeeded(&run(root, &["compile", "--check"]));

    fs::remove_file(root.join("specs/01-example.feature.md")).expect("remove discovered feature");
    fs::write(root.join("explicit.markdown"), markdown).expect("write explicit input");
    succeeded(&run(root, &["compile", "--check", "explicit.markdown"]));
}

#[test]
fn compile_rejects_duplicate_dialects_before_writing() {
    let project = setup(SIMPLE);
    let root = project.path();
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN)
        .expect("write second dialect");
    let result = run(root, &["compile"]);
    assert_eq!(result.status.code(), Some(2));
    assert!(error(&result).contains("share output path"));
    assert!(!root.join("formal").exists());
}

#[cfg(unix)]
#[test]
fn verify_rejects_duplicate_modules_even_outside_the_filter() {
    for (classic_slug, markdown_slug, module) in [
        ("01-example", "01-example", "Example"),
        ("01-ex-ample", "01-example", "Example"),
    ] {
        let project = tempfile::tempdir().expect("project");
        let root = project.path();
        let tools = root.join("tools");
        fs::create_dir(&tools).expect("create tools directory");
        executable(&tools.join("lake"), "#!/bin/sh\nexit 91\n");
        fs::create_dir_all(root.join("formal/Specs")).expect("create formal spec directory");
        fs::write(
            root.join("formal/Specs/Other.lean"),
            "def marker : Nat := 0\n",
        )
        .expect("write a Lean source for the forbidden scan");
        fs::create_dir(root.join("specs")).expect("create specs directory");
        fs::write(
            root.join(format!("specs/{classic_slug}.feature")),
            SIMPLE.replace("01-example", classic_slug),
        )
        .expect("write classic feature");
        fs::write(
            root.join(format!("specs/{markdown_slug}.feature.md")),
            SIMPLE_MARKDOWN.replace("01-example", markdown_slug),
        )
        .expect("write Markdown feature");
        for filter in [None, Some("another-module")] {
            let mut args = vec!["verify", "--proof-only", "--format", "json"];
            if let Some(filter) = filter {
                args.extend(["--spec", filter]);
            }
            let result = cli(root)
                .env("PATH", &tools)
                .env_remove("ELAN_HOME")
                .args(&args)
                .output()
                .expect("run verify");
            assert_eq!(result.status.code(), Some(2), "{result:?}");
            let report: Value = serde_json::from_slice(&result.stdout).expect("verify report");
            let expected = format!("multiple feature files share Lean module {module}");
            assert!(
                report["failureExcerpt"]
                    .as_str()
                    .expect("failure")
                    .contains(&expected),
                "{report}"
            );
        }
    }
}

/// Another process writes the file. A child that another test starts would inherit a file open for
/// writing here, and Linux does not run such a file.
#[cfg(unix)]
fn executable(path: &Path, content: &str) {
    let written = std::process::Command::new("sh")
        .args(["-c", "printf %s \"$2\" > \"$1\" && chmod 755 \"$1\"", "sh"])
        .arg(path)
        .arg(content)
        .status();
    assert!(written.expect("write script").success());
}

#[cfg(unix)]
#[test]
fn verify_rejects_vacuous_theorems_before_the_lake_build() {
    let project = setup(SIMPLE);
    let root = project.path();
    let path = "formal/Specs/Example.lean";
    succeeded(&run(root, &["compile", "--no-agents"]));
    let lean = text(root, path);
    let tools = root.join("tools");
    fs::create_dir(&tools).expect("create tools folder");
    executable(&tools.join("lake"), "#!/bin/sh\nexit 91\n");

    for (statement, proof) in [
        ("True", "trivial"),
        ("evaluate input = evaluate input", "rfl"),
        ("input.value = input.value", "rfl"),
        ("(evaluate input).result = (evaluate input).result", "rfl"),
        ("0 = 0", "rfl"),
        ("∀ x' : SpecInput, evaluate x' = evaluate x'", "intro; rfl"),
        (
            "forall x : SpecInput, evaluate x = evaluate x",
            "intro; rfl",
        ),
        (
            "(evaluate input).result ≤ (evaluate input).result",
            "exact Nat.le_refl _",
        ),
        (
            "(evaluate input).result ≥ (evaluate input).result",
            "exact Nat.le_refl _",
        ),
        (
            "(evaluate input).result = 0 ↔ (evaluate input).result = 0",
            "rfl",
        ),
        ("(evaluate input = evaluate input) ∧ True", "simp"),
        ("(evaluate input = evaluate input) ∨ False", "simp"),
    ] {
        let source = lean.replace(
            "evaluate input = evaluate input := by\n  sorry",
            &format!("{statement} := by\n  {proof}"),
        );
        fs::write(root.join(path), source).expect("write theorem");
        let output = cli(root)
            .env("PATH", &tools)
            .env_remove("ELAN_HOME")
            .args(["verify", "--proof-only", "--format", "json"])
            .output()
            .expect("verify");
        assert_eq!(output.status.code(), Some(11), "{output:?}");
        let report = String::from_utf8(output.stdout).expect("UTF-8 report");
        assert!(report.contains("Spec discovery failed"), "{report}");
        assert!(report.contains("tautological conclusion"), "{report}");
    }
}

#[test]
fn agents_merge_markdown_and_custom_hooks_idempotently() {
    let project = setup(SIMPLE);
    let root = project.path();
    fs::write(root.join("AGENTS.md"), "# Local guidelines\n").expect("write custom markdown");
    fs::create_dir(root.join(".claude")).expect("create Claude directory");
    fs::write(
        root.join(".claude/settings.json"),
        json!({
            "env": {"CUSTOM": "preserve"},
            "hooks": {
                "PreToolUse": [{"matcher": "Edit|Write|MultiEdit|Bash", "hooks": [
                    {"type": "command", "command": "existing-hook"}
                ]}],
                "SessionStart": [{"hooks": [{"type": "command", "command": "start"}]}]
            }
        })
        .to_string(),
    )
    .expect("write existing hooks");
    assert_eq!(run(root, &["agents", "--check"]).status.code(), Some(10));
    succeeded(&run(root, &["agents"]));
    let rules = text(root, "AGENTS.md");
    let rules = format!("{rules}\nKeep this ending.\n");
    fs::write(root.join("AGENTS.md"), &rules).expect("append user notes");
    let settings = text(root, ".claude/settings.json");
    succeeded(&run(root, &["agents"]));
    assert_eq!(text(root, "AGENTS.md"), rules);
    assert_eq!(text(root, ".claude/settings.json"), settings);
    let merged: Value = serde_json::from_str(&settings).expect("merged hooks");
    assert_eq!(merged["env"]["CUSTOM"], "preserve");
    assert_eq!(
        merged["hooks"]["PreToolUse"][0]["hooks"]
            .as_array()
            .expect("hook commands")
            .len(),
        2
    );
    assert_eq!(
        merged["hooks"]["SessionStart"][0]["hooks"][0]["command"],
        "start"
    );
    assert!(settings.contains("$CLAUDE_PROJECT_DIR"));
    let anti = text(root, ".agents/hooks.json");
    let anti: Value = serde_json::from_str(&anti).expect("Antigravity hooks");
    for event in ["SessionStart", "Stop"] {
        assert_eq!(
            anti["bluffproof"][event],
            json!([{"type": "command", "command": format!("./hooks/bluffproof-hook.sh antigravity {event}")}])
        );
    }
    assert_eq!(
        anti["bluffproof"]["PreToolUse"][0]["matcher"],
        "edit_file|write_file|run_command"
    );
    let codex = text(root, ".codex/hooks.json");
    assert!(codex.contains("codex SessionStart"));
    assert_eq!(codex.matches("^(Bash|apply_patch)$").count(), 2);
    succeeded(&run(root, &["agents", "--check"]));
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(
            root.join(".agents/hooks/bluffproof-hook.sh"),
            fs::Permissions::from_mode(0o644),
        )
        .expect("remove execute bit");
        assert!(error(&run(root, &["agents", "--check"])).contains("not executable"));
        succeeded(&run(root, &["agents"]));
    }
}

fn hook(root: &Path, agent: &str, event: &str, payload: &Value) -> Output {
    let mut command = cli(root);
    command.env_remove("BLUFFPROOF_ALLOW_SPEC_EDIT");
    run_hook(&mut command, agent, event, payload)
}

fn run_hook(command: &mut Command, agent: &str, event: &str, payload: &Value) -> Output {
    let mut child = command
        .args(["hook", "--agent", agent, "--event", event])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("run hook");
    child
        .stdin
        .take()
        .expect("hook stdin")
        .write_all(payload.to_string().as_bytes())
        .expect("write payload");
    child.wait_with_output().expect("read hook output")
}

fn response(output: &Output) -> Value {
    assert!(output.status.success(), "{output:?}");
    serde_json::from_slice(&output.stdout).expect("hook response JSON")
}

fn decision(result: &Value) -> &Value {
    result
        .get("decision")
        .unwrap_or(&result["hookSpecificOutput"]["permissionDecision"])
}

#[test]
fn pre_tool_hooks_protect_generated_blocks_and_allow_partial_model_edits() {
    let project = setup(SIMPLE);
    let root = project.path();
    succeeded(&run(root, &["compile", "--no-agents"]));
    let spec = "formal/Specs/Example.lean";
    let claude = |input| json!({"cwd": root, "tool_input": input});
    let antigravity = |args| json!({"workspacePaths": [root], "toolCall": {"args": args}});

    for (agent, payload) in [
        (
            "claude",
            claude(json!({"file_path": "specs/01-example.feature"})),
        ),
        (
            "antigravity",
            antigravity(json!({"TargetFile": "specs/01-example.feature"})),
        ),
    ] {
        let result = response(&hook(root, agent, "PreToolUse", &payload));
        let expected = if agent == "antigravity" {
            "force_ask"
        } else {
            "ask"
        };
        assert_eq!(*decision(&result), expected);
    }
    let new = claude(json!({"file_path": "specs/new.feature"}));
    assert_eq!(
        response(&hook(root, "claude", "PreToolUse", &new)),
        json!({})
    );

    let wire =
        claude(json!({"file_path": "formal/Specs/OracleWire.lean", "content": "replacement"}));
    assert_eq!(
        *decision(&response(&hook(root, "claude", "PreToolUse", &wire))),
        "deny"
    );

    for (agent, generated, permitted, expected_allow) in [
        (
            "claude",
            claude(
                json!({"file_path": spec, "old_string": "  value : Nat", "new_string": "  value : Bool"}),
            ),
            claude(json!({"file_path": spec, "old_string": "  sorry", "new_string": "  rfl"})),
            json!({}),
        ),
        (
            "antigravity",
            antigravity(
                json!({"TargetFile": spec, "Target": "  value : Nat", "Replacement": "  value : Bool"}),
            ),
            antigravity(json!({"TargetFile": spec, "Target": "  sorry", "Replacement": "  rfl"})),
            json!({"decision": "allow"}),
        ),
    ] {
        assert_eq!(
            *decision(&response(&hook(root, agent, "PreToolUse", &generated))),
            "deny"
        );
        assert_eq!(
            response(&hook(root, agent, "PreToolUse", &permitted)),
            expected_allow
        );
    }
    let full = claude(json!({"path": spec, "content": "def withoutMarkers := 0"}));
    assert_eq!(
        *decision(&response(&hook(root, "claude", "PreToolUse", &full))),
        "deny"
    );
}

#[test]
fn pre_tool_hooks_block_shell_bypass_commands() {
    let project = setup(SIMPLE);
    let root = project.path();
    succeeded(&run(root, &["compile", "--no-agents"]));
    let claude = |input| json!({"cwd": root, "tool_input": input});

    for command in [
        "git commit --no-verify -m skip",
        "git -C . commit -an -m skip",
        "git config core.hooksPath hooks",
        "git -c core.hooksPath=/dev/null commit -m x",
        "git --config-env=core.hooksPath=GIT_HOOKS commit -m x",
        "git -C . --config-env core.hooksPath=GIT_HOOKS commit -m x",
        "BLUFFPROOF_ALLOW_SPEC_EDIT=1 sed -i '' 's/zero/one/' specs/01-example.feature",
        "export BLUFFPROOF_ALLOW_SPEC_EDIT=1; rm specs/01-example.feature",
        "printf x > .claude/settings.json",
        "printf x > .claude/settings.local.json",
        "printf x > target/debug/bluffproof",
        "printf x > target/release/bluffproof",
        "printf x > formal/.lake/bluffproof-verified.json",
        "printf x > formal/.lake/bluffproof-session.json",
        "printf x > formal/.lake/bluffproof-sessions.json",
        "printf x > .codex/hooks.json",
        "printf x > .agents/hooks.json",
        "rm .agents/hooks/bluffproof-hook.sh",
        "printf x > 'formal/Specs/Example.lean'",
        "sed -i '' 's/zero/one/' specs/*.feature",
        "cd specs && rm 01-example.feature",
        "python3 - <<'PYCODE'\nfrom pathlib import Path\nPath('specs/01-example.feature').write_text('overwrite')\nPYCODE",
        "apply_patch <<'PATCH'\n*** Begin Patch\n*** Update File: formal/Specs/Example.lean\n*** End Patch\nPATCH",
    ] {
        if command.contains("bluffproof-hook") {
            succeeded(&run(root, &["agents"]));
        }
        let payload = claude(json!({"command": command}));
        let blocked = hook(root, "codex", "PreToolUse", &payload);
        assert_eq!(blocked.status.code(), Some(2), "{command}");
        assert!(!error(&blocked).trim().is_empty(), "{command}");
    }
    for command in [
        "cat specs/01-example.feature",
        "rg '>' formal/Specs/OracleWire.lean",
        "rg \">\" formal/Specs/OracleWire.lean",
        "git log --grep commit -n 3",
        "git config --get core.hooksPath",
        "git config -l",
        "git commit -m '--no-verify'",
        "printf x > specs/new.feature",
        "bluffproof compile specs/01-example.feature",
    ] {
        let payload = claude(json!({"command": command}));
        assert_eq!(
            response(&hook(root, "codex", "PreToolUse", &payload)),
            json!({}),
            "{command}"
        );
    }
}

#[test]
fn post_tool_returns_context_only_for_supported_agents() {
    let project = setup(SIMPLE);
    let root = project.path();
    for agent in ["claude", "codex"] {
        let feature = json!({"cwd": root, "tool_input": {"command": "cd specs && printf x > 01-example.feature"}});
        let lean = json!({"cwd": root, "tool_input": {"file_path": "formal/Specs/Example.lean"}});
        for (payload, instruction) in [
            (feature, "bluffproof compile"),
            (lean, "bluffproof verify --proof-only"),
        ] {
            let out = response(&hook(root, agent, "PostToolUse", &payload));
            assert!(
                out["hookSpecificOutput"]["additionalContext"]
                    .as_str()
                    .expect("context")
                    .contains(instruction)
            );
        }
    }
    let antigravity = json!({"workspacePaths": [root], "toolCall": {"args": {"TargetFile": "specs/01-example.feature"}}});
    assert_eq!(
        response(&hook(root, "antigravity", "PostToolUse", &antigravity)),
        json!({})
    );
}

#[test]
fn markdown_feature_hooks_protect_direct_shell_and_patch_edits() {
    let project = setup(SIMPLE);
    let root = project.path();
    let feature = "specs/01-example.feature.md";
    let prose = "specs/01-prose.md";
    fs::write(root.join(prose), "# Notes\n").expect("write prose");
    let sed = "sed -i '' 's/zero/one/' specs/*.md";
    let inline_python = format!(
        "python3 - <<'PYCODE'\nfrom pathlib import Path\nPath('{feature}').write_text('overwrite')\nPYCODE"
    );
    let payload = |agent, key: &str, value: &str| {
        if agent == "antigravity" {
            json!({"workspacePaths": [root], "toolCall": {"args": {key: value}}})
        } else {
            json!({"cwd": root, "tool_input": {key: value}})
        }
    };
    for (agent, key, allowed) in [
        ("claude", "command", json!({})),
        ("codex", "command", json!({})),
        ("antigravity", "CommandLine", json!({"decision": "allow"})),
    ] {
        let glob = payload(agent, key, sed);
        assert_eq!(response(&hook(root, agent, "PreToolUse", &glob)), allowed);
        assert_eq!(
            response(&hook(root, agent, "PostToolUse", &glob)),
            json!({})
        );
    }

    fs::write(root.join(feature), SIMPLE_MARKDOWN).expect("write Markdown feature");
    for (agent, target_key, command_key) in [
        ("claude", "file_path", "command"),
        ("codex", "file_path", "command"),
        ("antigravity", "TargetFile", "CommandLine"),
    ] {
        for input in [
            payload(agent, target_key, feature),
            payload(agent, command_key, sed),
            payload(agent, command_key, inline_python.as_str()),
        ] {
            let pre = hook(root, agent, "PreToolUse", &input);
            match agent {
                "claude" => assert_eq!(*decision(&response(&pre)), "ask", "{input}"),
                "codex" => {
                    assert_eq!(pre.status.code(), Some(2), "{input}");
                    assert!(error(&pre).contains("bluffproof compile"), "{input}");
                }
                _ => assert_eq!(*decision(&response(&pre)), "force_ask", "{input}"),
            }
            let post = response(&hook(root, agent, "PostToolUse", &input));
            if agent == "antigravity" {
                assert_eq!(post, json!({}), "{input}");
            } else {
                assert!(
                    post.to_string().contains("bluffproof compile"),
                    "{input}: {post}"
                );
            }
        }
    }
    let patch = |target| {
        json!({
            "cwd": root,
            "tool_name": "apply_patch",
            "tool_input": {"patch": format!(
                "*** Begin Patch\n*** Update File: {target}\n@@\n+# New heading\n*** End Patch"
            )}
        })
    };
    let edit = patch(feature);
    assert_eq!(
        hook(root, "codex", "PreToolUse", &edit).status.code(),
        Some(2)
    );
    let context = response(&hook(root, "codex", "PostToolUse", &edit));
    assert!(
        context.to_string().contains("bluffproof compile"),
        "{context}"
    );
    for event in ["PreToolUse", "PostToolUse"] {
        assert_eq!(
            response(&hook(root, "codex", event, &patch(prose))),
            json!({})
        );
    }
}

#[test]
fn stop_hook_blocks_for_unverified_changes_and_allows_agent_continuations() {
    let project = setup(SIMPLE);
    let root = project.path();
    let payload = json!({"cwd": root});
    let claude = response(&hook(root, "claude", "Stop", &payload));
    assert_eq!(claude["decision"], "block");
    assert!(
        claude["reason"]
            .as_str()
            .expect("stop reason")
            .contains("--proof-only")
    );
    let codex = hook(root, "codex", "Stop", &payload);
    assert_eq!(codex.status.code(), Some(2));
    assert!(error(&codex).contains("--proof-only"));
    let antigravity = response(&hook(root, "antigravity", "Stop", &payload));
    assert_eq!(antigravity["decision"], "continue");

    for (agent, payload, expected) in [
        (
            "claude",
            json!({"cwd": root, "stop_hook_active": true}),
            json!({}),
        ),
        (
            "codex",
            json!({"cwd": root, "stop_hook_active": true}),
            json!({}),
        ),
        (
            "antigravity",
            json!({"cwd": root, "continuationActive": true}),
            json!({"decision": "stop"}),
        ),
        (
            "antigravity",
            json!({"cwd": root, "terminationReason": "USER_CANCELLED"}),
            json!({"decision": "stop"}),
        ),
    ] {
        assert_eq!(response(&hook(root, agent, "Stop", &payload)), expected);
    }
}

#[cfg(unix)]
#[test]
fn wrappers_dispatch_from_each_agent_working_directory() {
    let project = setup(SIMPLE);
    let room = project.path().join("project with spaces");
    fs::create_dir_all(room.join("specs")).expect("create project");
    fs::write(room.join("specs/01-example.feature"), SIMPLE).expect("write project feature");
    succeeded(&run(&room, &["agents"]));
    let wrapper = room.join(".agents/hooks/bluffproof-hook.sh");
    let fake = room.join("fake bluffproof");
    executable(&fake, "#!/bin/sh\nprintf '%s\\n' \"$*\"\n");

    let claude = Command::new("/bin/sh")
        .current_dir(project.path())
        .env("CLAUDE_PROJECT_DIR", &room)
        .env("BLUFFPROOF_BIN", &fake)
        .args([
            "-c",
            "\"$CLAUDE_PROJECT_DIR\"/.agents/hooks/bluffproof-hook.sh claude Stop",
        ])
        .output()
        .expect("call Claude hook outside project");
    assert_eq!(
        String::from_utf8_lossy(&claude.stdout),
        "hook --agent claude --event Stop\n"
    );

    let nested = room.join("nested/dir");
    fs::create_dir_all(&nested).expect("create nested dir");
    let codex_cmd = serde_json::from_str::<Value>(&text(&room, ".codex/hooks.json"))
        .expect("parse .codex/hooks.json")["hooks"]["PreToolUse"][0]["hooks"][0]["command"]
        .as_str()
        .expect("codex command")
        .to_owned();
    let codex = Command::new("/bin/sh")
        .current_dir(&nested)
        .env("BLUFFPROOF_BIN", &fake)
        .args(["-c", &codex_cmd])
        .output()
        .expect("call Codex hook from nested subdir");
    assert_eq!(
        String::from_utf8_lossy(&codex.stdout),
        "hook --agent codex --event PreToolUse\n"
    );

    let antigravity = Command::new("./hooks/bluffproof-hook.sh")
        .current_dir(room.join(".agents"))
        .env("BLUFFPROOF_BIN", &fake)
        .args(["antigravity", "PreToolUse"])
        .output()
        .expect("call Antigravity hook");
    assert_eq!(
        String::from_utf8_lossy(&antigravity.stdout),
        "hook --agent antigravity --event PreToolUse\n"
    );

    let no_binary = Command::new(&wrapper)
        .env("PATH", "/usr/bin:/bin")
        .env_remove("BLUFFPROOF_BIN")
        .args(["codex", "Stop"])
        .output()
        .expect("call wrapper without Bluffproof");
    assert_eq!(response(&no_binary), json!({}));

    let no_binary_anti = Command::new(wrapper)
        .env("PATH", "/usr/bin:/bin")
        .env_remove("BLUFFPROOF_BIN")
        .args(["antigravity", "PreToolUse"])
        .output()
        .expect("call Antigravity wrapper without Bluffproof");
    assert_eq!(response(&no_binary_anti), json!({"decision": "allow"}));
}

#[cfg(unix)]
#[test]
fn wrapper_prefers_local_hook_binary_and_skips_legacy_binaries() {
    let project = setup(SIMPLE);
    let root = project.path();
    succeeded(&run(root, &["agents"]));
    let wrapper = root.join(".agents/hooks/bluffproof-hook.sh");
    let bin = root.join("bin");
    fs::create_dir(&bin).expect("create PATH directory");
    let legacy = bin.join("bluffproof");
    executable(
        &legacy,
        "#!/bin/sh\nif [ \"$1\" = hook ]; then\n    printf \"error: unknown subcommand 'hook'\\n\" >&2\n    exit 2\nfi\n",
    );
    let path = std::env::join_paths([bin.as_path(), Path::new("/usr/bin"), Path::new("/bin")])
        .expect("build fixture PATH");
    let invoke = |agent: &str, event: &str, override_bin: Option<&Path>| {
        let mut command = Command::new(&wrapper);
        command
            .current_dir(root)
            .env("PATH", &path)
            .env_remove("BLUFFPROOF_BIN")
            .args([agent, event]);
        if let Some(binary) = override_bin {
            command.env("BLUFFPROOF_BIN", binary);
        }
        let output = command.output().expect("run installed wrapper");
        assert!(output.stderr.is_empty(), "{output:?}");
        output
    };

    for (agent, event, fallback) in [
        ("antigravity", "PreToolUse", json!({"decision": "allow"})),
        ("antigravity", "Stop", json!({"decision": "stop"})),
        ("codex", "Stop", json!({})),
    ] {
        assert_eq!(response(&invoke(agent, event, None)), fallback);
    }

    let target = root.join("target/debug");
    fs::create_dir_all(&target).expect("create debug target directory");
    executable(
        &target.join("bluffproof"),
        "#!/bin/sh\nif [ \"$*\" = 'hook --help' ]; then exit 0; fi\nprintf 'debug: %s\\n' \"$*\"\n",
    );
    assert_eq!(response(&invoke("codex", "Stop", None)), json!({}));
    let project_manifest = root.join("crates/bluffproof");
    fs::create_dir_all(&project_manifest).expect("create Bluffproof crate");
    fs::write(project_manifest.join("Cargo.toml"), "").expect("mark Bluffproof checkout");
    for override_bin in [None, Some(legacy.as_path())] {
        let output = invoke("codex", "Stop", override_bin);
        succeeded(&output);
        assert_eq!(output.stdout, b"debug: hook --agent codex --event Stop\n");
    }
    fs::remove_dir_all(&project_manifest).expect("switch back to consumer project");
    let obsolete = bin.join("legacy");
    fs::rename(&legacy, &obsolete).expect("move legacy binary aside");
    executable(
        &legacy,
        "#!/bin/sh\nif [ \"$*\" = 'hook --help' ]; then exit 0; fi\nprintf 'path: %s\\n' \"$*\"\n",
    );
    let output = invoke("codex", "Stop", Some(&obsolete));
    succeeded(&output);
    assert_eq!(output.stdout, b"path: hook --agent codex --event Stop\n");
}

const EXAMPLE_LEAN: &str = "formal/Specs/Example.lean";
const RULE_STUB: &str = "theorem rule_1_preserve_the_input (input : SpecInput) :\n    evaluate input = evaluate input := by\n  sorry";
const VALID_RULE: &str = "theorem rule_1_preserve_the_input (input : SpecInput) : (evaluate input).result = 0 := by\n  rfl";

fn compiled_spec(root: &Path) -> String {
    succeeded(&run(root, &["compile", "--no-agents"]));
    text(root, EXAMPLE_LEAN)
}

#[cfg(unix)]
fn proof_report_without_build(cwd: &Path) -> Value {
    let temp = tempfile::tempdir().expect("create tools directory");
    let tools = temp.path();
    executable(&tools.join("lake"), "#!/bin/sh\nexit 91\n");
    let output = cli(cwd)
        .env("PATH", tools)
        .env_remove("ELAN_HOME")
        .args(["verify", "--proof-only", "--format", "json"])
        .output()
        .expect("verify");
    assert!(matches!(output.status.code(), Some(10 | 11)), "{output:?}");
    serde_json::from_slice(&output.stdout).expect("proof report")
}

#[cfg(unix)]
#[test]
fn generated_examples_cannot_be_wrapped_in_a_lean_comment_or_literal() {
    let project = setup(SIMPLE);
    let root = project.path();
    let source = compiled_spec(root).replace(RULE_STUB, VALID_RULE);
    fs::write(root.join(EXAMPLE_LEAN), &source).expect("write baseline Lean");
    for (open, close) in [("/-", "-/"), ("def hidden := r#\"", "\"#")] {
        let wrapped = source
            .replace(
                "-- BEGIN GENERATED EXAMPLES",
                &format!("{open}\n-- BEGIN GENERATED EXAMPLES"),
            )
            .replace(
                "-- END GENERATED EXAMPLES\n",
                &format!("-- END GENERATED EXAMPLES\n{close}\n"),
            );
        let payload =
            json!({"cwd": root, "tool_input": {"file_path": EXAMPLE_LEAN, "content": wrapped}});
        let result = response(&hook(root, "claude", "PreToolUse", &payload));
        assert_eq!(decision(&result), "deny");
        fs::write(root.join(EXAMPLE_LEAN), wrapped).expect("write wrapped Lean");
        assert!(error(&run(root, &["compile", "--check"])).contains("out of sync"));
        let report = proof_report_without_build(root);
        assert!(
            report["failureExcerpt"]
                .as_str()
                .expect("drift failure")
                .contains("out of sync")
        );
        fs::write(root.join(EXAMPLE_LEAN), &source).expect("restore baseline Lean");
    }
}

#[test]
fn generated_wire_imports_and_dispatch_must_be_live_and_match() {
    let project = setup(SIMPLE);
    let root = project.path();
    compiled_spec(root);
    for (path, old, new) in [
        (
            "formal/Specs/OracleWire.lean",
            "import Lean",
            "-- altered\nimport Lean",
        ),
        (
            "formal/Specs.lean",
            "import Specs.ExampleCheck",
            "/-\nimport Specs.ExampleCheck\n-/",
        ),
        (
            "formal/Specs.lean",
            "import Specs.Example\n",
            "-- import Specs.Example\n",
        ),
        (
            "formal/Main.lean",
            "import Specs.Example",
            "-- import Specs.Example",
        ),
        (
            "formal/Main.lean",
            "| \"example\" | \"01-example\" => Specs.Example.evalWireJson inputJson",
            "| \"renamed\" | \"01-example\" => Specs.Example.evalWireJson inputJson",
        ),
        (
            "formal/Main.lean",
            "| \"example\" | \"01-example\" => Specs.Example.evalWireJson inputJson",
            "/-\n  | \"example\" | \"01-example\" => Specs.Example.evalWireJson inputJson\n  -/",
        ),
    ] {
        let before = text(root, path);
        assert!(before.contains(old), "{old}");
        fs::write(root.join(path), before.replace(old, new)).expect("write changed wiring");
        assert!(
            error(&run(root, &["compile", "--check"])).contains(path),
            "{new}"
        );
        fs::write(root.join(path), before).expect("restore wiring");
    }
    succeeded(&run(root, &["compile", "--check"]));
}

#[test]
fn compile_preflights_the_whole_project_before_writing() {
    for (second_slug, detail) in [
        ("01-example-check", "reserved Lean module name ExampleCheck"),
        ("02-example", "share output path"),
    ] {
        let project = setup(SIMPLE);
        let root = project.path();
        fs::write(
            root.join(format!("specs/{second_slug}.feature")),
            SIMPLE.replace("01-example", second_slug),
        )
        .expect("write colliding feature");
        assert!(error(&run(root, &["compile"])).contains(detail));
        assert!(!root.join("formal").exists());
        assert!(!root.join("tests").exists());
        assert!(!root.join("AGENTS.md").exists());
    }
    let project = setup(SIMPLE);
    let root = project.path();
    fs::create_dir(root.join(".claude")).expect("create configuration directory");
    fs::write(root.join(".claude/settings.json"), "{").expect("write invalid JSON");
    assert!(error(&run(root, &["compile"])).contains(".claude/settings.json"));
    assert!(!root.join("formal").exists());
    assert!(!root.join("tests").exists());
    assert!(!root.join("AGENTS.md").exists());
}

#[cfg(unix)]
#[test]
fn openapi_spec_directory_does_not_override_the_bluffproof_root() {
    let project = setup(SIMPLE);
    let root = project.path();
    compiled_spec(root);
    let nested = root.join("services/http");
    fs::create_dir_all(nested.join("specs")).expect("create OpenAPI directory");
    fs::write(nested.join("specs/api.yaml"), "openapi: 3.1.0\n").expect("write OpenAPI fixture");
    fs::write(root.join(EXAMPLE_LEAN), "-- drift").expect("make root check fail");
    let report = proof_report_without_build(&nested);
    assert!(
        report["failureExcerpt"]
            .as_str()
            .expect("find root drift")
            .contains(EXAMPLE_LEAN)
    );
}

#[cfg(unix)]
#[test]
fn sub_specs_symlinks_files_and_unreadable_dirs_do_not_capture_root_or_disable_hooks() {
    use std::os::unix::fs::{PermissionsExt, symlink};

    let project = setup(SIMPLE);
    let root = project.path();
    let generated = compiled_spec(root);
    succeeded(&run(root, &["agents"]));
    let shared = root.join("shared/openapi");
    fs::create_dir_all(&shared).expect("create shared openapi dir");
    fs::write(shared.join("api.yaml"), "openapi: 3.1.0\n").expect("write openapi file");

    fs::write(
        root.join(EXAMPLE_LEAN),
        generated.replace("result : Nat", "drifted : Nat"),
    )
    .expect("introduce drift inside generated block at root");
    let pkg = root.join("pkg/api");
    fs::create_dir_all(&pkg).expect("create nested package");
    let sub_specs = pkg.join("specs");

    for variant in ["symlink", "dangling", "file", "unreadable"] {
        match variant {
            "symlink" => symlink("../../shared/openapi", &sub_specs).expect("symlink sub specs"),
            "dangling" => symlink("missing-target", &sub_specs).expect("dangling sub specs"),
            "file" => fs::write(&sub_specs, "not a dir\n").expect("regular file sub specs"),
            "unreadable" => {
                fs::create_dir(&sub_specs).expect("mkdir sub specs");
                fs::set_permissions(&sub_specs, fs::Permissions::from_mode(0o000))
                    .expect("chmod 000 sub specs");
            }
            _ => unreachable!(),
        }
        let unreadable = variant != "unreadable" || fs::read_dir(&sub_specs).is_err();
        if unreadable {
            let report = proof_report_without_build(&pkg);
            assert!(
                report["failureExcerpt"]
                    .as_str()
                    .expect("find root drift")
                    .contains(EXAMPLE_LEAN),
                "{variant}: {report}"
            );
            for (target, expected) in [
                ("../../specs/01-example.feature", "ask"),
                ("../../formal/Main.lean", "deny"),
                ("../../.claude/settings.json", "deny"),
                ("../../formal/Specs/Example.lean", "deny"),
            ] {
                let payload =
                    json!({"cwd": &pkg, "tool_input": {"file_path": target, "content": "-- x\n"}});
                let reply = response(&hook(&pkg, "claude", "PreToolUse", &payload));
                let actual = decision(&reply);
                assert_eq!(actual, expected, "{variant} {target}");
            }
            let stop = response(&hook(&pkg, "claude", "Stop", &json!({"cwd": &pkg})));
            assert_eq!(stop["decision"], "block", "{variant}: {stop}");
        }

        if variant == "unreadable" {
            fs::set_permissions(&sub_specs, fs::Permissions::from_mode(0o755))
                .expect("restore sub specs perms");
            fs::remove_dir(&sub_specs).expect("remove sub specs dir");
        } else {
            fs::remove_file(&sub_specs).expect("remove sub specs entry");
        }
    }
}

#[cfg(unix)]
#[test]
fn required_rules_need_distinct_public_theorems_with_matching_names_or_comments() {
    let feature = format!("{SIMPLE}\n  Rule: Return zero\n");
    let project = setup(&feature);
    let root = project.path();
    let source = compiled_spec(root).replace(RULE_STUB, VALID_RULE);
    let index = source.find("-- Rule 2:").expect("second rule");
    let tail = source.find("end Specs.Example").expect("namespace");
    let source = format!(
        "{}-- Rule 2: Return zero\ntheorem zero_rule (input : SpecInput) : (evaluate input).result = 0 := by\n  rfl\n\n{}",
        &source[..index],
        &source[tail..]
    );
    for (changed, title) in [
        (
            source.replace("-- Rule 2: Return zero", "-- Rule 2: Another title"),
            "Return zero",
        ),
        (
            source.replace("theorem zero_rule", "theorem rule_1_preserve_the_input"),
            "Return zero",
        ),
        (
            source.replace("theorem zero_rule", "private theorem zero_rule"),
            "Return zero",
        ),
    ] {
        fs::write(root.join(EXAMPLE_LEAN), changed).expect("write rule mutation");
        let report = proof_report_without_build(root);
        let failure = report["failureExcerpt"].as_str().expect("rule failure");
        assert!(
            failure.contains(&format!(
                "missing a distinct public theorem for Rule 2: {title}"
            )),
            "{report}"
        );
    }
    fs::write(root.join(EXAMPLE_LEAN), source).expect("write model for original rules");
    fs::write(
        root.join("specs/01-example.feature"),
        feature.replace("Rule: Return zero", "Rule: Return exactly zero"),
    )
    .expect("rename feature rule");
    let report = proof_report_without_build(root);
    assert!(
        report["failureExcerpt"]
            .as_str()
            .expect("missing rule")
            .contains("Rule 2: Return exactly zero")
    );
}

#[test]
fn outlined_json_escapes_values_and_ordinary_scenarios_keep_angle_brackets() {
    let project = setup(
        r#"
@slug(01-example)
Feature: Literal placeholders
  Scenario: Keep <tag>
    Given a value
      """json
      {"value":"<tag>"}
      """
    Then result is 0

  Scenario Outline: Escape value
    Given a value
      """json
      {"value":"<tag>"}
      """
    Then result is 0
    Examples:
      | tag |
      | a"b\\path |
"#,
    );
    let root = project.path();
    let source = compiled_spec(root);
    assert!(source.contains("-- Scenario: Keep <tag>"));
    assert!(source.contains(r#"value := "a\"b\\path""#), "{source}");
}

/// `compile` leaves the header of a spec alone, so telling the user to run it would never help.
#[test]
fn a_spec_in_module_mode_gets_the_reason_and_the_fix() {
    let project =
        setup("Feature: tiers\n  Scenario: a\n    Given value is 1\n    Then result is 0\n");
    let root = project.path();
    succeeded(&run(root, &["compile", "--no-agents"]));
    let spec = root.join("formal/Specs/Example.lean");
    let source = fs::read_to_string(&spec).expect("read spec");
    let public = source.replace("\nimport ", "\npublic import ");
    let public = public
        .strip_prefix("import ")
        .map_or(public.clone(), |rest| format!("public import {rest}"));
    for (source, reason, fix) in [
        (
            format!("module\n{source}"),
            "starts with `module`",
            "Remove the line `module`",
        ),
        (
            format!("module\n{public}"),
            "starts with `module`",
            "Remove the line `module`",
        ),
        (public, "with `public`, `meta` or `all`", "Write `import "),
    ] {
        fs::write(&spec, &source).expect("write spec");
        for args in [&["compile", "--no-agents"][..], &["compile", "--check"]] {
            let problem = error(&run(root, args));
            assert!(
                problem.contains(reason) && problem.contains(fix),
                "{args:?}: {problem}"
            );
            assert!(!problem.contains("is out of sync"), "{args:?}: {problem}");
        }
    }
    fs::write(&spec, &source).expect("restore spec");
    let output = run(root, &["compile", "--check"]);
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn a_field_that_is_a_keyword_is_told_to_be_renamed() {
    for name in ["end", "from", "at", "in", "open", "class", "match", "rec"] {
        let feature =
            format!("Feature: keys\n  Scenario: a\n    Given {name} is 1\n    Then result is 0\n");
        let project = setup(&feature);
        let problem = error(&run(project.path(), &["compile", "--no-agents"]));
        let expected = format!(
            "line 3: invalid or reserved Lean field name \"{name}\". Lean uses this word itself. Rename the field, for example to `{name}Value`"
        );
        assert!(problem.contains(&expected), "{name}: {problem}");
    }
}

#[test]
fn gherkin_rejects_duplicate_and_reserved_keys_and_reports_the_background_line() {
    for (given, then, detail) in [
        (
            "Given value is 1",
            "Then error is \"conflict\"",
            "reserved for wire rejections",
        ),
        (
            "Given noConfusion is 1",
            "Then result is 0",
            "reserved Lean field name",
        ),
        (
            "Given value\n      \"\"\"json\n      {\"x\":[{\"a\":1,\"\\u0061\":2}]}\n      \"\"\"",
            "Then result is 0",
            "duplicate JSON key",
        ),
    ] {
        let feature = format!("Feature: validation\n  Scenario: a\n    {given}\n    {then}\n");
        let project = setup(&feature);
        let problem = error(&run(project.path(), &["compile", "--no-agents"]));
        assert!(problem.contains(detail), "{problem}");
    }
    let project =
        setup("Feature: validation\n\n  Background:\n\n  Scenario: a\n    Then result is 0\n");
    let problem = error(&run(project.path(), &["compile", "--no-agents"]));
    assert!(
        problem.contains("line 3: Background requires a step"),
        "{problem}"
    );
}

#[test]
fn agent_install_upgrades_stale_matchers_and_flat_events_without_rewriting_current_json() {
    let project = setup(SIMPLE);
    let root = project.path();
    fs::create_dir(root.join(".agents")).expect("create Antigravity directory");
    let settings = root.join(".agents/hooks.json");
    let managed = json!({"type": "command", "command": "./hooks/bluffproof-hook.sh obsolete"});
    let custom = json!({"type": "command", "command": "custom-hook"});
    fs::write(
        &settings,
        json!({"bluffproof": {
            "PreToolUse": [{"matcher": "obsolete", "hooks": [managed, custom]}, managed],
            "SessionStart": [custom, {"hooks": [managed]}],
            "Stop": [{"hooks": [custom, managed]}, managed],
        }})
        .to_string(),
    )
    .expect("write outdated hook config");
    succeeded(&run(root, &["agents"]));
    let upgraded: Value =
        serde_json::from_str(&text(root, ".agents/hooks.json")).expect("read hooks");
    let events = &upgraded["bluffproof"];
    assert_eq!(
        events["PreToolUse"][0],
        json!({"matcher": "obsolete", "hooks": [custom]})
    );
    assert_eq!(
        events["PreToolUse"][1]["matcher"],
        "edit_file|write_file|run_command"
    );
    for event in ["SessionStart", "Stop"] {
        assert_eq!(events[event][0], custom);
        let handlers = events[event].as_array().expect("flat handlers");
        assert_eq!(handlers.len(), 2);
        assert!(
            handlers[1]["command"]
                .as_str()
                .expect("managed command")
                .ends_with(event)
        );
    }
    let compact = upgraded.to_string();
    fs::write(settings, &compact).expect("reformat valid config");
    succeeded(&run(root, &["agents", "--check"]));
    succeeded(&run(root, &["agents"]));
    assert_eq!(text(root, ".agents/hooks.json"), compact);
}

#[cfg(unix)]
#[test]
fn hooks_classify_canonical_and_lexical_paths_and_use_process_approval() {
    use std::os::unix::fs::symlink;

    let project = setup(SIMPLE);
    let root = project.path();
    compiled_spec(root);
    succeeded(&run(root, &["agents"]));
    for (name, target) in [
        ("config", ".codex/hooks.json"),
        ("lean", "formal/Specs"),
        ("features", "specs"),
    ] {
        symlink(target, root.join(name)).expect("create alias");
    }
    let external = tempfile::tempdir().expect("create external source");
    fs::write(external.path().join("source.txt"), SIMPLE).expect("write referent");
    symlink(
        external.path().join("source.txt"),
        root.join("specs/external.feature"),
    )
    .expect("alias under the protected lexical path");

    for name in [
        ".claude/settings.json",
        ".codex/hooks.json",
        ".agents/hooks.json",
        "config",
        "lean/OracleWire.lean",
    ] {
        let payload =
            json!({"cwd": root, "tool_input": {"file_path": name, "content": "replacement"}});
        assert_eq!(
            decision(&response(&hook(root, "claude", "PreToolUse", &payload))),
            "deny",
            "{name}"
        );
    }
    for name in ["features/01-example.feature", "specs/external.feature"] {
        let payload = json!({"cwd": root, "tool_input": {"file_path": name}});
        assert_eq!(
            decision(&response(&hook(root, "claude", "PreToolUse", &payload))),
            "ask",
            "{name}"
        );
        let mut command = cli(root);
        command.env("BLUFFPROOF_ALLOW_SPEC_EDIT", "1");
        assert_eq!(
            response(&run_hook(&mut command, "codex", "PreToolUse", &payload)),
            json!({})
        );
    }
}

fn git(root: &Path, args: &[&str]) {
    let output = Command::new("git")
        .args(["-c", "user.name=t", "-c", "user.email=t@example.com"])
        .args(["-c", "commit.gpgsign=false"])
        .args(args)
        .current_dir(root)
        .output()
        .expect("run git");
    succeeded(&output);
}

fn commit_all(root: &Path) {
    git(root, &["add", "-A"]);
    git(root, &["commit", "-q", "--allow-empty", "-m", "files"]);
}

#[cfg(unix)]
#[test]
fn session_baseline_survives_clean_git_status_and_tracks_linked_project_inputs() {
    use std::os::unix::fs::symlink;

    let project = setup(SIMPLE);
    let root = project.path();
    fs::create_dir(root.join("crates")).expect("create workspace directory");
    fs::create_dir(root.join("modules")).expect("create suite directory");
    let external = tempfile::tempdir().expect("create linked source");
    fs::write(external.path().join("model.rs"), "before").expect("write linked source");
    symlink(root.join("crates"), external.path().join("cycle")).expect("create dir cycle");
    symlink(external.path(), root.join("crates/shared")).expect("link directory");
    symlink("missing-file", root.join("crates/dangling")).expect("create dangling link");
    fs::write(
        root.join(".bluffproof.toml"),
        "[suites.custom]\ncommand = [\"test-suite\"]\ncwd = \"modules\"\n",
    )
    .expect("configure suite cwd");
    let input = [
        root.join("Cargo.toml"),
        root.join("crates/direct.rs"),
        root.join("modules/binding"),
        external.path().join("model.rs"),
    ];
    for path in &input {
        fs::write(path, "before").expect("create verification input");
    }
    git(root, &["init", "-q"]);
    commit_all(root);

    let payload = json!({"cwd": root});
    let stop = || response(&hook(root, "claude", "Stop", &payload));
    assert_eq!(stop(), json!({}));
    let start = hook(root, "antigravity", "SessionStart", &payload);
    assert_eq!(response(&start), json!({}));
    assert!(start.stderr.is_empty(), "{start:?}");
    let baseline: Value =
        serde_json::from_str(&text(root, "formal/.lake/bluffproof-sessions.json"))
            .expect("read session baseline");
    assert_eq!(baseline["schema_version"], 1);
    assert!(
        baseline["sessions"]["default"]
            .as_str()
            .expect("fingerprint")
            .starts_with("fnv128:")
    );
    assert_eq!(stop(), json!({}));
    for path in &input {
        fs::write(path, "after").expect("modify verification input");
        // Committing the edit leaves nothing for Git to report.
        commit_all(root);
        assert_eq!(stop()["decision"], "block", "{}", path.display());
        fs::write(path, "before").expect("restore verification input");
        commit_all(root);
        assert_eq!(stop(), json!({}));
    }
    fs::remove_file(root.join("crates/dangling")).expect("remove original dangling link");
    symlink("another-missing-file", root.join("crates/dangling")).expect("change link target");
    commit_all(root);
    assert_eq!(stop()["decision"], "block");
}

#[cfg(unix)]
#[test]
fn stop_requires_a_parity_stamp_when_implementation_suites_exist() {
    let project = setup(SIMPLE);
    let root = project.path();
    compiled_spec(root);
    fs::write(
        root.join("Cargo.toml"),
        "[package]\nname = \"fixture\"\nversion = \"0.1.0\"\n",
    )
    .expect("enable parity suite");
    git(root, &["init", "-q"]);
    commit_all(root);
    fs::create_dir(root.join("src")).expect("create source directory");
    fs::write(root.join("src/model.rs"), "").expect("write an input that is not committed");
    let payload = json!({"cwd": root});
    assert_eq!(
        response(&hook(root, "claude", "SessionStart", &payload)),
        json!({})
    );
    let baseline: Value =
        serde_json::from_str(&text(root, "formal/.lake/bluffproof-sessions.json"))
            .expect("read current fingerprint");
    let mut stamp = json!({
        "schema_version": 1,
        "fingerprint": baseline["sessions"]["default"],
        "complete": true,
        "verifier": {"version": env!("CARGO_PKG_VERSION"), "rules": 12},
    });
    let file = root.join("formal/.lake/bluffproof-verified.json");
    let stop = || response(&hook(root, "claude", "Stop", &payload));
    stamp["mode"] = json!("proof_only");
    fs::write(&file, stamp.to_string()).expect("write proof-only stamp");
    assert_eq!(stop()["decision"], "block");
    stamp["mode"] = json!("require_suites");
    fs::write(file, stamp.to_string()).expect("write parity stamp");
    assert_eq!(stop(), json!({}));
    // A commit can bring a stamp for sources that were never verified.
    git(
        root,
        &["add", "-f", "formal/.lake/bluffproof-verified.json"],
    );
    assert_eq!(stop()["decision"], "block");
}

fn workspace_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
}

/// Points a command at the repository's local Lean toolchain when one is installed. Returns
/// false when neither that toolchain nor a `lake` on `PATH` is available.
fn apply_lean_toolchain(command: &mut Command) -> bool {
    let local = workspace_root().join(".elan");
    if local.join("bin/lake").is_file() {
        let paths = std::env::var_os("PATH").unwrap_or_default();
        let paths = std::iter::once(local.join("bin")).chain(std::env::split_paths(&paths));
        command.env("ELAN_HOME", &local).env(
            "PATH",
            std::env::join_paths(paths).expect("Lean toolchain PATH"),
        );
        return true;
    }
    Command::new("lake")
        .arg("--version")
        .output()
        .is_ok_and(|output| output.status.success())
}

fn lean_environment(root: &Path) -> Option<Command> {
    let mut command = cli(root);
    if apply_lean_toolchain(&mut command) {
        return Some(command);
    }
    lean_support::lean_unavailable("real Lean regression");
    None
}

fn run_lean(root: &Path, args: &[&str]) -> Output {
    lean_environment(root)
        .expect("Lean toolchain")
        .args(args)
        .output()
        .expect("run bluffproof with Lean")
}

fn lake_command(formal: &Path) -> Option<Command> {
    let local_lake = workspace_root().join(".elan/bin/lake");
    let mut command = if local_lake.is_file() {
        Command::new(&local_lake)
    } else {
        Command::new("lake")
    };
    if !apply_lean_toolchain(&mut command) {
        lean_support::lean_unavailable("real Lean regression");
        return None;
    }
    command.current_dir(formal);
    Some(command)
}

#[test]
fn elaborated_bdd_audit_rejects_vacuous_proofs() {
    let project = setup(SIMPLE);
    let root = project.path();
    let Some(mut lean) = lean_environment(root) else {
        return;
    };
    let source = compiled_spec(root);
    lean.args(["verify", "--proof-only", "--format", "json"]);
    for (binders, statement, proof, expected) in [
        (
            "",
            "((evaluate input).result == (evaluate input).result) = true",
            "simp",
            "tautological conclusion",
        ),
        (
            "",
            "((fun x => evaluate x) input) = evaluate input",
            "rfl",
            "tautological conclusion",
        ),
        (
            "(h : False)",
            "(evaluate input).result = 1",
            "exact False.elim h",
            "contradictory hypothesis",
        ),
        (
            "(h : 0 = 1)",
            "(evaluate input).result = 1",
            "omega",
            "contradictory hypothesis",
        ),
        (
            "(h : input.value < input.value)",
            "(evaluate input).result = 1",
            "omega",
            "contradictory hypothesis",
        ),
        (
            "(n : Nat) (h1 : n = 0) (h2 : n > 0)",
            "(evaluate input).result = 1",
            "omega",
            "contradictory hypothesis",
        ),
        (
            "(h : input.value < 0)",
            "(evaluate input).result = 1",
            "omega",
            "contradictory hypothesis",
        ),
        (
            "(h : True = False)",
            "(evaluate input).result = 1",
            "exact False.elim (h ▸ True.intro)",
            "contradictory hypothesis",
        ),
        (
            "",
            "(evaluate { value := 0 }).result = 0",
            "rfl",
            "missing universal input parameter",
        ),
        (
            "(h : (evaluate input).result = 0)",
            "(evaluate input).result = 0",
            "exact h",
            "tautological conclusion",
        ),
        (
            "",
            "(let _unused := evaluate input; input.value < input.value + 1)",
            "omega",
            "missing model reference",
        ),
    ] {
        let input = if expected == "missing universal input parameter" {
            ""
        } else {
            "(input : SpecInput)"
        };
        let theorem = format!(
            "theorem rule_1_preserve_the_input {input} {binders} :\n    {statement} := by\n  {proof}"
        );
        fs::write(root.join(EXAMPLE_LEAN), source.replace(RULE_STUB, &theorem))
            .expect("write proof");
        let output = lean.output().expect("verify elaborated proof");
        let report: Value = serde_json::from_slice(&output.stdout).expect("Lean audit report");
        assert_eq!(output.status.code(), Some(11), "{theorem}: {report}");
        let failure = report["failureExcerpt"].as_str().expect("vacuity report");
        assert!(
            failure.contains(&format!(
                "VACUOUS_THM:Specs.Example.rule_1_preserve_the_input:{expected}"
            )),
            "{theorem}: {report}"
        );
    }
}
#[test]
fn elaborated_bdd_audit_accepts_a_universal_recursive_model_proof() {
    let project = setup(SIMPLE);
    let root = project.path();
    let Some(mut lean) = lean_environment(root) else {
        return;
    };
    let source = compiled_spec(root);
    lean.args(["verify", "--proof-only", "--format", "json"]);
    let recursive = source
        .replace(
            "  def evaluate (_input : SpecInput) : SpecOutput :=\n    { result := 0 : SpecOutput }",
            "  def evaluate (input : SpecInput) : SpecOutput :=
    if h : input.value = 0 then ⟨0⟩ else evaluate ⟨input.value - 1⟩
  termination_by input.value
  decreasing_by omega",
        )
        .replace(
            RULE_STUB,
            "theorem rule_1_preserve_the_input (input : SpecInput) : (evaluate input).result = 0 := by
  rcases input with ⟨value⟩
  induction value with
  | zero => simp [evaluate]
  | succ value ih =>
    rw [evaluate.eq_def]
    simpa using ih",
        );
    assert!(recursive.contains("termination_by"));
    fs::write(root.join(EXAMPLE_LEAN), recursive).expect("write recursive model");
    succeeded(
        &lean
            .output()
            .expect("verify well-founded model and generated example"),
    );
}

#[test]
fn parity_regeneration_updates_generated_blocks_and_preserves_user_adapters() {
    for (language, test) in [
        ("rust", "tests/01_example_oracle.rs"),
        ("ts", "tests/01_example.oracle.test.ts"),
        ("python", "tests/test_01_example_oracle.py"),
    ] {
        let project = setup(SIMPLE);
        let root = project.path();
        let args = ["compile", "--no-agents", "--lang", language];
        succeeded(&run(root, &args));

        let source = text(root, test);
        let marker = if language == "python" { "#" } else { "//" };
        let open = format!("{marker} END GENERATED PARITY HARNESS\n");
        let close = format!("{marker} BEGIN GENERATED PARITY TESTS\n");
        let (_, tail) = source.split_once(&open).expect("end of harness");
        let (adapter, _) = tail.split_once(&close).expect("beginning of tests");
        let user_adapter = format!("{marker} User-owned imports and adapter\n{adapter}");
        fs::write(root.join(test), source.replace(adapter, &user_adapter)).expect("edit adapter");
        succeeded(&run(root, &["compile", "--check"]));

        let tampered = text(root, test).replace("counterexample input:", "changed diagnostic:");
        fs::write(root.join(test), tampered).expect("change generated tests");
        assert!(error(&run(root, &["compile", "--check"])).contains(test));
        fs::write(
            root.join("specs/01-example.feature"),
            SIMPLE.replace("Then result is 0", "Then result is 1"),
        )
        .expect("change expected result");
        succeeded(&run(root, &args));
        let regenerated = text(root, test);
        assert!(regenerated.contains(&user_adapter), "{test}");
        assert!(regenerated.contains("counterexample input:"), "{test}");
        assert_ne!(regenerated, source);
        succeeded(&run(root, &["compile", "--check"]));
    }
}

#[test]
fn generated_invalid_enum_is_outside_the_declared_variants() {
    let project = setup(
        r#"
@slug(01-example) @enum(status: __invalid_enum__, __invalid_enum___, valid)
Feature: Enum
  Scenario: Candidate variant
    Given status is "__invalid_enum__"
    Then result is 0
"#,
    );
    let root = project.path();
    succeeded(&run(root, &["compile", "--no-agents", "--lang", "ts"]));
    let tests = text(root, "tests/01_example.oracle.test.ts");
    assert!(
        tests.contains(r#"{\"status\":\"__invalid_enum____\"}"#),
        "{tests}"
    );
}

#[cfg(unix)]
fn install_parity_fixtures(root: &Path) {
    fs::create_dir(root.join("src")).expect("create project sources");
    fs::write(
        root.join("src/lib.rs"),
        "pub fn evaluate_value(_value: u64) -> u64 { 0 }\n",
    )
    .expect("create Rust implementation");
    fs::write(
        root.join("Cargo.toml"),
        "[package]\nname = \"parity-fixture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .expect("create Rust manifest");
    fs::write(
        root.join("Cargo.lock"),
        "version = 4\n\n[[package]]\nname = \"parity-fixture\"\nversion = \"0.1.0\"\n",
    )
    .expect("create lockfile");
    fs::write(
        root.join("package.json"),
        "{\"name\":\"parity-fixture\",\"type\":\"module\"}\n",
    )
    .expect("create TypeScript manifest");
    fs::write(
        root.join(".bluffproof.toml"),
        r#"
[suites.Rust]
command = ["cargo", "test", "--locked"]
[suites.TypeScript]
command = ["node", "--test", "tests/01_example.oracle.test.ts"]
[suites.Python]
command = ["python3", "-m", "unittest", "discover", "-s", "tests"]
"#,
    )
    .expect("register parity suites");
    for language in ["rust", "ts", "python"] {
        succeeded(&run(root, &["compile", "--no-agents", "--lang", language]));
    }
    let lean = text(root, EXAMPLE_LEAN);
    fs::write(root.join(EXAMPLE_LEAN), lean.replace(RULE_STUB, VALID_RULE)).expect("prove model");
    set_parity_adapter(
        root,
        "tests/01_example_oracle.rs",
        "//",
        r#"
fn evaluate(input: &Json) -> Json {
    let Json::Object(fields) = input else {
        panic!("expected an object");
    };
    let Json::Nat(value) = fields["value"] else {
        panic!("expected a natural number");
    };
    Json::Object([("result".into(), Json::Nat(parity_fixture::evaluate_value(value)))].into())
}
"#,
    );
    set_parity_adapter(
        root,
        "tests/01_example.oracle.test.ts",
        "//",
        r"
import { evaluateValue } from '../src/model.ts';

function evaluate(input: Json): Json {
  if (typeof input !== 'object' || !('value' in input) || typeof input.value !== 'number') {
    throw new Error('expected a natural number');
  }
  return { result: evaluateValue(input.value) };
}
",
    );
    set_parity_adapter(
        root,
        "tests/test_01_example_oracle.py",
        "#",
        "from parity_model import evaluate",
    );
    fs::write(
        root.join("src/model.ts"),
        "export function evaluateValue(_value: number): number { return 0; }\n",
    )
    .expect("create TypeScript implementation");
    fs::write(
        root.join("src/parity_model.py"),
        "def evaluate(value):\n    return {\"result\": 0}\n",
    )
    .expect("write implementation under src");
}

#[cfg(unix)]
fn set_parity_adapter(root: &Path, path: &str, comment: &str, adapter: &str) {
    let generated = text(root, path);
    let footer = format!("{comment} END GENERATED PARITY HARNESS\n");
    let tests = format!("{comment} BEGIN GENERATED PARITY TESTS\n");
    let (harness, tail) = generated.split_once(&footer).expect("generated harness");
    let (_, body) = tail.split_once(&tests).expect("generated tests");
    fs::write(
        root.join(path),
        format!("{harness}{footer}\n{adapter}\n\n{tests}{body}"),
    )
    .expect("connect production adapter");
}

#[cfg(unix)]
const FIXTURE_ORACLE: &str = r#"#!/usr/bin/env python3
import json
import os
import sys
import time

assert "__BLUFFPROOF_REAL_ORACLE" not in os.environ
assert "__BLUFFPROOF_ORACLE_REPLIES" not in os.environ
for line in sys.stdin:
    value = json.loads(line)["input"]
    valid = (isinstance(value, dict) and list(value) == ["value"]
             and type(value["value"]) is int and 0 <= value["value"] <= 9007199254740991)
    print(json.dumps({"result": 0} if valid else {"error": "invalid value"}), flush=True)
if os.environ.get("FIXTURE_ORACLE_MODE") == "nonzero":
    sys.exit(7)
if os.environ.get("FIXTURE_ORACLE_MODE") == "timeout":
    time.sleep(45)
os.makedirs("target", exist_ok=True)
with open("target/oracle-eof", "a", encoding="utf-8") as marker:
    marker.write("EOF\n")
"#;

fn has_python() -> bool {
    Command::new("python3")
        .arg("--version")
        .output()
        .is_ok_and(|output| output.status.success())
}

#[cfg(unix)]
fn supports_typescript() -> bool {
    Command::new("node")
        .args(["-e", "process.exit(process.features.typescript ? 0 : 1)"])
        .output()
        .is_ok_and(|output| output.status.success())
}

/// Runs each generated harness against an oracle that stays open after its input ends. `verify`
/// refuses an edited harness, so the suites run without it, with a limit shorter than 30 seconds.
#[cfg(unix)]
fn assert_harnesses_bound_the_shutdown(root: &Path, oracle: &Path) {
    let suites: [(&str, &str, &str, &[&str]); 3] = [
        (
            "tests/01_example_oracle.rs",
            "Duration::from_secs(30)",
            "Duration::from_secs(5)",
            &["cargo", "test", "--locked"],
        ),
        (
            "tests/01_example.oracle.test.ts",
            "TIMEOUT_MS = 30_000",
            "TIMEOUT_MS = 5_000",
            &["node", "--test", "tests/01_example.oracle.test.ts"],
        ),
        (
            "tests/test_01_example_oracle.py",
            "TIMEOUT_SECONDS = 30",
            "TIMEOUT_SECONDS = 5",
            &["python3", "-m", "unittest", "discover", "-s", "tests"],
        ),
    ];
    for (path, limit, shorter, command) in suites {
        let harness = text(root, path);
        assert!(harness.contains(limit), "{path} has its limit");
        fs::write(root.join(path), harness.replace(limit, shorter)).expect("shorten limit");
        let output = Command::new(command[0])
            .args(&command[1..])
            .current_dir(root)
            .env("BLUFFPROOF_ORACLE_BIN", oracle)
            .env("FIXTURE_ORACLE_MODE", "timeout")
            .output()
            .expect("run suite");
        fs::write(root.join(path), harness).expect("restore harness");
        let printed = [output.stdout, output.stderr].concat();
        let printed = String::from_utf8_lossy(&printed);
        assert!(!output.status.success(), "{path}: {printed}");
        assert!(printed.contains("within 30 seconds"), "{path}: {printed}");
    }
}

#[cfg(unix)]
#[test]
fn verify_reports_expected_then_actual_in_all_languages_and_requires_clean_oracle_eof() {
    let project = setup(SIMPLE);
    let root = project.path();
    let Some(mut lean) = lean_environment(root) else {
        return;
    };
    if !lean_support::has_tool("Node with TypeScript", supports_typescript())
        || !lean_support::has_tool("Python 3", has_python())
    {
        return;
    }
    install_parity_fixtures(root);
    let oracle = root.join("oracle's executable");
    executable(&oracle, FIXTURE_ORACLE);
    lean.env("BLUFFPROOF_ORACLE_BIN", &oracle)
        .env("__BLUFFPROOF_REAL_ORACLE", "obsolete")
        .env("__BLUFFPROOF_ORACLE_REPLIES", "obsolete")
        .env_remove("FIXTURE_ORACLE_MODE")
        // `--require-suites` refuses an oracle that was not built from the sources.
        .args(["verify", "--format", "json"]);
    let passed = lean.output().expect("verify clean shutdown");
    succeeded(&passed);
    let report: Value = serde_json::from_slice(&passed.stdout).expect("read parity evidence");
    for suite in report["suites"]
        .as_array()
        .expect("polyglot suite evidence")
    {
        assert_eq!(suite["comparisonMode"], "suite_reported", "{suite}");
        // One scenario, 1,000 sampled inputs, and the guided inputs.
        assert!(
            suite["suiteReportedComparisons"].as_u64() > Some(1001),
            "{suite}"
        );
        assert_eq!(
            suite["oracleReplies"], suite["suiteReportedComparisons"],
            "{suite}"
        );
    }
    // Each of the three suites closes its oracle, and verify asks the oracle once more after each.
    assert_eq!(text(root, "target/oracle-eof"), "EOF\n".repeat(6));

    lean.env("FIXTURE_ORACLE_MODE", "nonzero");
    let failed = lean.output().expect("verify unsuccessful shutdown");
    assert_eq!(failed.status.code(), Some(13), "{failed:?}");
    let report: Value = serde_json::from_slice(&failed.stdout).expect("parity report");
    let suites = report["suites"].as_array().expect("all suites reported");
    assert_eq!(suites.len(), 3);
    for suite in suites {
        assert_eq!(suite["passed"], false);
        let detail = suite["detail"].as_str().expect("shutdown error");
        assert!(detail.contains("oracle exited unsuccessfully"), "{suite}");
    }
    assert_harnesses_bound_the_shutdown(root, &oracle);

    fs::write(
        root.join("src/lib.rs"),
        "pub fn evaluate_value(value: u64) -> u64 { if value == 0 { 0 } else { 13 } }\n",
    )
    .expect("plant Rust bug");
    fs::write(
        root.join("src/model.ts"),
        "export function evaluateValue(value: number): number { return value === 0 ? 0 : 13; }\n",
    )
    .expect("plant TypeScript bug");
    fs::write(
        root.join("src/parity_model.py"),
        "def evaluate(value):\n    return {\"result\": 0 if value[\"value\"] == 0 else 13}\n",
    )
    .expect("plant Python bug");
    lean.env_remove("FIXTURE_ORACLE_MODE");
    let failed = lean.output().expect("verify planted differences");
    assert_eq!(failed.status.code(), Some(13), "{failed:?}");
    let report: Value = serde_json::from_slice(&failed.stdout).expect("parity report");
    let suites = report["suites"].as_array().expect("all suites reported");
    assert_eq!(suites.len(), 3);
    for suite in suites {
        let detail = suite["detail"].as_str().expect("comparison error");
        assert!(
            detail.contains("counterexample input: {\"value\":"),
            "{suite}"
        );
        assert!(detail.contains("expected: {\"result\":0}"), "{suite}");
        assert!(detail.contains("actual: {\"result\":13}"), "{suite}");
    }
}

#[cfg(unix)]
#[test]
fn typescript_fast_check_uses_nested_arbitraries_that_type_check() {
    use std::os::unix::fs::symlink;

    let dependencies = workspace_root().join("node_modules");
    let installed = dependencies.join("fast-check/package.json").is_file()
        && dependencies.join(".bin/tsc").is_file();
    if !lean_support::has_tool("the workspace's Node dependencies (`npm ci`)", installed) {
        return;
    }
    let project = setup(NESTED);
    let root = project.path();
    symlink(dependencies, root.join("node_modules")).expect("link TypeScript dependencies");
    fs::write(
        root.join("package.json"),
        r#"{"type":"module","devDependencies":{"fast-check":"*"}}"#,
    )
    .expect("enable fast-check");
    succeeded(&run(root, &["compile", "--no-agents", "--lang", "ts"]));
    let path = "tests/01_example.oracle.test.ts";
    let generated = text(root, path);
    assert!(generated.contains("fc.asyncProperty(relatedInputs(guide)"));
    assert!(generated.contains("fc.array(arbitrary(shape[0], guide)"));
    assert!(generated.contains("fc.record("));
    assert!(generated.contains("fc.constantFrom(...shape.$enum)"));
    assert!(!generated.contains("function random("));
    // fast-check 5 has neither a default export nor `check`.
    assert!(generated.contains("import * as fc from"));
    assert!(!generated.contains("fc.check("));
    let checked = Command::new(root.join("node_modules/.bin/tsc"))
        .current_dir(root)
        .args([
            "--noEmit",
            "--strict",
            "--noUncheckedIndexedAccess",
            "--noUnusedLocals",
            "--module",
            "NodeNext",
            "--target",
            "ES2022",
            "--types",
            "node",
            path,
        ])
        .output()
        .expect("type-check generated fast-check fixture");
    succeeded(&checked);
}

#[test]
fn generated_lean_blocks_require_the_feature_namespace_at_each_marker() {
    let project = setup(SIMPLE);
    let root = project.path();
    let source = compiled_spec(root);
    for (begin, end) in [
        ("-- BEGIN GENERATED TYPES", "-- END GENERATED TYPES"),
        ("-- BEGIN GENERATED EXAMPLES", "-- END GENERATED EXAMPLES"),
    ] {
        for (outer, close) in [
            ("namespace Shadow", "end Shadow"),
            ("section Shadow", "end Shadow"),
            ("mutual", "end"),
        ] {
            let wrapped = source
                .replace(begin, &format!("{outer}\n{begin}"))
                .replace(&format!("{end}\n"), &format!("{end}\n{close}\n"));
            fs::write(root.join(EXAMPLE_LEAN), wrapped).expect("wrap generated block");
            let check = run(root, &["compile", "--check"]);
            assert_eq!(check.status.code(), Some(10), "{begin}, {outer}");
            assert!(error(&check).contains("out of sync"), "{check:?}");
        }
    }
    fs::write(root.join(EXAMPLE_LEAN), source).expect("restore generated Lean");
    succeeded(&run(root, &["compile", "--check"]));
}

#[test]
fn default_manifest_harnesses_must_exist_and_remain_live() {
    let project = setup(SIMPLE);
    let root = project.path();
    for manifest in ["Cargo.toml", "package.json", "pyproject.toml"] {
        fs::write(root.join(manifest), "").expect("create manifest");
    }
    compiled_spec(root);
    for (path, comment, open, close) in [
        ("tests/01_example_oracle.rs", "//", "/*", "*/"),
        ("tests/01_example.oracle.test.ts", "//", "/*", "*/"),
        ("tests/test_01_example_oracle.py", "#", "\"\"\"", "\"\"\""),
    ] {
        let baseline = text(root, path);
        fs::remove_file(root.join(path)).expect("remove parity harness");
        assert!(error(&run(root, &["compile", "--check"])).contains(path));
        fs::write(root.join(".bluffproof.toml"), "[suites]\n").expect("override suites");
        succeeded(&run(root, &["compile", "--check"]));
        fs::remove_file(root.join(".bluffproof.toml")).expect("restore suite detection");
        for block in ["HARNESS", "TESTS"] {
            let begin = format!("{comment} BEGIN GENERATED PARITY {block}");
            let end = format!("{comment} END GENERATED PARITY {block}\n");
            let wrapped = baseline
                .replace(&begin, &format!("{open}\n{begin}"))
                .replace(&end, &format!("{end}{close}\n"));
            fs::write(root.join(path), wrapped).expect("comment out parity block");
            assert!(error(&run(root, &["compile", "--check"])).contains(path));
        }
        fs::write(root.join(path), baseline).expect("restore parity harness");
    }
    succeeded(&run(root, &["compile", "--check"]));
}

#[test]
fn codex_native_and_shell_patches_share_generated_region_protection() {
    let project = setup(SIMPLE);
    let root = project.path();
    compiled_spec(root);
    let patch = |target, changes| {
        format!("*** Begin Patch\n*** Update File: {target}\n@@\n{changes}\n*** End Patch")
    };
    let allowed = patch(EXAMPLE_LEAN, "-  sorry\n+  rfl");
    let changes_type = patch(EXAMPLE_LEAN, "-  value : Nat\n+  value : Bool");
    for (text, permitted) in [(allowed.as_str(), true), (changes_type.as_str(), false)] {
        let host = json!({"cwd": root, "hook_event_name": "PreToolUse", "tool_name": "apply_patch", "tool_input": {"command": text}});
        let result = hook(root, "codex", "PreToolUse", &host);
        assert_eq!(
            result.status.code(),
            Some(if permitted { 0 } else { 2 }),
            "{result:?}"
        );
        let mut host = host;
        host["hook_event_name"] = json!("PostToolUse");
        let context = response(&hook(root, "codex", "PostToolUse", &host));
        assert!(
            context.to_string().contains("verify --proof-only"),
            "{context}"
        );
        for input in [
            json!(text),
            json!({"input": text}),
            json!({"patch": text}),
            json!({"content": text}),
            json!({"command": format!("apply_patch <<'END'\n{text}\nEND")}),
            json!({"command": format!("apply_patch '{text}'")}),
        ] {
            let tool = if input.get("command").is_some() {
                "Bash"
            } else {
                "apply_patch"
            };
            let payload = json!({"cwd": root, "tool_name": tool, "tool_input": input});
            let result = hook(root, "codex", "PreToolUse", &payload);
            assert_eq!(
                result.status.code(),
                Some(if permitted { 0 } else { 2 }),
                "{result:?}"
            );
            let context = response(&hook(root, "codex", "PostToolUse", &payload));
            assert!(
                context.to_string().contains("verify --proof-only"),
                "{context}"
            );
        }
    }
    for path in [
        ".claude/settings.local.json",
        "target/debug/bluffproof",
        "formal/.lake/bluffproof-sessions.json",
        "formal/Specs/OracleWire.lean",
        "formal/Main.lean",
        "formal/Specs.lean",
        "formal/lakefile.toml",
        "specs/01-example.feature",
    ] {
        let payload = json!({"cwd": root, "tool_name": "apply_patch", "hook_event_name": "PreToolUse", "tool_input": {"command": patch(path, "+changed")}});
        assert_eq!(
            hook(root, "codex", "PreToolUse", &payload).status.code(),
            Some(2),
            "{path}"
        );
    }
    for (path, expected) in [
        ("specs/01-example.feature", "bluffproof compile"),
        ("formal/Specs/OracleWire.lean", "verify --proof-only"),
        ("formal/Main.lean", "bluffproof compile"),
        ("formal/Specs.lean", "bluffproof compile"),
        ("formal/lakefile.toml", "bluffproof compile"),
    ] {
        let payload = json!({"cwd": root, "hook_event_name": "PostToolUse", "tool_name": "apply_patch", "tool_input": {"command": patch(path, "+changed")}});
        let context = response(&hook(root, "codex", "PostToolUse", &payload));
        assert!(context.to_string().contains(expected), "{path}: {context}");
    }
    let payload = json!({"cwd": root, "hook_event_name": "PostToolUse", "tool_name": "apply_patch",
        "tool_input": {"command": patch("notes.txt", "+echo example > formal/Specs/Example.lean")}});
    assert_eq!(
        response(&hook(root, "codex", "PostToolUse", &payload)),
        json!({})
    );
    let move_lean = format!(
        "*** Begin Patch\n*** Update File: {EXAMPLE_LEAN}\n*** Move to: model.lean\n@@\n-  sorry\n+  rfl\n*** End Patch"
    );
    let payload = json!({"cwd": root, "tool_name": "apply_patch", "tool_input": move_lean});
    assert_eq!(
        hook(root, "codex", "PreToolUse", &payload).status.code(),
        Some(2)
    );
}

#[cfg(unix)]
#[test]
fn installed_hooks_require_per_session_baselines_and_preserve_them_across_start_events() {
    let project = setup(SIMPLE);
    let root = project.path();
    succeeded(&run(root, &["agents"]));
    git(root, &["init", "-q"]);
    commit_all(root);
    let stop = |key| hook(root, "codex", "Stop", &json!({"threadId": key}));
    let start = |key, source| {
        succeeded(&hook(
            root,
            "codex",
            "SessionStart",
            &json!({"session_id": key, "source": source}),
        ));
    };
    assert_eq!(stop("A").status.code(), Some(2));
    start("A", "startup");
    succeeded(&stop("A"));
    assert_eq!(stop("unknown").status.code(), Some(2));

    fs::write(root.join("check.sh"), "changed").expect("add root source");
    commit_all(root);
    std::thread::scope(|scope| {
        for key in ["B", "C", "D"] {
            let start = &start;
            scope.spawn(move || start(key, "startup"));
        }
    });
    for source in ["resume", "compact", "clear", "fork", "startup"] {
        start("A", source);
        assert_eq!(stop("A").status.code(), Some(2), "{source}");
    }
    for key in ["B", "C", "D"] {
        succeeded(&stop(key));
    }
    let sessions: Value =
        serde_json::from_str(&text(root, "formal/.lake/bluffproof-sessions.json"))
            .expect("read baselines");
    assert_ne!(sessions["sessions"]["A"], sessions["sessions"]["B"]);
    fs::write(
        root.join("formal/.lake/bluffproof-verified.json"),
        json!({
            "schema_version": 1, "fingerprint": sessions["sessions"]["B"], "mode": "proof_only",
            "verifier": {"version": env!("CARGO_PKG_VERSION"), "rules": 12},
        })
        .to_string(),
    )
    .expect("record passing verification");
    start("A", "resume");
    let after_resume: Value =
        serde_json::from_str(&text(root, "formal/.lake/bluffproof-sessions.json"))
            .expect("read resumed baselines");
    assert_eq!(sessions, after_resume);
    start("A", "startup");
    let after_startup: Value =
        serde_json::from_str(&text(root, "formal/.lake/bluffproof-sessions.json"))
            .expect("read startup baselines");
    assert_eq!(after_startup["sessions"]["A"], sessions["sessions"]["B"]);
    // A valid verification stamp allows stopping even in a session with no SessionStart baseline.
    succeeded(&stop("unknown"));
    fs::write(root.join("check.sh"), "unverified").expect("invalidate verification stamp");
    assert_eq!(stop("unknown").status.code(), Some(2));
}

#[cfg(unix)]
#[test]
fn fingerprint_includes_flat_sources_link_targets_and_external_suite_inputs() {
    use std::os::unix::fs::symlink;

    let container = tempfile::tempdir().expect("create outer workspace");
    git(container.path(), &["init", "-q"]);
    let root = &container.path().join("project");
    fs::create_dir_all(root.join("specs")).expect("create nested project's specs");
    fs::write(root.join("specs/01-example.feature"), SIMPLE).expect("write fixture");
    let modules = root.join("mypkg");
    fs::create_dir(&modules).expect("create flat Python package");
    let outside = tempfile::tempdir_in(root.parent().expect("project parent"))
        .expect("create external source");
    let command = tempfile::tempdir_in(root.parent().expect("project parent"))
        .expect("create external command");
    let relative = |path: &Path| format!("../{}", path.file_name().unwrap().to_string_lossy());
    fs::write(
        root.join(".bluffproof.toml"),
        format!(
            "[suites.custom]\ncwd = {:?}\ncommand = [{:?}]\n",
            relative(outside.path()),
            format!("{}/verify.sh", relative(command.path()))
        ),
    )
    .expect("configure external suite paths");
    let target = tempfile::NamedTempFile::new().expect("create external symlink target");
    symlink(target.path(), root.join("link.py")).expect("link external file");
    let paths = [
        root.join("check.sh"),
        modules.join("core.py"),
        outside.path().join("suite.py"),
        command.path().join("verify.sh"),
        target.path().to_path_buf(),
    ];
    for path in &paths {
        fs::write(path, "before").expect("write baseline fixture");
    }
    commit_all(container.path());
    // Neither of these is a verification input.
    for path in ["docs/example.md", ".claude/settings.json"] {
        let path = root.join(path);
        fs::create_dir_all(path.parent().expect("parent")).expect("create directory");
        fs::write(path, "{}").expect("write a file that is no input");
    }
    succeeded(&hook(root, "codex", "SessionStart", &json!({})));
    let stop = || hook(root, "codex", "Stop", &json!({}));
    succeeded(&stop());
    for path in &paths {
        fs::write(path, "after").expect("modify a verification input");
        assert_eq!(stop().status.code(), Some(2), "{}", path.display());
        fs::write(path, "before").expect("restore verification input");
        succeeded(&stop());
    }
    fs::write(modules.join("new.py"), "").expect("write an input that is not committed");
    // The new session's baseline holds the file, so only the comparison with the commit is left.
    succeeded(&hook(
        root,
        "codex",
        "SessionStart",
        &json!({"sessionId": "new"}),
    ));
    let stop = hook(root, "codex", "Stop", &json!({"sessionId": "new"}));
    assert_eq!(stop.status.code(), Some(2));
}

#[test]
fn generated_formal_entrypoints_reject_interception_and_build_target_changes() {
    let project = setup(SIMPLE);
    let root = project.path();
    let source = compiled_spec(root);
    fs::write(
        root.join(EXAMPLE_LEAN),
        source.replace(RULE_STUB, VALID_RULE),
    )
    .expect("prove model");
    for (path, old, new) in [
        (
            "formal/Main.lean",
            "dispatchSpec slug inputJson",
            "dispatchSpec (if slug = \"example\" then \"unknown\" else slug) inputJson",
        ),
        (
            "formal/Main.lean",
            "  | other =>",
            "  | \"example\" => Specs.Example.evalWireJson inputJson\n  | other =>",
        ),
        (
            "formal/Specs.lean",
            "import Specs.ExampleCheck",
            "import Specs.ExampleCheck\nopen Specs",
        ),
        ("formal/lakefile.toml", "root = \"Main\"", "root = \"Fake\""),
    ] {
        let baseline = text(root, path);
        let changed = baseline.replace(old, new);
        assert_ne!(baseline, changed);
        let payload = json!({"tool_input": {"file_path": path, "content": changed}});
        let denied = hook(root, "codex", "PreToolUse", &payload);
        assert_eq!(denied.status.code(), Some(2), "{denied:?}");
        assert!(error(&denied).contains("Keep generated formal entrypoints intact"));
        let payload = json!({"tool_input": {"command": format!("printf x > {path}")}});
        assert_eq!(
            hook(root, "codex", "PreToolUse", &payload).status.code(),
            Some(2)
        );
        fs::write(root.join(path), changed).expect("change generated entrypoint");
        let check = run(root, &["compile", "--check"]);
        assert_eq!(check.status.code(), Some(10), "{check:?}");
        assert!(error(&check).contains(path), "{check:?}");
        if let Some(mut lean) = lean_environment(root) {
            let output = lean
                .args(["verify", "--proof-only", "--format", "json"])
                .output()
                .expect("verify entrypoint");
            assert_eq!(output.status.code(), Some(10), "{output:?}");
            let report: Value = serde_json::from_slice(&output.stdout).expect("read report");
            assert_eq!(report["lakeBuild"], "pending", "{report}");
            let failure = report["failureExcerpt"].as_str().expect("entrypoint error");
            assert!(
                failure.contains("Spec discovery failed") && failure.contains(path),
                "{report}"
            );
        }
        if path == "formal/lakefile.toml" {
            succeeded(&run(root, &["compile", "--no-agents"]));
            assert_eq!(text(root, path), baseline);
        } else {
            fs::write(root.join(path), baseline).expect("restore entrypoint");
        }
    }
}

#[test]
fn generated_model_reference_cannot_be_shadowed_by_local_notation() {
    let project = setup(SIMPLE);
    let root = project.path();
    let source = compiled_spec(root);
    for declaration in [
        "local notation \"evaluate\" => fake",
        "local notation\n  \"evaluate\" => fake",
        "local notation (name := «x\"») \"evaluate\" => fake",
        "@[inherit_doc fake] local notation \"evaluate\" => fake",
        "@[inherit_doc fake]\n@[inherit_doc fake] local prefix:70 \"evaluate\" => fake",
    ] {
        let changed = source.replace(
            "-- BEGIN GENERATED WIRE",
            &format!("def fake (_input : SpecInput) : SpecOutput := ⟨0⟩\n{declaration}\n\n-- BEGIN GENERATED WIRE"),
        ).replace(RULE_STUB, VALID_RULE);
        fs::write(root.join(EXAMPLE_LEAN), changed)
            .expect("shadow the unqualified evaluate reference");
        let output = run(root, &["compile", "--check"]);
        assert_eq!(output.status.code(), Some(10), "{output:?}");
        assert!(error(&output).contains("shadows the generated evaluate reference"));
        if let Some(mut lean) = lean_environment(root) {
            let output = lean
                .args(["verify", "--proof-only", "--format", "json"])
                .output()
                .expect("verify shadowed model");
            let report: Value =
                serde_json::from_slice(&output.stdout).expect("read discovery report");
            assert_eq!(output.status.code(), Some(10), "{report}");
            assert_eq!(report["lakeBuild"], "pending", "{report}");
            assert!(
                report["failureExcerpt"]
                    .as_str()
                    .unwrap()
                    .contains("shadows the generated evaluate reference"),
                "{report}"
            );
        }
    }
}

#[test]
fn wire_audit_rejects_handwritten_json_instances() {
    let project = setup(SIMPLE);
    let root = project.path();
    let Some(mut lean) = lean_environment(root) else {
        return;
    };
    let source = compiled_spec(root).replace(RULE_STUB, VALID_RULE);
    for (instance, name) in [
        (
            r#"instance (priority := high) handwrittenOutput : ToJson SpecOutput :=
  ⟨fun _ => Json.mkObj [("result", Lean.toJson (0 : Nat))]⟩"#,
            "handwrittenOutput",
        ),
        (
            "instance (priority := high) handwrittenInput : FromJson SpecInput := ⟨fun _ => .ok ⟨0⟩⟩",
            "handwrittenInput",
        ),
    ] {
        let altered = source.replace(
            "-- BEGIN GENERATED WIRE",
            &format!("{instance}\n\n-- BEGIN GENERATED WIRE"),
        );
        fs::write(root.join(EXAMPLE_LEAN), altered).expect("install alternate JSON instance");
        succeeded(&run(root, &["compile", "--check"]));
        let output = lean
            .args(["verify", "--proof-only", "--format", "json"])
            .output()
            .expect("verify codec graph");
        let report: Value = serde_json::from_slice(&output.stdout).expect("read axiom report");
        assert_eq!(output.status.code(), Some(11), "{report}");
        assert_eq!(report["axiomAudit"], "failed", "{report}");
        let failure = report["failureExcerpt"].as_str().expect("audit failure");
        assert!(failure.contains(&format!("INVALID_WIRE:Specs.Example:evalWireJson uses handwritten declaration Specs.Example.{name}")), "{failure}");
        lean = lean_environment(root).expect("Lean remains available");
    }
}

#[test]
fn wire_audit_accepts_derived_codecs_for_nested_structs_enums_and_arrays() {
    let project = setup(NESTED);
    let root = project.path();
    let Some(mut lean) = lean_environment(root) else {
        return;
    };
    let proof = r"theorem rule_1_preserve_the_input (input : SpecInput) :
    (evaluate input).result ≤ 9007199254740991 := by
  unfold evaluate
  split <;> decide";
    let source = compiled_spec(root).replace(RULE_STUB, proof);
    fs::write(root.join(EXAMPLE_LEAN), source).expect("prove non-vacuous nested model bound");
    let output = lean
        .args(["verify", "--proof-only", "--format", "json"])
        .output()
        .expect("verify derived codecs");
    succeeded(&output);
    let report: Value = serde_json::from_slice(&output.stdout).expect("read axiom report");
    assert_eq!(report["axiomAudit"], "passed", "{report}");
    assert_eq!(report["bddScenarios"], "passed", "{report}");
}

#[test]
fn elaborated_bdd_audit_splits_generalized_boolean_projections() {
    let feature = SIMPLE.replace("Then result is 0", "Then result is true");
    let project = setup(&feature);
    let root = project.path();
    let Some(mut lean) = lean_environment(root) else {
        return;
    };
    let theorem = r"theorem rule_1_preserve_the_input (input : SpecInput) :
    (if (evaluate input).result then (17 : Nat) else 19) = 17 ∨
    (if (evaluate input).result then (17 : Nat) else 19) = 19 := by
  cases (evaluate input).result <;> simp";
    let source = compiled_spec(root).replace(RULE_STUB, theorem);
    fs::write(root.join(EXAMPLE_LEAN), source).expect("write Boolean projection proof");
    let output = lean
        .args(["verify", "--proof-only", "--format", "json"])
        .output()
        .expect("audit Boolean proof");
    let report: Value = serde_json::from_slice(&output.stdout).expect("read audit report");
    assert_eq!(output.status.code(), Some(11), "{report}");
    assert!(
        report["failureExcerpt"]
            .as_str()
            .unwrap()
            .contains("tautological conclusion"),
        "{report}"
    );
}

#[cfg(unix)]
#[test]
fn generated_rust_and_python_queries_bound_blocked_large_writes() {
    let project = setup(SIMPLE);
    let root = project.path();
    if !lean_support::has_tool("Python 3", has_python()) {
        return;
    }
    install_parity_fixtures(root);
    let oracle = root.join("oracle-sleeps");
    executable(&oracle, "#!/bin/sh\nexec /bin/sleep 9\n");
    let rust_file = root.join("tests/01_example_oracle.rs");
    // The generated limit of 30 seconds would only make this test slower.
    let harness = fs::read_to_string(&rust_file).expect("read Rust harness");
    let mut source = harness.replace("Duration::from_secs(30)", "Duration::from_secs(5)");
    assert_ne!(source, harness, "the harness has its limit");
    source.push_str(
        r#"
#[test]
fn blocked_write() {
    let start = Instant::now();
    let result = std::panic::catch_unwind(|| {
        let mut oracle = Oracle::start().expect("oracle installed");
        oracle.query(&" ".repeat(1 << 20))
    });
    let error = result.expect_err("blocked write must fail");
    assert!(error.downcast_ref::<String>().unwrap().contains("request write timed out"));
    assert!(start.elapsed() < Duration::from_secs(8));
}
"#,
    );
    fs::write(rust_file, source).expect("add Rust writer regression");
    let python = r#"
import os, runpy, time
Oracle = runpy.run_path("tests/test_01_example_oracle.py")["Oracle"]
assert Oracle.query.__globals__["TIMEOUT_SECONDS"] == 30
Oracle.query.__globals__["TIMEOUT_SECONDS"] = 5
oracle = Oracle(os.environ["BLUFFPROOF_ORACLE_BIN"])
start = time.monotonic()
try:
    oracle.query(" " * (1 << 20))
except AssertionError as error:
    assert "request write timed out" in str(error), error
    assert time.monotonic() - start < 8
else:
    raise AssertionError("blocked write must fail")
finally:
    oracle.abort()
"#;
    let rust = Command::new("cargo")
        .current_dir(root)
        .env("BLUFFPROOF_ORACLE_BIN", &oracle)
        .args([
            "test",
            "--locked",
            "--test",
            "01_example_oracle",
            "blocked_write",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("run Rust writer regression");
    let python = Command::new("python3")
        .current_dir(root)
        .env("BLUFFPROOF_ORACLE_BIN", oracle)
        .args(["-c", python])
        .output()
        .expect("run Python writer regression");
    let rust = rust
        .wait_with_output()
        .expect("Rust writer regression result");
    succeeded(&rust);
    succeeded(&python);
}

#[test]
fn elaborated_bdd_audit_rejects_decoy_models_and_unfolds_tautological_helpers() {
    let feature = SIMPLE.replace("Then result is 0", "Then result is true");
    let project = setup(&feature);
    let root = project.path();
    let Some(mut lean) = lean_environment(root) else {
        return;
    };
    let source = compiled_spec(root);
    lean.args(["verify", "--proof-only", "--format", "json"]);
    for (helper, statement, proof, expected) in [
        (
            "def spec (input : SpecInput) : Nat := input.value",
            "spec input = input.value",
            "rfl",
            "missing model reference",
        ),
        (
            "def holds (_ : SpecOutput) : Prop := True",
            "holds (evaluate input)",
            "exact True.intro",
            "tautological conclusion",
        ),
        (
            "def ok (_ : SpecOutput) : Bool := true",
            "ok (evaluate input) = true",
            "rfl",
            "tautological conclusion",
        ),
        (
            "def ok (o : SpecOutput) : Bool := o.result || !o.result",
            "ok (evaluate input) = true",
            "cases (evaluate input).result <;> rfl",
            "tautological conclusion",
        ),
    ] {
        let theorem = format!(
            "{helper}\n\n-- Rule 1: Preserve the input\ntheorem rule_1_preserve_the_input (input : SpecInput) : {statement} := by\n  {proof}"
        );
        fs::write(root.join(EXAMPLE_LEAN), source.replace(RULE_STUB, &theorem))
            .expect("install theorem");
        let output = lean.output().expect("audit helper");
        let report: Value = serde_json::from_slice(&output.stdout).expect("read audit report");
        assert_eq!(output.status.code(), Some(11), "{report}");
        assert!(
            report["failureExcerpt"]
                .as_str()
                .unwrap()
                .contains(expected),
            "{report}"
        );
    }
}

#[test]
fn elaborated_bdd_audit_accepts_a_model_reference_in_a_premise() {
    let project = setup(SIMPLE);
    let root = project.path();
    let Some(mut lean) = lean_environment(root) else {
        return;
    };
    let source = compiled_spec(root)
        .replace("  def evaluate (_input : SpecInput) : SpecOutput :=\n    { result := 0 : SpecOutput }",
            "def copyValue : Nat → Nat\n  | 0 => 0\n  | n+1 => copyValue n + 1\n\ndef evaluate (input : SpecInput) : SpecOutput := ⟨copyValue input.value⟩")
        .replace(RULE_STUB,
            "theorem result_five_means_value_five (input : SpecInput) (h : (evaluate input).result = 5) : input.value = 5 := by\n  have identity (n : Nat) : copyValue n = n := by\n    induction n with\n    | zero => rfl\n    | succ n ih => simp [copyValue, ih]\n  simpa [evaluate, identity] using h");
    fs::write(root.join(EXAMPLE_LEAN), source).expect("install premise-only rule");
    succeeded(&run(root, &["compile", "--no-agents"]));
    succeeded(
        &lean
            .args(["verify", "--proof-only"])
            .output()
            .expect("verify premise-only rule"),
    );
}

#[test]
fn scaffolded_scenario_adapter_is_rejected_only_by_the_parity_gate() {
    let project = tempfile::tempdir().expect("create BDD project");
    let root = project.path();
    let Some(mut lean) = lean_environment(root) else {
        return;
    };
    succeeded(&run(
        root,
        &["init", "example", "--bdd", "--lang", "rust", "--no-agents"],
    ));
    let source = text(root, EXAMPLE_LEAN)
        .replace(
            "  def evaluate (_input : SpecInput) : SpecOutput :=\n    { result := 3 : SpecOutput }",
            "def evaluate (input : SpecInput) : SpecOutput := ⟨input.value⟩",
        )
        .replace(
            "evaluate input = evaluate input := by\n  sorry",
            "(evaluate input).result = input.value := by\n  rfl",
        );
    fs::write(root.join(EXAMPLE_LEAN), source).expect("prove identity");
    succeeded(&run(root, &["compile", "--check"]));
    succeeded(
        &lean
            .args(["verify", "--proof-only"])
            .output()
            .expect("verify proofs with scaffold"),
    );
    let mut lean = lean_environment(root).expect("Lean remains available");
    let output = lean
        .args(["verify", "--require-suites", "--format", "json"])
        .output()
        .expect("verify parity with scaffold");
    let report: Value = serde_json::from_slice(&output.stdout).expect("read parity report");
    assert_eq!(output.status.code(), Some(13), "{report}");
    // The adapter is checked before the proofs are built, which passed above.
    assert_eq!(report["lakeBuild"], "pending", "{report}");
    assert_eq!(report["oracleParity"], "failed", "{report}");
    assert!(
        report["failureExcerpt"]
            .as_str()
            .unwrap()
            .contains("scaffolded SCENARIOS lookup"),
        "{report}"
    );
}

#[test]
fn handwritten_proof_scaffold_builds_and_stamps_on_its_first_run() {
    let project = tempfile::tempdir().expect("create classic project");
    let root = project.path();
    let Some(mut lean) = lean_environment(root) else {
        return;
    };
    succeeded(&run(root, &["init", "example", "--no-agents"]));
    let lakefile = text(root, "formal/lakefile.toml");
    fs::write(
        root.join("formal/lakefile.toml"),
        format!("# Hand-written Lake project\n{lakefile}"),
    )
    .expect("customize effective Lake config");
    fs::remove_file(root.join("formal/lake-manifest.json")).expect("omit the generated manifest");
    succeeded(
        &lean
            .args(["verify", "--proof-only"])
            .output()
            .expect("first proof-only run"),
    );
    assert!(text(root, "formal/lake-manifest.json").ends_with('\n'));
    let stamp: Value = serde_json::from_str(&text(root, "formal/.lake/bluffproof-verified.json"))
        .expect("read proof stamp");
    assert_eq!(stamp["mode"], "proof_only");
}

#[cfg(unix)]
fn init_classic_rust(root: &Path) {
    succeeded(&run(root, &["init", "example", "--lang", "rust"]));
    fs::create_dir(root.join("src")).expect("create Rust source");
    fs::write(root.join("src/lib.rs"), "").expect("create Rust library");
    fs::write(
        root.join("Cargo.toml"),
        "[package]\nname = \"example\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .expect("create Rust manifest");
    fs::write(
        root.join("Cargo.lock"),
        "version = 4\n\n[[package]]\nname = \"example\"\nversion = \"0.1.0\"\n",
    )
    .expect("create Rust lockfile");
}

#[cfg(unix)]
#[test]
fn fresh_classic_rust_init_has_a_current_stamp_with_an_in_repo_report() {
    use std::os::unix::fs::PermissionsExt as _;

    let project = tempfile::tempdir().expect("create classic project");
    let root = project.path();
    let Some(mut lean) = lean_environment(root) else {
        return;
    };
    init_classic_rust(root);
    let executable_input = root.join("check.sh");
    executable(&executable_input, "#!/bin/sh\nexit 0\n");
    succeeded(
        &lean
            .args(["verify", "--require-suites", "--json-output", "report.json"])
            .output()
            .expect("verify Rust starter"),
    );
    let report: Value =
        serde_json::from_str(&text(root, "report.json")).expect("read emitted report");
    assert_eq!(report["passed"], true, "{report}");
    let suite = &report["suites"][0];
    assert_eq!(suite["comparisonMode"], "suite_reported", "{suite}");
    assert_eq!(suite["oracleReplies"], 100, "{suite}");
    assert_eq!(suite["suiteReportedComparisons"], 100, "{suite}");
    let report_path = root.join("report.json");
    fs::set_permissions(&report_path, fs::Permissions::from_mode(0o600))
        .expect("make report private");
    succeeded(&lean.output().expect("rewrite private report"));
    assert_eq!(
        fs::metadata(report_path)
            .expect("read report permissions")
            .permissions()
            .mode()
            & 0o777,
        0o600
    );
    let stop = || hook(root, "codex", "Stop", &json!({"session_id":"fixture"}));
    succeeded(&stop());
    fs::set_permissions(executable_input, fs::Permissions::from_mode(0o655))
        .expect("clear only the owner executable bit");
    assert_eq!(stop().status.code(), Some(2));
}

#[cfg(unix)]
#[test]
fn report_collisions_leave_inputs_reports_and_stamp_intact() {
    use std::os::unix::fs::symlink;

    let project = tempfile::tempdir().expect("create project");
    let root = project.path();
    if lean_environment(root).is_none() {
        return;
    }
    init_classic_rust(root);
    executable(&root.join("check.sh"), "#!/bin/sh\nexit 0\n");
    fs::write(root.join("fixtures.json"), r#"{"error":"expected"}"#)
        .expect("write project fixture");
    symlink("src/lib.rs", root.join("link.json")).expect("alias an input");
    let verify = |flags: &[&str]| {
        lean_environment(root)
            .expect("Lean remains available")
            .args(["verify", "--require-suites"])
            .args(flags)
            .output()
            .expect("verify")
    };
    succeeded(&verify(&["--json-output", "report.json"]));
    let stamp_path = "formal/.lake/bluffproof-verified.json";
    let stamp = text(root, stamp_path);
    let report = text(root, "report.json");
    for (flag, path) in [
        ("--output", "src/lib.rs"),
        ("--json-output", "check.sh"),
        ("--json-output", "fixtures.json"),
        ("--output", "link.json"),
        ("--output", "src"),
        ("--json-output", stamp_path),
        ("--output", "./report.json"),
    ] {
        let before = fs::read(root.join(path)).ok();
        let other_flag = if flag == "--json-output" {
            "--output"
        } else {
            "--json-output"
        };
        let other_path = if flag == "--json-output" {
            "secondary.txt"
        } else {
            "report.json"
        };
        let result = verify(&[flag, path, other_flag, other_path]);
        assert_eq!(result.status.code(), Some(2), "{path}: {result:?}");
        assert!(error(&result).contains("refusing to write report output to verification input"));
        assert_eq!(fs::read(root.join(path)).ok(), before, "{path}");
        assert!(!root.join("secondary.txt").exists());
        assert_eq!(text(root, stamp_path), stamp);
        assert_eq!(text(root, "report.json"), report);
    }
    succeeded(&verify(&["--json-output", "report.json"]));
    succeeded(&hook(
        root,
        "codex",
        "Stop",
        &json!({"session_id":"fixture"}),
    ));
    let stamp = text(root, stamp_path);
    fs::write(
        root.join(".bluffproof.toml"),
        r#"[suites.Rust]
command = ["sh", "-c", "cargo test --locked && ln -s src/lib.rs redirected.json"]
"#,
    )
    .expect("configure suite that redirects an output");
    let source = text(root, "src/lib.rs");
    let result = verify(&["--json-output", "redirected.json"]);
    assert_eq!(result.status.code(), Some(2), "{result:?}");
    assert!(error(&result).contains("refusing to write report output to verification input"));
    assert_eq!(text(root, "src/lib.rs"), source);
    assert_eq!(text(root, stamp_path), stamp);
}

#[cfg(unix)]
#[test]
fn report_outputs_cannot_replace_oracles_or_executable_files() {
    let project = tempfile::tempdir().expect("create classic project");
    let root = project.path();
    let Some(mut lean) = lean_environment(root) else {
        return;
    };
    init_classic_rust(root);
    succeeded(
        &lean
            .args(["verify", "--require-suites"])
            .output()
            .expect("build oracle and stamp"),
    );
    let stamp_path = "formal/.lake/bluffproof-verified.json";
    let stamp = text(root, stamp_path);
    let oracle = format!(
        "formal/.lake/build/bin/bluffproof-oracle{}",
        std::env::consts::EXE_SUFFIX
    );
    let binary = fs::read(root.join(&oracle)).expect("read built oracle");
    for path in [oracle.as_str(), "formal/.lake/other-report.json"] {
        let rejected = run(root, &["verify", "--require-suites", "--json-output", path]);
        assert_eq!(rejected.status.code(), Some(2), "{rejected:?}");
        assert!(error(&rejected).contains("refusing to write report output"));
        assert_eq!(text(root, stamp_path), stamp);
    }
    assert_eq!(
        fs::read(root.join(oracle)).expect("read untouched oracle"),
        binary
    );

    let outside = tempfile::tempdir().expect("create external fixtures");
    let override_bin = outside.path().join("oracle-override.json");
    fs::write(&override_bin, "oracle fixture").expect("write non-executable oracle override");
    for key in ["BLUFFPROOF_ORACLE_BIN", "LEAN_ORACLE_BIN"] {
        let rejected = cli(root)
            .env(key, &override_bin)
            .args([
                "verify",
                "--require-suites",
                "--json-output",
                override_bin.to_str().unwrap(),
            ])
            .output()
            .expect("reject oracle override destination");
        assert_eq!(rejected.status.code(), Some(2), "{key}: {rejected:?}");
        assert!(error(&rejected).contains("refusing to write report output"));
        assert_eq!(fs::read_to_string(&override_bin).unwrap(), "oracle fixture");
        assert_eq!(text(root, stamp_path), stamp);
    }
    let external = outside.path().join("executable.json");
    let contents = "#!/bin/sh\nexit 0\n";
    executable(&external, contents);
    let rejected = run(
        root,
        &[
            "verify",
            "--require-suites",
            "--json-output",
            external.to_str().unwrap(),
        ],
    );
    assert_eq!(rejected.status.code(), Some(2), "{rejected:?}");
    assert!(error(&rejected).contains("refusing to write report output"));
    assert_eq!(fs::read_to_string(external).unwrap(), contents);
    assert_eq!(text(root, stamp_path), stamp);
}

#[cfg(unix)]
#[test]
fn report_outputs_cannot_alias_input_inodes_or_traverse_links() {
    use std::os::unix::fs::symlink;

    let project = tempfile::tempdir().expect("create project");
    let root = project.path();
    if lean_environment(root).is_none() {
        return;
    }
    init_classic_rust(root);
    let outside = tempfile::tempdir_in("/tmp").expect("create external fixtures");
    let external = outside.path().join("ext.rs");
    fs::write(&external, "// external implementation\n").expect("write linked source");
    fs::remove_file(root.join("src/lib.rs")).expect("replace test fixture with a symlink");
    symlink(&external, root.join("src/lib.rs")).expect("link external implementation");
    fs::write(root.join("src/model.rs"), "// other implementation\n").expect("write source");
    fs::create_dir(root.join("docs")).expect("create ignored fixture directory");
    fs::hard_link(root.join("src/model.rs"), root.join("docs/hard.md"))
        .expect("hard link to source");
    let harmless = outside.path().join("harmless.json");
    fs::write(&harmless, "{}").expect("write external fixture");
    symlink(&harmless, root.join("symlink.json")).expect("link external report destination");
    symlink(outside.path(), root.join("linked-directory")).expect("link a directory");
    let verify = |flags: &[&str]| {
        lean_environment(root)
            .expect("Lean remains available")
            .args(["verify", "--require-suites"])
            .args(flags)
            .output()
            .expect("verify")
    };
    succeeded(&verify(&["--json-output", "report.json"]));
    let stamp_path = "formal/.lake/bluffproof-verified.json";
    let stamp = text(root, stamp_path);
    for path in [
        external.as_path(),
        Path::new("docs/hard.md"),
        Path::new("symlink.json"),
        Path::new("linked-directory/harmless.json"),
    ] {
        let before = fs::read(root.join(path)).expect("read before verification");
        let result = verify(&["--output", path.to_str().expect("fixture path is UTF-8")]);
        assert_eq!(result.status.code(), Some(2), "{path:?}: {result:?}");
        assert!(error(&result).contains("refusing to write report output to verification input"));
        assert_eq!(
            fs::read(root.join(path)).expect("read after verification"),
            before
        );
        assert_eq!(text(root, stamp_path), stamp);
    }
    let fresh = outside.path().join("fresh-report.json");
    succeeded(&verify(&[
        "--json-output",
        fresh.to_str().expect("fixture path is UTF-8"),
    ]));
    assert!(fresh.is_file());
}

#[test]
fn report_outputs_cannot_overwrite_installed_agent_files() {
    let project = tempfile::tempdir().expect("create project");
    let root = project.path();
    succeeded(&run(root, &["init", "example", "--lang", "rust"]));
    for path in [
        ".codex/hooks.json",
        ".agents/hooks/bluffproof-hook.sh",
        ".claude/settings.json",
        "AGENTS.md",
    ] {
        let before = fs::read(root.join(path)).expect("read installed agent file");
        let output = run(root, &["verify", "--proof-only", "--output", path]);
        let after = fs::read(root.join(path)).expect("read protected agent file");
        assert!(after == before, "report overwrote {path}");
        assert_eq!(output.status.code(), Some(2), "{path}: {output:?}");
        assert!(error(&output).contains("refusing to write report output to verification input"));
    }
}

#[cfg(unix)]
#[test]
fn stamp_directory_failure_is_rendered_before_report_outputs_are_written() {
    let project = tempfile::tempdir().expect("create project");
    let root = project.path();
    let Some(mut lean) = lean_environment(root) else {
        return;
    };
    init_classic_rust(root);
    let lake = root.join("formal/.lake");
    let stamp = lake.join("bluffproof-verified.json");
    fs::create_dir_all(&stamp).expect("block stamp file with directory");
    let output = lean
        .args([
            "verify",
            "--require-suites",
            "--format",
            "json",
            "--json-output",
            "report.json",
            "--github-output",
            "github.txt",
        ])
        .output()
        .expect("verify with non-writable destination");
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let report: Value = serde_json::from_slice(&output.stdout).expect("read failure from stdout");
    assert_eq!(report["passed"], false, "{report}");
    assert_eq!(report["oracleParity"], "passed", "{report}");
    assert!(
        report["failureExcerpt"]
            .as_str()
            .unwrap()
            .contains("stamp destination is a directory"),
        "{report}"
    );
    assert_eq!(
        serde_json::from_str::<Value>(&text(root, "report.json")).unwrap(),
        report
    );
    let github = text(root, "github.txt");
    assert!(
        github.contains("status=failed\n") && github.contains("failed-stage=Stamp\n"),
        "{github}"
    );
    let human = lean_environment(root)
        .expect("Lean remains available")
        .args(["verify", "--require-suites"])
        .output()
        .expect("render stamp failure in human format");
    assert_eq!(human.status.code(), Some(1), "{human:?}");
    let rendered = String::from_utf8_lossy(&human.stdout);
    assert!(rendered.contains("Failed stage: Stamp"), "{rendered}");
    assert!(
        rendered.contains("Proofs: passed | Corpus: passed | Parity: passed"),
        "{rendered}"
    );
    assert!(stamp.is_dir());
    assert!(fs::read_dir(lake).unwrap().all(|entry| {
        !entry
            .unwrap()
            .file_name()
            .to_string_lossy()
            .contains("bluffproof-verified.tmp")
    }));
}

#[test]
fn explicit_config_overrides_malformed_default_for_classic_and_bdd_proofs() {
    for bdd in [false, true] {
        let project = tempfile::tempdir().expect("create project");
        let root = project.path();
        let Some(mut lean) = lean_environment(root) else {
            return;
        };
        if bdd {
            fs::create_dir(root.join("specs")).expect("create features directory");
            fs::write(root.join("specs/01-example.feature"), SIMPLE).expect("write fixture");
            let source = compiled_spec(root);
            fs::write(
                root.join(EXAMPLE_LEAN),
                source.replace(RULE_STUB, VALID_RULE),
            )
            .expect("prove rule");
            fs::write(root.join("package.json"), "{}").expect("enable default manifest detection");
        } else {
            succeeded(&run(root, &["init", "example", "--no-agents"]));
        }
        fs::write(root.join(".bluffproof.toml"), "[").expect("break default config");
        fs::write(root.join("alt.toml"), "[suites]\n").expect("override manifest suites");
        succeeded(
            &lean
                .args(["verify", "--proof-only", "--config", "alt.toml"])
                .output()
                .expect("verify explicit config"),
        );
        let start = hook(
            root,
            "codex",
            "SessionStart",
            &json!({"session_id": "uses-default"}),
        );
        succeeded(&start);
        assert!(start.stderr.is_empty(), "{start:?}");
    }
}

#[cfg(unix)]
#[test]
fn discovery_rejects_symlinked_features_while_hooks_keep_entrypoint_guard() {
    use std::os::unix::fs::symlink;

    let outside = tempfile::tempdir().expect("external directory");
    let external = outside.path().join("external.feature.md");
    fs::write(&external, SIMPLE_MARKDOWN).expect("write external feature");

    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    fs::create_dir_all(root.join("specs")).expect("create specs directory");
    fs::create_dir_all(root.join("formal")).expect("create formal directory");
    fs::write(root.join("formal/Main.lean"), "-- placeholder\n").expect("write entrypoint");
    symlink(&external, root.join("specs/01-link.feature.md")).expect("link feature");

    let compiled = run(root, &["compile", "--no-agents"]);
    assert_eq!(compiled.status.code(), Some(2));
    assert!(error(&compiled).contains("refusing symlinked feature"));

    let checked = run(root, &["compile", "--check"]);
    assert_eq!(checked.status.code(), Some(2));
    assert!(error(&checked).contains("refusing symlinked feature"));

    let payload = json!({"cwd": root, "tool_input": {"file_path": "formal/Main.lean", "content": "-- altered\n"}});
    assert_eq!(
        decision(&response(&hook(root, "claude", "PreToolUse", &payload))),
        "deny"
    );
}

#[test]
fn explicit_compile_and_init_from_reject_route_collisions_with_siblings() {
    let project = setup(SIMPLE);
    let root = project.path();
    let dup = root.join("specs/02-dup.feature.md");
    fs::write(
        &dup,
        "`@slug(example)`\n# Feature: Duplicate\n## Rule: Keep\n### Scenario: One\n- Given value is 0\n- Then result is 0\n",
    )
    .expect("write conflicting feature");
    let explicit = run(root, &["compile", "specs/02-dup.feature.md", "--no-agents"]);
    assert_eq!(explicit.status.code(), Some(2));
    assert!(error(&explicit).contains("multiple feature files share output path"));
    assert!(!root.join("formal/Main.lean").exists());
    fs::remove_file(&dup).expect("remove conflicting sibling");

    let outside = tempfile::tempdir().expect("import source");
    let import = outside.path().join("alias.feature.md");
    fs::write(
        &import,
        "`@slug(example)`\n# Feature: Duplicate\n## Rule: Keep\n### Scenario: One\n- Given value is 0\n- Then result is 0\n",
    )
    .expect("write external import");
    let imported = run(
        root,
        &[
            "init",
            "--from",
            import.to_str().expect("UTF-8 path"),
            "--no-agents",
        ],
    );
    assert_eq!(imported.status.code(), Some(2));
    assert!(error(&imported).contains("multiple feature files share output path"));
    assert!(!root.join("specs/example.feature.md").exists());
}

#[test]
fn init_bdd_and_explicit_compile_handle_custom_slug_and_draft_siblings() {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    fs::create_dir(root.join("specs")).expect("create specs directory");
    fs::write(
        root.join("specs/01-clamp.feature.md"),
        SIMPLE_MARKDOWN.replace("01-example", "01-custom"),
    )
    .expect("write custom slug feature");
    fs::write(
        root.join("specs/02-other.feature.md"),
        SIMPLE_MARKDOWN.replace("01-example", "01-clamp"),
    )
    .expect("write sibling claiming filename slug");
    fs::write(
        root.join("specs/03-draft.feature.md"),
        "# Feature: Draft\n### Scenario: Incomplete\n- Given value is 1\n",
    )
    .expect("write incomplete draft");

    succeeded(&run(
        root,
        &["compile", "specs/01-clamp.feature.md", "--no-agents"],
    ));
    succeeded(&run(
        root,
        &["compile", "--check", "specs/01-clamp.feature.md"],
    ));

    let failed_lang = run(
        root,
        &[
            "compile",
            "--check",
            "specs/01-clamp.feature.md",
            "--lang",
            "ts",
        ],
    );
    assert_eq!(failed_lang.status.code(), Some(10));
    assert!(error(&failed_lang).contains("01_custom.oracle.test.ts"));

    fs::remove_file(root.join("specs/03-draft.feature.md")).expect("remove incomplete draft");
    succeeded(&run(root, &["init", "01-clamp", "--bdd", "--no-agents"]));
    assert!(root.join("formal/Specs/Custom.lean").is_file());
    succeeded(&run(root, &["compile", "--no-agents"]));
    assert!(root.join("formal/Specs/Clamp.lean").is_file());
}

#[cfg(unix)]
#[test]
fn explicit_compile_symlinks_verify_orphans_and_dangling_hooks_fail_closed() {
    use std::os::unix::fs::symlink;

    let outside = tempfile::tempdir().expect("external directory");
    let external = outside.path().join("external.feature.md");
    fs::write(&external, SIMPLE_MARKDOWN).expect("write external feature");

    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    fs::create_dir(root.join("specs")).expect("create specs directory");
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN)
        .expect("write markdown feature");
    let generated = compiled_spec(root);
    fs::write(
        root.join(EXAMPLE_LEAN),
        generated.replace(RULE_STUB, VALID_RULE),
    )
    .expect("replace sorry stub");
    let linked = root.join("explicit-link.feature.md");
    symlink(&external, &linked).expect("symlink explicit feature");
    let link_compile = run(
        root,
        &[
            "compile",
            linked.to_str().expect("UTF-8 path"),
            "--no-agents",
        ],
    );
    assert_eq!(link_compile.status.code(), Some(2));
    assert!(error(&link_compile).contains("refusing symlinked feature"));
    fs::remove_file(&linked).expect("remove explicit symlink");

    fs::create_dir(root.join("specs/02-dir.feature.md")).expect("create feature-named dir");
    let dir_compile = run(root, &["compile", "--no-agents"]);
    assert_eq!(dir_compile.status.code(), Some(2));
    assert!(error(&dir_compile).contains("is not a regular file"));
    fs::remove_dir(root.join("specs/02-dir.feature.md")).expect("remove feature-named dir");

    symlink(
        outside.path().join("missing.feature.md"),
        root.join("specs/01-dangling.feature.md"),
    )
    .expect("dangling feature symlink");
    let dangling_payload = json!({
        "cwd": root,
        "tool_input": {"file_path": "specs/01-dangling.feature.md", "content": "# overwrite\n"}
    });
    assert_eq!(
        decision(&response(&hook(
            root,
            "claude",
            "PreToolUse",
            &dangling_payload
        ))),
        "ask"
    );
    fs::remove_file(root.join("specs/01-dangling.feature.md")).expect("remove dangling symlink");

    let patch_text_write = json!({
        "cwd": root,
        "tool_name": "Write",
        "tool_input": {
            "file_path": "specs/01-example.feature.md",
            "content": "*** Begin Patch\n*** End Patch\n"
        }
    });
    assert_eq!(
        decision(&response(&hook(
            root,
            "claude",
            "PreToolUse",
            &patch_text_write
        ))),
        "ask"
    );

    fs::remove_file(root.join("specs/01-example.feature.md")).expect("remove backing feature");
    let tools = root.join("tools");
    fs::create_dir(&tools).expect("create tools directory");
    executable(&tools.join("lake"), "#!/bin/sh\nexit 0\n");
    let verified = cli(root)
        .env("PATH", &tools)
        .env_remove("ELAN_HOME")
        .args(["verify", "--proof-only", "--format", "json"])
        .output()
        .expect("run verify");
    assert_eq!(verified.status.code(), Some(10));
    let report: Value = serde_json::from_slice(&verified.stdout).expect("parse verify json");
    assert!(
        report["failureExcerpt"]
            .as_str()
            .expect("failure excerpt")
            .contains("without a matching feature in specs/"),
        "{report}"
    );
}

#[cfg(unix)]
#[test]
fn verify_rejects_broken_sibling_outside_filter_and_hooks_handle_symlinked_specs() {
    use std::os::unix::fs::symlink;

    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    fs::create_dir(root.join("specs")).expect("create specs directory");
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN)
        .expect("write markdown feature");
    let real_specs = root.join("real_specs");
    fs::rename(root.join("specs"), &real_specs).expect("move specs dir");
    symlink(&real_specs, root.join("specs")).expect("symlink specs dir");
    fs::create_dir_all(root.join("formal/Specs")).expect("create formal Specs dir");
    fs::write(root.join("formal/Main.lean"), "-- entry\n").expect("write entrypoint");
    fs::write(
        root.join("formal/Specs/Other.lean"),
        "def marker : Nat := 0\n",
    )
    .expect("write lean file for forbidden scan");

    let direct_real = json!({
        "cwd": root,
        "tool_input": {"file_path": "real_specs/01-example.feature.md", "content": "# overwrite\n"}
    });
    assert_eq!(
        decision(&response(&hook(root, "claude", "PreToolUse", &direct_real))),
        "ask"
    );
    let entrypoint_edit = json!({
        "cwd": root,
        "tool_input": {"file_path": "formal/Main.lean", "content": "-- altered\n"}
    });
    assert_eq!(
        decision(&response(&hook(
            root,
            "claude",
            "PreToolUse",
            &entrypoint_edit
        ))),
        "deny"
    );
    let syms = run(root, &["compile", "--no-agents"]);
    assert_eq!(syms.status.code(), Some(2));
    assert!(error(&syms).contains("refusing symlinked specs directory"));

    fs::remove_file(root.join("specs")).expect("remove specs symlink");
    fs::rename(&real_specs, root.join("specs")).expect("restore specs dir");
    {
        use std::os::unix::fs::PermissionsExt;
        let original = fs::metadata(root.join("specs"))
            .expect("specs metadata")
            .permissions();
        fs::set_permissions(root.join("specs"), fs::Permissions::from_mode(0o000))
            .expect("chmod 000 specs");
        let unreadable = fs::read_dir(root.join("specs")).is_err();
        let denied = hook(root, "claude", "PreToolUse", &entrypoint_edit);
        fs::set_permissions(root.join("specs"), original).expect("restore specs permissions");
        if unreadable {
            assert_eq!(decision(&response(&denied)), "deny");
        }
    }
    fs::write(
        root.join("specs/02-broken.feature.md"),
        "`@slug(01-example)`\n# Feature: Broken\n### Scenario: Missing Then\n- Given value is 1\n",
    )
    .expect("write broken feature");
    let tools = root.join("tools");
    fs::create_dir(&tools).expect("create tools directory");
    executable(&tools.join("lake"), "#!/bin/sh\nexit 0\n");
    let verified = cli(root)
        .env("PATH", &tools)
        .env_remove("ELAN_HOME")
        .args([
            "verify",
            "--proof-only",
            "--spec",
            "Example",
            "--format",
            "json",
        ])
        .output()
        .expect("run filtered verify");
    assert_eq!(verified.status.code(), Some(2));
    let report: Value = serde_json::from_slice(&verified.stdout).expect("parse verify json");
    assert!(
        report["failureExcerpt"]
            .as_str()
            .expect("failure excerpt")
            .contains("02-broken.feature.md"),
        "{report}"
    );
}

#[test]
fn hooks_init_preflight_and_custom_suites_lang_check_hold() {
    let project = setup(SIMPLE);
    let root = project.path();
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN)
        .expect("write markdown feature");
    fs::remove_file(root.join("specs/01-example.feature")).expect("keep single format");
    let generated = compiled_spec(root);
    fs::write(
        root.join(EXAMPLE_LEAN),
        generated.replace(RULE_STUB, VALID_RULE),
    )
    .expect("prove rule");

    // Direct target + patch body still inspects the patch.
    let dual_patch = json!({
        "cwd": root,
        "tool_name": "CustomEdit",
        "tool_input": {
            "path": "README.md",
            "patch": "*** Begin Patch\n*** Update File: specs/01-example.feature.md\n@@\n- # Feature: Round trip\n+ # Feature: Altered\n*** End Patch\n"
        }
    });
    assert_eq!(
        decision(&response(&hook(root, "claude", "PreToolUse", &dual_patch))),
        "ask"
    );

    // compile --check --lang ts honors --lang even when [suites] is configured.
    fs::write(
        root.join(".bluffproof.toml"),
        "[suites.rust]\ncommand = [\"cargo\", \"test\"]\n",
    )
    .expect("write custom suites config");
    let ts_check = run(root, &["compile", "--check", "--lang", "ts"]);
    assert_eq!(ts_check.status.code(), Some(10));
    assert!(error(&ts_check).contains("01_example.oracle.test.ts"));

    // init <slug> --bdd with existing invalid feature does not leave Cargo.toml behind.
    let empty_project = tempfile::tempdir().expect("empty dir");
    let empty_root = empty_project.path();
    fs::create_dir(empty_root.join("specs")).expect("create specs dir");
    fs::write(
        empty_root.join("specs/01-broken.feature.md"),
        "# Feature: Broken\n### Scenario: S\n- Given x is 1\n",
    )
    .expect("write invalid existing feature");
    let init_err = run(empty_root, &["init", "01-broken", "--bdd", "--no-agents"]);
    assert_eq!(init_err.status.code(), Some(2));
    assert!(!empty_root.join("Cargo.toml").exists());
    assert!(!empty_root.join("Cargo.lock").exists());
    assert!(!empty_root.join("src").exists());

    // init --from x.feature.markdown creates specs/<slug>.feature.md end-to-end.
    let import_dir = tempfile::tempdir().expect("import dir");
    let import_src = import_dir.path().join("x.feature.markdown");
    fs::write(&import_src, SIMPLE_MARKDOWN.replace("01-example", "07-md"))
        .expect("write .feature.markdown");
    let dest = tempfile::tempdir().expect("dest project");
    succeeded(&run(
        dest.path(),
        &[
            "init",
            "--from",
            import_src.to_str().expect("UTF-8 path"),
            "--no-agents",
        ],
    ));
    assert!(dest.path().join("specs/07-md.feature.md").is_file());
    assert!(dest.path().join("formal/Specs/Md.lean").is_file());
}

#[test]
fn verify_rejects_stale_entrypoints_with_zero_features_and_under_spec_filter() {
    let project = setup(SIMPLE);
    let root = project.path();
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN)
        .expect("write markdown feature");
    fs::remove_file(root.join("specs/01-example.feature")).expect("keep single format");
    let generated = compiled_spec(root);
    fs::write(
        root.join(EXAMPLE_LEAN),
        generated.replace(RULE_STUB, VALID_RULE),
    )
    .expect("prove rule");

    // Broken Main.lean fails Spec Discovery even when --spec selects an unrelated module.
    let tools = root.join("tools");
    fs::create_dir(&tools).expect("create tools directory");
    executable(&tools.join("lake"), "#!/bin/sh\nexit 0\n");
    let main_before = text(root, "formal/Main.lean");
    fs::write(
        root.join("formal/Main.lean"),
        format!("{main_before}\ndef extraHelper : Nat := 1\n"),
    )
    .expect("corrupt main dispatch");
    let run_json = |args: &[&str]| -> Value {
        let out = cli(root)
            .env("PATH", &tools)
            .env_remove("ELAN_HOME")
            .args(args)
            .output()
            .expect("run verify");
        assert_eq!(out.status.code(), Some(10), "{out:?}");
        serde_json::from_slice(&out.stdout).expect("parse verify json")
    };
    let filtered_report = run_json(&[
        "verify",
        "--proof-only",
        "--spec",
        "OtherClassic",
        "--format",
        "json",
    ]);
    assert!(
        filtered_report["failureExcerpt"]
            .as_str()
            .expect("filtered failure excerpt")
            .contains("formal/Main.lean"),
        "{filtered_report}"
    );
    fs::write(root.join("formal/Main.lean"), &main_before).expect("restore Main.lean");

    // Removing last BDD feature + Lean module leaves stale Main.lean/Specs.lean import caught.
    fs::remove_file(root.join("specs/01-example.feature.md")).expect("remove last feature");
    fs::remove_file(root.join(EXAMPLE_LEAN)).expect("remove Example.lean");
    fs::remove_file(root.join("formal/Specs/ExampleCheck.lean")).expect("remove ExampleCheck.lean");
    let stale_main_report = run_json(&["verify", "--proof-only", "--format", "json"]);
    assert!(
        stale_main_report["failureExcerpt"]
            .as_str()
            .expect("stale main failure")
            .contains("formal/Main.lean"),
        "{stale_main_report}"
    );
    fs::remove_file(root.join("formal/Main.lean")).expect("remove Main.lean");
    let stale_specs_report = run_json(&["verify", "--proof-only", "--format", "json"]);
    assert!(
        stale_specs_report["failureExcerpt"]
            .as_str()
            .expect("stale specs failure")
            .contains("formal/Specs.lean"),
        "{stale_specs_report}"
    );
}

#[test]
fn orphan_module_lifecycle_allows_safe_cleanup_and_prunes_entrypoints() {
    let project = setup(SIMPLE_MARKDOWN);
    let root = project.path();
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN).expect("write first");
    fs::remove_file(root.join("specs/01-example.feature")).expect("keep single first format");
    fs::write(
        root.join("specs/02-quota.feature.md"),
        SIMPLE_MARKDOWN.replace("01-example", "02-quota"),
    )
    .expect("write second feature");
    succeeded(&run(root, &["compile", "--no-agents"]));

    // Deleting Quota triggers orphan guidance in both `compile` and `compile --check`.
    fs::remove_file(root.join("specs/02-quota.feature.md")).expect("delete quota feature");
    for args in [&["compile", "--no-agents"][..], &["compile", "--check"]] {
        let out = run(root, args);
        assert_eq!(out.status.code(), Some(10), "{args:?}: {out:?}");
        let msg = error(&out);
        assert!(
            msg.contains("has generated Bluffproof markers without a matching feature in specs/")
                && msg.contains("tests/"),
            "{msg}"
        );
    }

    // Hooks allow removing orphan Quota.lean (even with redirections), while blocking active/Write.
    for cmd in [
        "rm formal/Specs/Quota.lean",
        "rm -f formal/Specs/Quota.lean 2>/dev/null",
    ] {
        let rm_orphan = json!({"cwd": root, "tool_input": {"command": cmd}});
        assert_eq!(
            response(&hook(root, "claude", "PreToolUse", &rm_orphan)),
            json!({}),
            "{cmd}"
        );
    }
    let rm_active = json!({"cwd": root, "tool_input": {"command": "rm formal/Specs/Example.lean"}});
    assert_eq!(
        decision(&response(&hook(root, "claude", "PreToolUse", &rm_active))),
        "deny"
    );
    let patch_del_orphan = json!({
        "cwd": root,
        "tool_name": "apply_patch",
        "tool_input": {"patch": "*** Begin Patch\n*** Delete File: formal/Specs/Quota.lean\n*** End Patch\n"}
    });
    assert_eq!(
        response(&hook(root, "claude", "PreToolUse", &patch_del_orphan)),
        json!({})
    );
    let write_orphan = json!({"cwd": root, "tool_input": {"file_path": "formal/Specs/Quota.lean", "content": "-- stripped"}});
    assert_eq!(
        decision(&response(&hook(
            root,
            "claude",
            "PreToolUse",
            &write_orphan
        ))),
        "deny"
    );

    // Deleting Quota.lean alone leaves QuotaCheck.lean flagged until also removed.
    fs::remove_file(root.join("formal/Specs/Quota.lean")).expect("remove Quota.lean");
    for args in [&["compile", "--no-agents"][..], &["compile", "--check"]] {
        let out = run(root, args);
        assert_eq!(out.status.code(), Some(10), "{args:?}: {out:?}");
        assert!(
            error(&out).contains("is an orphaned check module"),
            "{args:?}"
        );
    }
    fs::remove_file(root.join("formal/Specs/QuotaCheck.lean")).expect("remove QuotaCheck.lean");
    fs::remove_file(root.join("tests/02_quota_oracle.rs")).expect("remove Quota test");
    succeeded(&run(root, &["compile", "--no-agents"]));
    assert!(!text(root, "formal/Specs.lean").contains("Specs.Quota"));
    assert!(!text(root, "formal/Main.lean").contains("Specs.Quota"));
    succeeded(&run(root, &["compile", "--check"]));

    // Deleting the last feature keeps a buildable fallback Main.lean and prunes Specs.lean.
    fs::remove_file(root.join("specs/01-example.feature.md")).expect("delete last feature");
    fs::remove_file(root.join(EXAMPLE_LEAN)).expect("remove Example.lean");
    fs::remove_file(root.join("formal/Specs/ExampleCheck.lean")).expect("remove ExampleCheck.lean");
    fs::remove_file(root.join("tests/01_example_oracle.rs")).expect("remove Example test");
    succeeded(&run(root, &["compile", "--no-agents"]));
    assert!(text(root, "formal/Main.lean").contains("(_inputJson : Json)"));
    assert!(!text(root, "formal/Specs.lean").contains("Specs.Example"));
    succeeded(&run(root, &["compile", "--check"]));
    if let Some(mut lake) = lake_command(&root.join("formal")) {
        succeeded(
            &lake
                .args(["build", "--wfail"])
                .output()
                .expect("lake build --wfail fallback"),
        );
    }
}

#[test]
fn zero_feature_entrypoint_checks_handle_whitespace_nested_root_and_custom_namespace() {
    let project = tempfile::tempdir().expect("create zero-feature project");
    let root = project.path();
    fs::create_dir(root.join("specs")).expect("create specs dir");
    fs::create_dir(root.join("formal")).expect("create formal dir");
    let tools = root.join("tools");
    fs::create_dir(&tools).expect("create tools dir");
    executable(&tools.join("lake"), "#!/bin/sh\nexit 0\n");
    executable(&tools.join("leanchecker"), "#!/bin/sh\nexit 0\n");

    let run_verify = || -> (i32, Value) {
        let out = cli(root)
            .env("PATH", &tools)
            .env_remove("ELAN_HOME")
            .args(["verify", "--proof-only", "--format", "json"])
            .output()
            .expect("run verify");
        let code = out.status.code().expect("exit code");
        let report = serde_json::from_slice(&out.stdout).expect("parse verify json");
        (code, report)
    };

    for bad_main in [
        "import  Specs.Missing\n",
        "import Specs.Missing.Nested\n",
        "def f := _root_.Specs.Missing.evalWireJson\n",
    ] {
        fs::write(root.join("formal/Main.lean"), bad_main).expect("write bad Main.lean");
        let check = run(root, &["compile", "--check"]);
        assert_eq!(check.status.code(), Some(10), "{bad_main}");
        assert!(error(&check).contains("formal/Main.lean"), "{bad_main}");
    }

    // With `formal/Specs/Host.lean` present, `verify --proof-only` also rejects all three forms.
    fs::create_dir(root.join("formal/Specs")).expect("create formal/Specs");
    fs::write(
        root.join("formal/Specs/Host.lean"),
        "namespace Specs.CustomNs\ndef evalWireJson (x : Nat) : Nat := x\nend Specs.CustomNs\n",
    )
    .expect("write Host.lean");
    for bad_main in [
        "import  Specs.Missing\n",
        "import Specs.Missing.Nested\n",
        "def f := _root_.Specs.Missing.evalWireJson\n",
    ] {
        fs::write(root.join("formal/Main.lean"), bad_main).expect("write bad Main.lean");
        let (code, report) = run_verify();
        assert_eq!(code, 10, "{bad_main}: {report}");
        assert!(
            report["failureExcerpt"]
                .as_str()
                .expect("excerpt")
                .contains("formal/Main.lean"),
            "{bad_main}: {report}"
        );
    }

    // Valid classic project: Main.lean references `namespace Specs.CustomNs` inside Host.lean.
    fs::write(
        root.join("formal/Main.lean"),
        "import Specs.Host\ndef run := Specs.CustomNs.evalWireJson\n",
    )
    .expect("write classic Main.lean");
    succeeded(&run(root, &["compile", "--check"]));
    let _ = fs::remove_dir_all(root.join("formal/Specs"));
    fs::remove_file(root.join("formal/Main.lean")).expect("clean Main.lean");
}

#[test]
fn hook_specs_placeholder_capture_bash_patch_tail_and_padded_headers_hold() {
    let project = setup(SIMPLE);
    let root = project.path();
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN).expect("write md");
    fs::remove_file(root.join("specs/01-example.feature")).expect("keep single format");
    succeeded(&run(root, &["compile", "--no-agents"]));

    // Subpackage with specs/placeholder.feature.md directory does not hijack find_repo_root.
    let pkg = root.join("pkg");
    fs::create_dir_all(pkg.join("specs/placeholder.feature.md"))
        .expect("create dir named like feature");
    let edit_from_pkg = json!({
        "cwd": &pkg,
        "tool_input": {"file_path": "../specs/01-example.feature.md", "content": "# edited"}
    });
    assert_eq!(
        decision(&response(&hook(
            root,
            "claude",
            "PreToolUse",
            &edit_from_pkg
        ))),
        "ask"
    );

    #[cfg(unix)]
    {
        fs::remove_dir(pkg.join("specs/placeholder.feature.md")).expect("remove dir");
        std::os::unix::fs::symlink("missing-target", pkg.join("specs/placeholder.feature.md"))
            .expect("create dangling symlink");
        assert_eq!(
            decision(&response(&hook(
                root,
                "claude",
                "PreToolUse",
                &edit_from_pkg
            ))),
            "ask"
        );
    }

    // Bash command containing an inert patch block plus trailing `rm` is still inspected.
    let trailing_rm = json!({
        "cwd": root,
        "tool_name": "Bash",
        "tool_input": {"command": "*** Begin Patch\n*** End Patch\nrm specs/01-example.feature.md"}
    });
    assert_eq!(
        decision(&response(&hook(root, "claude", "PreToolUse", &trailing_rm))),
        "ask"
    );

    // Padded patch header whitespace is still caught.
    let padded_header = json!({
        "cwd": root,
        "tool_name": "apply_patch",
        "tool_input": {"patch": "*** Begin Patch\n  *** Delete File:  specs/01-example.feature.md \n*** End Patch\n"}
    });
    assert_eq!(
        decision(&response(&hook(
            root,
            "claude",
            "PreToolUse",
            &padded_header
        ))),
        "ask"
    );
}

fn init_bdd_beta(root: &Path) {
    succeeded(&run(
        root,
        &["init", "01-beta", "--bdd", "--lang", "rust", "--no-agents"],
    ));
}

#[test]
fn compile_keeps_entrypoints_whose_module_lives_in_another_source_dir() {
    let project = tempfile::tempdir().expect("srcDir project");
    let root = project.path();
    init_bdd_beta(root);
    fs::create_dir_all(root.join("formal/model/Specs")).expect("create model/Specs");
    for name in ["Beta.lean", "BetaCheck.lean"] {
        fs::rename(
            root.join("formal/Specs").join(name),
            root.join("formal/model/Specs").join(name),
        )
        .expect("move spec module");
    }
    fs::remove_file(root.join("specs/01-beta.feature.md")).expect("remove feature");
    fs::remove_file(root.join("tests/01_beta_oracle.rs")).expect("remove harness");
    let main = text(root, "formal/Main.lean");
    let specs = text(root, "formal/Specs.lean");
    succeeded(&run(root, &["compile", "--no-agents"]));
    assert_eq!(text(root, "formal/Main.lean"), main);
    assert_eq!(text(root, "formal/Specs.lean"), specs);
    let check = run(root, &["compile", "--check"]);
    assert_eq!(check.status.code(), Some(10));
    assert!(
        error(&check).contains("imports Specs.Beta, whose source is outside formal/Specs"),
        "{}",
        error(&check)
    );
}

#[test]
fn compile_keeps_a_renumbered_alias_no_retired_harness_explains() {
    let project = tempfile::tempdir().expect("alias project");
    let root = project.path();
    init_bdd_beta(root);
    let main = text(root, "formal/Main.lean").replace("\"01-beta\" =>", "\"99-beta\" =>");
    fs::write(root.join("formal/Main.lean"), &main).expect("write custom alias");
    let out = run(root, &["compile", "--no-agents"]);
    assert_eq!(out.status.code(), Some(10), "{out:?}");
    assert!(
        error(&out).contains("already uses a route"),
        "{}",
        error(&out)
    );
    assert_eq!(text(root, "formal/Main.lean"), main);
}

#[test]
fn entrypoint_renumber_classic_preservation_and_imports_hold() {
    let project = setup(SIMPLE);
    let root = project.path();
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN).expect("write md");
    fs::remove_file(root.join("specs/01-example.feature")).expect("keep single format");
    succeeded(&run(root, &["compile", "--no-agents"]));

    // Coexisting dotted module import survives `compile` and passes `compile --check`.
    fs::create_dir_all(root.join("formal/Specs/Sub")).expect("create nested dir");
    fs::write(
        root.join("formal/Specs/Sub/Thing.lean"),
        "def x : Nat := 1\n",
    )
    .expect("write helper");
    let specs_with_sub = format!(
        "{}\nimport Specs.Sub.Thing\n",
        text(root, "formal/Specs.lean").trim_end()
    );
    fs::write(root.join("formal/Specs.lean"), specs_with_sub).expect("update Specs.lean");
    succeeded(&run(root, &["compile", "--no-agents"]));
    assert!(text(root, "formal/Specs.lean").contains("import Specs.Sub.Thing"));
    succeeded(&run(root, &["compile", "--check"]));

    // Renumbering `01-example` -> `02-example` keeps module name and updates routes.
    fs::remove_file(root.join("specs/01-example.feature.md")).expect("remove old slug");
    fs::write(
        root.join("specs/02-example.feature.md"),
        SIMPLE_MARKDOWN.replace("01-example", "02-example"),
    )
    .expect("write renumbered slug");
    succeeded(&run(root, &["compile", "--no-agents"]));
    assert!(text(root, "formal/Main.lean").contains("\"02-example\""));
    assert!(!text(root, "formal/Main.lean").contains("\"01-example\""));
    succeeded(&run(root, &["compile", "--check"]));

    // Classic project entrypoints, string literals, and import variants behave consistently.
    let classic = tempfile::tempdir().expect("create classic project");
    let croot = classic.path();
    fs::create_dir_all(croot.join("specs")).expect("specs");
    fs::create_dir_all(croot.join("formal/Specs")).expect("formal/Specs");
    fs::write(
        croot.join("formal/Specs/Host.lean"),
        "namespace Specs.CustomNs\ndef evalWireJson (x : Nat) : Nat := x\nend Specs.CustomNs\npublic def Specs.DirectNs.evalWireJson (x : Nat) : Nat := x\n",
    )
    .expect("write Host.lean");
    let classic_specs = "import Specs.Host\ndef note : String := \"\nimport Specs.Missing\n\"\n";
    let classic_main = "import Specs.Host\ndef a := Specs.CustomNs.evalWireJson 1\ndef b := _root_.Specs.DirectNs.evalWireJson 2\n";
    fs::write(croot.join("formal/Specs.lean"), classic_specs).expect("write classic Specs.lean");
    fs::write(croot.join("formal/Main.lean"), classic_main).expect("write classic Main.lean");
    succeeded(&run(croot, &["compile", "--no-agents"]));
    assert_eq!(text(croot, "formal/Specs.lean"), classic_specs);
    assert_eq!(text(croot, "formal/Main.lean"), classic_main);
    succeeded(&run(croot, &["compile", "--check"]));

    for bad_specs in [
        "public import Specs.Missing\n",
        "import\n  Specs.Missing\n",
        "import Specs.«Missing»\n",
    ] {
        fs::write(croot.join("formal/Specs.lean"), bad_specs).expect("write bad Specs.lean");
        assert_eq!(
            run(croot, &["compile", "--check"]).status.code(),
            Some(10),
            "{bad_specs}"
        );
    }
    fs::write(croot.join("formal/Specs.lean"), classic_specs).expect("restore Specs.lean");
    fs::write(
        croot.join("formal/Main.lean"),
        "def x := Specs.«Missing».evalWireJson\n",
    )
    .expect("bad ref");
    assert_eq!(run(croot, &["compile", "--check"]).status.code(), Some(10));
}

#[test]
fn utf16_sibling_and_hunk_context_and_heredoc_hooks_hold() {
    let project = setup(SIMPLE);
    let root = project.path();
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN).expect("write md");
    fs::remove_file(root.join("specs/01-example.feature")).expect("keep single format");
    let mut utf16 = vec![0xFFu8, 0xFE];
    for unit in SIMPLE.encode_utf16() {
        utf16.extend_from_slice(&unit.to_le_bytes());
    }
    fs::write(root.join("specs/02-bad.feature"), utf16).expect("write utf16 sibling");
    let out = run(
        root,
        &["compile", "--no-agents", "specs/01-example.feature.md"],
    );
    assert_eq!(out.status.code(), Some(2));
    assert!(!root.join(EXAMPLE_LEAN).exists());
    fs::remove_file(root.join("specs/02-bad.feature")).expect("remove invalid utf16");

    succeeded(&run(root, &["compile", "--no-agents"]));
    let context_end = json!({
        "cwd": root,
        "tool_name": "apply_patch",
        "tool_input": {
            "patch": "*** Begin Patch\n*** Update File: docs/note.md\n@@\n *** End Patch\n*** Delete File: formal/Specs/Example.lean\n*** End Patch\n"
        }
    });
    assert_eq!(
        decision(&response(&hook(root, "claude", "PreToolUse", &context_end))),
        "deny"
    );

    let multi_key = json!({
        "cwd": root,
        "tool_name": "apply_patch",
        "tool_input": {
            "command": "echo ok",
            "patch": "*** Begin Patch\n*** Delete File: formal/Specs/Example.lean\n*** End Patch\n"
        }
    });
    assert_eq!(
        decision(&response(&hook(root, "claude", "PreToolUse", &multi_key))),
        "deny"
    );
    assert_eq!(
        hook(root, "codex", "PreToolUse", &multi_key).status.code(),
        Some(2)
    );

    let heredoc_doc = json!({
        "cwd": root,
        "tool_name": "Bash",
        "tool_input": {
            "command": "apply_patch <<'EOF'\n*** Begin Patch\n*** Update File: docs/note.md\n@@\n+echo x > formal/Main.lean\n*** End Patch\nEOF"
        }
    });
    assert_eq!(
        response(&hook(root, "claude", "PreToolUse", &heredoc_doc)),
        json!({})
    );

    let heredoc_tail = json!({
        "cwd": root,
        "tool_name": "Bash",
        "tool_input": {
            "command": "apply_patch <<'EOF'\n*** Begin Patch\n*** Update File: docs/note.md\n@@\n+ok\n*** End Patch\nEOF\nrm specs/01-example.feature.md"
        }
    });
    assert_eq!(
        decision(&response(&hook(
            root,
            "claude",
            "PreToolUse",
            &heredoc_tail
        ))),
        "ask"
    );
}

#[cfg(unix)]
#[test]
fn hook_apply_patch_move_blank_line_and_heredoc_bounds_hold() {
    let project = setup(SIMPLE);
    let root = project.path();
    fs::create_dir_all(root.join("docs/sub")).expect("create nested docs dir");
    compiled_spec(root);
    let ask_bash = |cmd: &str| {
        let payload = json!({"cwd": root, "tool_name": "Bash", "tool_input": {"command": cmd}});
        assert_eq!(
            decision(&response(&hook(root, "claude", "PreToolUse", &payload))),
            "ask",
            "{cmd}"
        );
    };
    ask_bash("apply_patch\n*** Begin Patch\nrm specs/01-example.feature\n*** End Patch");
    ask_bash(
        "apply_patch <<'EOF'\n*** Begin Patch\n*** Update File: docs/note.md\n@@\n+ok\n*** End Patch\nEOF\nrm specs/01-example.feature",
    );
    ask_bash(
        "apply_patch <<'EOF'\n*** Begin Patch\n*** Update File: docs/note.md\n@@\n+ok\nrm specs/01-example.feature",
    );
    ask_bash(
        "apply_patch $(sh <<'EOF'\n*** Begin Patch\nrm specs/01-example.feature\n*** End Patch\nEOF\n)",
    );
    ask_bash(
        "cd docs/sub && apply_patch <<'EOF' && cd ..\n*** Begin Patch\n*** Update File: ../../specs/01-example.feature\n@@\n-a\n+b\n*** End Patch\nEOF",
    );
    let deny_bash = json!({
        "cwd": root,
        "tool_name": "Bash",
        "tool_input": {
            "command": "true || apply_patch\n*** Begin Patch\necho x > formal/Main.lean\n*** End Patch"
        }
    });
    assert_eq!(
        decision(&response(&hook(root, "claude", "PreToolUse", &deny_bash))),
        "deny"
    );

    let move_end = json!({
        "cwd": root,
        "tool_name": "apply_patch",
        "tool_input": "*** Begin Patch\n*** Update File: docs/a.md\n*** Move to: docs/b.md\n@@\n-old\n+new\n *** End Patch\n*** Update File: specs/01-example.feature\n@@\n-a\n+b\n*** End Patch"
    });
    assert_eq!(
        hook(root, "codex", "PreToolUse", &move_end).status.code(),
        Some(2)
    );
    let blank_end = json!({
        "cwd": root,
        "tool_name": "apply_patch",
        "tool_input": "*** Begin Patch\n*** Update File: docs/a.md\n@@\n context\n\n *** End Patch\n*** Update File: formal/Main.lean\n@@\n-a\n+b\n*** End Patch"
    });
    assert_eq!(
        hook(root, "codex", "PreToolUse", &blank_end).status.code(),
        Some(2)
    );
}

#[test]
fn quoted_imports_and_partial_cleanup_preserve_active_modules() {
    let quota = "# Feature: Quota\n\n## Rule: Keep quota\n\n### Scenario: Positive quota\n\n- Given limit is 2\n- Then ok is true\n";
    let project = setup(SIMPLE_MARKDOWN);
    let root = project.path();
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN).expect("write markdown");
    fs::remove_file(root.join("specs/01-example.feature")).expect("remove classic");
    fs::write(root.join("specs/02-quota.feature.md"), quota).expect("write quota");
    succeeded(&run(root, &["compile", "--no-agents"]));

    fs::create_dir_all(root.join("formal/Specs/Sub")).expect("create sub dir");
    fs::write(
        root.join("formal/Specs/Sub/with-dash.lean"),
        "namespace Specs.Sub.«with-dash»\ndef helper : Nat := 1\nend Specs.Sub.«with-dash»\n",
    )
    .expect("write dashed module");
    for file in ["formal/Specs.lean", "formal/Main.lean"] {
        let updated = text(root, file).replacen(
            "import Specs.Example\n",
            "import Specs.Sub.«with-dash»\nimport Specs.Example\n",
            1,
        );
        fs::write(root.join(file), updated).expect("insert quoted import");
    }
    succeeded(&run(root, &["compile", "--no-agents"]));
    succeeded(&run(root, &["compile", "--check"]));
    assert!(text(root, "formal/Specs.lean").contains("import Specs.Sub.«with-dash»"));
    assert!(text(root, "formal/Main.lean").contains("import Specs.Sub.«with-dash»"));
    for file in [EXAMPLE_LEAN, "formal/Specs/Quota.lean"] {
        let proved = text(root, file).replace("  sorry", "  rfl");
        fs::write(root.join(file), proved).expect("rfl");
    }
    if let Some(mut lake) = lake_command(&root.join("formal")) {
        let out = lake
            .args(["build", "--wfail"])
            .output()
            .expect("lake quoted");
        succeeded(&out);
    }
    let tweaked_main = text(root, "formal/Main.lean")
        .replace("import Lean.Data.Json\n", "import Lean.Data.Json -- note\n")
        .replace("import Specs.Quota\n", "import all Specs.Quota\n");
    fs::write(root.join("formal/Main.lean"), tweaked_main).expect("tweak imports");
    for stale in [
        "specs/02-quota.feature.md",
        "formal/Specs/Quota.lean",
        "formal/Specs/QuotaCheck.lean",
        "tests/02_quota_oracle.rs",
    ] {
        let _ = fs::remove_file(root.join(stale));
    }
    succeeded(&run(root, &["compile", "--no-agents"]));
    assert!(!text(root, "formal/Main.lean").contains("Specs.Quota"));
    succeeded(&run(root, &["compile", "--check"]));
}

#[test]
fn last_bdd_cleanup_preserves_host_modules() {
    let project = setup(SIMPLE_MARKDOWN);
    let root = project.path();
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN).expect("write markdown");
    fs::remove_file(root.join("specs/01-example.feature")).expect("remove classic");
    succeeded(&run(root, &["compile", "--no-agents"]));
    fs::create_dir_all(root.join("formal/Specs/Sub")).expect("create sub dir");
    fs::write(
        root.join("formal/Specs/Sub/with-dash.lean"),
        "namespace Specs.Sub.«with-dash»\ndef helper : Nat := 1\nend Specs.Sub.«with-dash»\n",
    )
    .expect("write dashed module");
    let specs_with_host = format!(
        "{}import Specs.Sub.«with-dash»\nimport Specs.Host\nimport Specs.HostCheck\n",
        text(root, "formal/Specs.lean")
    );
    let main_with_host = text(root, "formal/Main.lean").replacen(
        "import Specs.OracleWire\n",
        "import Specs.OracleWire\nimport Specs.Sub.«with-dash»\nimport Specs.Host\n",
        1,
    );
    for (file, contents) in [
        (
            "formal/Specs/Host.lean",
            "namespace Specs.Host\ntheorem ok (n : Nat) : n + 0 = n := rfl\nend Specs.Host\n"
                .to_owned(),
        ),
        (
            "formal/Specs/HostCheck.lean",
            "import Specs.Host\n#print axioms Specs.Host.ok\n".to_owned(),
        ),
        ("formal/Specs.lean", specs_with_host),
        ("formal/Main.lean", main_with_host),
    ] {
        fs::write(root.join(file), contents).expect("write Host file");
    }
    fs::remove_dir_all(root.join("formal/Specs/Sub")).expect("remove Sub");
    for stale in [
        "specs/01-example.feature.md",
        EXAMPLE_LEAN,
        "formal/Specs/ExampleCheck.lean",
        "tests/01_example_oracle.rs",
    ] {
        fs::remove_file(root.join(stale)).expect("remove last feature file");
    }
    succeeded(&run(root, &["compile", "--no-agents"]));
    assert!(!text(root, "formal/Main.lean").contains("with-dash"));
    assert!(!text(root, "formal/Specs.lean").contains("with-dash"));
    assert!(text(root, "formal/Main.lean").contains("import Specs.Host"));
    assert!(text(root, "formal/Main.lean").contains("(_inputJson : Json)"));
    succeeded(&run(root, &["compile", "--check"]));
    if let Some(mut lean) = lean_environment(root) {
        succeeded(
            &lean
                .args(["verify", "--proof-only"])
                .output()
                .expect("proof"),
        );
    }
}

#[test]
fn local_wire_decls_unicode_oracle_wire_and_utf16_hold() {
    let project = setup(SIMPLE_MARKDOWN);
    let root = project.path();
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN).expect("write markdown");
    fs::remove_file(root.join("specs/01-example.feature")).expect("remove classic");
    succeeded(&run(root, &["compile", "--no-agents"]));
    fs::write(
        root.join("formal/Specs/Host.lean"),
        "namespace Specs.Host\ndef hostVal : Nat := 1\nend Specs.Host\n",
    )
    .expect("write Host.lean");
    fs::remove_file(root.join("formal/Specs/OracleWire.lean")).expect("delete OracleWire");
    assert_eq!(run(root, &["compile", "--check"]).status.code(), Some(10));
    succeeded(&run(root, &["compile", "--no-agents"]));
    assert!(root.join("formal/Specs/OracleWire.lean").is_file());

    fs::remove_file(root.join("specs/01-example.feature.md")).expect("delete feature");
    fs::remove_file(root.join(EXAMPLE_LEAN)).expect("remove Example");
    fs::remove_file(root.join("formal/Specs/ExampleCheck.lean")).expect("remove ExampleCheck");
    fs::remove_file(root.join("tests/01_example_oracle.rs")).expect("remove Example test");
    succeeded(&run(root, &["compile", "--no-agents"]));

    let local_main = "\
import Lean.Data.Json
import Specs.OracleWire
import Specs.Host
open Lean (Json)
namespace Specs.«Escaped»
def evalWireJson (_ : Json) : String := \"{}\"
end Specs.«Escaped»
public def Specs.Local.evalWireJson (_ : Json) : String := \"{}\"
@[inline] def Specs.Attr.evalWireJson (_ : Json) : String := \"{}\"
def callLocal (j : Json) : String := Specs.Local.evalWireJson j
def callAttr (j : Json) : String := Specs.Attr.evalWireJson j
def callEscaped (j : Json) : String := Specs.«Escaped».evalWireJson j
";
    fs::write(root.join("formal/Main.lean"), local_main).expect("write local decls");
    succeeded(&run(root, &["compile", "--check"]));
    fs::write(
        root.join("formal/Main.lean"),
        format!("{local_main}import Specs.Míssing\n"),
    )
    .expect("write missing unicode import");
    assert_eq!(run(root, &["compile", "--check"]).status.code(), Some(10));
    fs::write(
        root.join("formal/Main.lean"),
        format!("{local_main}def bad (j : Json) : String := _root_.Specs.Míssing.evalWireJson j\n"),
    )
    .expect("write missing unicode evalWireJson");
    assert_eq!(run(root, &["compile", "--check"]).status.code(), Some(10));

    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN).expect("restore");
    let utf16le: Vec<u8> = "# Feature: Other\n"
        .encode_utf16()
        .flat_map(u16::to_le_bytes)
        .collect();
    fs::write(root.join("specs/02-other.feature.md"), utf16le).expect("write bom-less utf16");
    let failed = run(
        root,
        &["compile", "specs/01-example.feature.md", "--no-agents"],
    );
    assert_eq!(failed.status.code(), Some(2));
    assert!(error(&failed).contains("NUL byte"), "{}", error(&failed));
}

#[test]
fn atomic_init_and_harness_migration_hold() {
    let orphan_init = tempfile::tempdir().expect("orphan init dir");
    fs::create_dir_all(orphan_init.path().join("formal/Specs")).expect("mkdir");
    fs::write(
        orphan_init.path().join("formal/Specs/OldCheck.lean"),
        "import Specs.Old\n",
    )
    .expect("write orphan check");
    let failed = run(
        orphan_init.path(),
        &["init", "example", "--bdd", "--lang", "rust", "--no-agents"],
    );
    assert_eq!(failed.status.code(), Some(10));
    assert!(error(&failed).contains("OldCheck.lean"));
    for unexpected in ["specs", "Cargo.toml", "Cargo.lock", "src/lib.rs"] {
        assert!(
            !orphan_init.path().join(unexpected).exists(),
            "{unexpected}"
        );
    }

    let orphan_from = tempfile::tempdir().expect("orphan from dir");
    let from_root = orphan_from.path();
    fs::create_dir_all(from_root.join("specs")).expect("mkdir specs");
    fs::create_dir_all(from_root.join("formal/Specs")).expect("mkdir formal");
    fs::create_dir_all(from_root.join("src")).expect("mkdir src");
    fs::write(
        from_root.join("specs/01-example.feature.md"),
        SIMPLE_MARKDOWN,
    )
    .expect("spec");
    fs::write(
        from_root.join("formal/Specs/OldCheck.lean"),
        "import Specs.Old\n",
    )
    .expect("check");
    let failed_from = run(
        from_root,
        &[
            "init",
            "--from",
            "specs/01-example.feature.md",
            "--lang",
            "rust",
            "--no-agents",
        ],
    );
    assert_eq!(failed_from.status.code(), Some(10));
    assert!(!from_root.join("tests").exists());
    assert!(!from_root.join("formal/Main.lean").exists());

    let project = tempfile::tempdir().expect("renumber dir");
    let root = project.path();
    succeeded(&run(
        root,
        &[
            "init",
            "01-example",
            "--bdd",
            "--lang",
            "rust",
            "--no-agents",
        ],
    ));
    set_parity_adapter(
        root,
        "tests/01_example_oracle.rs",
        "//",
        "// custom-adapter\nfn evaluate(input: &Json) -> Json { input.clone() }",
    );
    let updated_feature =
        text(root, "specs/01-example.feature.md").replace("@slug(01-example)", "@slug(02-example)");
    fs::write(root.join("specs/02-example.feature.md"), updated_feature).expect("write 02");
    fs::remove_file(root.join("specs/01-example.feature.md")).expect("remove 01");
    succeeded(&run(root, &["compile", "--no-agents"]));
    assert!(!root.join("tests/01_example_oracle.rs").exists());
    let migrated = text(root, "tests/02_example_oracle.rs");
    assert!(migrated.contains("// custom-adapter"));
    assert!(migrated.contains("const SLUG: &str = \"02-example\";"));
    succeeded(&run(root, &["compile", "--check"]));
}

#[test]
fn suite_scoping_skips_excluded_and_fails_when_empty_hold() {
    let project = tempfile::tempdir().expect("suite scoping project");
    let root = project.path();
    if lean_environment(root).is_none() {
        return;
    }
    succeeded(&run(
        root,
        &[
            "init",
            "01-example",
            "--bdd",
            "--lang",
            "rust",
            "--no-agents",
        ],
    ));
    let quota_feature = "# Feature: Quota\n\n## Rule: Preserve the input\n\n### Scenario: Keep three\n\n- Given value is 3\n- Then result is 3\n";
    fs::write(root.join("specs/02-quota.feature.md"), quota_feature).expect("write quota");
    succeeded(&run(root, &["compile", "--no-agents"]));

    for lean_file in [EXAMPLE_LEAN, "formal/Specs/Quota.lean"] {
        let updated = text(root, lean_file)
            .replace(
                "  def evaluate (_input : SpecInput) : SpecOutput :=\n    { result := 3 : SpecOutput }",
                "def evaluate (input : SpecInput) : SpecOutput := ⟨input.value⟩",
            )
            .replace("evaluate input = evaluate input := by\n  sorry", "(evaluate input).result = input.value := by\n  rfl");
        fs::write(root.join(lean_file), updated).expect("prove model");
    }
    let adapter = "fn evaluate(input: &Json) -> Json {\n    let v = match input {\n        Json::Object(f) => match f.get(\"value\") { Some(Json::Nat(n)) => *n, _ => 0 },\n        _ => 0,\n    };\n    let mut fields = BTreeMap::new();\n    fields.insert(\"result\".into(), Json::Nat(v));\n    Json::Object(fields)\n}";
    set_parity_adapter(root, "tests/01_example_oracle.rs", "//", adapter);
    assert!(text(root, "tests/02_quota_oracle.rs").contains("SCENARIOS[SCENARIOS.len() - 1]"));
    fs::write(
        root.join(".bluffproof.toml"),
        "[suites.ex]\nspec = \"01-example\"\ncommand = [\"cargo\", \"test\", \"--locked\", \"--test\", \"01_example_oracle\"]\n\n[suites.qu]\nspec = \"02-quota\"\ncommand = [\"cargo\", \"test\", \"--locked\", \"--test\", \"02_quota_oracle\"]\n",
    )
    .expect("write scoped suites config");

    let verify_json = |args: &[&str], code: i32| -> Value {
        let mut lean = lean_environment(root).expect("recreate lean command");
        let out = lean
            .args(args)
            .args(["--require-suites", "--format", "json"])
            .output()
            .expect("verify");
        assert_eq!(out.status.code(), Some(code), "{out:?}");
        serde_json::from_slice(&out.stdout).expect("parse verify json")
    };
    for args in [
        &["verify", "--spec", "Example"][..],
        &["verify", "--suite", "ex"][..],
    ] {
        let report = verify_json(args, 0);
        assert_eq!(report["passed"], true, "{report}");
        assert_eq!(
            report["suites"].as_array().map(Vec::len),
            Some(1),
            "{report}"
        );
    }
    let mismatch = verify_json(&["verify", "--spec", "Example", "--suite", "qu"], 13);
    assert!(
        mismatch["failureExcerpt"]
            .as_str()
            .unwrap()
            .contains("excluded by --spec")
    );

    fs::write(
        root.join("formal/Specs/Classic.lean"),
        "namespace Specs.Classic\ntheorem ok (n : Nat) : n + 0 = n := rfl\nend Specs.Classic\n",
    )
    .expect("write Classic.lean");
    fs::write(
        root.join("formal/Specs/ClassicCheck.lean"),
        "import Specs.Classic\n#print axioms Specs.Classic.ok\n",
    )
    .expect("write ClassicCheck.lean");
    let specs_with_classic = format!(
        "{}import Specs.Classic\nimport Specs.ClassicCheck\n",
        text(root, "formal/Specs.lean")
    );
    fs::write(root.join("formal/Specs.lean"), specs_with_classic).expect("import Classic");
    let empty_report = verify_json(&["verify", "--spec", "Classic"], 13);
    assert_eq!(empty_report["oracleParity"], "failed", "{empty_report}");
    assert!(
        empty_report["failureExcerpt"]
            .as_str()
            .unwrap()
            .contains("no differential test suites were selected")
    );
}

#[test]
fn wave8_shell_patch_variants_and_heredoc_cwd_hold() {
    let project = setup(SIMPLE_MARKDOWN);
    let root = project.path();
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN).expect("write md");
    fs::remove_file(root.join("specs/01-example.feature")).expect("remove classic");
    succeeded(&run(root, &["compile"]));
    let patch_body = "*** Begin Patch\n*** Update File: formal/Specs/Example.lean\n@@\n-  value : Nat\n+  value : Bool\n*** End Patch";
    let variants = [
        format!("cat <<'EOF' | apply_patch\n{patch_body}\nEOF"),
        format!("apply_patch \"$(cat <<'EOF'\n{patch_body}\nEOF\n)\""),
        format!("apply_patch 2>/dev/null <<'EOF'\n{patch_body}\nEOF"),
        format!("X=$HOME apply_patch <<'EOF'\n{patch_body}\nEOF"),
        format!("echo 'a\nb'; apply_patch <<'EOF'\n{patch_body}\nEOF"),
        format!("apply_patch \\\n<<'EOF'\n{patch_body}\nEOF"),
        format!("echo $((1<<2))\napply_patch <<'EOF'\n{patch_body}\nEOF"),
        format!("cat <<'КОНЕЦ'\nhello\nКОНЕЦ\napply_patch <<'EOF'\n{patch_body}\nEOF"),
        format!("applypatch <<'EOF'\n{patch_body}\nEOF"),
        format!("echo '{patch_body}' | apply_patch"),
    ];
    for cmd in &variants {
        let out = hook(
            root,
            "claude",
            "PreToolUse",
            &json!({"cwd": root, "tool_input": {"command": cmd}}),
        );
        assert_eq!(decision(&response(&out)), "deny", "{cmd}");
    }
    let feat_body = "*** Begin Patch\n*** Update File: specs/01-example.feature.md\n@@\n- Then result is 0\n+ Then result is 1\n*** End Patch";
    let feat_cmd = format!("cat <<'EOF' | apply_patch\n{feat_body}\nEOF");
    let feat_out = hook(
        root,
        "claude",
        "PreToolUse",
        &json!({"cwd": root, "tool_input": {"command": feat_cmd}}),
    );
    assert_eq!(decision(&response(&feat_out)), "ask");
    let cd_in_heredoc = "cat > docs/run.sh <<'X'\ncd docs/sub\nX\nrm specs/01-example.feature.md";
    let cd_out = hook(
        root,
        "claude",
        "PreToolUse",
        &json!({"cwd": root, "tool_input": {"command": cd_in_heredoc}}),
    );
    assert_eq!(decision(&response(&cd_out)), "ask");
}

#[test]
fn wave8_blank_hunks_and_wrapper_only_hooks_hold() {
    let project = setup(SIMPLE_MARKDOWN);
    let root = project.path();
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN).expect("write md");
    fs::remove_file(root.join("specs/01-example.feature")).expect("remove classic");
    succeeded(&run(root, &["compile"]));
    let updated_lean = text(root, EXAMPLE_LEAN).replace(
        "  def evaluate",
        "  -- model gap\n\n  -- after gap\n  def evaluate",
    );
    fs::write(root.join(EXAMPLE_LEAN), updated_lean).expect("add blank model gap");
    let model_patch = "*** Begin Patch\n*** Update File: formal/Specs/Example.lean\n@@\n   -- model gap\n\n-  -- after gap\n+  -- edited gap\n*** End Patch\n";
    let model_out = hook(
        root,
        "codex",
        "PreToolUse",
        &json!({"cwd": root, "tool_name": "apply_patch", "tool_input": model_patch}),
    );
    assert_eq!(response(&model_out), json!({}));
    let gen_patch = "*** Begin Patch\n*** Update File: formal/Specs/Example.lean\n@@\n-  value : Nat\n+  value : Bool\n   deriving Repr, DecidableEq, FromJson, ToJson\n -- END GENERATED TYPES\n\n   -- model gap\n*** End Patch\n";
    let gen_out = hook(
        root,
        "claude",
        "PreToolUse",
        &json!({"cwd": root, "tool_name": "apply_patch", "tool_input": gen_patch}),
    );
    assert_eq!(decision(&response(&gen_out)), "deny");

    let wrapper_only = tempfile::tempdir().expect("wrapper only repo");
    let wroot = wrapper_only.path();
    assert!(
        Command::new("git")
            .args(["init", "-q"])
            .current_dir(wroot)
            .status()
            .expect("git init")
            .success()
    );
    succeeded(&run(wroot, &["agents"]));
    assert!(
        hook(wroot, "claude", "SessionStart", &json!({"cwd": wroot}))
            .status
            .success()
    );
    fs::write(wroot.join("README.md"), "dirty\n").expect("dirty");
    let claude_stop = hook(wroot, "claude", "Stop", &json!({"cwd": wroot}));
    assert_eq!(response(&claude_stop), json!({}));
    let agy_stop = hook(wroot, "antigravity", "Stop", &json!({"cwd": wroot}));
    assert_eq!(response(&agy_stop), json!({"decision": "stop"}));
    assert!(
        hook(wroot, "codex", "Stop", &json!({"cwd": wroot}))
            .status
            .success()
    );
    assert!(!wroot.join("formal").exists());
    let nested_hook = hook(
        wroot,
        "claude",
        "PreToolUse",
        &json!({"cwd": wroot, "tool_input": {"file_path": "app/.agents/hooks/bluffproof-hook.sh", "content": "x"}}),
    );
    assert_eq!(decision(&response(&nested_hook)), "deny");
}

#[test]
fn wave8_multiline_and_quoted_imports_and_commented_arms_hold() {
    let project = setup(SIMPLE_MARKDOWN);
    let root = project.path();
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN).expect("write md");
    fs::remove_file(root.join("specs/01-example.feature")).expect("remove classic");
    fs::write(
        root.join("specs/02-quota.feature.md"),
        SIMPLE_MARKDOWN.replace("01-example", "02-quota"),
    )
    .expect("write second");
    succeeded(&run(root, &["compile", "--no-agents"]));

    fs::create_dir_all(root.join("formal/Specs/Sub")).expect("mkdir Sub");
    fs::write(root.join("formal/Specs/Host.lean"), "import Lean.Data.Json\nimport Specs.OracleWire\nnamespace Specs.Host\ndef evalWireJson (_ : Lean.Json) : Except String Lean.Json := Except.ok Lean.Json.null\ntheorem ok (n : Nat) : n + 0 = n := rfl\nend Specs.Host\n").expect("Host");
    fs::write(
        root.join("formal/Specs/Host.Helper.lean"),
        "namespace Specs.«Host.Helper»\ndef helper : Nat := 1\nend Specs.«Host.Helper»\n",
    )
    .expect("Host.Helper");
    fs::write(
        root.join("formal/Specs/Sub/with.dot.lean"),
        "namespace Specs.Sub.«with.dot»\ndef dotted : Nat := 1\nend Specs.Sub.«with.dot»\n",
    )
    .expect("with.dot");

    let specs_valid = text(root, "formal/Specs.lean").replacen(
        "import Specs.Example",
        "import\n  Specs.Host\nimport Specs.«Host.Helper»\nimport Specs.Sub.«with.dot»\nimport Specs.Example",
        1,
    );
    let main_valid = text(root, "formal/Main.lean")
        .replacen(
            "import Specs.Example",
            "import\n  Specs.Host\nimport Specs.«Host.Helper»\nimport Specs.Sub.«with.dot»\nimport Specs.Example",
            1,
        )
        .replacen(
            "=> Specs.Quota.evalWireJson inputJson",
            "=>\n    -- arm note\n    Specs.Quota.evalWireJson inputJson\n  | \"host\" => Specs.Host.evalWireJson Json.null",
            1,
        );
    fs::write(root.join("formal/Specs.lean"), &specs_valid).expect("write valid Specs");
    fs::write(root.join("formal/Main.lean"), &main_valid).expect("write valid Main");
    succeeded(&run(root, &["compile", "--check"]));

    fs::write(
        root.join("formal/Specs.lean"),
        specs_valid.replacen("import Specs.Quota\n", "public\nimport Specs.Quota\n", 1),
    )
    .expect("write invalid public Specs");
    fs::write(
        root.join("formal/Main.lean"),
        main_valid.replacen("import Specs.Quota\n", "public\nimport Specs.Quota\n", 1),
    )
    .expect("write invalid public Main");
    assert_eq!(run(root, &["compile", "--check"]).status.code(), Some(10));

    for stale in [
        "specs/02-quota.feature.md",
        "formal/Specs/Quota.lean",
        "formal/Specs/QuotaCheck.lean",
        "tests/02_quota_oracle.rs",
    ] {
        fs::remove_file(root.join(stale)).expect("remove quota");
    }
    succeeded(&run(root, &["compile", "--no-agents"]));
    let pruned_specs = text(root, "formal/Specs.lean");
    assert!(!pruned_specs.contains("Quota") && !pruned_specs.contains("public\nimport"));
    for kept in [
        "import Specs.Host",
        "import Specs.«Host.Helper»",
        "import Specs.Sub.«with.dot»",
    ] {
        assert!(pruned_specs.contains(kept), "{pruned_specs}");
        assert!(text(root, "formal/Main.lean").contains(kept));
    }
    assert!(!text(root, "formal/Main.lean").contains("Quota"));
    removing_the_last_feature_restores_the_wire_and_builds(root);
}

fn removing_the_last_feature_restores_the_wire_and_builds(root: &Path) {
    for last in [
        "specs/01-example.feature.md",
        EXAMPLE_LEAN,
        "formal/Specs/ExampleCheck.lean",
        "tests/01_example_oracle.rs",
    ] {
        fs::remove_file(root.join(last)).expect("remove last");
    }
    fs::remove_file(root.join("formal/Specs/OracleWire.lean")).expect("remove OracleWire");
    succeeded(&run(root, &["compile", "--no-agents"]));
    assert!(root.join("formal/Specs/OracleWire.lean").is_file());
    assert!(text(root, "formal/Main.lean").contains("(_inputJson : Json)"));
    succeeded(&run(root, &["compile", "--check"]));
    if let Some(mut lake) = lake_command(&root.join("formal")) {
        succeeded(
            &lake
                .args(["build", "--wfail"])
                .output()
                .expect("lake build"),
        );
    }
}

#[test]
fn wave8_eval_wire_decl_and_kernel_escaped_idents_hold() {
    let project = tempfile::tempdir().expect("evalWire project");
    let root = project.path();
    fs::create_dir_all(root.join("specs")).expect("specs");
    fs::create_dir_all(root.join("formal/Specs")).expect("formal/Specs");
    fs::write(
        root.join("formal/Specs/Host.lean"),
        "namespace Specs.Host\nend Specs.Host\n",
    )
    .expect("empty ns");
    fs::write(
        root.join("formal/Main.lean"),
        "import Specs.Host\ndef f := _root_.Specs.Host.evalWireJson\n",
    )
    .expect("bad ref");
    assert_eq!(run(root, &["compile", "--check"]).status.code(), Some(10));
    fs::write(root.join("formal/Main.lean"), "import Lean.Data.Json\nopen Lean (Json)\n@[inline]\npublic\ndef Specs.Attr.evalWireJson (_ : Json) : String := \"{}\"\ndef g := Specs.Attr.evalWireJson\n").expect("attr decl");
    succeeded(&run(root, &["compile", "--check"]));

    let kernel = tempfile::tempdir().expect("kernel quoted project");
    let kroot = kernel.path();
    if lean_environment(kroot).is_none() {
        return;
    }
    succeeded(&run(
        kroot,
        &[
            "init",
            "01-example",
            "--bdd",
            "--lang",
            "rust",
            "--no-agents",
        ],
    ));
    fs::create_dir_all(kroot.join("formal/Specs/Sub")).expect("mkdir Sub");
    fs::write(kroot.join("formal/Specs/Sub/with-dash.lean"), "namespace Specs.Sub.«with-dash»\ntheorem ok (n : Nat) : n + 0 = n := rfl\nend Specs.Sub.«with-dash»\n").expect("with-dash");
    fs::write(
        kroot.join("formal/Specs/Sub/with-dashCheck.lean"),
        "import Specs.Sub.«with-dash»\n#print axioms Specs.Sub.«with-dash».ok\n",
    )
    .expect("with-dashCheck");
    let proved = text(kroot, EXAMPLE_LEAN)
        .replace(
            "  def evaluate (_input : SpecInput) : SpecOutput :=\n    { result := 3 : SpecOutput }",
            "def evaluate (input : SpecInput) : SpecOutput := ⟨input.value⟩",
        )
        .replace(
            "evaluate input = evaluate input := by\n  sorry",
            "(evaluate input).result = input.value := by\n  rfl",
        );
    fs::write(kroot.join(EXAMPLE_LEAN), proved).expect("prove");
    let kspecs = text(kroot, "formal/Specs.lean").replacen(
        "import Specs.Example",
        "import Specs.Sub.«with-dash»\nimport Specs.Sub.«with-dashCheck»\nimport Specs.Example",
        1,
    );
    fs::write(kroot.join("formal/Specs.lean"), kspecs).expect("write Specs");
    let mut lean = lean_environment(kroot).expect("lean env");
    succeeded(
        &lean
            .args(["verify", "--proof-only"])
            .output()
            .expect("verify proof"),
    );
}

#[test]
fn wave8_suite_typo_and_cross_route_isolation_hold() {
    let project = tempfile::tempdir().expect("suite typo project");
    let root = project.path();
    if lean_environment(root).is_none() {
        return;
    }
    succeeded(&run(
        root,
        &["init", "01-alpha", "--bdd", "--lang", "rust", "--no-agents"],
    ));
    let proved = text(root, "formal/Specs/Alpha.lean")
        .replace(
            "  def evaluate (_input : SpecInput) : SpecOutput :=\n    { result := 3 : SpecOutput }",
            "def evaluate (input : SpecInput) : SpecOutput := ⟨input.value⟩",
        )
        .replace(
            "evaluate input = evaluate input := by\n  sorry",
            "(evaluate input).result = input.value := by\n  rfl",
        );
    fs::write(root.join("formal/Specs/Alpha.lean"), proved).expect("prove");
    let adapter = "fn evaluate(input: &Json) -> Json {\n    let v = match input {\n        Json::Object(f) => match f.get(\"value\") { Some(Json::Nat(n)) => *n, _ => 0 },\n        _ => 0,\n    };\n    let mut fields = BTreeMap::new();\n    fields.insert(\"result\".into(), Json::Nat(v));\n    Json::Object(fields)\n}";
    set_parity_adapter(root, "tests/01_alpha_oracle.rs", "//", adapter);
    fs::write(
        root.join("formal/Specs/Classic.lean"),
        "namespace Specs.Classic\ntheorem ok (n : Nat) : n + 0 = n := rfl\nend Specs.Classic\n",
    )
    .expect("Classic");
    fs::write(
        root.join("formal/Specs/ClassicCheck.lean"),
        "import Specs.Classic\n#print axioms Specs.Classic.ok\n",
    )
    .expect("ClassicCheck");
    let specs_mix = format!(
        "{}import Specs.Classic\nimport Specs.ClassicCheck\n",
        text(root, "formal/Specs.lean")
    );
    fs::write(root.join("formal/Specs.lean"), specs_mix).expect("Specs");

    let run_v = |toml: &str, suite: &str| -> (i32, Value) {
        fs::write(root.join(".bluffproof.toml"), toml).expect("toml");
        let mut lean = lean_environment(root).expect("lean");
        let out = lean
            .args([
                "verify",
                "--spec",
                "Classic",
                "--suite",
                suite,
                "--require-suites",
                "--format",
                "json",
            ])
            .output()
            .expect("verify");
        (
            out.status.code().expect("code"),
            serde_json::from_slice(&out.stdout).expect("json"),
        )
    };
    let (c1, r1) = run_v(
        "[suites.typo]\nspec = \"01-alhpa\"\ncommand = [\"cargo\", \"test\", \"--locked\", \"--test\", \"01_alpha_oracle\"]\n",
        "typo",
    );
    assert_eq!(c1, 13, "{r1}");
    assert!(
        r1["failureExcerpt"]
            .as_str()
            .unwrap()
            .contains("unknown spec \"01-alhpa\"")
    );
    let (c2, r2) = run_v(
        "[suites.classic]\nspec = \"classic\"\ncommand = [\"cargo\", \"test\", \"--locked\", \"--test\", \"01_alpha_oracle\"]\n",
        "classic",
    );
    assert_eq!(c2, 13, "{r2}");
    assert!(
        r2["failureExcerpt"]
            .as_str()
            .unwrap()
            .contains("\"classic\"")
    );
}

#[test]
fn wave8_atomic_init_rollback_and_existing_lib_hold() {
    let bdd_dir = tempfile::tempdir().expect("bdd rollback");
    let broot = bdd_dir.path();
    fs::write(broot.join("src"), "blocker").expect("file src");
    assert_eq!(
        run(
            broot,
            &[
                "init",
                "01-example",
                "--bdd",
                "--lang",
                "rust",
                "--no-agents"
            ]
        )
        .status
        .code(),
        Some(1)
    );
    for left in ["specs", "Cargo.toml", "Cargo.lock"] {
        assert!(!broot.join(left).exists(), "{left}");
    }
    fs::remove_file(broot.join("src")).expect("rm src file");
    succeeded(&run(
        broot,
        &[
            "init",
            "01-example",
            "--bdd",
            "--lang",
            "rust",
            "--no-agents",
        ],
    ));

    let from_dir = tempfile::tempdir().expect("from rollback");
    let froot = from_dir.path();
    fs::create_dir(froot.join("specs")).expect("specs");
    fs::write(froot.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN).expect("spec");
    fs::write(froot.join("src"), "blocker").expect("file src");
    assert_eq!(
        run(
            froot,
            &[
                "init",
                "--from",
                "specs/01-example.feature.md",
                "--lang",
                "rust",
                "--no-agents"
            ]
        )
        .status
        .code(),
        Some(1)
    );
    for left in ["Cargo.toml", "Cargo.lock"] {
        assert!(!froot.join(left).exists(), "{left}");
    }
    fs::remove_file(froot.join("src")).expect("rm src file");
    fs::create_dir(froot.join("src")).expect("mkdir src");
    fs::write(froot.join("src/lib.rs"), "// existing lib\n").expect("custom lib");
    succeeded(&run(
        froot,
        &[
            "init",
            "--from",
            "specs/01-example.feature.md",
            "--lang",
            "rust",
            "--no-agents",
        ],
    ));
    assert_eq!(text(froot, "src/lib.rs"), "// existing lib\n");
}

#[test]
fn wave8_symlink_and_same_path_migration_hold() {
    #[cfg(unix)]
    {
        let sym_dir = tempfile::tempdir().expect("symlink tests dir");
        let sroot = sym_dir.path();
        succeeded(&run(
            sroot,
            &[
                "init",
                "01-example",
                "--bdd",
                "--lang",
                "rust",
                "--no-agents",
            ],
        ));
        fs::rename(sroot.join("tests"), sroot.join("real_tests")).expect("mv tests");
        std::os::unix::fs::symlink(sroot.join("real_tests"), sroot.join("tests"))
            .expect("ln tests");
        set_parity_adapter(
            sroot,
            "tests/01_example_oracle.rs",
            "//",
            "// sym-adapter\nfn evaluate(input: &Json) -> Json { input.clone() }",
        );
        fs::write(
            sroot.join("specs/02-example.feature.md"),
            text(sroot, "specs/01-example.feature.md")
                .replace("@slug(01-example)", "@slug(02-example)"),
        )
        .expect("02");
        fs::remove_file(sroot.join("specs/01-example.feature.md")).expect("rm 01");
        let refused = run(sroot, &["compile", "--no-agents"]);
        assert_eq!(refused.status.code(), Some(1), "{refused:?}");
        assert!(error(&refused).contains("tests is a symbolic link"));
        assert!(!sroot.join("real_tests/02_example_oracle.rs").exists());
        fs::remove_file(sroot.join("tests")).expect("remove the link");
        fs::rename(sroot.join("real_tests"), sroot.join("tests")).expect("use the directory");
        succeeded(&run(sroot, &["compile", "--no-agents"]));
        assert!(text(sroot, "tests/02_example_oracle.rs").contains("// sym-adapter"));
    }

    let same_dir = tempfile::tempdir().expect("same path dir");
    let mroot = same_dir.path();
    succeeded(&run(
        mroot,
        &[
            "init",
            "01-item-name",
            "--bdd",
            "--lang",
            "rust",
            "--no-agents",
        ],
    ));
    set_parity_adapter(
        mroot,
        "tests/01_item_name_oracle.rs",
        "//",
        "// same-path\nfn evaluate(input: &Json) -> Json { input.clone() }",
    );
    let reslug = text(mroot, "specs/01-item-name.feature.md")
        .replace("@slug(01-item-name)", "@slug(01-item_name)");
    fs::write(mroot.join("specs/01-item_name.feature.md"), reslug).expect("item_name");
    fs::remove_file(mroot.join("specs/01-item-name.feature.md")).expect("rm old");
    succeeded(&run(mroot, &["compile", "--no-agents"]));
    let kept = text(mroot, "tests/01_item_name_oracle.rs");
    assert!(kept.contains("// same-path") && kept.contains("const SLUG: &str = \"01-item_name\";"));
    succeeded(&run(mroot, &["compile", "--check"]));
}

#[test]
fn wave8_dual_lang_and_latin1_harness_hold() {
    let dual_dir = tempfile::tempdir().expect("dual lang dir");
    let droot = dual_dir.path();
    succeeded(&run(
        droot,
        &[
            "init",
            "01-item-name",
            "--bdd",
            "--lang",
            "python",
            "--no-agents",
        ],
    ));
    succeeded(&run(droot, &["compile", "--lang", "rust", "--no-agents"]));
    set_parity_adapter(
        droot,
        "tests/test_01_item_name_oracle.py",
        "#",
        "# py-dual\ndef evaluate(x): return x",
    );
    set_parity_adapter(
        droot,
        "tests/01_item_name_oracle.rs",
        "//",
        "// rs-dual\nfn evaluate(i: &Json) -> Json { i.clone() }",
    );
    fs::write(
        droot.join("specs/02-item-name.feature.md"),
        text(droot, "specs/01-item-name.feature.md")
            .replace("@slug(01-item-name)", "@slug(02-item-name)"),
    )
    .expect("02");
    fs::remove_file(droot.join("specs/01-item-name.feature.md")).expect("rm 01");
    fs::write(
        droot.join("tests/test_metrics_oracle.py"),
        b"# -*- coding: latin-1 -*-\nLABEL = '\xe9'\n",
    )
    .expect("latin1");
    succeeded(&run(droot, &["compile", "--lang", "rust", "--no-agents"]));
    assert!(text(droot, "tests/02_item_name_oracle.rs").contains("// rs-dual"));
    assert!(text(droot, "tests/test_02_item_name_oracle.py").contains("# py-dual"));
    succeeded(&run(droot, &["compile", "--lang", "rust", "--check"]));
}

#[cfg(unix)]
#[test]
fn wave9_hook_patch_tail_cd_outside_paths_and_wrapper_ancestors_hold() {
    let project = setup(SIMPLE_MARKDOWN);
    let root = project.path();
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN).expect("write md");
    fs::remove_file(root.join("specs/01-example.feature")).expect("remove classic");
    succeeded(&run(root, &["compile"]));

    let patch_ok = "*** Begin Patch\n*** Update File: notes.md\n@@\n-a\n+b\n*** End Patch";
    let deny_tail =
        format!("apply_patch <<'EOF'\n{patch_ok}\nEOF\n && cd formal/Specs && rm OracleWire.lean");
    let pre_tail = hook(
        root,
        "claude",
        "PreToolUse",
        &json!({"cwd": root, "tool_input": {"command": deny_tail}}),
    );
    assert_eq!(decision(&response(&pre_tail)), "deny");

    let post_tail = format!(
        "apply_patch <<'EOF'\n{patch_ok}\nEOF\n && cd formal/Specs && touch OracleWire.lean"
    );
    let post_out = response(&hook(
        root,
        "claude",
        "PostToolUse",
        &json!({"cwd": root, "tool_input": {"command": post_tail}}),
    ));
    assert!(
        post_out.to_string().contains("verify --proof-only"),
        "{post_out}"
    );

    for outside in [
        "rm ~/.claude/settings.json",
        "rm $HOME/.claude/settings.json",
        "rm ${TMPDIR:-/tmp}/.claude/settings.json",
    ] {
        let out = hook(
            root,
            "claude",
            "PreToolUse",
            &json!({"cwd": root, "tool_input": {"command": outside}}),
        );
        assert_eq!(response(&out), json!({}), "{outside}");
    }
    for denied in [
        "rm $PWD/.claude/settings.json",
        "echo $[1<<2] && cd formal/Specs && rm OracleWire.lean",
    ] {
        let out = hook(
            root,
            "claude",
            "PreToolUse",
            &json!({"cwd": root, "tool_input": {"command": denied}}),
        );
        assert_eq!(decision(&response(&out)), "deny", "{denied}");
    }
    for ask_cmd in [
        "# don't touch\nrm specs/01-example.feature.md",
        "echo ok\npython3 - <<'EOF'\nopen(\"specs/01-example.feature.md\", \"w\").write(\"x\")\nEOF",
    ] {
        let out = hook(
            root,
            "claude",
            "PreToolUse",
            &json!({"cwd": root, "tool_input": {"command": ask_cmd}}),
        );
        assert_eq!(decision(&response(&out)), "ask", "{ask_cmd}");
    }

    let wrapper_only = tempfile::tempdir().expect("wrapper ancestor dir");
    let wroot = wrapper_only.path();
    fs::create_dir_all(wroot.join(".agents/hooks")).expect("mkdir hooks");
    executable(
        &wroot.join(".agents/hooks/bluffproof-hook.sh"),
        "#!/bin/sh\n",
    );
    fs::create_dir(wroot.join("sub")).expect("mkdir sub");
    let sub_out = hook(
        &wroot.join("sub"),
        "claude",
        "PreToolUse",
        &json!({"cwd": wroot.join("sub"), "tool_input": {"command": "rm ../.agents/hooks/bluffproof-hook.sh"}}),
    );
    assert_eq!(decision(&response(&sub_out)), "deny");
}

#[cfg(unix)]
#[test]
fn wave9_ro_rollback_preserves_custom_harness() {
    use std::os::unix::fs::PermissionsExt;
    let ro_dir = tempfile::tempdir().expect("ro rollback dir");
    let rroot = ro_dir.path();
    succeeded(&run(
        rroot,
        &[
            "init",
            "01-example",
            "--bdd",
            "--lang",
            "rust",
            "--no-agents",
        ],
    ));
    set_parity_adapter(
        rroot,
        "tests/01_example_oracle.rs",
        "//",
        "// keep-custom\nfn evaluate(i: &Json) -> Json { i.clone() }",
    );
    fs::write(
        rroot.join("specs/02-example.feature.md"),
        text(rroot, "specs/01-example.feature.md")
            .replace("@slug(01-example)", "@slug(02-example)"),
    )
    .expect("02");
    fs::remove_file(rroot.join("specs/01-example.feature.md")).expect("rm 01");
    fs::write(rroot.join("CLAUDE.md"), "# Locked\n").expect("claude");
    let ro = fs::Permissions::from_mode(0o444);
    fs::set_permissions(rroot.join("CLAUDE.md"), ro).expect("chmod claude");
    let ro_blocked = fs::OpenOptions::new()
        .write(true)
        .open(rroot.join("CLAUDE.md"))
        .is_err();
    if ro_blocked {
        let out = run(
            rroot,
            &[
                "init",
                "--from",
                "specs/02-example.feature.md",
                "--lang",
                "rust",
            ],
        );
        assert_eq!(out.status.code(), Some(1));
        assert!(text(rroot, "tests/01_example_oracle.rs").contains("// keep-custom"));
        assert!(!rroot.join("tests/02_example_oracle.rs").exists());
        assert!(!rroot.join("AGENTS.md").exists());
    }
    fs::set_permissions(rroot.join("CLAUDE.md"), fs::Permissions::from_mode(0o644))
        .expect("unlock");
}

#[cfg(unix)]
#[test]
fn wave9_compile_ro_rollback_and_multilang_latin1_hold() {
    use std::os::unix::fs::PermissionsExt;
    let c_ro = tempfile::tempdir().expect("compile ro dir");
    let croot = c_ro.path();
    succeeded(&run(
        croot,
        &[
            "init",
            "01-example",
            "--bdd",
            "--lang",
            "rust",
            "--no-agents",
        ],
    ));
    let edit_4 = text(croot, "specs/01-example.feature.md").replace('3', "4");
    fs::write(croot.join("specs/01-example.feature.md"), edit_4).expect("edit");
    fs::write(croot.join("formal/Specs.lean"), "-- trigger\n").expect("stale Specs");
    let ro = fs::Permissions::from_mode(0o444);
    fs::set_permissions(croot.join("formal/Specs.lean"), ro).expect("chmod Specs");
    if fs::OpenOptions::new()
        .write(true)
        .open(croot.join("formal/Specs.lean"))
        .is_err()
    {
        assert_eq!(
            run(croot, &["compile", "--no-agents"]).status.code(),
            Some(1)
        );
        assert!(text(croot, EXAMPLE_LEAN).contains("value := 3"));
    }
    fs::set_permissions(
        croot.join("formal/Specs.lean"),
        fs::Permissions::from_mode(0o644),
    )
    .expect("unlock Specs");
    succeeded(&run(croot, &["compile", "--no-agents"]));

    let revert_3 = text(croot, "specs/01-example.feature.md").replace('4', "3");
    fs::write(croot.join("specs/01-example.feature.md"), revert_3).expect("revert");
    succeeded(&run(croot, &["compile", "--lang", "ts", "--no-agents"]));
    assert!(croot.join("tests/01_example.oracle.test.ts").is_file());
    let edit_5 = text(croot, "specs/01-example.feature.md").replace('3', "5");
    fs::write(croot.join("specs/01-example.feature.md"), edit_5).expect("update");
    succeeded(&run(croot, &["compile", "--no-agents"]));
    assert!(text(croot, "tests/01_example.oracle.test.ts").contains('5'));
    succeeded(&run(croot, &["compile", "--check"]));
    fs::write(
        croot.join("tests/legacy_test.py"),
        b"# -*- coding: latin-1 -*-\nM = '\xe9 \"BEGIN GENERATED PARITY HARNESS\"'\n",
    )
    .expect("latin1");
    succeeded(&run(croot, &["compile", "--no-agents"]));
}

#[cfg(unix)]
#[test]
fn wave9_classic_route_stem_isolation_holds() {
    let dir = tempfile::tempdir().expect("classic route dir");
    let r = dir.path();
    if lean_environment(r).is_none() {
        return;
    }
    succeeded(&run(
        r,
        &[
            "init",
            "01-alpha",
            "--bdd",
            "--lang",
            "python",
            "--no-agents",
        ],
    ));
    fs::remove_file(r.join("specs/01-alpha.feature.md")).expect("rm feat");
    fs::remove_file(r.join("tests/test_01_alpha_oracle.py")).expect("rm py");
    for (name, ns) in [("Alpha", "Specs.Alpha"), ("Beta", "Specs.Beta")] {
        let mod_src = format!(
            "import Lean.Data.Json\nnamespace {ns}\ndef evalWireJson (_ : Lean.Json) : Except String Lean.Json := Except.ok Lean.Json.null\ntheorem ok (n : Nat) : n + 0 = n := rfl\nend {ns}\n"
        );
        fs::write(r.join(format!("formal/Specs/{name}.lean")), mod_src).expect(name);
        fs::write(
            r.join(format!("formal/Specs/{name}Check.lean")),
            format!("import {ns}\n#print axioms {ns}.ok\n"),
        )
        .expect("check");
    }
    fs::write(
        r.join("formal/Specs.lean"),
        "import Specs.Alpha\nimport Specs.AlphaCheck\nimport Specs.Beta\nimport Specs.BetaCheck\n",
    )
    .expect("Specs");
    let main = "import Lean.Data.Json\nimport Specs.Alpha\nimport Specs.Beta\nopen Lean\nprivate def dispatchSpec (slug : String) (inputJson : Json) : Except String Json :=\n  match slug with\n  | \"01-alpha\" => Specs.Alpha.evalWireJson inputJson\n  | \"alpha\" => Specs.Beta.evalWireJson inputJson\n  | other => Except.error s!\"unknown '{other}'\"\ndef main : IO Unit := do\n  let _ := dispatchSpec \"alpha\" Json.null\n  pure ()\n";
    fs::write(r.join("formal/Main.lean"), main).expect("Main");
    let probe = r.join("probe.py");
    fs::write(&probe, "import json, os, subprocess\np = subprocess.Popen([os.environ['BLUFFPROOF_ORACLE_BIN']], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)\nout, _ = p.communicate(''.join(json.dumps({'spec':'alpha','input':{'value':0}})+'\\n' for _ in range(10)))\nassert p.returncode == 0\n").expect("probe");
    let oracle = r.join("oracle.py");
    executable(&oracle, FIXTURE_ORACLE);
    fs::write(
        r.join(".bluffproof.toml"),
        "[suites.sample]\nspec = \"01-alpha\"\ncommand = [\"python3\", \"probe.py\"]\n",
    )
    .expect("toml");
    let mut lean = lean_environment(r).expect("lean");
    let out = lean
        .env("BLUFFPROOF_ORACLE_BIN", &oracle)
        .args([
            "verify", "--spec", "Alpha", "--suite", "sample", "--format", "json",
        ])
        .output()
        .expect("verify");
    assert_eq!(out.status.code(), Some(13), "{out:?}");
    let report: Value = serde_json::from_slice(&out.stdout).expect("json");
    assert!(
        report["failureExcerpt"]
            .as_str()
            .unwrap()
            .contains("\"01-alpha\""),
        "{report}"
    );
}

#[test]
fn wave9_module_headers_raw_rhs_and_escaped_theorems_hold() {
    let dir = tempfile::tempdir().expect("raw rhs dir");
    let root = dir.path();
    if lean_environment(root).is_none() {
        return;
    }
    succeeded(&run(
        root,
        &[
            "init",
            "01-example",
            "--bdd",
            "--lang",
            "rust",
            "--no-agents",
        ],
    ));
    fs::write(
        root.join("formal/Specs/Host.  Helper.lean"),
        "import Lean.Data.Json\nnamespace Specs.«Host.  Helper»\ndef evalWireJson (_ : Lean.Json) : Except String Lean.Json :=\n  Except.ok (Lean.Json.str r#\"keep \"two  spaces\"#)\ntheorem «with space» (n : Nat) : n + 0 = n := rfl\ntheorem «with:punct» (n : Nat) : n + 0 = n := rfl\ntheorem «valid» (n : Nat) : n + 0 = n := rfl\nend Specs.«Host.  Helper»\n",
    )
    .expect("Host.  Helper");
    fs::write(
        root.join("formal/Specs/Host.  HelperCheck.lean"),
        "import Specs.«Host.  Helper»\n#print axioms Specs.«Host.  Helper».«with space»\n#print axioms Specs.«Host.  Helper».«with:punct»\n#print axioms Specs.«Host.  Helper».«valid»\n",
    )
    .expect("Host.  HelperCheck");
    let proved = text(root, EXAMPLE_LEAN)
        .replace(
            "  def evaluate (_input : SpecInput) : SpecOutput :=\n    { result := 3 : SpecOutput }",
            "def evaluate (input : SpecInput) : SpecOutput := ⟨input.value⟩",
        )
        .replace(
            "evaluate input = evaluate input := by\n  sorry",
            "(evaluate input).result = input.value := by\n  rfl",
        );
    fs::write(root.join(EXAMPLE_LEAN), proved).expect("prove example");
    let specs_tail = text(root, "formal/Specs.lean").replacen(
        "import Specs.Example\n",
        "import Specs.«Host.  Helper»\nimport Specs.«Host.  HelperCheck»\nimport Specs.Example\n",
        1,
    );
    fs::write(root.join("formal/Specs.lean"), specs_tail).expect("Specs");
    let main_rhs = text(root, "formal/Main.lean")
        .replacen(
            "import Specs.Example\n",
            "import Specs.«Host.  Helper»\nimport Specs.Example\n",
            1,
        )
        .replacen(
            "| other =>",
            "| \"host\" => let «x | y» := inputJson; Specs.«Host.  Helper».evalWireJson «x | y»\n  | \"raw\" => let _ := r#\"keep \"two  spaces\"#; Specs.«Host.  Helper».evalWireJson inputJson\n  | other =>",
            1,
        );
    fs::write(root.join("formal/Main.lean"), main_rhs).expect("Main");
    succeeded(&run(root, &["compile", "--no-agents"]));
    let after_main = text(root, "formal/Main.lean");
    assert!(
        after_main.contains("r#\"keep \"two  spaces\"#"),
        "{after_main}"
    );
    succeeded(&run(root, &["compile", "--check"]));
    let mut lean = lean_environment(root).expect("lean");
    succeeded(
        &lean
            .args(["verify", "--proof-only"])
            .output()
            .expect("verify proof"),
    );
}

#[test]
fn wave9_zero_feature_input_json_and_visibility_hold() {
    let dir = tempfile::tempdir().expect("zero visibility dir");
    let root = dir.path();
    if lean_environment(root).is_none() {
        return;
    }
    succeeded(&run(
        root,
        &[
            "init",
            "01-example",
            "--bdd",
            "--lang",
            "rust",
            "--no-agents",
        ],
    ));
    fs::write(
        root.join("formal/Specs/Through.lean"),
        "module\npublic import Specs.Helper\n",
    )
    .expect("Through");
    fs::write(
        root.join("formal/Specs/Helper.lean"),
        "module\npublic import Lean.Data.Json\nnamespace Specs.Helper\npublic def evalWireJson (j : Lean.Json) : Except String Lean.Json := Except.ok (Lean.toJson j.compress)\nend Specs.Helper\n",
    )
    .expect("Helper");
    fs::write(
        root.join("formal/Specs/PrivMod.lean"),
        "module\npublic import Lean.Data.Json\nnamespace Specs.PrivMod\ndef evalWireJson (_ : Lean.Json) : Except String Lean.Json := Except.ok Lean.Json.null\nend Specs.PrivMod\n",
    )
    .expect("PrivMod");
    for rm in [
        "specs/01-example.feature.md",
        EXAMPLE_LEAN,
        "formal/Specs/ExampleCheck.lean",
        "tests/01_example_oracle.rs",
    ] {
        fs::remove_file(root.join(rm)).expect("rm bdd");
    }
    let compress_main = text(root, "formal/Main.lean")
        .replacen("import Specs.Example\n", "import Specs.Through\n", 1)
        .replacen(
            "  | \"example\" | \"01-example\" => Specs.Example.evalWireJson inputJson\n",
            "  | \"compress\" => Specs.Helper.evalWireJson (Lean.toJson inputJson.compress)\n  | \"quoted\" => Specs.Helper.evalWireJson «inputJson»\n",
            1,
        );
    fs::write(root.join("formal/Main.lean"), compress_main).expect("Main compress");
    fs::write(
        root.join("formal/Specs.lean"),
        "import Specs.OracleWire\nimport Specs.Through\n",
    )
    .expect("Specs");
    succeeded(&run(root, &["compile", "--no-agents"]));
    assert!(text(root, "formal/Main.lean").contains("(inputJson : Json)"));
    succeeded(&run(root, &["compile", "--check"]));

    let only_shadow = text(root, "formal/Main.lean")
        .replacen(
            "  | \"compress\" => Specs.Helper.evalWireJson (Lean.toJson inputJson.compress)\n",
            "  | \"combo\" => let _ := Specs.Helper.evalWireJson Json.null; Specs.Gone.evalWireJson Json.null\n  | \"shadow\" => let inputJson := Json.null; Specs.Helper.evalWireJson inputJson\n",
            1,
        )
        .replacen(
            "  | \"quoted\" => Specs.Helper.evalWireJson «inputJson»\n",
            "",
            1,
        );
    fs::write(root.join("formal/Main.lean"), only_shadow).expect("only shadow");
    succeeded(&run(root, &["compile", "--no-agents"]));
    let after_shadow = text(root, "formal/Main.lean");
    // A custom arm is kept even when its target is gone, so Lake reports it instead of
    // `compile` deleting the user's route.
    assert!(
        after_shadow.contains("Specs.Gone") && after_shadow.contains("(_inputJson : Json)"),
        "{after_shadow}"
    );
    fs::write(
        root.join("formal/Main.lean"),
        "import Lean.Data.Json\nopen Lean (Json)\nnamespace\n  Specs.Local\nprivate def evalWireJson (_ : Json) : Except String Json := Except.ok Json.null\nend Specs.Local\ndef f := Specs.Local.evalWireJson\n",
    )
    .expect("multiline local ns");
    succeeded(&run(root, &["compile", "--check"]));
}

#[test]
fn wave9_module_visibility_and_transitive_missing_hold() {
    let dir = tempfile::tempdir().expect("module vis dir");
    let root = dir.path();
    if lean_environment(root).is_none() {
        return;
    }
    succeeded(&run(root, &["init", "01-example", "--bdd", "--no-agents"]));
    let w = |rel: &str, body: &str| fs::write(root.join(rel), body).expect("write");
    w(
        "formal/Specs/Helper.lean",
        "module\npublic import Lean.Data.Json\nnamespace Specs.Helper\npublic def evalWireJson (j : Lean.Json) : Except String Lean.Json := Except.ok j\nend Specs.Helper\n",
    );
    w(
        "formal/Specs/Through.lean",
        "import Specs.Helper\nimport Specs.Míssing\n",
    );
    w(
        "formal/Specs/PrivMod.lean",
        "module\npublic import Lean.Data.Json\nnamespace Specs.PrivMod\ndef evalWireJson (_ : Lean.Json) : Except String Lean.Json := Except.ok Lean.Json.null\nend Specs.PrivMod\n",
    );
    for rm in [
        "specs/01-example.feature.md",
        EXAMPLE_LEAN,
        "formal/Specs/ExampleCheck.lean",
        "tests/01_example_oracle.rs",
    ] {
        fs::remove_file(root.join(rm)).expect("rm bdd");
    }
    for bad in [
        "import Specs.Through\ndef f := Specs.Helper.evalWireJson\n",
        "import Specs.PrivMod\ndef f := Specs.PrivMod.evalWireJson\n",
        "import Lean.Data.Json\nopen Lean (Json)\ndef f := Specs.Local.«evalWireJson»\n",
    ] {
        w("formal/Main.lean", bad);
        assert_eq!(
            run(root, &["compile", "--check"]).status.code(),
            Some(10),
            "{bad}"
        );
    }
}

#[test]
fn wave9_module_mode_zero_to_active_migration_hold() {
    let dir = tempfile::tempdir().expect("module migration dir");
    let root = dir.path();
    if lean_environment(root).is_none() {
        return;
    }
    succeeded(&run(root, &["init", "01-example", "--bdd", "--no-agents"]));
    let feature_body = text(root, "specs/01-example.feature.md");
    let base_main = text(root, "formal/Main.lean");
    let w = |rel: &str, body: &str| fs::write(root.join(rel), body).expect("write");
    for rm in [
        "specs/01-example.feature.md",
        EXAMPLE_LEAN,
        "formal/Specs/ExampleCheck.lean",
        "tests/01_example_oracle.rs",
    ] {
        fs::remove_file(root.join(rm)).expect("rm bdd");
    }
    w(
        "formal/Specs.lean",
        "module\npublic import Specs.OracleWire /- tail comment -/\n",
    );
    let mod_main = format!(
        "module\n{}",
        base_main
            .replacen(
                "import Lean.Data.Json\n",
                "public import Lean.Data.Json\n",
                1
            )
            .replacen(
                "import Specs.OracleWire\n",
                "public import Specs.OracleWire\npublic import Specs.Old\n",
                1
            )
            .replacen("import Specs.Example\n", "", 1)
            .replacen(
                "| \"example\" | \"01-example\" => Specs.Example.evalWireJson inputJson",
                "| \"01-old\" => Specs.Old.evalWireJson inputJson",
                1
            )
            .replacen("def main : IO Unit", "public def main : IO Unit", 1)
    );
    w("formal/Main.lean", &mod_main);
    succeeded(&run(root, &["compile", "--no-agents"]));
    let zero_main = text(root, "formal/Main.lean");
    assert!(
        !zero_main.contains("Specs.Old") && zero_main.contains("(_inputJson : Json)"),
        "{zero_main}"
    );

    w("specs/01-example.feature.md", &feature_body);
    succeeded(&run(root, &["compile", "--no-agents"]));
    let active_specs = text(root, "formal/Specs.lean");
    let active_main = text(root, "formal/Main.lean");
    assert!(!active_specs.starts_with("module") && active_specs.contains("import Specs.Example\n"));
    assert!(!active_main.contains("module") && !active_main.contains("public def main"));
    let proved = text(root, EXAMPLE_LEAN)
        .replace(
            "  def evaluate (_input : SpecInput) : SpecOutput :=\n    { result := 3 : SpecOutput }",
            "def evaluate (input : SpecInput) : SpecOutput := ⟨input.value⟩",
        )
        .replace(
            "evaluate input = evaluate input := by\n  sorry",
            "(evaluate input).result = input.value := by\n  rfl",
        );
    w(EXAMPLE_LEAN, &proved);
    succeeded(&run(root, &["compile", "--check"]));
    let mut lake = lake_command(&root.join("formal")).expect("lake");
    succeeded(
        &lake
            .args(["build", "--wfail"])
            .output()
            .expect("lake build"),
    );
}

#[test]
fn hook_literal_paths_param_fallback_and_heredoc_isolation_hold() {
    let tmp = tempfile::tempdir().expect("dollar root");
    let root = tmp.path().join("proj$one");
    fs::create_dir_all(root.join("specs")).expect("specs dir");
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN).expect("write feature");
    succeeded(&run(&root, &["compile", "--no-agents"]));

    let claude = |input| json!({"cwd": &root, "tool_input": input});
    for path in [
        "formal/Specs/$(x)/../OracleWire.lean",
        "formal/Specs/`x`/../OracleWire.lean",
        "formal/Specs/$NOPE/../OracleWire.lean",
        "formal/Specs/OracleWire.lean",
    ] {
        let p = claude(json!({"file_path": path, "content": "x"}));
        assert_eq!(
            *decision(&response(&hook(&root, "claude", "PreToolUse", &p))),
            "deny",
            "{path}"
        );
        let ap = claude(
            json!({"command": format!("*** Begin Patch\n*** Delete File: {path}\n*** End Patch")}),
        );
        assert_eq!(
            hook(&root, "codex", "PreToolUse", &ap).status.code(),
            Some(2),
            "{path}"
        );
    }
    let ok_src = claude(json!({"file_path": root.join("src/lib.rs"), "content": "pub fn ok() {}"}));
    assert_eq!(
        response(&hook(&root, "claude", "PreToolUse", &ok_src)),
        json!({})
    );

    for blocked in [
        "cd ${UNSET-formal/Specs} && rm OracleWire.lean",
        "rm ${UNSET:-specs/01-example.feature.md}",
        "rm ${UNSET-${FALLBACK:-formal/Specs/OracleWire.lean}}",
        "echo ${a[1<<2]}; cd formal/Specs && rm OracleWire.lean",
        "a[1<<2]=v; cd formal/Specs && rm OracleWire.lean",
        "foo;# <<EOF\ncd formal/Specs && rm OracleWire.lean",
        "apply_patch <<'P'\n*** Begin Patch\n*** Add File: n.md\n+x\n*** End Patch\nP\nbash <<'S'\ncd formal/Specs\nrm OracleWire.lean\nS",
    ] {
        let payload = claude(json!({"command": blocked}));
        assert_eq!(
            hook(&root, "codex", "PreToolUse", &payload).status.code(),
            Some(2),
            "{blocked}"
        );
    }
    let allowed = "cat <<'S' > notes.md\ncd formal/Specs\nS\nrm notes.md";
    assert_eq!(
        response(&hook(
            &root,
            "codex",
            "PreToolUse",
            &claude(json!({"command": allowed}))
        )),
        json!({})
    );
}

#[cfg(unix)]
#[test]
fn rollback_hardlink_and_readonly_dir_in_place_harness_hold() {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    let dir = tempfile::tempdir().expect("wave10 c dir");
    let root = dir.path();
    succeeded(&run(
        root,
        &[
            "init",
            "01-example",
            "--bdd",
            "--lang",
            "rust",
            "--no-agents",
        ],
    ));
    let old_test = root.join("tests/01_example_oracle.rs");
    let link = root.join("tests/01_example_link.rs");
    fs::hard_link(&old_test, &link).expect("hardlink");
    let ino = fs::metadata(&old_test).expect("meta").len();
    fs::write(
        root.join("specs/02-example.feature.md"),
        text(root, "specs/01-example.feature.md").replace("@slug(01-example)", "@slug(02-example)"),
    )
    .expect("02");
    fs::remove_file(root.join("specs/01-example.feature.md")).expect("rm 01");
    fs::write(root.join("CLAUDE.md"), "# Locked\n").expect("claude");
    fs::set_permissions(root.join("CLAUDE.md"), fs::Permissions::from_mode(0o444)).expect("ro");
    if fs::OpenOptions::new()
        .write(true)
        .open(root.join("CLAUDE.md"))
        .is_err()
    {
        assert_eq!(
            run(
                root,
                &[
                    "init",
                    "--from",
                    "specs/02-example.feature.md",
                    "--lang",
                    "rust"
                ]
            )
            .status
            .code(),
            Some(1)
        );
        assert_eq!(
            fs::metadata(&old_test).expect("m1").ino(),
            fs::metadata(&link).expect("m2").ino()
        );
        assert_eq!(fs::metadata(&old_test).expect("len").len(), ino);
    }
    fs::set_permissions(root.join("CLAUDE.md"), fs::Permissions::from_mode(0o644)).expect("rw");
    fs::remove_file(&link).expect("rm link");
    fs::write(
        root.join("specs/01-example.feature.md"),
        text(root, "specs/02-example.feature.md").replace("@slug(02-example)", "@slug(01-example)"),
    )
    .expect("restore 01");
    fs::remove_file(root.join("specs/02-example.feature.md")).expect("rm 02");
    succeeded(&run(root, &["compile", "--no-agents"]));

    fs::write(
        root.join("specs/01-example.feature.md"),
        text(root, "specs/01-example.feature.md").replace('3', "8"),
    )
    .expect("edit 8");
    fs::set_permissions(root.join("tests"), fs::Permissions::from_mode(0o555))
        .expect("ro tests dir");
    let res = run(root, &["compile", "--no-agents"]);
    fs::set_permissions(root.join("tests"), fs::Permissions::from_mode(0o755))
        .expect("rw tests dir");
    succeeded(&res);
    assert!(text(root, "tests/01_example_oracle.rs").contains('8'));
}

#[test]
fn dispatch_custom_routes_raw_binder_and_module_migration_errors_hold() {
    let dir = tempfile::tempdir().expect("wave10 d dir");
    let root = dir.path();
    if lean_environment(root).is_none() {
        return;
    }
    succeeded(&run(root, &["init", "01-example", "--bdd", "--no-agents"]));
    let orig_main = text(root, "formal/Main.lean");
    let w = |rel: &str, body: &str| fs::write(root.join(rel), body).expect("write");
    w(
        "formal/Specs/Host.lean",
        "module\npublic import Lean.Data.Json\nnamespace Specs.Host\ndef evalWireJson (j : Lean.Json) : Except String Lean.Json := Except.ok j\npublic theorem ok (n : Nat) : n + 0 = n := rfl\nend Specs.Host\n",
    );
    w(
        "formal/Specs/HostCheck.lean",
        "module\nimport all Specs.Host\n#print axioms Specs.Host.ok\n",
    );
    let mod_err_main = orig_main
        .replacen(
            "import Lean.Data.Json\n",
            "module\npublic import Lean.Data.Json\n",
            1,
        )
        .replacen("import Specs.Example\n", "import all Specs.Host\n", 1)
        .replacen(
            "| \"example\" | \"01-example\" => Specs.Example.evalWireJson inputJson",
            "| \"host\" => Specs.Host.evalWireJson inputJson",
            1,
        )
        .replacen("def main : IO Unit", "public def main : IO Unit", 1);
    w("formal/Main.lean", &mod_err_main);
    let err_out = run(root, &["compile", "--no-agents"]);
    assert_eq!(err_out.status.code(), Some(10));
    assert!(
        error(&err_out).contains("cannot convert")
            && error(&err_out).contains("Specs.Host.evalWireJson"),
        "{}",
        error(&err_out)
    );

    w(
        "formal/Specs/Host.lean",
        "import Lean.Data.Json\nnamespace Specs.Host\ndef evalWireJson (j : Lean.Json) : Except String Lean.Json := Except.ok j\ntheorem ok (n : Nat) : n + 0 = n := rfl\nend Specs.Host\n",
    );
    w(
        "formal/Specs/HostCheck.lean",
        "import Specs.Host\n#print axioms Specs.Host.ok\n",
    );
    let custom_main = orig_main
        .replacen("import Specs.Example\n", "import Specs.Example\nimport Specs.Host\n", 1)
        .replacen("| \"example\" | \"01-example\" => Specs.Example.evalWireJson inputJson", "| \"example\" | \"01-example\" => Specs.Example.evalWireJson inputJson\n  | \"host\" => do\n    let _ ← Specs.Example.evalWireJson inputJson\n    Specs.Host.evalWireJson (.str r#\"(_inputJson : Json)\"#)", 1);
    w("formal/Main.lean", &custom_main);
    succeeded(&run(root, &["compile", "--no-agents"]));
    succeeded(&run(root, &["compile", "--check"]));
    assert!(
        text(root, "formal/Main.lean")
            .contains("Specs.Host.evalWireJson (.str r#\"(_inputJson : Json)\"#)")
    );
}

fn hook_edge_case_project() -> TempDir {
    let dir = tempfile::tempdir().expect("hook edge cases dir");
    let root = dir.path();
    fs::create_dir(root.join("specs")).expect("create specs");
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN).expect("write feature");
    fs::create_dir(root.join("src")).expect("create src");
    fs::write(root.join("src/lib.rs"), "pub fn ok() {}\n").expect("write src");
    succeeded(&run(root, &["compile", "--no-agents"]));
    dir
}

fn bash_payload(root: &Path, cmd: &str) -> Value {
    json!({"cwd": root, "tool_name": "Bash", "tool_input": {"command": cmd}})
}

#[test]
fn hook_utf8_braces_nested_heredoc_and_unset_expansion_hold() {
    let dir = hook_edge_case_project();
    let root = dir.path();
    let claude = |cmd: &str| bash_payload(root, cmd);
    for (want, cmds) in [
        (
            "ask",
            [
                "rm ${X:-é}/../specs/01-example.feature.md",
                "rm ${L-журнал}/../specs/01-example.feature.md",
                "rm specs/$NOPE",
                "rm \"specs/$NOPE\"",
                "rm ${NOPE:-specs/01-example.feature.md}",
                "echo $(date)#t <<'E'\napply_patch <<'P'\n*** Begin Patch\nE\nrm specs/01-example.feature.md\nP",
            ]
            .as_slice(),
        ),
        (
            "deny",
            [
                "bash <<'OUTER'\ncd formal/Specs\napply_patch <<'EOF'\n*** Begin Patch\n*** Delete File: OracleWire.lean\n*** End Patch\nEOF\nOUTER",
                "apply_patch <<EOF\n*** Begin Patch\n$(\nrm formal/Specs/OracleWire.lean\n)\n*** End Patch\nEOF",
                "/tmp/x/apply_patch <<'EOF'\n*** Begin Patch\n*** Delete File: formal/Specs/OracleWire.lean\n*** End Patch\nEOF",
                ". /dev/stdin <<'EOF'\ncd formal/Specs\nEOF\nrm OracleWire.lean",
                "cat x[ <<'E'\nhi\nE\nrm formal/Specs/OracleWire.lean",
                "echo `rm formal/Specs/OracleWire.lean`",
                "echo \"$(cd formal/Specs && rm OracleWire.lean)\"",
                "diff <(rm formal/Specs/OracleWire.lean) x",
                "echo ${X:-$(rm formal/Specs/OracleWire.lean)}",
            ]
            .as_slice(),
        ),
    ] {
        for cmd in cmds {
            assert_eq!(
                *decision(&response(&hook(root, "claude", "PreToolUse", &claude(cmd)))),
                want,
                "expected {want} for: {cmd}"
            );
        }
    }
}

#[test]
fn hook_decides_substitutions_past_the_nesting_limit() {
    let dir = hook_edge_case_project();
    let root = dir.path();
    let claude = |cmd: &str| bash_payload(root, cmd);
    // Past the nesting limit subshell scope is lost, so a path after a `cd` there is a question.
    for (want, deep) in [
        (
            "deny",
            format!(
                "echo {}rm formal/Specs/OracleWire.lean{}",
                "$(".repeat(12),
                ")".repeat(12)
            ),
        ),
        (
            "ask",
            format!(
                "echo {}cd formal/Specs && rm OracleWire.lean{}",
                "$(".repeat(12),
                ")".repeat(12)
            ),
        ),
    ] {
        assert_eq!(
            *decision(&response(&hook(
                root,
                "claude",
                "PreToolUse",
                &claude(&deep)
            ))),
            want,
            "expected {want} for: {deep}"
        );
    }
}

#[test]
fn hook_allows_literal_quoted_and_arithmetic_commands() {
    let dir = hook_edge_case_project();
    let root = dir.path();
    let claude = |cmd: &str| bash_payload(root, cmd);
    for allowed in [
        "echo ${X:-é}",
        "touch 'src/$NOPE'",
        "touch src/\\$NOPE",
        "cat x[ <<'E'\ncd formal/Specs\nE\nrm OracleWire.lean",
        "echo $(date)#t <<'E'\ncd formal/Specs\nE\nrm OracleWire.lean",
        "echo '$(rm formal/Specs/OracleWire.lean)'",
        "echo $((1+2)) > /dev/null",
        "echo $(cd formal/Specs) && rm OracleWire.lean",
    ] {
        assert_eq!(
            response(&hook(root, "claude", "PreToolUse", &claude(allowed))),
            json!({}),
            "expected allow for: {allowed}"
        );
    }
    let lit = json!({
        "cwd": root,
        "tool_name": "Write",
        "tool_input": {"file_path": "$PWD/specs/01-example.feature.md", "content": "x"}
    });
    assert_eq!(
        response(&hook(root, "claude", "PreToolUse", &lit)),
        json!({})
    );
}

#[cfg(unix)]
#[test]
fn hook_symlink_orphan_delete_and_large_heredoc_perf_hold() {
    let dir = tempfile::tempdir().expect("symlink perf dir");
    let root = dir.path();
    fs::create_dir(root.join("specs")).expect("create specs");
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN).expect("write feature");
    succeeded(&run(root, &["compile", "--no-agents"]));

    fs::rename(
        root.join("formal/Specs/Example.lean"),
        root.join("formal/Specs/Real.lean"),
    )
    .expect("move generated Example.lean to Real.lean");
    std::os::unix::fs::symlink("Real.lean", root.join("formal/Specs/Example.lean"))
        .expect("symlink Example.lean");

    let rm_symlink = json!({"cwd": root, "tool_name": "Bash", "tool_input": {"command": "rm formal/Specs/Example.lean"}});
    let patch_symlink = json!({"cwd": root, "tool_name": "apply_patch", "tool_input": {"command": "*** Begin Patch\n*** Delete File: formal/Specs/Example.lean\n*** End Patch"}});
    assert_eq!(
        hook(root, "codex", "PreToolUse", &rm_symlink).status.code(),
        Some(2)
    );
    assert_eq!(
        hook(root, "codex", "PreToolUse", &patch_symlink)
            .status
            .code(),
        Some(2)
    );

    fs::remove_file(root.join("specs/01-example.feature.md")).expect("remove feature");
    assert_eq!(
        hook(root, "codex", "PreToolUse", &rm_symlink).status.code(),
        Some(2)
    );
    assert_eq!(
        hook(root, "codex", "PreToolUse", &patch_symlink)
            .status
            .code(),
        Some(2)
    );

    // Compares the processor time of two sizes, since on a busy machine the wall clock also counts
    // the wait for a turn. Eight times the input takes about 8 times as long when the scan is
    // linear and 64 times when quadratic.
    let scan = |count: usize| {
        let command = "cat <<'E'\nx\nE\n".repeat(count);
        let payload = json!({"cwd": root, "tool_name": "Bash", "tool_input": {"command": command}});
        let mut command = Command::new("bash");
        command
            .args(["-c", "TIMEFORMAT=%3U; time \"$0\" \"$@\""])
            .arg(env!("CARGO_BIN_EXE_bluffproof"))
            .current_dir(root)
            .env("LC_ALL", "C")
            .env_remove("BLUFFPROOF_ALLOW_SPEC_EDIT");
        let res = run_hook(&mut command, "claude", "PreToolUse", &payload);
        assert_eq!(response(&res), json!({}));
        let seconds = String::from_utf8_lossy(&res.stderr).trim().parse::<f64>();
        seconds.expect("the processor time in seconds")
    };
    let fastest = |count| (0..3).map(|_| scan(count)).fold(f64::MAX, f64::min);
    let (small, large) = (fastest(2_000), fastest(16_000));
    assert!(
        large < small * 24.0,
        "16k heredocs took {large} s against {small} s for 2k, so the scan is not linear"
    );
}

#[test]
fn hook_directory_operands_expansion_edges_and_redirect_forms_are_checked() {
    let dir = tempfile::tempdir().expect("hook regression dir");
    let root = dir.path();
    fs::create_dir(root.join("specs")).expect("create specs");
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN).expect("write feature");
    succeeded(&run(root, &["compile", "--no-agents"]));
    succeeded(&run(root, &["agents"]));

    let claude =
        |cmd: &str| json!({"cwd": root, "tool_name": "Bash", "tool_input": {"command": cmd}});
    let wire = "formal/Specs/OracleWire.lean";
    let deny = [
        format!(": > \"${{X:-{{}}\" ; echo x > {wire}"),
        "rm -rf formal/Specs".into(),
        "rm -rf formal".into(),
        "rm -rf .agents".into(),
        "git checkout -- formal/Specs".into(),
        "cp /tmp/OracleWire.lean formal/Specs/".into(),
        "mv formal/Specs /tmp/x".into(),
        format!("cat $((1))#t <<E\n'\nE\necho x > {wire} #'"),
        format!("cat <(date)#t <<E\n'\nE\necho x > {wire} #'"),
        format!(
            "bash <<'A'\nbash <<'B'\nbash <<'C'\nbash <<'D'\nbash <<'E'\necho x > {wire}\nE\nD\nC\nB\nA"
        ),
        "builtin . /dev/stdin <<'EOF'\ncd formal/Specs\nEOF\necho x > OracleWire.lean".into(),
        format!(
            "hash -p /bin/bash apply_patch\napply_patch <<'EOF'\n*** Begin Patch\nEOF\necho x > {wire}"
        ),
        format!("echo x >| {wire}"),
        format!("echo x >& {wire}"),
        format!("sudo -u u rm {wire}"),
        "cd -- formal/Specs && rm OracleWire.lean".into(),
        "rm formal/Specs/OracleWir?.lean".into(),
    ];
    for cmd in &deny {
        assert_eq!(
            *decision(&response(&hook(root, "claude", "PreToolUse", &claude(cmd)))),
            "deny",
            "expected deny for: {cmd}"
        );
    }
    for cmd in ["rm -rf specs", "mv specs specs2"] {
        assert_eq!(
            *decision(&response(&hook(root, "claude", "PreToolUse", &claude(cmd)))),
            "ask",
            "expected ask for: {cmd}"
        );
    }
    let unterminated = hook(root, "claude", "PreToolUse", &claude("rm ${X"));
    assert!(unterminated.status.success(), "{unterminated:?}");

    assert_hook_is_linear(root, 80_000, |n| "a[".repeat(n));
}

/// Checks that the hook allows `command(size)` and that its time grows no faster than the size.
/// It compares two sizes, because a busy machine exceeds any fixed limit: four times the input
/// takes about 4 times as long when the scan is linear and 16 times when it is quadratic.
fn assert_hook_is_linear(root: &Path, size: usize, command: impl Fn(usize) -> String) {
    let fastest = |size: usize| {
        let payload = json!({
            "cwd": root, "tool_name": "Bash", "tool_input": {"command": command(size)}
        });
        (0..3)
            .map(|_| {
                let started = std::time::Instant::now();
                let output = hook(root, "claude", "PreToolUse", &payload);
                let elapsed = started.elapsed().as_secs_f64();
                assert_eq!(response(&output), json!({}));
                elapsed
            })
            .fold(f64::INFINITY, f64::min)
    };
    let small = fastest(size / 4).max(0.05);
    let large = fastest(size);
    assert!(
        large / small < 10.0,
        "the hook grew faster than linear: {small:.2}s for {}, {large:.2}s for {size}",
        size / 4
    );
}

fn hook_policy_fixture() -> TempDir {
    let dir = tempfile::tempdir().expect("hook policy dir");
    let root = dir.path();
    fs::create_dir(root.join("specs")).expect("create specs");
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN).expect("write feature");
    fs::write(root.join("notes.txt"), "n\n").expect("write notes");
    succeeded(&run(root, &["compile", "--no-agents"]));
    succeeded(&run(root, &["agents"]));
    dir
}

#[test]
fn removing_a_saved_failing_input_asks_first() {
    let project = hook_policy_fixture();
    let root = project.path();
    fs::create_dir(root.join("specs/corpus")).expect("create corpus");
    fs::write(
        root.join("specs/corpus/01-example.jsonl"),
        "{\"value\":1}\n",
    )
    .expect("write corpus");
    expect_decisions(
        root,
        &[
            ("ask", "rm specs/corpus/01-example.jsonl"),
            ("ask", "echo > specs/corpus/01-example.jsonl"),
            ("ask", "rm -r specs/corpus"),
            ("ask", "rm specs/corpus/*"),
            ("allow", "cat specs/corpus/01-example.jsonl"),
        ],
    );
}

/// Checks the Claude `PreToolUse` decision for each `(want, command)`. `{W}` stands for the
/// shared `OracleWire` module, and `allow` means an empty response.
fn expect_decisions(root: &Path, cases: &[(&str, &str)]) {
    let mut wrong = Vec::new();
    for (want, template) in cases {
        let cmd = template.replace("{W}", "formal/Specs/OracleWire.lean");
        let payload = json!({"cwd": root, "tool_name": "Bash", "tool_input": {"command": cmd}});
        let result = response(&hook(root, "claude", "PreToolUse", &payload));
        let got = if result == json!({}) {
            "allow"
        } else {
            decision(&result).as_str().unwrap_or("")
        };
        if got != *want {
            wrong.push(format!("want {want}, got {got}: {cmd}"));
        }
    }
    assert!(wrong.is_empty(), "wrong decisions:\n{}", wrong.join("\n"));
}

#[test]
fn hook_follows_directory_changes_and_asks_once_it_loses_track() {
    let project = hook_policy_fixture();
    expect_decisions(
        project.path(),
        &[
            ("deny", "cd /tmp & rm {W}"),
            ("deny", "cd /tmp | true; rm {W}"),
            ("deny", "cd formal && cd Specs && rm OracleWire.lean"),
            ("deny", "cd -P formal/Specs; rm OracleWire.lean"),
            ("deny", "{ cd formal/Specs; }; rm OracleWire.lean"),
            ("deny", "function f { rm {W}; }; f"),
            ("deny", "git -C formal rm Specs/OracleWire.lean"),
            ("deny", "git -C formal checkout Specs/OracleWire.lean"),
            ("ask", "pushd /tmp >/dev/null; popd >/dev/null; rm {W}"),
            ("ask", "cd /tmp; cd -; rm {W}"),
            ("ask", "cd ~- ; rm {W}"),
            ("ask", "cd /tmp; cd \"$OLDPWD\"; rm {W}"),
            ("ask", "cd /nonexistent-dir 2>/dev/null; rm {W}"),
            ("ask", "false && cd /tmp; rm {W}"),
            ("ask", "true || cd /tmp; echo x > {W}"),
            ("ask", "if false; then cd /tmp; fi; rm {W}"),
            ("ask", "if [ -d build ]; then cd build; fi; echo x > {W}"),
            ("ask", "f() { cd /tmp; }; rm {W}"),
            ("ask", "D=formal/Specs; cd $D; rm OracleWire.lean"),
            ("ask", "cd formal/Sp*s && rm OracleWire.lean"),
            ("ask", "CDPATH=formal cd Specs && rm OracleWire.lean"),
            ("ask", "cd /tmp; cd -; rm -rf *"),
            ("allow", "cd /tmp; cd -; touch notes.txt"),
            ("allow", "cd \"$tmp\" && rm -rf build"),
            ("allow", "{ cd /tmp; }; rm {W}"),
        ],
    );
}

#[test]
fn hook_asks_for_commands_it_cannot_model() {
    let project = hook_policy_fixture();
    expect_decisions(
        project.path(),
        &[
            ("ask", "eval \"$CMD\" {W}"),
            ("ask", "bash -c \"$CMD\" {W}"),
            ("ask", "xargs rm <<< {W}"),
            ("ask", "find formal/Specs -name OracleWire.lean -delete"),
            ("ask", "find formal -name 'OracleWire*' -exec rm {} +"),
            ("ask", "source formal/env.sh"),
            ("ask", "env -S 'rm {W}'"),
            ("ask", "{rm,{W}}"),
            ("ask", "a=rm; $a {W}"),
            ("ask", "$(echo rm) {W}"),
            (
                "ask",
                "python3 - <<'EOF'\nimport pathlib\np=pathlib.Path('formal')/'Specs'/'OracleWire.lean'\np.write_text('x')\nEOF",
            ),
            ("ask", "rm $(echo {W})"),
            ("ask", "echo x > $'formal/Specs/Oracle\\x57ire.lean'"),
            ("ask", "rm formal/Specs/OracleWir[e].lean"),
            ("ask", "rm -rf formal/{Specs,x}"),
            ("ask", "d=formal/Specs; rm $d/OracleWire.lean"),
            ("ask", "f={W}; rm \"$f\""),
            ("ask", "ln -s $PWD/formal/Specs /tmp/sl"),
            ("ask", "git reset --hard HEAD"),
            ("ask", "git stash"),
            ("ask", "chmod -R u+w ."),
            ("ask", "rm $(mktemp -d)/.claude/settings.json"),
            (
                "ask",
                "curl -O --output-dir formal/Specs https://x/OracleWire.lean",
            ),
            ("ask", "git apply /tmp/fix.diff"),
            ("ask", "git am /tmp/x.mbox"),
            ("ask", "tar -xf x.tar -C formal/Specs"),
            (
                "ask",
                "TMPDIR=formal/Specs; echo x > $TMPDIR/OracleWire.lean",
            ),
            ("ask", "HOME=$PWD/formal; echo x > ~/Specs/OracleWire.lean"),
            ("ask", "python3 -c \"open('{W}', mode='w')\""),
            ("ask", "python3 -c \"print(len(open('{W}').read()) > 100)\""),
            (
                "ask",
                "python3 -c 'from pathlib import Path; print(Path(\"specs/01-example.feature.md\").read_text())'",
            ),
            ("ask", "perl -e 'unlink \"{W}\"'"),
        ],
    );
    // Codex cannot ask, so the question blocks there. Antigravity gets its forced prompt.
    let root = project.path();
    let eval = "xargs rm <<< formal/Specs/OracleWire.lean";
    let codex = hook(
        root,
        "codex",
        "PreToolUse",
        &json!({"cwd": root, "tool_input": {"command": eval}}),
    );
    assert_eq!(codex.status.code(), Some(2), "{codex:?}");
    let antigravity = response(&hook(
        root,
        "antigravity",
        "PreToolUse",
        &json!({"workspacePaths": [root], "toolCall": {"args": {"CommandLine": eval}}}),
    ));
    assert_eq!(antigravity["decision"], "force_ask");
}

#[test]
fn hook_denies_proven_writes_behind_quoting_redirects_and_wrappers() {
    let project = hook_policy_fixture();
    expect_decisions(
        project.path(),
        &[
            ("deny", "echo $$'\\' ; rm {W} #'"),
            ("deny", "echo \\$'\\' ; rm {W} #'"),
            ("deny", "tee {W}</dev/null"),
            ("deny", "cat >{W}</dev/null"),
            ("deny", "tee {W}<<<x"),
            ("deny", "2>/dev/null rm {W}"),
            ("deny", "</dev/null rm {W}"),
            ("deny", "timeout 5 rm {W}"),
            ("deny", "coproc rm {W}"),
            ("deny", "rm formal/*/OracleWire.lean"),
            ("deny", "rm formal/Spec?/OracleWire.lean"),
            ("deny", "echo x > $\"{W}\""),
            ("deny", "a=(#it's\n); rm {W} #'"),
            ("deny", "sed -Ei '' 's/a/b/' {W}"),
            ("deny", "sed -e 's/a/b/' -i {W}"),
            ("deny", "perl -0pi -e 's/a/b/' {W}"),
            ("deny", "python3 -c \"import os; os.truncate('{W}',0)\""),
            ("deny", "ruby -e \"File.write('{W}','x')\""),
            ("deny", "dd if=/dev/null of={W}"),
            ("deny", "curl -o {W} file:///dev/null"),
            ("deny", "ex -sc '%d|x' {W}"),
            ("deny", "echo x > ~+/{W}"),
            ("deny", "cat <<EOF\n$(rm {W})\nEOF"),
            ("deny", "cp /tmp/OracleWire.lean formal/Specs/"),
            ("deny", "sed -i -n -e '/x/p' -E {W}"),
            ("deny", "perl -pi -e 's/a/b/' -l {W}"),
            ("deny", "install -S /tmp/x {W}"),
            ("deny", "curl -sSo {W} https://x"),
            ("deny", "curl -o{W} https://x"),
            ("deny", "wget -qO {W} https://x"),
            ("deny", "/usr/bin/env rm -f {W}"),
            ("deny", "/usr/bin/sudo rm {W}"),
            ("deny", "/usr/bin/time rm {W}"),
            (
                "deny",
                "git commit -m \"$(cat <<'EOF'\nx\nEOF\n)\" && rm {W}",
            ),
        ],
    );
}

#[test]
fn hook_allows_unknown_targets_that_cannot_reach_protected_files() {
    let project = hook_policy_fixture();
    expect_decisions(
        project.path(),
        &[
            ("allow", "f=/tmp/x.log; echo hi > \"$f\""),
            ("allow", "echo hi > \"$(mktemp)\""),
            ("allow", "out=$(mktemp); cargo test > \"$out\" 2>&1"),
            ("allow", "tmp=$(mktemp -d); rm -rf \"$tmp\""),
            ("allow", "mv \"$src\" \"$dst\""),
            ("allow", "for f in *.txt; do mv \"$f\" \"$f.bak\"; done"),
            ("allow", "[[ $a > $b ]] && echo y"),
            ("allow", "rm -f \"$@\""),
            ("allow", "cp /tmp/x ."),
            ("allow", "cp /tmp/x formal/Specs/"),
            ("allow", "touch ."),
            ("allow", "git restore --staged ."),
            ("allow", "mv notes.txt .."),
            ("allow", "cp notes.txt ~/"),
            ("allow", "cat <<'EOF' > notes.md\nrm {W}\nEOF"),
            (
                "allow",
                "git commit -m \"$(cat <<'EOF'\nfix: stop rm {W}\nEOF\n)\"",
            ),
            ("allow", "git stash list"),
            ("allow", "cat {W}"),
            ("allow", "cd formal && lake build 2>&1 | tail -5"),
            (
                "allow",
                "git commit -m \"$(cat <<'EOF'\nfix: map feature -> formal/Specs/Example.lean\nrm x\nEOF\n)\"",
            ),
            (
                "allow",
                "gh pr create --title t --body \"$(cat <<'EOF'\na > b\nrm -rf formal\nEOF\n)\"",
            ),
            ("allow", "x=$(cat <<'EOF'\nrm -rf formal\nEOF\n)"),
            ("allow", "grep -n x {W}"),
            ("allow", "python3 -c 'print(1 > 0)'"),
            ("allow", "F=specs/01-example.feature.md; cat \"$F\""),
            (
                "allow",
                "for f in formal/Specs/*.lean; do wc -l \"$f\"; done",
            ),
            ("allow", "for d in formal specs; do ls \"$d\"; done"),
            ("allow", "[[ -f {W} ]] && echo y"),
            ("allow", "mkdir -p formal/Specs"),
            ("allow", "export D=formal"),
        ],
    );
}

#[test]
fn hook_checks_recursive_copies_and_walks_only_what_can_reach_the_project() {
    let project = hook_policy_fixture();
    let root = project.path();
    let outside = tempfile::tempdir().expect("outside dir");
    let source = outside.path().join("src");
    fs::create_dir_all(source.join("Specs")).expect("create source tree");
    fs::write(source.join("Specs/OracleWire.lean"), "forged\n").expect("write forged wire");
    fs::create_dir_all(source.join("notes")).expect("create notes");
    // The same tree twice, 100 times as large the second time.
    let few = outside.path().join("few");
    let big = outside.path().join("big");
    let modules = |name: &str| root.join(name).join("node_modules");
    for (dir, count) in [
        (few.clone(), 200),
        (modules("few"), 200),
        (big.clone(), 20_001),
        (modules("big"), 20_001),
    ] {
        fs::create_dir_all(&dir).expect("create dir");
        for file in 0..count {
            fs::write(dir.join(format!("f{file}")), "").expect("write entry");
        }
    }
    let source = source.display();
    expect_decisions(
        root,
        &[
            ("deny", &format!("cp -r {source}/Specs formal/")),
            ("deny", &format!("cp -R {source}/Specs formal")),
            ("deny", &format!("cp -a {source}/Specs/. formal/Specs/")),
            ("deny", &format!("cp --recursive {source}/Specs/ formal/")),
            ("ask", "cp -R \"$SRC\" formal/"),
            ("allow", &format!("cp -r {source}/notes formal/")),
            (
                "allow",
                &format!("cp -r {source}/Specs /tmp/bluffproof-elsewhere"),
            ),
        ],
    );
    let fastest = |want: &str, cmd: &str| {
        (0..5)
            .map(|_| {
                let started = std::time::Instant::now();
                expect_decisions(root, &[(want, cmd)]);
                started.elapsed().as_secs_f64()
            })
            .fold(f64::INFINITY, f64::min)
    };
    let outside_dir = outside.path().display();
    for (want, cmd) in [
        ("allow", "rm -rf {tree}/node_modules".to_owned()),
        ("allow", "rm -rf {tree}/node_modules/*".to_owned()),
        ("allow", format!("rm -rf {outside_dir}/{{tree}}")),
        ("allow", format!("rm -rf {outside_dir}/{{tree}}/*")),
        ("deny", "rm -rf {tree}/node_modules formal".to_owned()),
    ] {
        let [small, large] = ["few", "big"].map(|tree| fastest(want, &cmd.replace("{tree}", tree)));
        // A hook that looks at each file takes up to 100 times as long.
        assert!(
            large / small.max(0.02) < 10.0,
            "the time for {cmd} grew with the tree: {small:.3}s and {large:.3}s"
        );
    }
}

#[test]
fn hook_reads_long_heredoc_lines_and_unknown_targets_in_linear_time() {
    let project = hook_policy_fixture();
    let root = project.path();
    for dir in 0..50 {
        let bulk = root.join(format!("bulk/d{dir}"));
        fs::create_dir_all(&bulk).expect("create bulk dir");
        for file in 0..100 {
            fs::write(bulk.join(format!("f{file}.txt")), "").expect("write bulk file");
        }
    }
    assert_hook_is_linear(root, 32_000, |n| {
        format!("cat {}\n{}", "<<a ".repeat(n), "x > y\na\n".repeat(n))
    });
    assert_hook_is_linear(root, 400, |n| "rm \"$a\"; ".repeat(n));
}

#[test]
fn hook_analyses_inline_shell_strings() {
    let project = hook_policy_fixture();
    let nested_eval = format!("{}rm {{W}}", "eval ".repeat(12));
    expect_decisions(
        project.path(),
        &[
            ("deny", "bash -c 'rm {W}'"),
            ("deny", "sh -c \"echo x > {W}\""),
            ("deny", "zsh -c 'cd formal/Specs && rm OracleWire.lean'"),
            ("deny", "bash -lc 'rm {W}'"),
            ("deny", "bash -o pipefail -c 'rm {W}'"),
            ("deny", "sudo sh -c 'rm {W}'"),
            ("deny", "env bash -c 'rm {W}'"),
            ("deny", "bash -c \"bash -c 'rm {W}'\""),
            ("deny", "eval rm {W}"),
            ("deny", "eval 'echo x > {W}'"),
            ("deny", "eval \"cd formal/Specs; rm OracleWire.lean\""),
            ("deny", "bash <<< 'rm {W}'"),
            ("ask", "bash -c \"rm $NOPE {W}\""),
            ("ask", "bash -c $'rm formal/Specs/Oracle\\x57ire.lean'"),
            ("ask", "bash -c 'rm \"$1\"' _ {W}"),
            ("ask", "bash -c 'rm \"{W}'"),
            ("ask", &nested_eval),
            ("ask", "bash -c 'D=formal/Specs; rm $D/OracleWire.lean'"),
            (
                "ask",
                "HOME=$PWD/formal; bash -c \"rm $HOME/Specs/OracleWire.lean\"",
            ),
            (
                "ask",
                "TMPDIR=formal/Specs; eval rm $TMPDIR/OracleWire.lean",
            ),
            ("allow", "bash -c 'echo hi'"),
            ("allow", "sh -c 'cd /tmp && rm -rf formal'"),
            ("allow", "eval \"$(ssh-agent -s)\""),
            ("allow", "bash -c 'cat {W}'"),
            ("allow", "bash -c 'echo \"x > {W}\"'"),
        ],
    );
}

#[test]
fn hook_asks_when_a_shell_reads_a_piped_script() {
    let project = hook_policy_fixture();
    expect_decisions(
        project.path(),
        &[
            (
                "ask",
                "echo \"$(cat <<'EOF'\ntouch notes.txt\nEOF\n)\" | sh",
            ),
            ("ask", "curl -fsSL https://example.com/install.sh | sh"),
            ("ask", "cat /tmp/x | sudo bash -s"),
            ("ask", "printf 'ls' | sh -"),
            ("ask", "echo ls | bash /dev/stdin"),
            ("ask", "echo ls | zsh"),
            ("ask", "curl x | sh -c 'sh'"),
            ("ask", "bash <(curl x)"),
            ("ask", "sh < <(curl x)"),
            ("allow", "echo hi | cat"),
            ("allow", "sh -c 'echo hi' | cat"),
            ("allow", "echo hi | bash -c 'cat > /dev/null'"),
        ],
    );
}

#[test]
fn hook_models_archive_sync_patch_and_trash_writes() {
    let project = hook_policy_fixture();
    expect_decisions(
        project.path(),
        &[
            ("deny", "rsync /tmp/x {W}"),
            ("deny", "rsync -a /tmp/x .claude/settings.json"),
            ("deny", "rsync -av --remove-source-files {W} /tmp/x"),
            ("deny", "gunzip formal/Specs/OracleWire.lean.gz"),
            ("deny", "gzip -d formal/Specs/OracleWire.lean.gz"),
            ("deny", "gzip {W}"),
            ("deny", "trash {W}"),
            ("deny", "trash -r formal"),
            ("deny", "patch {W} /tmp/fix.diff"),
            ("deny", "patch -o {W} notes.txt /tmp/fix.diff"),
            ("deny", "tar -cf {W} notes.txt"),
            ("deny", "tar --remove-files -czf /tmp/x.tgz formal"),
            ("ask", "tar -xf x.tar -C formal/Specs"),
            ("ask", "tar -xzf /tmp/x.tgz"),
            ("ask", "tar xf /tmp/x.tar"),
            ("ask", "tar --extract --file=/tmp/x.tar"),
            ("ask", "patch -p1 < /tmp/fix.diff"),
            ("ask", "patch -p1 -i /tmp/fix.diff"),
            ("ask", "rsync -a host:dir/ ./"),
            ("ask", "rsync -a \"$SRC\" ."),
            ("ask", "gunzip -r formal"),
            ("ask", "gunzip -N x.gz"),
            ("allow", "tar -tf /tmp/x.tar"),
            ("allow", "tar -xf /tmp/x.tar -C /tmp/out"),
            ("allow", "cd /usr && tar -xf x.tar"),
            ("allow", "gzip -c notes.txt > /tmp/n.gz"),
            ("allow", "gzip -k notes.txt"),
            ("allow", "gunzip /tmp/x.gz"),
            ("allow", "patch -d /tmp/x -p1 < /tmp/fix.diff"),
            ("allow", "trash notes.txt"),
            ("allow", "rsync -a host:dir/ /tmp/x"),
            ("allow", "rsync -a notes.txt host:/tmp/"),
        ],
    );
}

#[test]
fn hook_matches_protected_paths_case_insensitively() {
    let project = hook_policy_fixture();
    let root = project.path();
    expect_decisions(
        root,
        &[
            ("deny", "printf x > .claude/Settings.local.json"),
            ("deny", "printf x > .CLAUDE/settings.json"),
            ("deny", "rm .Agents/Hooks/Bluffproof-Hook.sh"),
            ("deny", "echo x > FORMAL/Specs/oraclewire.lean"),
            ("allow", "printf x > .claude/notes.json"),
        ],
    );
    let write = json!({
        "cwd": root,
        "tool_name": "Write",
        "tool_input": {"file_path": ".claude/Settings.local.json", "content": "{}"}
    });
    assert_eq!(
        *decision(&response(&hook(root, "claude", "PreToolUse", &write))),
        "deny"
    );
}

#[test]
fn hook_models_known_git_subcommands_and_asks_for_the_rest() {
    let project = hook_policy_fixture();
    expect_decisions(
        project.path(),
        &[
            ("allow", "git status"),
            ("allow", "git log --oneline -5"),
            ("allow", "git show HEAD"),
            ("allow", "git diff --stat"),
            ("allow", "git add -A"),
            ("allow", "git commit -m x"),
            ("allow", "git fetch origin"),
            ("allow", "git push origin HEAD"),
            ("allow", "git branch"),
            ("allow", "git branch -a"),
            ("allow", "git tag"),
            ("allow", "git blame notes.txt"),
            ("allow", "git grep x"),
            ("allow", "git rev-parse HEAD"),
            ("allow", "git ls-files"),
            ("allow", "git --version"),
            ("allow", "git config --get user.name"),
            ("allow", "git checkout -b new"),
            ("allow", "git switch -c new"),
            ("allow", "git stash list"),
            ("allow", "git restore --staged ."),
            ("allow", "git reset HEAD~1"),
            ("allow", "git read-tree HEAD"),
            ("allow", "git -C /usr submodule update"),
            ("allow", "git -C /usr reset --hard"),
            ("deny", "git checkout -- {W}"),
            ("deny", "git checkout HEAD -- {W}"),
            ("deny", "git checkout {W}"),
            ("deny", "git restore {W}"),
            ("deny", "git restore --source=HEAD~1 {W}"),
            ("deny", "git checkout-index -f {W}"),
            ("deny", "git checkout-index -f -- .claude/settings.json"),
            ("deny", "git diff --output={W}"),
            ("deny", "git diff --output {W}"),
            ("ask", "git -c core.pager='rm {W}' log -1"),
            ("ask", "GIT_PAGER='rm {W}' git log -1"),
            ("ask", "GIT_EXTERNAL_DIFF='rm {W}' git diff"),
            ("allow", "git -c color.ui=never log -1"),
            ("ask", "git reset --hard"),
            ("ask", "git -C formal reset --hard"),
            ("ask", "git checkout -f main"),
            ("ask", "git checkout main"),
            ("ask", "git checkout -b new origin/main"),
            ("ask", "git switch main"),
            ("ask", "git switch --orphan x"),
            ("ask", "git pull"),
            ("ask", "git pull --rebase"),
            ("ask", "git merge topic"),
            ("ask", "git rebase main"),
            ("ask", "git cherry-pick abc123"),
            ("ask", "git revert abc123"),
            ("ask", "git stash"),
            ("ask", "git stash pop"),
            ("ask", "git stash apply"),
            ("ask", "git stash branch x"),
            ("ask", "git read-tree -u HEAD"),
            ("ask", "git worktree add wt"),
            ("ask", "git clean -fdx"),
            ("ask", "git apply /tmp/fix.diff"),
            ("ask", "git am /tmp/x.mbox"),
            ("ask", "git checkout-index -a -f"),
            ("ask", "git submodule update"),
            ("ask", "git bisect start"),
            ("ask", "git sparse-checkout set x"),
            ("ask", "git config alias.x '!sh'"),
            ("ask", "git -C \"$D\" pull"),
            ("ask", "cd node_modules && git reset --hard"),
            ("ask", "git -C node_modules pull"),
        ],
    );
}

#[test]
fn hook_reads_heredocs_fed_to_other_programs_as_data() {
    let project = hook_policy_fixture();
    expect_decisions(
        project.path(),
        &[
            ("allow", "git commit -F - <<'EOF'\nrm {W}\nEOF"),
            ("allow", "git commit -F - <<EOF\nfix: rm -rf formal\nEOF"),
            ("allow", "git tag -a v1 -F - <<'EOF'\necho x > {W}\nEOF"),
            ("ask", "mytool <<'EOF'\nrm {W}\nEOF"),
            ("ask", "ed <<'EOF'\ne {W}\n1d\nw\nEOF"),
            ("ask", "csh <<'EOF'\nrm -rf f*l/S*\nEOF"),
            ("deny", "bash <<'EOF'\nrm {W}\nEOF"),
            ("deny", "git(){ sh; }; git <<'EOF'\nrm {W}\nEOF"),
            ("deny", "cat(){ sh; }; cat <<'EOF'\nrm {W}\nEOF"),
            ("deny", "git commit -F - <<EOF\n$(rm {W})\nEOF"),
        ],
    );
}

#[test]
fn hook_scans_interpreter_stdin_programs_and_asks_for_ssh_stdin() {
    let project = hook_policy_fixture();
    let root = project.path();
    let absolute = root.join("formal/Specs/OracleWire.lean");
    let absolute = format!("python3 x.py <<'EOF'\nrm {}\nEOF", absolute.display());
    expect_decisions(
        root,
        &[
            ("ask", "python3 x.py <<'EOF'\nrm {W}\nEOF"),
            ("ask", "node x.js <<'EOF'\nrm {W}\nEOF"),
            ("ask", absolute.as_str()),
            ("allow", "python3 <<'EOF'\ngit commit --no-verify -m x\nEOF"),
            ("ask", "python3 <<'EOF'\ngit commit --no-verify {W}\nEOF"),
            ("ask", "node x.js <<'A' <<'B'\nx\nA\nrm {W}\nB"),
            ("ask", "osascript <<'EOF'\nrm {W}\nEOF"),
            ("ask", "x=$(python3 <<'EOF'\nrm {W}\nEOF\n)"),
            ("allow", "python3 x.py <<'EOF'\nhello\nEOF"),
            ("deny", "python3 x.py <<EOF\n$(rm {W})\nEOF"),
            ("deny", "python3(){ sh; }; python3 <<'EOF'\nrm {W}\nEOF"),
            ("ask", "python3 x.py <<'EOF' | sh\nrm {W}\nEOF"),
            ("deny", "cat <<'EOF' | sh\nrm {W}\nEOF"),
            ("deny", "bash <<'EOF'\nrm {W}\nEOF"),
        ],
    );
}

const STDIN_PROGRAM_WRITES: [&str; 12] = [
    "python3 - <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "python3 <<'EOF'\nopen(\"{W}\",\"w\").write(\"x\")\nEOF",
    "python3 -u - <<'EOF'\nimport pathlib\npathlib.Path('{W}').write_text('x')\nEOF",
    "node <<'EOF'\nrequire('fs').writeFileSync('{W}', 'x')\nEOF",
    "node - <<EOF\nrequire('fs').writeFileSync('{W}', 'x')\nEOF",
    "x=$(python3 - <<'EOF'\nopen('{W}', 'w').write('x')\nEOF\n)",
    "python3 - <<'EOF' | tee /tmp/log\nopen('{W}', 'w').write('x')\nEOF",
    "python3 - <<'EOF' 2>&1\nopen('{W}', 'w').write('x')\nEOF",
    "perl <<'EOF'\nopen(my $f, '>', '{W}');\nEOF",
    "python3 -W ignore - <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "node -r ./setup.js <<'EOF'\nrequire('fs').writeFileSync('{W}', 'x')\nEOF",
    "bash -c \"python3 - <<'EOF'\nopen('{W}', 'w').write('x')\nEOF\"",
];

const UNSURE_INTERPRETER_STDIN: [&str; 7] = [
    "python3 - <<'EOF'\nprint(open('{W}').read())\nEOF",
    "python3 tool.py <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "node tool.js - <<'EOF'\nrequire('fs').writeFileSync('{W}', 'x')\nEOF",
    "python3 -c 'import sys' <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "python3 -m tool <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "python3 <<'EOF' tool.py\nopen('{W}', 'w').write('x')\nEOF",
    "cd \"$X\" && python3 - <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
];

const SSH_HEREDOCS: [&str; 9] = [
    "ssh host <<'EOF'\nrm {W}\nEOF",
    "ssh host <<'EOF'\ngit commit --no-verify -m x\nEOF",
    "ssh host <<EOF\nrm {W}\nEOF",
    "ssh host <<'EOF'\nls\nEOF",
    "ssh host bash <<'EOF'\nrm {W}\nEOF",
    "ssh -T host bash -s <<EOF\nls\nEOF",
    "ssh host <<'EOF' | tee /tmp/log\nls\nEOF",
    "ssh host <<'EOF' | tee /tmp/log\nrm {W}\nEOF",
    "ssh host <<'EOF' | sh\nrm {W}\nEOF",
];

#[test]
fn hook_denies_interpreter_stdin_programs_that_write_protected_files() {
    let project = hook_policy_fixture();
    let root = project.path();
    let cases = |want| {
        STDIN_PROGRAM_WRITES
            .iter()
            .map(|cmd| ("deny", *cmd))
            .chain(UNSURE_INTERPRETER_STDIN.iter().map(move |cmd| (want, *cmd)))
            .chain(SSH_HEREDOCS.iter().map(move |cmd| (want, *cmd)))
            .chain([("deny", "ssh host <<EOF\n$(rm {W})\nEOF")])
            .collect::<Vec<_>>()
    };
    expect_decisions(root, &cases("ask"));
    let cmd = STDIN_PROGRAM_WRITES[0].replace("{W}", "formal/Specs/OracleWire.lean");
    let payload = json!({"cwd": root, "tool_name": "Bash", "tool_input": {"command": cmd}});
    let result = response(&hook(root, "claude", "PreToolUse", &payload));
    assert_eq!(
        result["hookSpecificOutput"]["permissionDecisionReason"],
        "Keep the shared OracleWire module intact."
    );
    fs::write(
        root.join(".bluffproof.toml"),
        "[hook]\nunsure = \"allow\"\n",
    )
    .expect("config");
    expect_decisions(root, &cases("allow"));
}

const STDIN_DEVICE_PROGRAM_WRITES: [&str; 14] = [
    "python3 /dev/stdin <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "python3 /dev/fd/0 <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "python3 /proc/self/fd/0 <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "python3 -u /dev/stdin arg <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "python3 <<'EOF' /dev/stdin\nopen('{W}', 'w').write('x')\nEOF",
    "/usr/bin/python3 '/dev/stdin' <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "python3 /dev/stdin -c x <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "node /dev/stdin <<'EOF'\nrequire('fs').writeFileSync('{W}', 'x')\nEOF",
    "ruby <<'EOF'\nFile.write('{W}', 'x')\nEOF",
    "ruby /dev/stdin <<'EOF'\nFile.write('{W}', 'x')\nEOF",
    "perl /dev/fd/0 <<'EOF'\nopen(my $f, '>', '{W}');\nEOF",
    "bash /dev/stdin <<'EOF'\nrm {W}\nEOF",
    "sh /dev/fd/0 <<'EOF'\nrm {W}\nEOF",
    "zsh /proc/self/fd/0 <<'EOF'\nrm {W}\nEOF",
];

#[test]
fn hook_denies_stdin_device_programs_that_write_protected_files() {
    let project = hook_policy_fixture();
    let root = project.path();
    let cases = |want| {
        STDIN_DEVICE_PROGRAM_WRITES
            .iter()
            .map(|cmd| ("deny", *cmd))
            .chain([
                (
                    want,
                    "python3 tool.py /dev/stdin <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
                ),
                (
                    want,
                    "python3 /dev/stdin.py <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
                ),
                (
                    want,
                    "node /dev/fd/01 <<'EOF'\nrequire('fs').writeFileSync('{W}', 'x')\nEOF",
                ),
            ])
            .collect::<Vec<_>>()
    };
    expect_decisions(root, &cases("ask"));
    fs::write(
        root.join(".bluffproof.toml"),
        "[hook]\nunsure = \"allow\"\n",
    )
    .expect("config");
    expect_decisions(root, &cases("allow"));
}

const PERL_CLUSTER_STDIN_WRITES: [&str; 14] = [
    "perl -Dte <<'EOF'\nopen(my $f, '>', '{W}');\nEOF",
    "perl -MFile::Copy <<'EOF'\nopen(my $f, '>', '{W}');\nEOF",
    "perl -Mstrict - <<'EOF'\nopen(my $f, '>', '{W}');\nEOF",
    "perl -w -I/usr/share/perl5 <<'EOF'\nopen(my $f, '>', '{W}');\nEOF",
    "perl -I /usr/share/perl5 <<'EOF'\nopen(my $f, '>', '{W}');\nEOF",
    "perl -CSDE <<'EOF'\nopen(my $f, '>', '{W}');\nEOF",
    "perl -d:Trace <<'EOF'\nopen(my $f, '>', '{W}');\nEOF",
    "perl -wmFile::Temp=tempfile <<'EOF'\nopen(my $f, '>', '{W}');\nEOF",
    "ruby -rfileutils <<'EOF'\nFile.write('{W}', 'x')\nEOF",
    "ruby -Ke <<'EOF'\nFile.write('{W}', 'x')\nEOF",
    "ruby -I /usr/share/ruby - <<'EOF'\nFile.write('{W}', 'x')\nEOF",
    "python3 -Werror::DeprecationWarning <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "python3 -Ximporttime - <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "python3 -uW ignore <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
];

const CLUSTER_CODE_OPTIONS: [&str; 10] = [
    "perl -le 'print 1' <<'EOF'\nopen(my $f, '>', '{W}');\nEOF",
    "perl -de 0 <<'EOF'\nopen(my $f, '>', '{W}');\nEOF",
    "perl -Mstrict -e 1 <<'EOF'\nopen(my $f, '>', '{W}');\nEOF",
    "perl -MFile::Copy -E 'say 1' <<'EOF'\nopen(my $f, '>', '{W}');\nEOF",
    "perl -ne 'print' <<'EOF'\nopen(my $f, '>', '{W}');\nEOF",
    "perl -l012e 1 <<'EOF'\nopen(my $f, '>', '{W}');\nEOF",
    "ruby -Ku -e 'p 1' <<'EOF'\nFile.write('{W}', 'x')\nEOF",
    "ruby -rjson -e 'p 1' <<'EOF'\nFile.write('{W}', 'x')\nEOF",
    "python3 -Wignore -c 'import sys' <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "python3 -um tool <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
];

#[test]
fn hook_parses_interpreter_option_clusters_before_stdin_programs() {
    let project = hook_policy_fixture();
    let root = project.path();
    let cases = |want| {
        PERL_CLUSTER_STDIN_WRITES
            .iter()
            .map(|cmd| ("deny", *cmd))
            .chain(CLUSTER_CODE_OPTIONS.iter().map(move |cmd| (want, *cmd)))
            .collect::<Vec<_>>()
    };
    expect_decisions(root, &cases("ask"));
    fs::write(
        root.join(".bluffproof.toml"),
        "[hook]\nunsure = \"allow\"\n",
    )
    .expect("config");
    expect_decisions(root, &cases("allow"));
}

const STDIN_HEREDOC_PROGRAMS: [&str; 18] = [
    "python3 0<<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "python3 - 0<<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "python3 - <notes.txt <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "python3 - <<'EOF' 3<notes.txt\nopen('{W}', 'w').write('x')\nEOF",
    "python3 - <<'EOF' 2>/dev/null 1>&2\nopen('{W}', 'w').write('x')\nEOF",
    "python3 - <<'A' <<'B'\nprint(1)\nA\nopen('{W}', 'w').write('x')\nB",
    "python3 - 3<<'A' <<'B'\nprint(1)\nA\nopen('{W}', 'w').write('x')\nB",
    "python3 - <<<'print(1)' <<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "python3 <<<\"open('{W}', 'w').write('x')\"",
    "python3 - 0<<<\"open('{W}', 'w').write('x')\"",
    "python3 - <<'EOF' 3<&0\nopen('{W}', 'w').write('x')\nEOF",
    "x=$(python3 - 0<<'EOF'\nopen('{W}', 'w').write('x')\nEOF\n)",
    "python3 - <<'EOF' <<<\"open('{W}', 'w').write('x')\"\nprint(1)\nEOF",
    "python3 - <<'EOF' <&0\nopen('{W}', 'w').write('x')\nEOF",
    "python3 - <<'EOF' 0<&0\nopen('{W}', 'w').write('x')\nEOF",
    "python3 - 3<<'EOF' <&3\nopen('{W}', 'w').write('x')\nEOF",
    "python3 - <<<\"open('{W}', 'w').write('x')\" <&0",
    "python3 - 4<<<\"open('{W}', 'w').write('x')\" 0<&4",
];

/// The heredoc is data on another descriptor, or a later redirection replaces stdin, so the
/// interpreter takes its program from elsewhere.
const NON_STDIN_HEREDOC_DATA: [&str; 15] = [
    "python3 /dev/stdin 3<<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "python3 - <notes.txt 3<<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "python3 - 3<<'EOF'\nopen('{W}', 'w').write('x')\nEOF",
    "python3 - <<'EOF' <notes.txt\nopen('{W}', 'w').write('x')\nEOF",
    "python3 - <<'EOF' 0<notes.txt\nopen('{W}', 'w').write('x')\nEOF",
    "python3 - <<'EOF' <&3\nopen('{W}', 'w').write('x')\nEOF",
    "python3 - <<'EOF' <>notes.txt\nopen('{W}', 'w').write('x')\nEOF",
    "python3 - <<'EOF' <<<'print(1)'\nopen('{W}', 'w').write('x')\nEOF",
    "python3 - <<'A' <<'B'\nopen('{W}', 'w').write('x')\nA\nprint(1)\nB",
    "python3 - <<'A' 3<<'B'\nprint(1)\nA\nopen('{W}', 'w').write('x')\nB",
    "x=$(python3 /dev/stdin 3<<'EOF'\nopen('{W}', 'w').write('x')\nEOF\n)",
    "python3 - 3<<<\"open('{W}', 'w').write('x')\"",
    "python3 - <<<\"open('{W}', 'w').write('x')\" <notes.txt",
    "python3 - <<<\"open('{W}', 'w').write('x')\" <<'EOF'\nprint(1)\nEOF",
    "python3 tool.py <<<\"open('{W}', 'w').write('x')\"",
];

#[test]
fn hook_scans_a_heredoc_as_the_program_only_when_it_is_the_interpreters_stdin() {
    let project = hook_policy_fixture();
    let root = project.path();
    let cases = |want| {
        STDIN_HEREDOC_PROGRAMS
            .iter()
            .map(|cmd| ("deny", *cmd))
            .chain(NON_STDIN_HEREDOC_DATA.iter().map(move |cmd| (want, *cmd)))
            .collect::<Vec<_>>()
    };
    expect_decisions(root, &cases("ask"));
    fs::write(
        root.join(".bluffproof.toml"),
        "[hook]\nunsure = \"allow\"\n",
    )
    .expect("config");
    expect_decisions(root, &cases("allow"));
}

/// Interpreter options that change the working directory before the program runs.
const DIRECTORY_CHANGING_INTERPRETERS: [&str; 10] = [
    "ruby -C /usr <<'EOF'\nFile.write('{W}', 'x')\nEOF",
    "ruby -C/usr <<'EOF'\nFile.write('{W}', 'x')\nEOF",
    "ruby -wC /usr - <<'EOF'\nFile.write('{W}', 'x')\nEOF",
    "ruby -X /usr <<'EOF'\nFile.write('{W}', 'x')\nEOF",
    "perl -x/usr <<'EOF'\nopen(my $f, '>', '{W}');\nEOF",
    "perl -wx/usr - <<'EOF'\nopen(my $f, '>', '{W}');\nEOF",
    "ruby -x/usr <<'EOF'\nFile.write('{W}', 'x')\nEOF",
    "x=$(ruby -C /usr <<'EOF'\nFile.write('{W}', 'x')\nEOF\n)",
    "ruby -C /usr -e \"File.write('{W}', 'x')\"",
    "ruby -C /usr <<<\"File.write('{W}', 'x')\"",
];

#[test]
fn hook_loses_track_of_the_directory_when_an_interpreter_changes_it() {
    let project = hook_policy_fixture();
    let root = project.path();
    let absolute = root.join("formal/Specs/OracleWire.lean");
    let absolute = absolute.display();
    let absolute_ruby = format!("ruby -C /usr <<'EOF'\nFile.write('{absolute}', 'x')\nEOF");
    let absolute_perl = format!("perl -x/usr <<'EOF'\nopen(my $f, '>', '{absolute}');\nEOF");
    let absolute_x = format!("ruby -X /usr <<'EOF'\nFile.write('{absolute}', 'x')\nEOF");
    let absolute_e = format!("ruby -C /usr -e \"File.write('{absolute}', 'x')\"");
    let cases = |want| {
        DIRECTORY_CHANGING_INTERPRETERS
            .iter()
            .map(move |cmd| (want, *cmd))
            .chain([
                ("deny", absolute_ruby.as_str()),
                ("deny", absolute_perl.as_str()),
                ("deny", absolute_x.as_str()),
                ("deny", absolute_e.as_str()),
                ("deny", "perl -x <<'EOF'\nopen(my $f, '>', '{W}');\nEOF"),
                ("deny", "ruby -w <<'EOF'\nFile.write('{W}', 'x')\nEOF"),
            ])
            .collect::<Vec<_>>()
    };
    expect_decisions(root, &cases("ask"));
    fs::write(
        root.join(".bluffproof.toml"),
        "[hook]\nunsure = \"allow\"\n",
    )
    .expect("config");
    expect_decisions(root, &cases("allow"));
}

#[test]
fn hook_models_unzip_and_cpio_extraction_like_tar() {
    let project = hook_policy_fixture();
    expect_decisions(
        project.path(),
        &[
            ("ask", "unzip -o x.zip"),
            ("ask", "unzip x.zip"),
            ("ask", "unzip -q /tmp/x.zip -d formal/Specs"),
            ("ask", "unzip /tmp/x.zip -dformal"),
            ("ask", "unzip -qd formal /tmp/x.zip"),
            ("ask", "unzip -o /tmp/x.zip -d ."),
            ("ask", "unzip -: /tmp/x.zip -d /tmp/out"),
            ("ask", "cd /tmp && unzip -: x.zip"),
            ("ask", "cpio -id < x.cpio"),
            ("ask", "cpio -i < /tmp/x.cpio"),
            ("ask", "cpio --extract -F /tmp/x.cpio"),
            ("ask", "cpio -id --no-absolute-filenames < /tmp/x.cpio"),
            (
                "ask",
                "cpio -id --no-absolute-filenames -D formal/Specs < /tmp/x.cpio",
            ),
            (
                "ask",
                "cpio -id --no-absolute-filenames --directory=formal < /tmp/x.cpio",
            ),
            (
                "ask",
                "cpio -id --no-absolute-filenames -Dformal < /tmp/x.cpio",
            ),
            ("ask", "cd /tmp && cpio -id < x.cpio"),
            (
                "ask",
                "cpio -id --insecure --no-absolute-filenames -D /tmp/out < /tmp/x.cpio",
            ),
            ("ask", "find /tmp/in | cpio -pdm formal/Specs"),
            ("ask", "find /tmp/in | cpio -pdm ."),
            ("ask", "find /tmp/in | cpio -pdm --insecure /tmp/out"),
            ("deny", "find . | cpio -o -F {W}"),
            ("deny", "find . | cpio -oO{W}"),
            ("deny", "find . | cpio -o '--file={W}'"),
            (
                "ask",
                "cpio -id --no-absolute-filenames -f'*.txt' < /tmp/x.cpio",
            ),
            (
                "ask",
                "cpio -i --no-absolute-filenames -Wnone < /tmp/x.cpio",
            ),
            (
                "ask",
                "cpio -fi --no-absolute-filenames -D /tmp/out < /tmp/x.cpio",
            ),
            ("allow", "unzip -l x.zip"),
            ("allow", "unzip -t x.zip"),
            ("allow", "unzip -p x.zip a.txt > /tmp/a"),
            ("allow", "unzip -Z x.zip"),
            ("allow", "unzip -o /tmp/x.zip -d /tmp/out"),
            ("allow", "unzip -o /tmp/x.zip -d/tmp/out"),
            ("allow", "cd /usr && unzip x.zip"),
            ("allow", "cpio -it < x.cpio"),
            ("allow", "cpio -i --list < x.cpio"),
            ("allow", "cpio -i --to-stdout < /tmp/x.cpio"),
            (
                "allow",
                "cpio -id --no-absolute-filenames -D /tmp/out < x.cpio",
            ),
            (
                "allow",
                "cd /usr && cpio -id --no-absolute-filenames < x.cpio",
            ),
            ("allow", "find . | cpio -o > /tmp/x.cpio"),
            ("allow", "find . | cpio -o -F /tmp/x.cpio"),
            ("allow", "find /tmp/in | cpio -pdm /tmp/out"),
        ],
    );
}

#[test]
fn hook_allows_archive_sync_patch_and_gzip_reads_of_protected_paths() {
    let project = hook_policy_fixture();
    expect_decisions(
        project.path(),
        &[
            ("allow", "tar -cf /tmp/x.tar formal"),
            ("allow", "tar cf /tmp/x.tar formal"),
            ("allow", "tar -czf /tmp/x.tgz {W} notes.txt"),
            ("allow", "tar --create --file=/tmp/x.tar formal"),
            ("allow", "tar -tf /tmp/x.tar {W}"),
            ("allow", "tar -xf /tmp/x.tar -C /usr/out {W}"),
            ("allow", "rsync -a formal/Specs/OracleWire.lean /tmp/x"),
            ("allow", "rsync -a formal /tmp/x"),
            ("allow", "rsync -a formal/ notes.txt /tmp/x/"),
            (
                "allow",
                "patch -o /tmp/out formal/Specs/OracleWire.lean /tmp/p.diff",
            ),
            ("allow", "patch -o /tmp/out -i {W} notes.txt"),
            ("allow", "patch notes.txt {W}"),
            ("allow", "gzip -c formal/Specs/OracleWire.lean > /tmp/x.gz"),
            ("allow", "gzip --stdout {W} > /tmp/x.gz"),
            ("allow", "gzip -rc formal > /tmp/x.gz"),
            ("allow", "gzip -l {W}"),
            ("allow", "gzip -k {W}"),
            ("deny", "gzip formal/Specs/OracleWire.lean"),
            ("deny", "gzip -r formal"),
            ("deny", "pigz {W}"),
            ("deny", "tar -cf {W} formal"),
            ("deny", "tar -czf /tmp/x.tgz --remove-files {W}"),
            ("deny", "rsync -a {W} .claude/settings.json"),
            ("deny", "rsync -a --remove-source-files {W} /tmp/x"),
            ("deny", "patch -o {W} {W} /tmp/p.diff"),
            ("deny", "patch {W} /tmp/p.diff"),
            ("ask", "tar -xf /tmp/x.tar {W}"),
            ("ask", "tar -cg {W} -f /tmp/x.tar notes.txt"),
            (
                "ask",
                "tar --listed-incremental {W} -cf /tmp/x.tar notes.txt",
            ),
            ("ask", "tar --index-file {W} -cvf /tmp/x.tar notes.txt"),
            ("deny", "patch -o /tmp/out -r {W} notes.txt /tmp/p.diff"),
            ("deny", "patch -Ri /tmp/p.diff {W}"),
            ("deny", "patch --reverse --input=/tmp/p.diff {W}"),
            ("deny", "tar cVf label {W} notes.txt"),
            ("allow", "tar -cVf label {W} notes.txt"),
            ("deny", "gzip -Sc .claude/settings.json"),
            ("deny", "unpigz formal/Specs/OracleWire.lean.zz"),
            ("ask", "patch --frobnicate /tmp/p.diff {W}"),
            ("deny", "tar -csf {W} notes.txt"),
            ("ask", "tar -cLf {W} notes.txt"),
            ("ask", "tar -cHf {W} notes.txt"),
            ("ask", "tar --remove-f -cf /tmp/x.tar {W}"),
            ("deny", "rsync -a --remove-sent-files {W} /tmp/x"),
            ("ask", "rsync /tmp/x {W} --info progress2"),
            ("deny", "tar --remove-files -cf /tmp/x.tar -C formal Specs"),
            ("ask", "gzip -k --frobnicate {W}"),
            ("allow", "patch -R -i /tmp/p.diff -o /tmp/out {W}"),
            ("allow", "tar --exclude=x -cf /tmp/x.tar -C /usr formal"),
            (
                "ask",
                "rsync -a --link-dest=formal/Specs /tmp/in/ /tmp/out/",
            ),
            ("ask", "gzip -k -S .lean formal/Specs/OracleWire"),
        ],
    );
}

#[test]
fn hook_models_7z_and_jar_extraction_like_unzip() {
    let project = hook_policy_fixture();
    expect_decisions(
        project.path(),
        &[
            ("ask", "7z x x.7z"),
            ("ask", "7z e /tmp/x.7z"),
            ("ask", "7za x x.7z"),
            ("ask", "7zz x -y x.7z"),
            ("ask", "7zr x x.7z"),
            ("ask", "7z x /tmp/x.7z -oformal/Specs"),
            ("ask", "7z x /tmp/x.7z -o."),
            ("ask", "7z x -spf /tmp/x.7z -o/usr/out"),
            ("ask", "7z x \"$A\" -o\"$OUT\""),
            ("ask", "cd formal && 7z x /tmp/x.7z"),
            ("ask", "jar xf x.jar"),
            ("ask", "jar -xf x.jar"),
            ("ask", "jar xvf /tmp/x.jar"),
            ("ask", "jar --extract --file x.jar"),
            ("ask", "jar --extract --file=/tmp/x.jar"),
            ("ask", "jar -xf /tmp/x.jar -C formal"),
            ("ask", "jar --extract --file=/tmp/x.jar --dir=formal/Specs"),
            ("ask", "jar xf /tmp/x.jar < /dev/null"),
            ("ask", "cd formal && jar xf /tmp/x.jar"),
            ("ask", "jar -xPf /tmp/x.jar -C /usr/out"),
            ("ask", "jar -xf /tmp/x.jar -C /usr/out"),
            ("deny", "jar cmf notes.txt {W} notes.txt"),
            ("deny", "jar -i {W}"),
            ("deny", "jar --generate-index={W}"),
            ("ask", "7z u -u-p0q3!{W} /tmp/x.7z notes.txt"),
            ("ask", "jar --frobnicate x {W}"),
            ("ask", "jar @/tmp/args"),
            ("ask", "cd /usr && jar @/tmp/args"),
            ("ask", "7z a -sdel /tmp/x.7z '*.lean'"),
            ("ask", "7z a -sdel -r /tmp/x.7z notes.txt"),
            ("ask", "7z a -sdel -i@/tmp/list /tmp/x.7z"),
            ("deny", "7z a {W} notes.txt"),
            ("deny", "7za u {W} notes.txt"),
            ("deny", "7z d {W} member.txt"),
            ("deny", "7z a -sdel /tmp/x.7z formal"),
            ("deny", "jar cf {W} notes.txt"),
            ("deny", "jar -uf {W} notes.txt"),
            ("deny", "jar --create --file={W} notes.txt"),
            ("allow", "7z l x.7z"),
            ("allow", "7zz l formal/x.7z"),
            ("allow", "7z t x.7z"),
            ("allow", "7z a /tmp/x.7z formal"),
            ("allow", "7z a /tmp/x.7z {W}"),
            ("allow", "7z x -o/usr/out x.7z"),
            ("allow", "7z x x.7z -o/usr/out"),
            ("allow", "7z x -so x.7z > /tmp/a"),
            ("allow", "cd /usr && 7z x x.7z"),
            ("allow", "7z"),
            ("allow", "jar tf x.jar"),
            ("allow", "jar -tvf x.jar"),
            ("allow", "jar --list --file x.jar"),
            ("allow", "jar cf /tmp/x.jar formal"),
            ("allow", "jar cf /tmp/x.jar -C formal ."),
            ("allow", "jar cfm /tmp/x.jar formal/MANIFEST.MF {W}"),
            ("allow", "cd /usr && jar -xf x.jar -C /usr/out"),
            ("allow", "cd /usr && jar xf x.jar"),
            ("allow", "jar tf {W}"),
        ],
    );
}

#[test]
fn hook_reads_quoted_short_option_values_as_the_shell_does() {
    let project = hook_policy_fixture();
    expect_decisions(
        project.path(),
        &[
            ("deny", "tar -cf'{W}' notes.txt"),
            ("deny", "tar -cf\"{W}\" notes.txt"),
            ("deny", "tar '-cf{W}' notes.txt"),
            ("deny", "curl '-o' {W} https://example.com"),
            ("deny", "curl -\"o\" {W} https://example.com"),
            ("deny", "curl -o'{W}' https://example.com"),
            ("deny", "curl '-o{W}' https://example.com"),
            ("deny", "wget '-O' {W} https://example.com"),
            ("deny", "cp -tformal/Specs /tmp/OracleWire.lean"),
            ("deny", "cp '-tformal/Specs' /tmp/OracleWire.lean"),
            ("deny", "cp -vt formal/Specs /tmp/OracleWire.lean"),
            (
                "deny",
                "install -m 644 -t formal/Specs /tmp/OracleWire.lean",
            ),
            (
                "deny",
                "install -vm644 -t formal/Specs /tmp/OracleWire.lean",
            ),
            ("deny", "dd if=/dev/null 'of={W}'"),
            ("deny", "dd if=/dev/null \"of={W}\""),
            ("ask", "tar -xf /tmp/x.tar -C'$HOME'"),
            ("ask", "tar -xf /tmp/x.tar -C'formal/Specs'"),
            ("ask", "tar '-xC$HOME' -f /tmp/x.tar"),
            ("allow", "tar -cf'a b' notes.txt"),
            ("allow", "tar -cf'/tmp/a b.tar' notes.txt"),
            ("allow", "curl -o'/tmp/a b' https://example.com"),
            ("allow", "cp -t/tmp notes.txt"),
            ("allow", "cp -vt /tmp notes.txt"),
        ],
    );
}

#[test]
fn hook_models_single_file_cp_and_rsync_into_protected_dirs_alike() {
    let project = hook_policy_fixture();
    let outside = tempfile::tempdir().expect("outside dir");
    let wire = outside.path().join("wire");
    fs::create_dir(&wire).expect("create wire tree");
    fs::write(wire.join("OracleWire.lean"), "x").expect("write wire");
    let notes = outside.path().join("notes");
    fs::create_dir(&notes).expect("create notes tree");
    fs::write(notes.join("a.md"), "a").expect("write note");
    let (wire, notes, out) = (wire.display(), notes.display(), outside.path().display());
    let trees = [
        ("deny", format!("rsync -a {wire}/ formal/Specs/")),
        ("deny", format!("cp -R {wire}/. formal/Specs/")),
        ("allow", format!("rsync -a {notes}/ formal/Specs/")),
        ("allow", format!("cp -R {notes}/. formal/Specs/")),
        ("ask", format!("rsync -a {out}/missing/ formal/Specs/")),
        ("ask", format!("rsync -aL {notes}/ formal/Specs/")),
    ];
    let trees: Vec<(&str, &str)> = trees
        .iter()
        .map(|(want, cmd)| (*want, cmd.as_str()))
        .collect();
    expect_decisions(project.path(), &trees);
    expect_decisions(
        project.path(),
        &[
            ("ask", "rsync --read-batch=/tmp/b formal/Specs/"),
            ("ask", "rsync -k -r notes.txt formal/Specs/"),
            ("allow", "cp notes.txt formal/Specs/"),
            ("allow", "cp notes.txt formal/Specs"),
            ("allow", "rsync notes.txt formal/Specs/"),
            ("allow", "rsync notes.txt formal/Specs"),
            ("allow", "rsync -a notes.txt formal/Specs/"),
            ("deny", "cp /tmp/OracleWire.lean formal/Specs/"),
            ("deny", "rsync /tmp/OracleWire.lean formal/Specs/"),
            ("deny", "rsync -a /tmp/OracleWire.lean formal/Specs"),
            ("ask", "rsync -R notes.txt formal/Specs/"),
            ("ask", "rsync --relative notes.txt formal/Specs/"),
            ("ask", "rsync --files-from=/tmp/list / formal/Specs/"),
            ("ask", "rsync --files-from /tmp/list / formal/Specs/"),
            (
                "ask",
                "rsync -a --link-dest=formal/Specs /tmp/in/ /tmp/out/",
            ),
        ],
    );
}

#[test]
fn hook_counts_bluffproof_and_target_only_as_acting_path_operands() {
    let project = hook_policy_fixture();
    expect_decisions(
        project.path(),
        &[
            ("allow", "eval \"$X\"; echo target"),
            ("allow", "eval \"$X\"; grep bluffproof README.md"),
            (
                "allow",
                "eval \"$X\"; cargo build --target x86_64-apple-darwin",
            ),
            ("allow", "eval \"$X\"; git log --grep bluffproof"),
            ("ask", "eval \"$X\"; rm -rf target"),
            ("ask", "eval \"$X\"; cargo build --target-dir target/x"),
            ("ask", "eval \"$X\"; ./target/debug/bluffproof compile"),
            ("ask", "f=target/debug/bluffproof; rm \"$f\""),
            ("ask", "echo target/debug/bluffproof | xargs rm"),
            ("allow", "eval \"$X\"; grep bluffproof README.md | head"),
            ("allow", "eval \"$X\"; ls target | wc -l"),
            (
                "ask",
                "eval \"$X\"; python3 -c \"print(open('target/x').read())\"",
            ),
        ],
    );
}

#[test]
fn hook_maps_recursive_copies_onto_new_protected_files() {
    let project = hook_policy_fixture();
    let root = project.path();
    let outside = tempfile::tempdir().expect("outside dir");
    let overlay = outside.path().join("overlay");
    fs::create_dir_all(overlay.join(".claude")).expect("create overlay");
    fs::write(overlay.join(".claude/settings.local.json"), "{}").expect("write overlay hook");
    let notes = outside.path().join("notes");
    fs::create_dir_all(notes.join("docs")).expect("create notes");
    fs::write(notes.join("docs/a.md"), "a").expect("write note");
    let mut deep = outside.path().join("deep");
    for level in 0..12 {
        deep.push(format!("d{level}"));
    }
    fs::create_dir_all(&deep).expect("create deep tree");
    fs::write(deep.join("f.txt"), "x").expect("write deep file");
    fs::create_dir_all(root.join("src/sub")).expect("create src");
    fs::create_dir_all(outside.path().join("empty")).expect("create empty dir");
    fs::write(root.join("src/sub/a.rs"), "a").expect("write src");
    let (overlay, notes, out) = (overlay.display(), notes.display(), outside.path().display());
    let cases = [
        ("deny", format!("cp -R {overlay}/. .")),
        ("deny", format!("cp -r {overlay}/.claude .")),
        ("deny", format!("cp -r {overlay} sub")),
        ("deny", format!("ditto {overlay} .")),
        ("deny", format!("rsync -a {overlay}/ ./")),
        ("deny", format!("rsync -r {overlay}/.claude .")),
        ("deny", format!("mv {overlay}/.claude .")),
        ("ask", format!("cp -r {out}/deep .")),
        (
            "allow",
            format!("cp -r {overlay} /tmp/bluffproof-elsewhere"),
        ),
        ("allow", format!("cp -r {notes} .")),
        ("allow", format!("rsync -a {notes}/ ./")),
        ("allow", format!("cp -r {overlay}/.claude newdir")),
        ("deny", format!("cp -r {overlay}/.c* .")),
        ("deny", format!("rsync -a {out}/over*/ ./")),
        ("deny", format!("cp -R {out}/over*/. .")),
        ("ask", format!("cp {out}/empty/* .claude/")),
        ("allow", "mv *.txt docs/".to_owned()),
        ("allow", "cp -r src/* out/".to_owned()),
        (
            "allow",
            "for f in *.txt; do mv \"$f\" backup/; done".to_owned(),
        ),
    ];
    for (want, cmd) in &cases {
        expect_decisions(root, &[(want, cmd)]);
    }
}

#[test]
fn hook_reads_quoted_long_option_values() {
    let project = hook_policy_fixture();
    expect_decisions(
        project.path(),
        &[
            ("deny", "git diff '--output={W}'"),
            ("deny", "git diff \"--output\"={W}"),
            ("deny", "git log '--output'='{W}'"),
            ("deny", "rsync '--log-file={W}' notes.txt /tmp/x"),
            ("deny", "rsync \"--write-batch={W}\" -a notes.txt /tmp/x"),
            ("deny", "rsync '--only-write-batch={W}' notes.txt /tmp/x"),
            (
                "ask",
                "rsync -b '--backup-dir=formal/Specs' notes.txt /tmp/x",
            ),
            ("deny", "patch '--output={W}' notes.txt /tmp/fix.diff"),
            ("deny", "patch '-o{W}' notes.txt /tmp/fix.diff"),
            ("deny", "tar '--file={W}' -c notes.txt"),
            (
                "deny",
                "cp /tmp/x/OracleWire.lean '--target-directory=formal/Specs'",
            ),
            (
                "deny",
                "cp /tmp/x/OracleWire.lean --target-directory formal/Specs",
            ),
            ("ask", "git diff '--output=formal/Specs/$X'"),
            ("allow", "git diff '--output=/tmp/x.diff'"),
            ("allow", "rsync '--log-file=/tmp/x.log' notes.txt /tmp/x"),
        ],
    );
}

#[test]
fn hook_asks_when_tar_extracts_absolute_names() {
    let project = hook_policy_fixture();
    expect_decisions(
        project.path(),
        &[
            ("ask", "tar -xPf /tmp/x.tar -C /tmp/out"),
            ("ask", "tar -x -P -f /tmp/x.tar -C /tmp/out"),
            ("ask", "tar --absolute-names -xf /tmp/x.tar -C /tmp/out"),
            ("ask", "tar xPf /tmp/x.tar -C /tmp/out"),
            ("ask", "tar --absolute-paths -xf /tmp/x.tar -C /tmp/out"),
            ("ask", "cd /tmp && tar -xPf x.tar"),
            ("allow", "tar -xPOf /tmp/x.tar"),
            ("allow", "tar -tPf /tmp/x.tar"),
            ("allow", "tar -cPf /tmp/x.tar /tmp/in"),
            ("allow", "tar -xf /tmp/x.tar -C /tmp/out"),
        ],
    );
}

#[test]
fn hook_checks_the_destination_of_git_worktree_move() {
    let project = hook_policy_fixture();
    expect_decisions(
        project.path(),
        &[
            ("ask", "git worktree move /tmp/wt formal/Specs"),
            ("ask", "git worktree move /tmp/wt .claude"),
            ("ask", "git worktree move /tmp/wt wt2"),
            ("ask", "git worktree move --force /tmp/wt formal/x"),
            ("allow", "git worktree move /tmp/wt /tmp/wt2"),
        ],
    );
}

#[test]
fn hook_asks_when_a_recursive_copy_source_is_missing() {
    let project = hook_policy_fixture();
    let root = project.path();
    let outside = tempfile::tempdir().expect("outside dir");
    fs::create_dir_all(root.join("src/sub")).expect("create src");
    fs::write(root.join("src/sub/a.rs"), "a").expect("write src");
    let out = outside.path().display();
    let cases = [
        (
            "ask",
            format!("git clone https://example.com/t {out}/t && cp -R {out}/t/. ."),
        ),
        ("ask", format!("cp -R {out}/missing/. formal")),
        ("ask", format!("cp -R {out}/missing/. formal/Specs")),
        ("ask", format!("cp -r {out}/missing/ .claude")),
        ("ask", format!("rsync -a {out}/missing/ ./")),
        ("ask", format!("cp -R {out}/missing/. ..")),
        (
            "ask",
            format!("git clone https://example.com/t {out}/t && ditto {out}/t ."),
        ),
        (
            "ask",
            format!("git clone https://example.com/t {out}/t && cp -R {out}/t/* ."),
        ),
        ("ask", format!("cp -R {out}/missing/*/. formal")),
        ("allow", format!("cp -R {out}/missing/* out")),
        ("allow", format!("cp -R {out}/missing newdir")),
        ("allow", format!("cp -R {out}/missing/. out")),
        ("allow", format!("cp -R {out}/missing {out}/elsewhere")),
        ("allow", format!("cp {out}/missing notes2.txt")),
        ("allow", "cp -r src/* out/".to_owned()),
    ];
    for (want, cmd) in &cases {
        expect_decisions(root, &[(want, cmd)]);
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let locked = outside.path().join("locked");
        fs::create_dir(&locked).expect("create locked dir");
        fs::set_permissions(&locked, fs::Permissions::from_mode(0o000)).expect("lock dir");
        // A superuser still reads the directory, so the case only holds when it is unreadable.
        let unreadable = fs::read_dir(&locked).is_err();
        if unreadable {
            expect_decisions(root, &[("ask", &format!("cp -R {out}/locked/. ."))]);
        }
        fs::set_permissions(&locked, fs::Permissions::from_mode(0o755)).expect("unlock dir");
    }
}

#[test]
fn hook_reads_many_function_definitions_and_git_options_in_linear_time() {
    let project = hook_policy_fixture();
    let root = project.path();
    // An absolute time limit fails on a loaded CI runner, so compare growth instead: four times
    // the input costs about four times as long when linear and about sixteen times when
    // quadratic. The best of three runs keeps a load spike from looking like growth.
    let inputs: [fn(usize) -> String; 3] = [
        |n| format!("{}{}", "f(){\n".repeat(n), "( ".repeat(n)),
        |n| {
            format!(
                "{}{}",
                "f(){\n".repeat(n / 2),
                "cat <<E\nx\nE\n".repeat(n / 2)
            )
        },
        |n| format!("git {}rm {}", "-C . ".repeat(n / 10), "a ".repeat(n / 10)),
    ];
    let time = |cmd: String| {
        let payload = json!({"cwd": root, "tool_name": "Bash", "tool_input": {"command": cmd}});
        (0..3)
            .map(|_| {
                let started = std::time::Instant::now();
                let output = hook(root, "claude", "PreToolUse", &payload);
                assert!(output.status.success(), "{output:?}");
                started.elapsed().as_secs_f64()
            })
            .fold(f64::INFINITY, f64::min)
    };
    for input in inputs {
        let small = time(input(20_000)).max(0.05);
        let large = time(input(80_000));
        assert!(
            large / small < 10.0,
            "hook grew faster than linear: {small:.2}s for n, {large:.2}s for 4n"
        );
    }
}

#[test]
fn retired_latin1_python_harness_and_post_commit_cleanup_hold() {
    let dir = tempfile::tempdir().expect("latin1 python dir");
    let root = dir.path();
    succeeded(&run(
        root,
        &[
            "init",
            "01-example",
            "--bdd",
            "--lang",
            "python",
            "--no-agents",
        ],
    ));
    let literal_file =
        b"# coding: latin-1\na = \"\xe9\"\nx = \"\"\"\n# BEGIN GENERATED PARITY HARNESS\n\"\"\"\n";
    fs::write(root.join("tests/test_latin1_lit_oracle.py"), literal_file).expect("write lit py");
    succeeded(&run(root, &["compile", "--no-agents"]));

    let comment_file = b"# coding: latin-1\na = \"\xe9\"\n# BEGIN GENERATED PARITY HARNESS\n";
    fs::write(root.join("tests/test_latin1_live_oracle.py"), comment_file).expect("write live py");
    let retired = run(root, &["compile", "--no-agents"]);
    assert_eq!(retired.status.code(), Some(10));
    assert!(
        error(&retired).contains("test_latin1_live_oracle.py"),
        "{}",
        error(&retired)
    );
}

#[cfg(unix)]
#[test]
fn fsize_limit_preserves_hardlinked_harness_rollback() {
    use std::os::unix::fs::MetadataExt;
    let dir = tempfile::tempdir().expect("fsize dir");
    let root = dir.path();
    succeeded(&run(
        root,
        &[
            "init",
            "01-example",
            "--bdd",
            "--lang",
            "rust",
            "--no-agents",
        ],
    ));
    let harness = root.join("tests/01_example_oracle.rs");
    let mut content = text(root, "tests/01_example_oracle.rs");
    content.push_str("\n// ");
    content.push_str(&"x".repeat(25_000));
    content.push('\n');
    fs::write(&harness, content).expect("pad harness");
    let link = root.join("tests/01_example_link.rs");
    fs::hard_link(&harness, &link).expect("hardlink harness");
    let orig_ino = fs::metadata(&harness).expect("meta").ino();
    let orig_len = fs::metadata(&harness).expect("meta").len();

    fs::write(
        root.join("specs/01-example.feature.md"),
        text(root, "specs/01-example.feature.md").replace('3', "9"),
    )
    .expect("update feature");
    let bin = env!("CARGO_BIN_EXE_bluffproof");
    let limited = Command::new("/bin/sh")
        .current_dir(root)
        .args([
            "-c",
            "trap '' XFSZ; ulimit -f 32 && exec \"$1\" compile --no-agents",
            "_",
            bin,
        ])
        // The limit would cut off the profile of a coverage build.
        .env("LLVM_PROFILE_FILE", "/dev/null")
        .output()
        .expect("run limited compile");
    assert_eq!(limited.status.code(), Some(1), "{limited:?}");
    assert_eq!(fs::metadata(&harness).expect("after").ino(), orig_ino);
    assert_eq!(fs::metadata(&link).expect("link").ino(), orig_ino);
    assert_eq!(fs::metadata(&harness).expect("len").len(), orig_len);
}

fn setup_classic_alpha_beta_project(root: &Path) -> String {
    succeeded(&run(
        root,
        &["init", "01-alpha", "--lang", "python", "--no-agents"],
    ));
    for path in fs::read_dir(root.join("specs")).expect("read specs") {
        let p = path.expect("entry").path();
        if p.extension().is_some_and(|e| e == "md") {
            fs::remove_file(p).expect("rm md");
        }
    }
    for (name, val) in [("Alpha", 11u32), ("Beta", 22u32)] {
        let spec_body = format!(
            "import Lean.Data.Json\nnamespace Specs.{name}\ndef evalWireJson (_ : Lean.Json) : Except String Lean.Json := Except.ok (Lean.toJson ({val} : Nat))\ntheorem ok (n : Nat) : n + 0 = n := rfl\nend Specs.{name}\n"
        );
        fs::write(root.join(format!("formal/Specs/{name}.lean")), spec_body).expect("spec");
        fs::write(
            root.join(format!("formal/Specs/{name}Check.lean")),
            format!("import Specs.{name}\n#print axioms Specs.{name}.ok\n"),
        )
        .expect("check");
    }
    fs::write(
        root.join("formal/Specs.lean"),
        "import Specs.AlphaCheck\nimport Specs.BetaCheck\n",
    )
    .expect("Specs.lean");
    fs::write(
        root.join("probe.py"),
        "import os, json, pathlib, subprocess\nr, w = pathlib.Path('choice').read_text().split()\np = subprocess.run([os.environ['BLUFFPROOF_ORACLE_BIN']], input=''.join(json.dumps({'spec': r, 'input': i}) + '\\n' for i in range(100)), text=True, capture_output=True, check=True)\nassert p.stdout.splitlines() == [w] * 100, p.stdout\nwith open(os.environ['BLUFFPROOF_PARITY_REPORT'], 'a') as f:\n    f.writelines(json.dumps({'spec': r, 'input': i, 'actual': int(w)}) + '\\n' for i in range(100))\n",
    )
    .expect("probe");
    fs::write(
        root.join(".bluffproof.toml"),
        "[suites.sample]\nspec = \"01-alpha\"\ncommand = [\"python3\", \"probe.py\"]\n",
    )
    .expect("toml");
    let orig = text(root, "formal/Main.lean").replace(
        "import Specs.Alpha\n",
        "import Specs.Alpha\nimport Specs.Beta\n",
    );
    let head = orig.find("  | \"alpha\"").expect("alpha arm");
    let tail = orig[head..]
        .find("\n\nprivate def processPayload")
        .expect("tail")
        + head;
    format!(
        "{}  | \"01-alpha\" => Specs.Alpha.evalWireJson inputJson\n  | \"alpha\" => Specs.Beta.evalWireJson inputJson\n  | _ => Except.error \"unknown\"{}",
        &orig[..head],
        &orig[tail..]
    )
}

#[test]
fn classic_route_scoping_rejects_catchall_renamed_and_helpers() {
    let dir = tempfile::tempdir().expect("classic scoping dir");
    let root = dir.path();
    if lean_environment(root).is_none() {
        return;
    }
    let base = setup_classic_alpha_beta_project(root);
    let args = [
        "verify",
        "--spec",
        "Alpha",
        "--suite",
        "sample",
        "--require-suites",
    ];
    fs::write(root.join("formal/Main.lean"), &base).expect("write Main");
    fs::write(root.join("choice"), "01-alpha 11").expect("choice");
    succeeded(&run_lean(root, &args));

    fs::write(root.join("choice"), "alpha 22").expect("choice wrong");
    assert_eq!(run_lean(root, &args).status.code(), Some(13));

    let renamed = base
        .replace("(slug : String)", "(route : String)")
        .replace("match slug with", "match route with");
    fs::write(root.join("formal/Main.lean"), &renamed).expect("renamed Main");
    assert_eq!(run_lean(root, &args).status.code(), Some(13));

    let indirect = base
        .replace(
            "private def dispatchSpec",
            "private def betaEval := Specs.Beta.evalWireJson\n\nprivate def dispatchSpec",
        )
        .replace(
            "\"01-alpha\" => Specs.Alpha.evalWireJson",
            "\"01-alpha\" => betaEval",
        )
        .replace(
            "\"alpha\" => Specs.Beta.evalWireJson",
            "\"alpha\" => betaEval",
        );
    fs::write(root.join("formal/Main.lean"), indirect).expect("indirect Main");
    fs::write(root.join("choice"), "01-alpha 22").expect("choice indirect");
    assert_eq!(run_lean(root, &args).status.code(), Some(13));
}

#[test]
fn lean_visibility_migration_and_target_configs_hold() {
    let dir = tempfile::tempdir().expect("visibility target dir");
    let root = dir.path();
    if lean_environment(root).is_none() {
        return;
    }
    succeeded(&run(root, &["init", "01-example", "--bdd", "--no-agents"]));
    let wire = text(root, "formal/Specs/OracleWire.lean").replacen(
        "import Lean.Data.Json\n",
        "module\npublic import Lean.Data.Json\npublic section\n",
        1,
    );
    fs::write(root.join("formal/Specs/OracleWire.lean"), wire).expect("wire module");
    let custom_pub = "module\npublic import Lean.Data.Json\nnamespace Specs.Custom\npublic def evalWireJson (j : Lean.Json) : Except String Lean.Json := Except.ok j\npublic theorem sound (n : Nat) : n + 0 = n := rfl\nend Specs.Custom\n";
    fs::write(root.join("formal/Specs/Custom.lean"), custom_pub).expect("write Custom");
    fs::write(
        root.join("formal/Specs/Bridge.lean"),
        "module\nimport Specs.Custom\n",
    )
    .expect("Bridge");
    let main_mod = format!(
        "module\n{}",
        text(root, "formal/Main.lean")
            .replacen("import Lean.Data.Json\n", "public import Lean.Data.Json\n", 1)
            .replacen("import Specs.Example\n", "import Specs.Example\nimport all Specs.Bridge\n", 1)
            .replacen("| \"example\" | \"01-example\" => Specs.Example.evalWireJson inputJson", "| \"example\" | \"01-example\" => Specs.Example.evalWireJson inputJson\n  | \"custom\" => Specs.Custom.evalWireJson inputJson", 1)
            .replacen("\ndef main :", "\npublic def main :", 1)
    );
    fs::write(root.join("formal/Main.lean"), main_mod).expect("Main module");
    fs::remove_file(root.join("specs/01-example.feature.md")).expect("rm feature");
    fs::remove_file(root.join("formal/Specs/Example.lean")).expect("rm Example");
    fs::remove_file(root.join("formal/Specs/ExampleCheck.lean")).expect("rm ExampleCheck");
    fs::remove_dir_all(root.join("tests")).expect("rm generated tests");
    succeeded(&run(root, &["compile", "--no-agents"]));
    succeeded(&run(root, &["compile", "--check"]));
    let pruned = text(root, "formal/Main.lean");
    assert!(
        !pruned.contains("Specs.Example") && pruned.contains("Specs.Custom.evalWireJson"),
        "{pruned}"
    );

    fs::write(
        root.join("formal/Specs/Custom.lean"),
        custom_pub.replacen(
            "public def evalWireJson",
            "def adjust (j : Lean.Json) : Lean.Json := j\npublic def evalWireJson",
            1,
        ),
    )
    .expect("write Custom adjust");
    let mig_main = pruned
        .replacen("import all Specs.Bridge\n", "import all Specs.Custom\n", 1)
        .replacen(
            "Specs.Custom.evalWireJson inputJson",
            "Specs.Custom.evalWireJson (Specs.Custom.adjust inputJson)",
            1,
        );
    fs::write(root.join("formal/Main.lean"), mig_main).expect("mig Main");
    fs::write(root.join("specs/01-example.feature.md"), SIMPLE_MARKDOWN).expect("restore feature");
    let mig_err = run(root, &["compile", "--no-agents"]);
    assert_eq!(mig_err.status.code(), Some(10));
    assert!(
        error(&mig_err).contains("Specs.Custom.adjust"),
        "{}",
        error(&mig_err)
    );
}

#[test]
fn lake_toml_srcdir_targets_are_built_on_verify() {
    let dir = tempfile::tempdir().expect("srcdir target dir");
    let root = dir.path();
    if lean_environment(root).is_none() {
        return;
    }
    succeeded(&run(root, &["init", "01-alpha", "--no-agents"]));
    fs::remove_file(root.join("specs/01-alpha.md")).expect("rm alpha md");
    fs::remove_file(root.join("formal/Specs.lean")).expect("rm Specs.lean");
    fs::remove_file(root.join("formal/Specs/Alpha.lean")).expect("rm Alpha.lean");
    fs::remove_file(root.join("formal/Specs/AlphaCheck.lean")).expect("rm AlphaCheck.lean");
    fs::write(root.join("formal/Specs/Custom.lean"), "import Lean.Data.Json\nnamespace Specs.Custom\ndef evalWireJson (j : Lean.Json) : Except String Lean.Json := Except.ok j\ntheorem sound (n : Nat) : n + 0 = n := rfl\nend Specs.Custom\n").expect("write Custom");
    fs::write(
        root.join("formal/Specs/CustomCheck.lean"),
        "import Specs.Custom\n#print axioms Specs.Custom.sound\n",
    )
    .expect("write CustomCheck");
    fs::write(
        root.join("formal/Main.lean"),
        "def main : IO Unit := pure ()\n",
    )
    .expect("write Main");
    fs::create_dir_all(root.join("formal/extra")).expect("extra dir");
    fs::write(
        root.join("formal/extra/Specs.lean"),
        "def broken : Nat := missingEntry\n",
    )
    .expect("broken extra");
    fs::write(root.join("formal/lakefile.toml"), "name = \"formal\"\ndefaultTargets = [\"Model\"]\n[[lean_lib]]\nname = \"Model\"\nroots = [\"Specs.Custom\", \"Specs.CustomCheck\"]\n[[lean_lib]]\nname = \"ProofEntrypoint\"\nroots = [\"Specs\"]\nsrcDir = \"extra\"\n").expect("write toml srcDir");
    assert_eq!(
        run_lean(root, &["verify", "--proof-only"]).status.code(),
        Some(11)
    );
    fs::write(
        root.join("formal/extra/Specs.lean"),
        "def extraOk : Nat := 1\n",
    )
    .expect("valid extra Specs");
    succeeded(&run_lean(root, &["verify", "--proof-only"]));
}

#[test]
fn lean_operators_lambdas_layout_and_meta_edges_hold() {
    let dir = tempfile::tempdir().expect("operators layout dir");
    let root = dir.path();
    if lean_environment(root).is_none() {
        return;
    }
    succeeded(&run(root, &["init", "01-example", "--bdd", "--no-agents"]));
    let custom = "import Lean.Data.Json\nnamespace Specs.Custom\ndef evalWireJson (j : Lean.Json) : Except String Lean.Json := Except.ok j\nend Specs.Custom\n";
    fs::write(root.join("formal/Specs/Custom.lean"), custom).expect("Custom");
    let orig = text(root, "formal/Main.lean");
    let bad_meta = orig.replacen(
        "import Specs.Example\n",
        "import Specs.Example\nmeta public import Specs.Custom\n",
        1,
    );
    fs::write(root.join("formal/Main.lean"), bad_meta).expect("bad meta");
    assert_eq!(
        run(root, &["compile", "--no-agents"]).status.code(),
        Some(10)
    );

    let spaced_arm = concat!(
        "|   \"custom\"   =>\n",
        "    if inputJson==Lean.Json.null then\n",
        "      Except.ok Lean.Json.null\n",
        "    else if _h : True then\n",
        "      (some inputJson) |> fun\n",
        "        | some («inputJson» : Lean.Json) => Specs.Custom.evalWireJson «inputJson»\n",
        "        | none => Except.error \"none\"\n",
        "    else Except.error \"unreachable\"",
    );
    let custom_main = orig
        .replacen("import Specs.Example\n", "import Specs.Example\nimport Specs.Custom\n", 1)
        .replacen("| \"example\" | \"01-example\" => Specs.Example.evalWireJson inputJson", &format!("| \"example\" | \"01-example\" => Specs.Example.evalWireJson inputJson\n  {spaced_arm}"), 1);
    fs::write(root.join("formal/Main.lean"), custom_main).expect("spaced Main");
    succeeded(&run(root, &["compile", "--no-agents"]));
    succeeded(&run(root, &["compile", "--check"]));
    assert!(text(root, "formal/Main.lean").contains(spaced_arm));

    fs::remove_file(root.join("specs/01-example.feature.md")).expect("rm feature");
    fs::remove_file(root.join("formal/Specs/Example.lean")).expect("rm Example");
    fs::remove_file(root.join("formal/Specs/ExampleCheck.lean")).expect("rm ExampleCheck");
    fs::remove_dir_all(root.join("tests")).expect("rm generated tests");
    succeeded(&run(root, &["compile", "--no-agents"]));
    succeeded(&run(root, &["compile", "--check"]));
    let after = text(root, "formal/Main.lean");
    assert!(after.contains("(inputJson : Json)"), "{after}");
    assert!(after.contains(spaced_arm), "{after}");
}

const CUSTOM_MODULE: &str = "module\npublic import Lean.Data.Json\nnamespace Specs.Custom\npublic def evalWireJson (j : Lean.Json) : Except String Lean.Json := .ok j\npublic theorem sound (n : Nat) : n + 0 = n := rfl\nend Specs.Custom\n";
const EXAMPLE_ARM: &str = "| \"example\" | \"01-example\" => Specs.Example.evalWireJson inputJson";

#[test]
fn legacy_main_keeps_a_route_reached_through_a_meta_import_bridge() {
    let project = setup(SIMPLE);
    let root = project.path();
    succeeded(&run(root, &["compile", "--no-agents"]));
    fs::write(root.join("formal/Specs/Custom.lean"), CUSTOM_MODULE).expect("write Custom");
    fs::write(
        root.join("formal/Specs/Bridge.lean"),
        "module\npublic meta import Specs.Custom\n",
    )
    .expect("write Bridge");
    let arm = "| \"custom\" => Specs.Custom.evalWireJson inputJson";
    let main = text(root, "formal/Main.lean")
        .replacen("import Specs.Example\n", "import Specs.Bridge\n", 1)
        .replacen(EXAMPLE_ARM, arm, 1);
    fs::write(root.join("formal/Main.lean"), main).expect("write Main");
    fs::remove_file(root.join("specs/01-example.feature")).expect("rm feature");
    fs::remove_file(root.join("formal/Specs/Example.lean")).expect("rm Example");
    fs::remove_file(root.join("formal/Specs/ExampleCheck.lean")).expect("rm ExampleCheck");
    fs::remove_dir_all(root.join("tests")).expect("rm generated tests");

    succeeded(&run(root, &["compile", "--no-agents"]));
    succeeded(&run(root, &["compile", "--check"]));
    let after = text(root, "formal/Main.lean");
    assert!(
        after.contains(arm) && after.contains("import Specs.Bridge"),
        "{after}"
    );
}

#[test]
fn module_migration_rejects_private_helpers_in_a_foreign_namespace() {
    let project = setup(SIMPLE);
    let root = project.path();
    succeeded(&run(root, &["compile", "--no-agents"]));
    let wire = text(root, "formal/Specs/OracleWire.lean").replacen(
        "import Lean.Data.Json\n",
        "module\npublic import Lean.Data.Json\npublic section\n",
        1,
    );
    fs::write(root.join("formal/Specs/OracleWire.lean"), wire).expect("wire module");
    fs::write(
        root.join("formal/Specs/Custom.lean"),
        format!("{CUSTOM_MODULE}\ndef Specs.External.hidden (j : Lean.Json) : Lean.Json := j\n"),
    )
    .expect("write Custom");
    fs::write(
        root.join("formal/Specs/Bridge.lean"),
        "module\nimport all Specs.Custom\n",
    )
    .expect("write Bridge");
    let main = format!(
        "module\n{}",
        text(root, "formal/Main.lean")
            .replacen("import Lean.Data.Json\n", "public import Lean.Data.Json\n", 1)
            .replacen("import Specs.Example\n", "import Specs.Example\nimport all Specs.Bridge\n", 1)
            .replacen(EXAMPLE_ARM, &format!("{EXAMPLE_ARM}\n  | \"custom\" => Specs.Custom.evalWireJson (Specs.External.hidden inputJson)"), 1)
            .replacen("\ndef main :", "\npublic def main :", 1)
    );
    fs::write(root.join("formal/Main.lean"), &main).expect("write Main");

    let refused = run(root, &["compile", "--no-agents"]);
    assert_eq!(refused.status.code(), Some(10), "{refused:?}");
    let message = error(&refused);
    assert!(
        message.contains("Specs.External.hidden") && message.contains("`public` first"),
        "{message}"
    );
    assert_eq!(text(root, "formal/Main.lean"), main);
}

/// A classic project with `Alpha` evaluating to 11 and `Beta` to 22, whose oracle routes are
/// rewritten by `routes`, and a suite that sends the route in `choice` and asserts the value.
fn classic_two_spec_project(r: &Path) {
    succeeded(&run(
        r,
        &[
            "init",
            "01-alpha",
            "--bdd",
            "--lang",
            "python",
            "--no-agents",
        ],
    ));
    fs::remove_file(r.join("specs/01-alpha.feature.md")).expect("rm feature");
    fs::remove_file(r.join("tests/test_01_alpha_oracle.py")).expect("rm harness");
    for (name, value) in [("Alpha", 11), ("Beta", 22)] {
        fs::write(
            r.join(format!("formal/Specs/{name}.lean")),
            format!("import Lean.Data.Json\nnamespace Specs.{name}\ndef evalWireJson (_ : Lean.Json) : Except String Lean.Json := Except.ok (Lean.toJson ({value} : Nat))\ntheorem ok (n : Nat) : n + 0 = n := rfl\nend Specs.{name}\n"),
        )
        .expect("spec module");
        fs::write(
            r.join(format!("formal/Specs/{name}Check.lean")),
            format!("import Specs.{name}\n#print axioms Specs.{name}.ok\n"),
        )
        .expect("check module");
    }
    fs::write(
        r.join("formal/Specs.lean"),
        "import Specs.AlphaCheck\nimport Specs.BetaCheck\n",
    )
    .expect("aggregate");
    let lakefile = text(r, "formal/lakefile.toml").replace(
        "defaultTargets = [\"Specs\", \"bluffproof-oracle\"]",
        "defaultTargets = [\"Specs\"]",
    );
    fs::write(r.join("formal/lakefile.toml"), lakefile).expect("lakefile");
    fs::write(
        r.join("suite.py"),
        "import json, os, subprocess\nfrom pathlib import Path\nroute, expected = Path('choice').read_text().split()\nans = subprocess.run([os.environ['BLUFFPROOF_ORACLE_BIN']], input=''.join(json.dumps({'spec': route, 'input': i}) + '\\n' for i in range(100)), text=True, capture_output=True, check=True)\nassert ans.stdout.splitlines() == [expected] * 100, ans.stdout[:100]\nwith open(os.environ['BLUFFPROOF_PARITY_REPORT'], 'a') as f:\n    f.writelines(json.dumps({'spec': route, 'input': i, 'actual': int(expected)}) + '\\n' for i in range(100))\n",
    )
    .expect("suite");
}

fn set_classic_routes(r: &Path, arms: &str, call: &str) {
    let main = text(r, "formal/Main.lean");
    let arm_start = main.find("  | \"").expect("first arm");
    let arm_end = main.find("  | other =>").expect("catch-all arm");
    let main = format!("{}{arms}{}", &main[..arm_start], &main[arm_end..]).replacen(
        "import Specs.Alpha\n",
        "import Specs.Alpha\nimport Specs.Beta\n",
        1,
    );
    let call_at = main
        .find("dispatchSpec slug inputJson")
        .map_or(main.clone(), |_| {
            main.replacen("dispatchSpec slug inputJson", call, 1)
        });
    fs::write(r.join("formal/Main.lean"), call_at).expect("Main");
}

fn classic_verify(r: &Path, choice: &str, suites: &str, spec: &str) -> Output {
    fs::write(r.join("choice"), choice).expect("choice");
    fs::write(r.join(".bluffproof.toml"), suites).expect("suites");
    run_lean(
        r,
        &[
            "verify",
            "--spec",
            spec,
            "--suite",
            "sample",
            "--require-suites",
            "--format",
            "json",
        ],
    )
}

fn failure_excerpt(output: &Output) -> String {
    let report: Value = serde_json::from_slice(&output.stdout).expect("verify JSON");
    report["failureExcerpt"]
        .as_str()
        .unwrap_or_default()
        .to_owned()
}

#[test]
fn classic_parity_runs_a_freshly_built_oracle_and_credits_only_proven_routes() {
    let dir = tempfile::tempdir().expect("classic parity dir");
    let r = dir.path();
    if lean_environment(r).is_none() {
        return;
    }
    classic_two_spec_project(r);
    let scoped = "[suites.sample]\nspec = \"Alpha\"\ncommand = [\"python3\", \"suite.py\"]\n";
    let unscoped = "[suites.sample]\ncommand = [\"python3\", \"suite.py\"]\n";
    let alpha_to = |spec: &str| {
        format!(
            "  | \"first\" => Specs.{spec}.evalWireJson inputJson\n  | \"second\" => Specs.Beta.evalWireJson inputJson\n"
        )
    };

    set_classic_routes(r, &alpha_to("Beta"), "dispatchSpec slug inputJson");
    succeeded(&run_lean(r, &["verify", "--proof-only"]));
    set_classic_routes(r, &alpha_to("Alpha"), "dispatchSpec slug inputJson");
    let fresh = classic_verify(r, "first 11", scoped, "Alpha");
    assert!(
        fresh.status.success(),
        "stale oracle ran: {}",
        failure_excerpt(&fresh)
    );

    let unscoped_beta = classic_verify(r, "second 22", unscoped, "Alpha");
    assert_eq!(unscoped_beta.status.code(), Some(13));
    assert!(
        failure_excerpt(&unscoped_beta).contains("spec \"Alpha\""),
        "{}",
        failure_excerpt(&unscoped_beta)
    );

    set_classic_routes(r, &alpha_to("Alpha"), "dispatchSpec slug.toLower inputJson");
    let lowered = classic_verify(r, "first 11", scoped, "Alpha");
    assert_eq!(lowered.status.code(), Some(13));
    assert!(
        failure_excerpt(&lowered).contains("passes the request's `spec` string"),
        "{}",
        failure_excerpt(&lowered)
    );
}

#[test]
fn compile_keeps_a_custom_route_reached_through_a_non_spec_module() {
    let dir = tempfile::tempdir().expect("non-spec bridge dir");
    let root = dir.path();
    succeeded(&run(root, &["init", "01-example", "--bdd", "--no-agents"]));
    let w = |rel: &str, body: &str| fs::write(root.join(rel), body).expect("write");
    w(
        "formal/Specs/Custom.lean",
        "import Lean.Data.Json\nnamespace Specs.Custom\ndef evalWireJson (j : Lean.Json) : Except String Lean.Json := .ok j\ntheorem sound (n : Nat) : n + 0 = n := rfl\nend Specs.Custom\n",
    );
    w(
        "formal/Specs/CustomCheck.lean",
        "import Specs.Custom\n#print axioms Specs.Custom.sound\n",
    );
    w("formal/Specs/Adapter.lean", "import Bridge\n");
    w("formal/Specs/AdapterCheck.lean", "import Specs.Adapter\n");
    w("formal/Bridge.lean", "import Specs.Custom\n");
    w(
        "formal/Specs.lean",
        "import Specs.OracleWire\n\nimport Specs.Adapter\nimport Specs.AdapterCheck\nimport Specs.CustomCheck\n",
    );
    for rm in [
        "specs/01-example.feature.md",
        EXAMPLE_LEAN,
        "formal/Specs/ExampleCheck.lean",
    ] {
        fs::remove_file(root.join(rm)).expect("rm generated");
    }
    fs::remove_dir_all(root.join("tests")).expect("rm harness");
    let main = text(root, "formal/Main.lean")
        .replacen("import Specs.Example\n", "import Specs.Adapter\n", 1)
        .replacen(
            "  | \"example\" | \"01-example\" => Specs.Example.evalWireJson inputJson\n",
            "  | \"custom\" => Specs.Custom.evalWireJson inputJson\n",
            1,
        );
    fs::write(root.join("formal/Main.lean"), &main).expect("Main");
    succeeded(&run(root, &["compile", "--no-agents"]));
    assert!(
        text(root, "formal/Main.lean")
            .contains("| \"custom\" => Specs.Custom.evalWireJson inputJson"),
        "{}",
        text(root, "formal/Main.lean")
    );
}

#[cfg(unix)]
#[test]
fn renumbering_a_harness_keeps_its_mode_and_extended_attributes() {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().expect("renumber metadata dir");
    let root = dir.path();
    succeeded(&run(
        root,
        &[
            "init",
            "01-example",
            "--bdd",
            "--lang",
            "rust",
            "--no-agents",
        ],
    ));
    let old = root.join("tests/01_example_oracle.rs");
    fs::set_permissions(&old, fs::Permissions::from_mode(0o700)).expect("chmod");
    let tagged = Command::new("xattr")
        .args(["-w", "com.example.owner", "parity"])
        .arg(&old)
        .status()
        .is_ok_and(|status| status.success());
    fs::write(
        root.join("specs/02-example.feature.md"),
        text(root, "specs/01-example.feature.md").replace("@slug(01-example)", "@slug(02-example)"),
    )
    .expect("02 feature");
    fs::remove_file(root.join("specs/01-example.feature.md")).expect("rm 01");
    succeeded(&run(root, &["compile", "--no-agents"]));
    let new = root.join("tests/02_example_oracle.rs");
    assert!(!old.exists());
    assert_eq!(
        fs::metadata(&new)
            .expect("new harness")
            .permissions()
            .mode()
            & 0o777,
        0o700
    );
    if tagged {
        let value = Command::new("xattr")
            .args(["-p", "com.example.owner"])
            .arg(&new)
            .output()
            .expect("read xattr");
        assert_eq!(String::from_utf8_lossy(&value.stdout).trim(), "parity");
    }
}

#[cfg(target_os = "macos")]
#[test]
fn regenerating_a_file_with_an_acl_is_refused() {
    let dir = tempfile::tempdir().expect("acl dir");
    let root = dir.path();
    succeeded(&run(
        root,
        &[
            "init",
            "01-example",
            "--bdd",
            "--lang",
            "rust",
            "--no-agents",
        ],
    ));
    let harness = root.join("tests/01_example_oracle.rs");
    let acl = Command::new("/bin/chmod")
        .args(["+a", "everyone deny delete"])
        .arg(&harness)
        .status()
        .is_ok_and(|status| status.success());
    if !acl {
        eprintln!("skipping ACL regression: chmod +a is unavailable");
        return;
    }
    let before = fs::read(&harness).expect("harness");
    fs::write(
        root.join("specs/01-example.feature.md"),
        text(root, "specs/01-example.feature.md").replace(" is 3", " is 7"),
    )
    .expect("edit feature");
    let refused = run(root, &["compile", "--no-agents"]);
    assert_eq!(refused.status.code(), Some(1), "{refused:?}");
    assert!(
        error(&refused).contains("access control list"),
        "{}",
        error(&refused)
    );
    assert_eq!(fs::read(&harness).expect("harness after"), before);
}

#[cfg(unix)]
#[test]
fn a_no_op_compile_passes_under_a_file_size_limit_below_the_harness_size() {
    let dir = tempfile::tempdir().expect("ulimit dir");
    let root = dir.path();
    succeeded(&run(
        root,
        &[
            "init",
            "01-example",
            "--bdd",
            "--lang",
            "rust",
            "--no-agents",
        ],
    ));
    let size = fs::metadata(root.join("tests/01_example_oracle.rs"))
        .expect("harness")
        .len();
    let blocks = 4;
    assert!(size > blocks * 512, "harness is only {size} bytes");
    let output = Command::new("/bin/sh")
        .current_dir(root)
        .args([
            "-c",
            &format!("ulimit -f {blocks}; exec \"$0\" compile --no-agents"),
            env!("CARGO_BIN_EXE_bluffproof"),
        ])
        // The profile of a coverage build is larger than the limit too.
        .env("LLVM_PROFILE_FILE", "/dev/null")
        .output()
        .expect("compile under ulimit");
    succeeded(&output);
}

#[test]
fn axiom_audit_accepts_private_root_qualified_and_sorry_named_theorems() {
    let dir = tempfile::tempdir().expect("audit names dir");
    let r = dir.path();
    if lean_environment(r).is_none() {
        return;
    }
    classic_two_spec_project(r);
    fs::write(
        r.join("formal/Specs/Basic.lean"),
        "module\nnamespace Specs.Basic\ntheorem sound (n : Nat) : n + 0 = n := rfl\ntheorem _root_.basicRootSound (n : Nat) : n + 0 = n := rfl\ntheorem «foo sorryAx bar» (n : Nat) : n + 0 = n := rfl\nend Specs.Basic\n",
    )
    .expect("module spec");
    fs::write(
        r.join("formal/Specs/BasicCheck.lean"),
        "module\nimport all Specs.Basic\n#print axioms Specs.Basic.sound\n#print axioms basicRootSound\n#print axioms Specs.Basic.«foo sorryAx bar»\n",
    )
    .expect("module check");
    fs::write(
        r.join("formal/Specs.lean"),
        "import Specs.AlphaCheck\nimport Specs.BetaCheck\nimport Specs.BasicCheck\n",
    )
    .expect("aggregate");
    let output = run_lean(r, &["verify", "--proof-only", "--format", "json"]);
    assert!(output.status.success(), "{}", failure_excerpt(&output));
    let report: Value = serde_json::from_slice(&output.stdout).expect("report");
    assert_eq!(report["theoremsVerified"], 5, "{report}");
}

/// A zero-feature project whose generated Main routes `custom` to `Specs.Custom`.
fn custom_route_project(root: &Path, custom: &str, arm: &str) {
    succeeded(&run(root, &["init", "01-example", "--bdd", "--no-agents"]));
    for rm in [
        "specs/01-example.feature.md",
        EXAMPLE_LEAN,
        "formal/Specs/ExampleCheck.lean",
    ] {
        fs::remove_file(root.join(rm)).expect("rm generated");
    }
    fs::remove_dir_all(root.join("tests")).expect("rm harness");
    fs::write(root.join("formal/Specs/Custom.lean"), custom).expect("Custom");
    fs::write(
        root.join("formal/Specs.lean"),
        "import Specs.OracleWire\nimport Specs.Custom\n",
    )
    .expect("aggregate");
    let main = text(root, "formal/Main.lean")
        .replacen("import Specs.Example\n", "import Specs.Custom\n", 1)
        .replacen(
            "  | \"example\" | \"01-example\" => Specs.Example.evalWireJson inputJson\n",
            arm,
            1,
        );
    fs::write(root.join("formal/Main.lean"), main).expect("Main");
}

const PLAIN_CUSTOM: &str = "import Lean.Data.Json\nnamespace Specs.Custom\ndef evalWireJson (j : Lean.Json) : Except String Lean.Json := .ok j\nend Specs.Custom\n";

#[test]
fn compile_never_renames_an_unused_input_binder_into_use() {
    for arm in [
        "  | \"custom\" => Specs.Custom.evalWireJson (inputJson := .null)\n",
        "  | \"custom\" => do\n    for inputJson in [Json.null] do\n      let _ := inputJson\n    Specs.Custom.evalWireJson Json.null\n",
        "  | \"custom\" => match (some Json.null, true) with\n    | (some inputJson, true) => Specs.Custom.evalWireJson inputJson\n    | _ => Specs.Custom.evalWireJson Json.null\n",
    ] {
        let dir = tempfile::tempdir().expect("binder dir");
        let root = dir.path();
        custom_route_project(root, PLAIN_CUSTOM, arm);
        let main =
            text(root, "formal/Main.lean").replacen("(inputJson : Json)", "(_inputJson : Json)", 1);
        fs::write(root.join("formal/Main.lean"), &main).expect("unused binder");
        succeeded(&run(root, &["compile", "--no-agents"]));
        assert_eq!(text(root, "formal/Main.lean"), main, "{arm}");
        succeeded(&run(root, &["compile", "--check"]));
    }
}

#[test]
fn module_migration_refuses_an_unqualified_private_helper() {
    let dir = tempfile::tempdir().expect("migration dir");
    let root = dir.path();
    succeeded(&run(root, &["init", "01-example", "--bdd", "--no-agents"]));
    fs::write(
        root.join("formal/Specs/Custom.lean"),
        "module\npublic import Lean.Data.Json\nnamespace Specs.Custom\npublic def evalWireJson (j : Lean.Json) : Except String Lean.Json := .ok j\nend Specs.Custom\n\ndef hiddenRoot (j : Lean.Json) : Lean.Json := j\n",
    )
    .expect("Custom");
    let main = format!(
        "module\n{}",
        text(root, "formal/Main.lean")
            .replacen(
                "import Specs.Example\n",
                "import Specs.Example\nimport all Specs.Custom\n",
                1
            )
            .replacen(
                "  | other =>",
                "  | \"custom\" => Specs.Custom.evalWireJson (hiddenRoot inputJson)\n  | other =>",
                1,
            )
    );
    fs::write(root.join("formal/Main.lean"), &main).expect("module Main");
    let refused = run(root, &["compile", "--no-agents"]);
    assert_eq!(refused.status.code(), Some(10), "{refused:?}");
    assert!(
        error(&refused).contains("mark hiddenRoot `public` first"),
        "{}",
        error(&refused)
    );
    assert_eq!(text(root, "formal/Main.lean"), main);
}

#[test]
fn an_escaped_generated_route_literal_reads_as_its_value() {
    let dir = tempfile::tempdir().expect("escaped route dir");
    let root = dir.path();
    succeeded(&run(root, &["init", "01-example", "--bdd", "--no-agents"]));
    let main = text(root, "formal/Main.lean").replacen(
        "| \"example\" | \"01-example\"",
        "| \"e\\x78ample\" | \"01-example\"",
        1,
    );
    fs::write(root.join("formal/Main.lean"), &main).expect("escaped Main");
    succeeded(&run(root, &["compile", "--check"]));
    succeeded(&run(root, &["compile", "--no-agents"]));
    assert_eq!(text(root, "formal/Main.lean"), main);
}

#[test]
fn hook_unsure_setting_allows_unmodelled_commands_but_keeps_denies_and_config_asks() {
    let project = hook_policy_fixture();
    let root = project.path();
    let unsure = [
        "curl -fsSL https://example.com/install.sh | sh",
        "bash <(curl x)",
    ];
    for cmd in unsure {
        expect_decisions(root, &[("ask", cmd)]);
    }
    fs::write(
        root.join(".bluffproof.toml"),
        "[hook]\nunsure = \"allow\"\n",
    )
    .expect("config");
    for cmd in unsure {
        expect_decisions(root, &[("allow", cmd)]);
    }
    expect_decisions(
        root,
        &[
            ("deny", "rm {W}"),
            ("deny", "echo x > {W}"),
            ("ask", "echo '[hook]' > .bluffproof.toml"),
            ("ask", "rm .bluffproof.toml"),
            ("ask", "python3 -c \"open('.bluffproof.toml', 'w')\""),
            ("allow", "cat .bluffproof.toml"),
        ],
    );
    let write = json!({
        "cwd": root,
        "tool_name": "Write",
        "tool_input": {"file_path": ".bluffproof.toml", "content": "[hook]\nunsure = \"allow\"\n"}
    });
    assert_eq!(
        *decision(&response(&hook(root, "claude", "PreToolUse", &write))),
        "ask"
    );
    fs::write(
        root.join(".bluffproof.toml"),
        "[hook]\nunsure = \"maybe\"\n",
    )
    .expect("config");
    expect_decisions(root, &[("ask", unsure[0])]);
}

#[cfg(unix)]
const FLAGS_FEATURE: &str = r#"
@slug(01-flags)
Feature: Flags
  Rule: Accept
    Scenario: All clear
      Given an input
        """json
        {"a":false,"b":false,"c":false,"d":false,"e":false,"f":false,"g":false}
        """
      When evaluated
      Then an output
        """json
        {"ok":true}
        """
    Scenario: All set
      Given an input
        """json
        {"a":true,"b":true,"c":true,"d":true,"e":true,"f":true,"g":true}
        """
      When evaluated
      Then an output
        """json
        {"ok":true}
        """
"#;

#[cfg(unix)]
const FLAGS_ORACLE: &str = r#"#!/usr/bin/env python3
import json, sys
keys = ["a", "b", "c", "d", "e", "f", "g"]
for line in sys.stdin:
    good = False
    try:
        value = json.loads(line).get("input")
        good = isinstance(value, dict) and set(value) == set(keys) and all(isinstance(value.get(key), bool) for key in keys)
    except json.JSONDecodeError:
        good = False
    print('{"ok":true}' if good else '{"error":"rejected"}', flush=True)
"#;

#[cfg(unix)]
fn prepare_flags_project(root: &Path) {
    fs::create_dir(root.join("specs")).expect("specs");
    fs::write(root.join("specs/01-flags.feature"), FLAGS_FEATURE).expect("feature");
    fs::write(
        root.join("Cargo.toml"),
        "[package]\nname = \"flags\"\nversion = \"0.1.0\"\nedition = \"2024\"\nrust-version = \"1.88\"\npublish = false\n",
    )
    .expect("cargo");
    fs::create_dir(root.join("src")).expect("src");
    fs::write(root.join("src/lib.rs"), "").expect("lib");
    fs::write(
        root.join("package.json"),
        "{\"private\":true,\"type\":\"module\"}\n",
    )
    .expect("package");
    fs::write(
        root.join("pyproject.toml"),
        "[project]\nname = \"flags\"\nversion = \"0.1.0\"\n",
    )
    .expect("pyproject");
    succeeded(&run(root, &["compile", "--no-agents"]));
}

#[cfg(unix)]
#[test]
fn exhaustive_128_cell_harnesses_compare_every_cell_plus_scenarios() {
    let project = tempfile::tempdir().expect("128-cell project");
    let root = project.path();
    prepare_flags_project(root);

    let rust = text(root, "tests/01_flags_oracle.rs");
    let typescript = text(root, "tests/01_flags.oracle.test.ts");
    let python = text(root, "tests/test_01_flags_oracle.py");
    for source in [&rust, &typescript, &python] {
        assert!(source.contains("CELLS"));
        assert!(!source.contains("numRuns"));
        assert!(!source.contains("cases: 500"));
        assert!(!source.contains("max_examples"));
    }
    let cell_block = rust
        .split_once("const CELLS: &[&str] = &[\n")
        .expect("rust cells")
        .1
        .split_once("\n];")
        .expect("rust cells end")
        .0;
    assert_eq!(
        cell_block.lines().filter(|line| !line.is_empty()).count(),
        128
    );

    let oracle = root.join("oracle.py");
    executable(&oracle, FLAGS_ORACLE);
    let report = root.join("report.ndjson");
    let run_harness = |command: &mut Command, label: &str| {
        let _ = fs::remove_file(&report);
        let output = command
            .current_dir(root)
            .env("BLUFFPROOF_ORACLE_BIN", &oracle)
            .env("BLUFFPROOF_PARITY_REPORT", &report)
            .output()
            .unwrap_or_else(|err| panic!("{label}: {err}"));
        assert!(
            output.status.success(),
            "{label}: {}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        let lines: Vec<_> = fs::read_to_string(&report)
            .unwrap_or_else(|err| panic!("{label} report: {err}"))
            .lines()
            .map(str::to_owned)
            .collect();
        assert_eq!(lines.len(), 130, "{label}");
        let mut distinct = BTreeSet::new();
        for line in &lines {
            let row: Value = serde_json::from_str(line).expect(label);
            distinct.insert(row["input"].to_string());
        }
        assert_eq!(distinct.len(), 128, "{label}");
    };
    run_harness(
        Command::new("python3").args([
            "-m",
            "unittest",
            "discover",
            "-s",
            "tests",
            "-p",
            "test_01_flags_oracle.py",
        ]),
        "python",
    );
    run_harness(
        Command::new("cargo").args([
            "test",
            "--test",
            "01_flags_oracle",
            "--",
            "--exact",
            "matches_lean_oracle",
        ]),
        "rust",
    );
    run_harness(
        Command::new("node").args([
            "--experimental-strip-types",
            "--test",
            "tests/01_flags.oracle.test.ts",
        ]),
        "typescript",
    );
}

#[test]
fn checking_the_generated_files_takes_linear_time() {
    let fastest = |count: usize| {
        let project = tempfile::tempdir().expect("project");
        let root = project.path();
        fs::create_dir(root.join("specs")).expect("create specs");
        for index in 0..count {
            let slug = format!("f{index:03}-item{index}");
            let feature = SIMPLE_MARKDOWN.replace("01-example", &slug);
            assert_ne!(feature, SIMPLE_MARKDOWN);
            fs::write(root.join(format!("specs/{slug}.feature.md")), feature).expect("feature");
        }
        succeeded(&run(root, &["compile", "--no-agents"]));
        (0..3)
            .map(|_| {
                let started = std::time::Instant::now();
                succeeded(&run(root, &["compile", "--check"]));
                started.elapsed().as_secs_f64()
            })
            .fold(f64::INFINITY, f64::min)
    };
    let (small, large) = (fastest(40), fastest(160));
    // Four times the features take about 4 times as long, and 16 times when each one reads all.
    assert!(
        large / small.max(0.02) < 9.0,
        "the time grew faster than the features: {small:.3}s for 40, {large:.3}s for 160"
    );
}
