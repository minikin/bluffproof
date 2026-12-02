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
    assert_eq!(check.status.code(), Some(1));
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
    assert_eq!(drift.status.code(), Some(1));
    assert!(error(&drift).contains("out of sync"));
    let missing_markers = run(root, &["compile", "--no-agents"]);
    assert_eq!(missing_markers.status.code(), Some(1));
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
    assert!(text(root, "tests/01_example_oracle.rs").contains("0..1_000"));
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
    assert!(root.join("specs/new-feature.feature").is_file());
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

#[cfg(unix)]
fn executable(path: &Path, content: &str) {
    use std::os::unix::fs::PermissionsExt;
    fs::write(path, content).expect("write test program");
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).expect("make executable");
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
        assert_eq!(output.status.code(), Some(1), "{output:?}");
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
    assert_eq!(run(root, &["agents", "--check"]).status.code(), Some(1));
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
        "python3 -c 'from pathlib import Path; print(Path(\"specs/01-example.feature\").read_text())'",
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
    assert_eq!(output.status.code(), Some(1), "{output:?}");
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

#[cfg(unix)]
#[test]
fn session_baseline_survives_clean_git_status_and_tracks_linked_project_inputs() {
    use std::os::unix::fs::symlink;

    let project = setup(SIMPLE);
    let root = project.path();
    let tools = root.join("tools");
    fs::create_dir_all(&tools).expect("create tool directory");
    executable(&tools.join("git"), "#!/bin/sh\n[ \"$1\" = status ]\n");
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

    let payload = json!({"cwd": root});
    let stop = || {
        response(&run_hook(
            cli(root).env("PATH", &tools),
            "claude",
            "Stop",
            &payload,
        ))
    };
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
        assert_eq!(stop()["decision"], "block", "{}", path.display());
        fs::write(path, "before").expect("restore verification input");
        assert_eq!(stop(), json!({}));
    }
    fs::remove_file(root.join("crates/dangling")).expect("remove original dangling link");
    symlink("another-missing-file", root.join("crates/dangling")).expect("change link target");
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
    let tools = root.join("tools");
    fs::create_dir(&tools).expect("create tools folder");
    executable(
        &tools.join("git"),
        "#!/bin/sh\nprintf ' M src/model.rs\\n'\n",
    );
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
    });
    let file = root.join("formal/.lake/bluffproof-verified.json");
    let stop = || {
        response(&run_hook(
            cli(root).env("PATH", &tools),
            "claude",
            "Stop",
            &payload,
        ))
    };
    stamp["mode"] = json!("proof_only");
    fs::write(&file, stamp.to_string()).expect("write proof-only stamp");
    assert_eq!(stop()["decision"], "block");
    stamp["mode"] = json!("require_suites");
    fs::write(file, stamp.to_string()).expect("write parity stamp");
    assert_eq!(stop(), json!({}));
}

fn workspace_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
}

fn lean_environment(root: &Path) -> Option<Command> {
    let mut command = cli(root);
    let local = workspace_root().join(".elan");
    let bin = local.join("bin/lake");
    if bin.is_file() {
        let paths = std::env::var_os("PATH").unwrap_or_default();
        let paths = std::iter::once(local.join("bin")).chain(std::env::split_paths(&paths));
        command.env("ELAN_HOME", local.clone());
        command.env(
            "PATH",
            std::env::join_paths(paths).expect("Lean toolchain PATH"),
        );
    } else if !Command::new("lake")
        .arg("--version")
        .output()
        .is_ok_and(|output| output.status.success())
    {
        eprintln!("skipping real Lean regression: lake is unavailable");
        return None;
    }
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
        assert_eq!(output.status.code(), Some(1), "{theorem}: {report}");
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
    time.sleep(20)
os.makedirs("target", exist_ok=True)
with open("target/oracle-eof", "a", encoding="utf-8") as marker:
    marker.write("EOF\n")
"#;

#[cfg(unix)]
fn supports_typescript() -> bool {
    Command::new("node")
        .args(["-e", "process.exit(process.features.typescript ? 0 : 1)"])
        .output()
        .is_ok_and(|output| output.status.success())
}

#[cfg(unix)]
#[test]
fn verify_reports_expected_then_actual_in_all_languages_and_requires_clean_oracle_eof() {
    let project = setup(SIMPLE);
    let root = project.path();
    let Some(mut lean) = lean_environment(root) else {
        return;
    };
    if !supports_typescript() || Command::new("python3").arg("--version").output().is_err() {
        eprintln!("skipping polyglot regression: Node with TypeScript and Python 3 are required");
        return;
    }
    install_parity_fixtures(root);
    let oracle = root.join("oracle's executable");
    executable(&oracle, FIXTURE_ORACLE);
    lean.env("BLUFFPROOF_ORACLE_BIN", &oracle)
        .env("__BLUFFPROOF_REAL_ORACLE", "obsolete")
        .env("__BLUFFPROOF_ORACLE_REPLIES", "obsolete")
        .env_remove("FIXTURE_ORACLE_MODE")
        .args(["verify", "--require-suites", "--format", "json"]);
    let passed = lean.output().expect("verify clean shutdown");
    succeeded(&passed);
    let report: Value = serde_json::from_slice(&passed.stdout).expect("read parity evidence");
    for suite in report["suites"]
        .as_array()
        .expect("polyglot suite evidence")
    {
        assert_eq!(suite["comparisonMode"], "suite_reported", "{suite}");
        assert_eq!(suite["suiteReportedComparisons"], 1001, "{suite}");
        assert_eq!(suite["oracleReplies"], 1001, "{suite}");
    }
    assert_eq!(text(root, "target/oracle-eof"), "EOF\nEOF\nEOF\n");

    for (mode, expected) in [
        ("nonzero", "oracle exited unsuccessfully"),
        ("timeout", "within 5 seconds"),
    ] {
        lean.env("FIXTURE_ORACLE_MODE", mode);
        let failed = lean.output().expect("verify unsuccessful shutdown");
        assert_eq!(failed.status.code(), Some(1), "{failed:?}");
        let report: Value = serde_json::from_slice(&failed.stdout).expect("parity report");
        let suites = report["suites"].as_array().expect("all suites reported");
        assert_eq!(suites.len(), 3);
        for suite in suites {
            assert_eq!(suite["passed"], false);
            assert!(
                suite["detail"]
                    .as_str()
                    .expect("shutdown error")
                    .contains(expected),
                "{suite}"
            );
        }
    }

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
    assert_eq!(failed.status.code(), Some(1), "{failed:?}");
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
    if !dependencies.join("fast-check/package.json").is_file()
        || !dependencies.join(".bin/tsc").is_file()
    {
        eprintln!("skipping TypeScript type check: install the workspace Node dependencies first");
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
    assert!(generated.contains("fc.asyncProperty(arbitrary(SCHEMA), compare)"));
    assert!(generated.contains("fc.array(arbitrary(shape[0])"));
    assert!(generated.contains("fc.record("));
    assert!(generated.contains("fc.constantFrom(...shape.$enum)"));
    assert!(!generated.contains("function random("));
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
            assert_eq!(check.status.code(), Some(1), "{begin}, {outer}");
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
    let tools = root.join("tools");
    fs::create_dir(&tools).expect("create git fixture directory");
    executable(&tools.join("git"), "#!/bin/sh\n[ \"$1\" = status ]\n");
    let stop = |key| {
        run_hook(
            cli(root).env("PATH", &tools),
            "codex",
            "Stop",
            &json!({"threadId": key}),
        )
    };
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
    fs::create_dir(container.path().join(".git")).expect("mark Git worktree");
    let root = &container.path().join("project");
    fs::create_dir_all(root.join("specs")).expect("create nested project's specs");
    fs::write(root.join("specs/01-example.feature"), SIMPLE).expect("write fixture");
    let tools = root.join("tools");
    let modules = root.join("mypkg");
    fs::create_dir(&tools).expect("create git fixture directory");
    fs::create_dir(&modules).expect("create flat Python package");
    executable(
        &tools.join("git"),
        "#!/bin/sh\nprintf ' M project/docs/example.md\\000?? project/.claude/settings.json\\000'\n",
    );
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
    succeeded(&hook(root, "codex", "SessionStart", &json!({})));
    let stop = || run_hook(cli(root).env("PATH", &tools), "codex", "Stop", &json!({}));
    succeeded(&stop());
    for path in &paths {
        fs::write(path, "after").expect("modify a verification input");
        assert_eq!(stop().status.code(), Some(2), "{}", path.display());
        fs::write(path, "before").expect("restore verification input");
        succeeded(&stop());
    }
    executable(
        &tools.join("git"),
        "#!/bin/sh\nprintf '?? project/mypkg/new.py\\000'\n",
    );
    // Refresh the baseline in a separate session, leaving only git's workspace signal.
    succeeded(&hook(
        root,
        "codex",
        "SessionStart",
        &json!({"sessionId": "new"}),
    ));
    let stop = run_hook(
        cli(root).env("PATH", &tools),
        "codex",
        "Stop",
        &json!({"sessionId": "new"}),
    );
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
        assert_eq!(check.status.code(), Some(1), "{check:?}");
        assert!(error(&check).contains(path), "{check:?}");
        if let Some(mut lean) = lean_environment(root) {
            let output = lean
                .args(["verify", "--proof-only", "--format", "json"])
                .output()
                .expect("verify entrypoint");
            assert_eq!(output.status.code(), Some(1), "{output:?}");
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
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(error(&output).contains("shadows the generated evaluate reference"));
        if let Some(mut lean) = lean_environment(root) {
            let output = lean
                .args(["verify", "--proof-only", "--format", "json"])
                .output()
                .expect("verify shadowed model");
            let report: Value =
                serde_json::from_slice(&output.stdout).expect("read discovery report");
            assert_eq!(output.status.code(), Some(1), "{report}");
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
        assert_eq!(output.status.code(), Some(1), "{report}");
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
    assert_eq!(output.status.code(), Some(1), "{report}");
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
    if Command::new("python3").arg("--version").output().is_err() {
        return;
    }
    install_parity_fixtures(root);
    let oracle = root.join("oracle-sleeps");
    executable(&oracle, "#!/bin/sh\nexec /bin/sleep 9\n");
    let rust_file = root.join("tests/01_example_oracle.rs");
    let mut source = fs::read_to_string(&rust_file).expect("read Rust harness");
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
oracle = runpy.run_path("tests/test_01_example_oracle.py")["Oracle"](os.environ["BLUFFPROOF_ORACLE_BIN"])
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
        assert_eq!(output.status.code(), Some(1), "{report}");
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
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert_eq!(report["bddScenarios"], "passed", "{report}");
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
    assert_eq!(suite["comparisonMode"], "suite_assertions", "{suite}");
    assert_eq!(suite["oracleReplies"], 100, "{suite}");
    assert!(suite.get("suiteReportedComparisons").is_none(), "{suite}");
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
