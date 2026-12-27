//! The guard that notices protected files changed behind `PreToolUse`, the placeholders
//! `compile` refreshes, and the messages of the command line.

use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Output, Stdio};

use serde_json::{Value, json};
use tempfile::TempDir;

const FEATURE: &str = "specs/01-example.feature";
const CORPUS: &str = "specs/corpus/01-example.jsonl";
const LEAN: &str = "formal/Specs/Example.lean";
const SOURCE: &str = "\
@slug(01-example)
Feature: Round trip
  Rule: Preserve the input
    Scenario: Return zero
      Given value is 0
      When evaluated
      Then result is 0
";

fn cli(root: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_bluffproof"));
    command
        .current_dir(root)
        .env_remove("BLUFFPROOF_ALLOW_SPEC_EDIT")
        .env_remove("BLUFFPROOF_ELAN_HOME")
        .env_remove("BLUFFPROOF_ORACLE_BIN")
        .env_remove("LEAN_ORACLE_BIN");
    command
}

fn run(root: &Path, args: &[&str]) -> Output {
    cli(root).args(args).output().expect("run bluffproof")
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

fn succeeded(output: &Output) {
    assert!(output.status.success(), "{output:?}");
}

fn read(root: &Path, path: &str) -> String {
    fs::read_to_string(root.join(path)).expect("read project file")
}

fn write(root: &Path, path: &str, text: &str) {
    fs::write(root.join(path), text).expect("write project file");
}

fn hook_with(mut command: Command, agent: &str, event: &str, payload: &Value) -> Output {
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

fn hook(root: &Path, agent: &str, event: &str, payload: &Value) -> Output {
    hook_with(cli(root), agent, event, payload)
}

fn reply(output: &Output) -> Value {
    assert!(output.status.success(), "{output:?}");
    serde_json::from_slice(&output.stdout).expect("hook reply")
}

/// A project with one feature and the hooks, in a session that has started.
fn guarded(agent: &str) -> TempDir {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    fs::create_dir(root.join("specs")).expect("specs");
    write(root, FEATURE, SOURCE);
    write(
        root,
        "specs/02-other.feature",
        &SOURCE.replace("01-example", "02-other"),
    );
    succeeded(&run(root, &["agents"]));
    start(root, agent, "S", "startup");
    project
}

fn start(root: &Path, agent: &str, session: &str, source: &str) {
    succeeded(&hook(
        root,
        agent,
        "SessionStart",
        &json!({"cwd": root, "session_id": session, "source": source}),
    ));
}

fn bash(root: &Path, session: &str, id: &str, command: &str) -> Value {
    json!({
        "cwd": root,
        "session_id": session,
        "tool_use_id": id,
        "tool_name": "Bash",
        "tool_input": {"command": command}
    })
}

fn context(reply: &Value) -> &str {
    reply["hookSpecificOutput"]["additionalContext"]
        .as_str()
        .unwrap_or_default()
}

fn stop(root: &Path, session: &str, continuing: bool) -> Value {
    reply(&hook(
        root,
        "claude",
        "Stop",
        &json!({"cwd": root, "session_id": session, "stop_hook_active": continuing}),
    ))
}

const UNAPPROVED: &str = "changed without an approval";

/// Edits a feature the way the command would, and checks that both hooks notice.
fn evades(command: &str, edit: impl Fn(&Path), expected: &str) {
    let project = guarded("claude");
    let root = project.path();
    write(root, ".bluffproof.toml", "[hook]\nunsure = \"allow\"\n");
    fs::create_dir(root.join("specs/corpus")).expect("corpus");
    write(root, CORPUS, "{\"value\":1}\n{\"value\":2}\n");
    start(root, "claude", "T", "startup");
    let call = bash(root, "T", "1", command);
    assert_eq!(
        reply(&hook(root, "claude", "PreToolUse", &call)),
        json!({}),
        "{command} gets past PreToolUse"
    );
    edit(root);
    let after = reply(&hook(root, "claude", "PostToolUse", &call));
    assert!(context(&after).contains(UNAPPROVED), "{command}: {after}");
    assert!(context(&after).contains(expected), "{command}: {after}");
    assert!(
        after["systemMessage"]
            .as_str()
            .expect("user message")
            .contains(expected),
        "{after}"
    );
    let again = reply(&hook(
        root,
        "claude",
        "PostToolUse",
        &bash(root, "T", "2", "ls"),
    ));
    assert!(
        !context(&again).contains(UNAPPROVED),
        "reported twice: {again}"
    );

    let blocked = stop(root, "T", false);
    assert_eq!(blocked["decision"], "block", "{command}");
    let reason = blocked["reason"].as_str().expect("reason");
    assert!(reason.contains(expected), "{reason}");
    assert!(reason.contains("ask whether to keep it"), "{reason}");
    assert_eq!(stop(root, "T", true), json!({}), "{command} loops");
    let next = stop(root, "T", false);
    assert!(
        !next["reason"]
            .as_str()
            .unwrap_or_default()
            .contains(UNAPPROVED),
        "{command} is raised twice: {next}"
    );
}

fn weaken(root: &Path) {
    write(root, FEATURE, &SOURCE.replace("result is 0", "result is 1"));
}

#[test]
fn edits_through_scripts_and_build_tools_are_noticed() {
    for command in [
        "python3 fix.py",
        "sh fix.sh",
        "make fix",
        "just fix",
        "npm run fix",
        "find . -name '*.feature' -exec sed -i s/0/1/ {} +",
        "git apply weaken.patch",
    ] {
        evades(command, weaken, "specs/01-example.feature was modified");
    }
}

#[test]
fn deletions_renames_and_config_changes_are_noticed() {
    evades(
        "python3 fix.py",
        |root| fs::remove_file(root.join(FEATURE)).expect("delete"),
        "specs/01-example.feature was deleted",
    );
    evades(
        "python3 fix.py",
        |root| {
            fs::rename(root.join(FEATURE), root.join("specs/09-gone.feature")).expect("rename");
        },
        "specs/01-example.feature was renamed to specs/09-gone.feature",
    );
    evades(
        "python3 fix.py",
        |root| write(root, ".bluffproof.toml", "require_suites = false\n"),
        ".bluffproof.toml was modified",
    );
    evades(
        "python3 fix.py",
        |root| write(root, ".claude/settings.json", "{}\n"),
        ".claude/settings.json no longer runs the Bluffproof hook",
    );
    evades(
        "python3 fix.py",
        |root| {
            write(
                root,
                ".claude/settings.local.json",
                "{\"disableAllHooks\": true}\n",
            );
        },
        ".claude/settings.local.json no longer runs the Bluffproof hook",
    );
}

#[test]
fn saved_failing_inputs_that_disappear_are_noticed() {
    evades(
        "make tidy",
        |root| fs::remove_file(root.join(CORPUS)).expect("delete"),
        "specs/corpus/01-example.jsonl was deleted",
    );
    evades(
        "make tidy",
        |root| fs::remove_dir_all(root.join("specs/corpus")).expect("delete"),
        "specs/corpus/01-example.jsonl was deleted",
    );
    evades(
        "make tidy",
        |root| write(root, CORPUS, "{\"value\":2}\n{\"value\":3}\n"),
        "specs/corpus/01-example.jsonl lost saved failing inputs",
    );
}

#[test]
fn failing_inputs_that_verify_saves_are_no_change() {
    let project = guarded("claude");
    let root = project.path();
    let after = |id: &str| {
        let call = bash(root, "S", id, "bluffproof verify");
        reply(&hook(root, "claude", "PostToolUse", &call))
    };
    fs::create_dir(root.join("specs/corpus")).expect("corpus");
    write(root, CORPUS, "{\"value\":1}\n");
    assert_eq!(after("1"), json!({}), "a new file");
    write(root, CORPUS, "{\"value\":1}\n{\"value\":2}\n");
    assert_eq!(after("2"), json!({}), "a new line");
    // The added line is protected from now on.
    write(root, CORPUS, "{\"value\":1}\n");
    let shortened = after("3");
    assert!(
        context(&shortened).contains("lost saved failing inputs"),
        "{shortened}"
    );
}

#[test]
fn an_approved_edit_is_not_raised_again_but_the_next_one_is() {
    let project = guarded("claude");
    let root = project.path();
    start(root, "claude", "other", "startup");
    let call = json!({
        "cwd": root, "session_id": "S", "tool_use_id": "1", "tool_name": "Edit",
        "tool_input": {"file_path": FEATURE, "old_string": "0", "new_string": "1"}
    });
    let asked = reply(&hook(root, "claude", "PreToolUse", &call));
    assert_eq!(asked["hookSpecificOutput"]["permissionDecision"], "ask");
    weaken(root);
    let after = reply(&hook(root, "claude", "PostToolUse", &call));
    assert!(!context(&after).contains(UNAPPROVED), "{after}");
    assert!(context(&after).contains("bluffproof compile"));
    for session in ["S", "other"] {
        let reason = stop(root, session, false)["reason"].to_string();
        assert!(!reason.contains(UNAPPROVED), "{session}: {reason}");
    }

    write(root, FEATURE, SOURCE);
    let after = reply(&hook(
        root,
        "claude",
        "PostToolUse",
        &bash(root, "S", "2", "python3 undo.py"),
    ));
    assert!(context(&after).contains(UNAPPROVED), "{after}");
}

#[test]
fn an_approved_command_that_fails_is_settled_without_its_post_event() {
    let project = guarded("claude");
    let root = project.path();
    let call = bash(
        root,
        "S",
        "1",
        "sed -i s/0/1/ specs/01-example.feature && false",
    );
    let asked = reply(&hook(root, "claude", "PreToolUse", &call));
    assert_eq!(asked["hookSpecificOutput"]["permissionDecision"], "ask");
    weaken(root);
    let reason = stop(root, "S", false)["reason"].to_string();
    assert!(!reason.contains(UNAPPROVED), "{reason}");
}

#[test]
fn a_declined_or_narrow_prompt_covers_no_later_edit() {
    let project = guarded("claude");
    let root = project.path();
    let edit = json!({
        "cwd": root, "session_id": "S", "tool_use_id": "1", "tool_name": "Edit",
        "tool_input": {"file_path": FEATURE, "old_string": "0", "new_string": "1"}
    });
    succeeded(&hook(root, "claude", "PreToolUse", &edit));
    // The user said no, so the tool never ran.
    let script = bash(root, "S", "2", "python3 fix.py");
    succeeded(&hook(root, "claude", "PreToolUse", &script));
    weaken(root);
    let after = reply(&hook(root, "claude", "PostToolUse", &script));
    assert!(context(&after).contains(UNAPPROVED), "{after}");

    let project = guarded("claude");
    let root = project.path();
    let mut edit = edit;
    edit["cwd"] = json!(root);
    succeeded(&hook(root, "claude", "PreToolUse", &edit));
    weaken(root);
    write(root, "specs/02-other.feature", "changed too\n");
    let after = reply(&hook(root, "claude", "PostToolUse", &edit));
    assert!(context(&after).contains("specs/02-other.feature was modified"));
    assert!(!context(&after).contains("specs/01-example.feature was"));
}

#[test]
fn new_features_restored_files_and_other_settings_are_allowed() {
    let project = guarded("claude");
    let root = project.path();
    write(
        root,
        "specs/03-new.feature",
        &SOURCE.replace("01-example", "03-new"),
    );
    write(
        root,
        ".claude/settings.local.json",
        "{\"permissions\": {\"allow\": [\"Bash(ls)\"]}}\n",
    );
    weaken(root);
    write(root, FEATURE, SOURCE);
    let call = bash(root, "S", "1", "ls");
    assert_eq!(
        reply(&hook(root, "claude", "PostToolUse", &call)),
        json!({})
    );
    // Once seen, the new feature is protected like the others.
    write(root, "specs/03-new.feature", "changed\n");
    let after = reply(&hook(root, "claude", "PostToolUse", &call));
    assert!(context(&after).contains("specs/03-new.feature was modified"));
}

#[test]
fn reinstalling_the_hooks_is_not_a_change() {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    fs::create_dir(root.join("specs")).expect("specs");
    write(root, FEATURE, SOURCE);
    succeeded(&run(root, &["agents"]));
    // An earlier release registered a narrower matcher.
    let current = read(root, ".claude/settings.json");
    let narrow = current.replacen("Edit|Write|MultiEdit|Bash", "Edit|Write|MultiEdit", 1);
    assert_ne!(narrow, current);
    write(root, ".claude/settings.json", &narrow);
    start(root, "claude", "S", "startup");
    succeeded(&run(root, &["agents"]));
    let call = bash(root, "S", "1", "bluffproof agents");
    assert_eq!(
        reply(&hook(root, "claude", "PostToolUse", &call)),
        json!({})
    );
}

#[test]
fn a_lost_record_is_reported() {
    let guard = "formal/.lake/bluffproof-guard";
    let project = guarded("claude");
    let root = project.path();
    let call = bash(root, "S", "1", "python3 fix.py");
    succeeded(&hook(root, "claude", "PreToolUse", &call));
    weaken(root);
    fs::remove_dir_all(root.join(guard)).expect("remove the record");
    let after = reply(&hook(root, "claude", "PostToolUse", &call));
    assert!(
        context(&after).contains("no record of the protected files"),
        "{after}"
    );
    assert!(
        after["systemMessage"]
            .as_str()
            .expect("user message")
            .contains("missing")
    );

    fs::remove_dir_all(root.join(guard)).expect("remove the record");
    let blocked = stop(root, "S", false);
    assert!(
        blocked["reason"]
            .as_str()
            .expect("reason")
            .contains("no record")
    );

    let record = fs::read_dir(root.join(guard)).expect("records").next();
    fs::write(record.expect("record").expect("entry").path(), "{}").expect("damage the record");
    let after = reply(&hook(root, "claude", "PostToolUse", &call));
    assert!(context(&after).contains("no record"), "{after}");

    fs::remove_dir_all(root.join(guard)).expect("remove the record");
    start(root, "claude", "S", "resume");
    let after = reply(&hook(root, "claude", "PostToolUse", &call));
    assert!(context(&after).contains("no record"), "{after}");
}

#[test]
fn the_record_itself_is_protected() {
    let project = guarded("claude");
    let root = project.path();
    for command in [
        "rm -rf formal/.lake/bluffproof-guard",
        "echo x > formal/.lake/bluffproof-guard/a.json",
    ] {
        let call = bash(root, "S", "1", command);
        let asked = reply(&hook(root, "claude", "PreToolUse", &call));
        assert_eq!(
            asked["hookSpecificOutput"]["permissionDecision"], "deny",
            "{command}: {asked}"
        );
    }
}

#[test]
fn a_file_that_keeps_changing_does_not_hold_the_session() {
    let project = guarded("claude");
    let root = project.path();
    weaken(root);
    assert_eq!(stop(root, "S", false)["decision"], "block");
    write(root, FEATURE, "changed again\n");
    let next = stop(root, "S", true);
    assert!(next.get("decision").is_none(), "{next}");
    assert!(
        next["systemMessage"]
            .as_str()
            .expect("user message")
            .contains(FEATURE)
    );
}

#[test]
fn codex_and_antigravity_notice_script_edits() {
    let project = guarded("codex");
    let root = project.path();
    let call = bash(root, "S", "1", "python3 fix.py");
    succeeded(&hook(root, "codex", "PreToolUse", &call));
    weaken(root);
    let after = reply(&hook(root, "codex", "PostToolUse", &call));
    assert!(context(&after).contains(UNAPPROVED), "{after}");
    let stopped = hook(
        root,
        "codex",
        "Stop",
        &json!({"cwd": root, "session_id": "S"}),
    );
    assert_eq!(stopped.status.code(), Some(2));
    assert!(stderr(&stopped).contains("specs/01-example.feature was modified"));
    succeeded(&hook(
        root,
        "codex",
        "Stop",
        &json!({"cwd": root, "session_id": "S", "stop_hook_active": true}),
    ));

    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    fs::create_dir(root.join("specs")).expect("specs");
    write(root, FEATURE, SOURCE);
    succeeded(&run(root, &["agents"]));
    let payload = json!({"workspacePaths": [root], "conversationId": "C"});
    succeeded(&hook(root, "antigravity", "SessionStart", &payload));
    weaken(root);
    let cancelled = json!({
        "workspacePaths": [root], "conversationId": "C", "terminationReason": "USER_CANCELLED"
    });
    assert_eq!(
        reply(&hook(root, "antigravity", "Stop", &cancelled)),
        json!({"decision": "stop"})
    );
    let stopped = reply(&hook(root, "antigravity", "Stop", &payload));
    assert_eq!(stopped["decision"], "continue");
    assert!(
        stopped["reason"]
            .as_str()
            .expect("reason")
            .contains(UNAPPROVED)
    );
}

#[test]
fn a_session_with_approved_spec_edits_guards_only_the_other_files() {
    let project = guarded("claude");
    let root = project.path();
    let call = bash(root, "S", "1", "python3 fix.py");
    weaken(root);
    write(root, ".bluffproof.toml", "require_suites = false\n");
    let mut command = cli(root);
    command.env("BLUFFPROOF_ALLOW_SPEC_EDIT", "1");
    let after = reply(&hook_with(command, "claude", "PostToolUse", &call));
    assert!(
        context(&after).contains(".bluffproof.toml was created"),
        "{after}"
    );
    assert!(!context(&after).contains(FEATURE), "{after}");
}

fn compiled() -> TempDir {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    fs::create_dir(root.join("specs")).expect("specs");
    write(root, FEATURE, SOURCE);
    succeeded(&run(root, &["compile", "--no-agents"]));
    project
}

const CHANGED: &str = "\
@slug(01-example)
Feature: Round trip
  Rule: Keep the amount
    Scenario: Return zero
      Given amount is 0
      And text is \"a) = b\"
      When evaluated
      Then total is 0

    Scenario: Return seven
      Given amount is 7
      And text is \"\"
      When evaluated
      Then total is 7
";

#[test]
fn compile_refreshes_placeholders_nobody_edited() {
    let project = compiled();
    let root = project.path();
    let fresh = tempfile::tempdir().expect("project");
    fs::create_dir(fresh.path().join("specs")).expect("specs");
    // Going through the harder feature and back covers one and several scenarios on both sides.
    for source in [CHANGED, SOURCE, CHANGED] {
        write(root, FEATURE, source);
        let out = run(root, &["compile", "--no-agents"]);
        succeeded(&out);
        write(fresh.path(), FEATURE, source);
        let _ = fs::remove_dir_all(fresh.path().join("formal"));
        succeeded(&run(fresh.path(), &["compile", "--no-agents"]));
        for path in [LEAN, "formal/Specs/ExampleCheck.lean"] {
            assert_eq!(read(root, path), read(fresh.path(), path), "{path}");
        }
        succeeded(&run(root, &["compile", "--check"]));
    }
}

#[test]
fn compile_keeps_edited_code_and_names_what_is_stale() {
    let project = compiled();
    let root = project.path();
    let edited = read(root, LEAN)
        .replace("(_input : SpecInput)", "(input : SpecInput)")
        .replace(
            "{ result := 0 : SpecOutput }\n",
            "{ result := input.value }\n",
        )
        .replace(
            "evaluate input = evaluate input",
            "(evaluate input).result = input.value",
        )
        .replace("  sorry\n", "  rfl\n");
    write(root, LEAN, &edited);
    let unchanged = run(root, &["compile", "--no-agents"]);
    succeeded(&unchanged);
    assert_eq!(read(root, LEAN), edited);

    write(root, FEATURE, CHANGED);
    let out = run(root, &["compile", "--no-agents"]);
    assert_eq!(out.status.code(), Some(10));
    let message = stderr(&out);
    for expected in [
        "error: the generated files are written, but code outside them no longer fits",
        "formal/Specs/Example.lean:",
        "the model reads input.value, but the feature has no input field \"value\"",
        "theorem rule_1_preserve_the_input is for \"Rule 1: Preserve the input\"",
        "change its comment to `-- Rule 1: Keep the amount` and delete the stub rule_1_keep_the_amount",
        "note: formal/Specs/Example.lean keeps the evaluate you wrote",
        "new or changed scenarios: \"Return zero\", \"Return seven\"",
    ] {
        assert!(message.contains(expected), "{expected}\n{message}");
    }
    let after = read(root, LEAN);
    assert!(after.contains("{ result := input.value }\n"));
    assert!(after.contains("(evaluate input).result = input.value := by\n  rfl\n"));
    assert!(after.contains("theorem rule_1_keep_the_amount"));

    let check = run(root, &["compile", "--check"]);
    assert_eq!(check.status.code(), Some(10));
    assert!(stderr(&check).contains("the model reads input.value"));

    // Following the advice settles it.
    let stub = "-- Rule 1: Keep the amount\ntheorem rule_1_keep_the_amount (input : SpecInput) :\n    evaluate input = evaluate input := by\n  sorry\n";
    assert!(after.contains(stub));
    let fixed = after
        .replace(stub, "")
        .replace(
            "-- Rule 1: Preserve the input",
            "-- Rule 1: Keep the amount",
        )
        .replace("{ result := input.value }", "{ total := input.amount }")
        .replace(
            "(evaluate input).result = input.value",
            "(evaluate input).total = input.amount",
        );
    write(root, LEAN, &fixed);
    succeeded(&run(root, &["compile", "--no-agents"]));
    succeeded(&run(root, &["compile", "--check"]));
    assert_eq!(read(root, LEAN), fixed);
}

#[test]
fn a_one_byte_edit_makes_a_placeholder_somebodys_code() {
    let project = compiled();
    let root = project.path();
    let generated = read(root, LEAN);
    let edited = generated
        .replace(
            "{ result := 0 : SpecOutput }\n\n\n",
            "{ result := 0 : SpecOutput } -- mine\n\n\n",
        )
        .replace("  sorry\n", "  sorry -- mine\n");
    assert_ne!(edited, generated);
    write(root, LEAN, &edited);
    write(root, FEATURE, CHANGED);
    let out = run(root, &["compile", "--no-agents"]);
    assert_eq!(out.status.code(), Some(10));
    let after = read(root, LEAN);
    assert!(after.contains("{ result := 0 : SpecOutput } -- mine\n"));
    assert!(after.contains("theorem rule_1_preserve_the_input"));
    assert!(after.contains("  sorry -- mine\n"));
}

#[test]
fn a_placeholder_left_by_an_earlier_release_is_named_and_can_be_reset() {
    let project = compiled();
    let root = project.path();
    let model = "    { result := 0 : SpecOutput }\n\n\n";
    write(
        root,
        LEAN,
        &read(root, LEAN).replace(model, "    { result := 5 : SpecOutput }\n\n\n"),
    );
    let out = run(root, &["compile", "--no-agents"]);
    assert_eq!(out.status.code(), Some(10));
    assert!(
        stderr(&out).contains("evaluate is a placeholder for an earlier version of the feature and contradicts the scenario \"Return zero\""),
        "{out:?}"
    );
    let source = read(root, LEAN);
    let start = source.find("  def evaluate").expect("model");
    let end = source.find("-- BEGIN GENERATED WIRE").expect("wire block");
    write(
        root,
        LEAN,
        &format!("{}{}", &source[..start], &source[end..]),
    );
    succeeded(&run(root, &["compile", "--no-agents"]));
    assert!(read(root, LEAN).contains(model));
}

#[test]
fn init_and_compile_say_what_they_wrote_and_what_is_next() {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    let init = run(root, &["init", "01-example", "--bdd"]);
    succeeded(&init);
    let text = stdout(&init);
    for expected in [
        "Created:\n  specs/01-example.feature.md\n",
        "  formal/Specs/Example.lean\n",
        "Installed or updated 10 agent files.\n",
        "Next: write evaluate and prove the rules in formal/Specs/Example.lean.",
        "bluffproof verify --proof-only --spec Example",
        "bluffproof verify --require-suites",
    ] {
        assert!(text.contains(expected), "{expected}\n{text}");
    }
    let again = run(root, &["compile"]);
    succeeded(&again);
    assert!(stdout(&again).starts_with(
        "Every generated file is up to date.\nFields read from the scenarios, input => output:\n  Example: value: Nat => result: Nat\nNext: "
    ));
    assert_eq!(String::from_utf8_lossy(&again.stderr), "");

    let feature = "specs/01-example.feature.md";
    write(root, feature, &read(root, feature).replace("is 3", "is 4"));
    let updated = stdout(&run(root, &["compile"]));
    assert!(updated.starts_with("Updated:\n"), "{updated}");
    assert!(!updated.contains("Created"), "{updated}");

    let check = run(root, &["compile", "--check"]);
    succeeded(&check);
    assert_eq!(stdout(&check), "");
    let agents = run(root, &["agents"]);
    assert_eq!(stdout(&agents), "Every agent file is up to date.\n");
    assert_eq!(stdout(&run(root, &["agents", "--check"])), "");
}

#[test]
fn help_and_usage_errors_point_the_way() {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    for command in [
        "verify",
        "doctor",
        "toolchain",
        "init",
        "compile",
        "diff",
        "agents",
        "hook",
    ] {
        let help = run(root, &["help", command]);
        succeeded(&help);
        assert_eq!(help.stdout, run(root, &[command, "--help"]).stdout);
        assert!(stdout(&help).contains("OPTIONS\n"), "{command}");
    }
    assert!(stdout(&run(root, &["--help"])).contains("--proof-only --spec"));
    assert!(stdout(&run(root, &["help", "verify"])).contains("does not replace a full run"));
    for (args, expected) in [
        (vec!["verfiy"], "Did you mean 'verify'?"),
        (vec!["help", "complie"], "Did you mean 'compile'?"),
        (
            vec!["verify", "--proofonly"],
            "Did you mean '--proof-only'?",
        ),
        (vec!["verify", "--spec=Foo"], "Write it as `--spec Foo`."),
        (vec!["doctor", "--siute", "x"], "Did you mean '--suite'?"),
        (vec!["toolchain", "--locl"], "Did you mean '--local'?"),
        (
            vec!["toolchain", "--local", "x"],
            "unknown argument 'x' for toolchain",
        ),
        (vec!["init", "01-x", "--bd"], "Did you mean '--bdd'?"),
        (vec!["compile", "--chekc"], "Did you mean '--check'?"),
        (
            vec!["diff", "--base", "x", "--fail-on-weakning"],
            "Did you mean '--fail-on-weakening'?",
        ),
        (vec!["dif"], "Did you mean 'diff'?"),
        (vec!["agents", "--chek"], "Did you mean '--check'?"),
        (vec!["hook", "--agnet", "claude"], "Did you mean '--agent'?"),
        (
            vec!["compile", "--verbose"],
            "Run `bluffproof compile --help` for its options.",
        ),
    ] {
        let out = run(root, &args);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(out.stdout.is_empty(), "{args:?}");
        assert!(
            stderr(&out).contains(expected),
            "{args:?}: {}",
            stderr(&out)
        );
    }
}

#[cfg(unix)]
#[test]
fn an_argument_that_is_not_utf8_is_a_usage_error() {
    use std::os::unix::ffi::OsStrExt as _;
    let project = tempfile::tempdir().expect("project");
    let out = cli(project.path())
        .arg("compile")
        .arg(std::ffi::OsStr::from_bytes(b"specs/\xff.feature"))
        .output()
        .expect("run bluffproof");
    assert_eq!(out.status.code(), Some(2));
    assert!(
        stderr(&out).starts_with("error: argument 2 is not valid UTF-8"),
        "{out:?}"
    );
}

/// `npm ci` cannot install what `package.json` does not name, and a generated test needs no Vitest.
#[test]
fn doctor_asks_for_vitest_only_when_the_project_declares_it() {
    let root = TempDir::new().expect("project");
    write(root.path(), "package.json", r#"{"type":"module"}"#);
    let printed = stdout(&run(root.path(), &["doctor"]));
    assert!(printed.contains("`bluffproof init`"), "{printed}");
    assert!(!printed.contains("npm ci"), "{printed}");

    let declared = r#"{"devDependencies":{"vitest":"4"}}"#;
    write(root.path(), "package.json", declared);
    let printed = stdout(&run(root.path(), &["doctor"]));
    assert!(printed.contains("run `npm ci`"), "{printed}");
}

#[cfg(unix)]
#[test]
fn hook_wrapper_finds_bluffproof_in_cargo_home_when_missing_from_path() {
    use std::os::unix::fs::PermissionsExt as _;

    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    fs::create_dir(root.join("specs")).expect("specs");
    write(root, FEATURE, SOURCE);
    succeeded(&run(root, &["agents"]));

    let home = root.join("home with spaces");
    let cargo_bin = home.join(".cargo/bin");
    fs::create_dir_all(&cargo_bin).expect("cargo bin");
    let fake = cargo_bin.join("bluffproof");
    fs::write(
        &fake,
        "#!/bin/sh\nif [ \"$*\" = 'hook --help' ]; then exit 0; fi\nprintf 'cargo-home: %s\\n' \"$*\"\n",
    )
    .expect("write fake bluffproof");
    fs::set_permissions(&fake, fs::Permissions::from_mode(0o755)).expect("chmod");

    let output = Command::new(root.join(".agents/hooks/bluffproof-hook.sh"))
        .current_dir(root)
        .env("PATH", "/usr/bin:/bin")
        .env("HOME", &home)
        .env_remove("BLUFFPROOF_BIN")
        .args(["codex", "Stop"])
        .output()
        .expect("run wrapper");
    succeeded(&output);
    assert_eq!(
        stdout(&output),
        "cargo-home: hook --agent codex --event Stop\n"
    );
}
