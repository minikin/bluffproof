use std::fs;
use std::path::Path;

use serde_json::json;
use tempfile::TempDir;

use super::expand::{expand_shell_word, is_shell_var_name, opens_ansi_quote};
use super::heredoc::{HeredocRole, find_heredocs};
use super::paths::{
    Kind, classify_path, lexical_path, mentions_config, patch_decision, shell_verdict,
};
use super::shell_eval::{ShellOp, resolve_literal, shell_operands, unmodelled_program};
use super::shell_scan::{analyze_shell, assigned_vars, shell_program, shell_statements, uses_var};
use super::{Agent, Event, HookAction, allow_output, pre_tool, session_key};

#[test]
fn agent_and_event_parse_valid_and_reject_invalid() {
    assert_eq!("claude".parse::<Agent>(), Ok(Agent::Claude));
    assert_eq!("codex".parse::<Agent>(), Ok(Agent::Codex));
    assert_eq!("antigravity".parse::<Agent>(), Ok(Agent::Antigravity));
    assert!("other".parse::<Agent>().is_err());

    assert_eq!("SessionStart".parse::<Event>(), Ok(Event::SessionStart));
    assert_eq!("PreToolUse".parse::<Event>(), Ok(Event::PreToolUse));
    assert_eq!("PostToolUse".parse::<Event>(), Ok(Event::PostToolUse));
    assert_eq!("Stop".parse::<Event>(), Ok(Event::Stop));
    assert!("Unknown".parse::<Event>().is_err());
}

#[test]
fn allow_output_and_session_key_handle_agent_payloads() {
    assert_eq!(
        allow_output(Agent::Antigravity, Some(Event::PreToolUse)),
        json!({"decision": "allow"})
    );
    assert_eq!(
        allow_output(Agent::Antigravity, Some(Event::Stop)),
        json!({"decision": "stop"})
    );
    assert_eq!(allow_output(Agent::Claude, Some(Event::Stop)), json!({}));

    assert_eq!(session_key(&json!({"sessionId": "abc"})), "abc");
    assert_eq!(session_key(&json!({})), "default");
}

#[test]
fn expand_shell_word_handles_variables_quotes_tilde_and_globs() {
    let dir = Path::new("/tmp/project");
    assert!(is_shell_var_name("FOO_1"));
    assert!(!is_shell_var_name("1FOO"));

    let pwd = expand_shell_word(dir, "${PWD}/specs", false).expect("PWD");
    assert_eq!(pwd.text, "/tmp/project/specs");
    assert!(!pwd.flags.unresolved);

    let fallback = expand_shell_word(dir, "${UNSET_BLUFFPROOF_VAR:-fallback}", true).expect("fb");
    assert_eq!(fallback.text, "fallback");

    let tilde_plus = expand_shell_word(dir, "~+/formal", false).expect("tilde+");
    assert_eq!(tilde_plus.text, "/tmp/project/formal");

    let ansi = expand_shell_word(dir, "$'a\\nb'", true).expect("ansi");
    assert!(ansi.flags.unresolved);
    assert!(opens_ansi_quote(b"$'x'", 1));
    assert!(!opens_ansi_quote(b"$$'x'", 2));
    assert!(!opens_ansi_quote(b"\\$'x'", 2));

    let glob = expand_shell_word(dir, "specs/*.feature", true).expect("glob");
    assert!(glob.flags.wildcard);

    let complex = expand_shell_word(dir, "specs/{a,b}.feature", true).expect("brace");
    assert!(complex.flags.complex);

    let cmd_subst = expand_shell_word(dir, "$(echo hi)", true).expect("cmd subst");
    assert!(cmd_subst.flags.unresolved);
}

#[test]
fn paths_classify_protected_targets_and_patches() {
    let temp = TempDir::new().expect("tempdir");
    let root = temp.path();
    fs::create_dir(root.join("specs")).expect("specs");
    fs::write(root.join("specs/01.feature"), "Feature: One\n").expect("feature");

    assert_eq!(
        classify_path(root, Path::new(".Agents/Hooks/Bluffproof-Hook.sh")),
        Some(Kind::Hook)
    );
    assert_eq!(
        classify_path(root, Path::new(".bluffproof.toml")),
        Some(Kind::Config)
    );
    assert_eq!(
        classify_path(root, Path::new("formal/Main.lean")),
        Some(Kind::Entrypoint)
    );
    assert_eq!(
        classify_path(root, Path::new("formal/Specs/OracleWire.lean")),
        Some(Kind::Wire)
    );
    assert_eq!(
        classify_path(root, Path::new("formal/Specs/One.lean")),
        Some(Kind::Lean)
    );
    assert_eq!(
        classify_path(root, Path::new("specs/01.feature")),
        Some(Kind::Feature)
    );
    assert_eq!(lexical_path(Path::new("a/b/../c")), Path::new("a/c"));
    assert!(mentions_config("cat > .Bluffproof.toml"));

    let patch = "\
*** Begin Patch
*** Update File: .bluffproof.toml
@@
-a
+b
*** End Patch";
    assert!(matches!(
        patch_decision(root, root, Agent::Claude, patch, false),
        Some(HookAction::Ask(_, _))
    ));
}

#[test]
fn shell_scan_and_heredoc_detect_statements_and_roles() {
    let cmd = "cd sub && cat <<'EOF' > out.txt\nhello\nEOF\npython3 - <<'PY'\nopen('specs/01.feature', 'w')\nPY";
    let stmts = shell_statements(cmd);
    assert!(stmts.len() >= 3);
    assert_eq!(shell_program(&stmts[0]).0, "cd");

    let heredocs = find_heredocs(cmd, false);
    assert_eq!(heredocs.len(), 2);
    assert!(matches!(
        heredocs[0].role,
        HeredocRole::Data { quoted: true }
    ));
    assert!(matches!(
        heredocs[1].role,
        HeredocRole::Code {
            quoted: true,
            stdin_program: true,
            ..
        }
    ));

    let temp = TempDir::new().expect("tempdir");
    let root = temp.path();
    fs::create_dir(root.join("specs")).expect("specs");
    fs::write(root.join("specs/01.feature"), "Feature: One\n").expect("feature");
    // `sub` does not exist, so `cd sub` makes `specs/01.feature` a soft `body_target`.
    let analyzed_uncertain = analyze_shell(root, root, cmd);
    assert!(!analyzed_uncertain.body_targets.is_empty());
    // Without an uncertain `cd`, `stdin_code_targets` records the proven write.
    let direct_py = "python3 - <<'PY'\nopen('specs/01.feature', 'w')\nPY";
    let analyzed_proven = analyze_shell(root, root, direct_py);
    assert!(!analyzed_proven.stdin_code_targets.is_empty());

    let var_cmd = "D=specs; rm \"$D/01.feature\"";
    let var_analyzed = analyze_shell(root, root, var_cmd);
    let vars = assigned_vars(&var_analyzed.statements);
    assert!(vars.contains(&"D"));
    assert!(uses_var("\"$D/01.feature\"", &vars));
}

#[test]
fn shell_eval_handles_operands_unmodelled_and_bypasses() {
    let temp = TempDir::new().expect("tempdir");
    let root = temp.path();
    fs::create_dir(root.join("specs")).expect("specs");
    fs::write(root.join("specs/01.feature"), "Feature: One\n").expect("feature");

    let git_bypass = json!({
        "tool_name": "Bash",
        "tool_input": {"command": "git commit --no-verify -m msg"}
    });
    assert!(matches!(
        pre_tool(root, root, Agent::Codex, &git_bypass),
        HookAction::DenyCodex(_)
    ));

    let stmts = shell_statements("tar -xf bundle.tar -C specs");
    assert!(!shell_operands(&stmts[0]).is_empty());

    let unmodelled = shell_statements("eval 'rm specs/01.feature'");
    assert!(unmodelled_program(&unmodelled[0]));

    let budget = std::cell::Cell::new(100);
    let literal = resolve_literal(root, root, "specs/01.feature", &budget);
    assert_eq!(literal.targets.len(), 1);
    assert!(shell_verdict(root, ShellOp::Write, &literal.targets[0], false).is_some());
}
