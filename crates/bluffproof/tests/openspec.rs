//! `OpenSpec` capabilities through the built binary: selection, compile, verify and the hook.

mod lean_support;

use std::fmt::Write as _;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

use lean_support::{report, workspace_root, write};
use serde_json::{Value, json};
use tempfile::TempDir;

const CONFIG: &str = "[openspec]\ncapabilities = [\"shipping\"]\n";

fn fixture(case: &str, file: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/openspec")
        .join(case)
        .join(file);
    fs::read_to_string(path).expect("fixture")
}

/// A project whose one capability is listed.
fn project(config: &str) -> TempDir {
    let root = tempfile::tempdir().expect("project");
    write(&root.path().join(".bluffproof.toml"), config);
    write(
        &root.path().join("openspec/specs/shipping/spec.md"),
        &fixture("added", "main.md"),
    );
    root
}

fn cli(root: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_bluffproof"));
    command
        .current_dir(root)
        // Keeps the test out of the proof cache of whoever runs it.
        .env("CI", "true")
        .env_remove("BLUFFPROOF_ALLOW_SPEC_EDIT");
    command
}

fn run(root: &Path, args: &[&str]) -> Output {
    cli(root).args(args).output().expect("run bluffproof")
}

/// Standard error of a run that succeeded.
#[track_caller]
fn passes(root: &Path, args: &[&str]) -> String {
    let output = run(root, args);
    assert!(output.status.success(), "{output:?}");
    String::from_utf8(output.stderr).expect("UTF-8")
}

#[track_caller]
fn fails(root: &Path, args: &[&str], message: &str) {
    let output = run(root, args);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success() && stderr.contains(message),
        "{output:?}"
    );
}

/// Every file under `formal` and `tests`, with its text.
fn generated(root: &Path) -> Vec<(PathBuf, String)> {
    let mut files = Vec::new();
    let mut pending = vec![root.join("formal"), root.join("tests")];
    while let Some(dir) = pending.pop() {
        for entry in fs::read_dir(dir).expect("generated directory") {
            let path = entry.expect("entry").path();
            if path.is_dir() {
                pending.push(path);
            } else {
                let text = fs::read_to_string(&path).expect("generated text");
                files.push((path.strip_prefix(root).expect("relative").to_owned(), text));
            }
        }
    }
    files.sort();
    files
}

#[test]
fn a_capability_compiles_to_what_the_same_feature_does() {
    let openspec = project(CONFIG);
    write(
        &openspec.path().join("Cargo.toml"),
        "[package]\nname = \"x\"\n",
    );
    passes(openspec.path(), &["compile"]);

    let gherkin = tempfile::tempdir().expect("project");
    write(
        &gherkin.path().join("Cargo.toml"),
        "[package]\nname = \"x\"\n",
    );
    let mut feature = String::from("@slug(shipping)\nFeature: shipping\n");
    for line in fixture("added", "main.md").lines() {
        if let Some(name) = line.strip_prefix("### Requirement: ") {
            writeln!(feature, "  Rule: {name}").expect("write feature");
        } else if let Some(name) = line.strip_prefix("#### Scenario: ") {
            writeln!(feature, "    Scenario: {name}").expect("write feature");
        } else if let Some((keyword, text)) = line
            .strip_prefix("- **")
            .and_then(|line| line.split_once("** "))
        {
            let keyword = format!("{}{}", &keyword[..1], keyword[1..].to_lowercase());
            writeln!(feature, "      {keyword} {text}").expect("write feature");
        }
    }
    write(&gherkin.path().join("specs/shipping.feature"), &feature);
    passes(gherkin.path(), &["compile"]);

    let files = generated(openspec.path());
    assert!(
        files
            .iter()
            .any(|(path, _)| path.ends_with("Shipping.lean"))
    );
    assert_eq!(files, generated(gherkin.path()));
}

#[test]
fn archiving_a_listed_change_leaves_the_compiled_output_alone() {
    let root = project(&format!("{CONFIG}changes = [\"edit\"]\n"));
    let root = root.path();
    let change = root.join("openspec/changes/edit");
    write(
        &change.join("specs/shipping/spec.md"),
        &fixture("all", "delta.md"),
    );
    passes(root, &["compile"]);
    let model = fs::read_to_string(root.join("formal/Specs/Shipping.lean")).expect("model");
    assert!(model.contains("Big orders cost more") && !model.contains("Light orders cost less"));
    let before = generated(root);

    let archive = root.join("openspec/changes/archive");
    fs::create_dir_all(&archive).expect("archive");
    fs::rename(&change, archive.join("2026-01-31-edit")).expect("archive the change");
    fails(root, &["compile", "--check"], "out of sync");
    write(
        &root.join("openspec/specs/shipping/spec.md"),
        &fixture("all", "archived.md"),
    );
    let notes = passes(root, &["compile", "--check"]);
    assert!(notes.contains("already archived: edit"), "{notes}");
    write(&root.join(".bluffproof.toml"), CONFIG);
    assert_eq!(passes(root, &["compile", "--check"]), "");
    assert_eq!(generated(root), before);
}

#[test]
fn unlisted_capabilities_and_changes_are_named() {
    let root = project(CONFIG);
    let root = root.path();
    write(
        &root.join("openspec/specs/billing/tax/spec.md"),
        "not a spec",
    );
    write(
        &root.join("openspec/changes/later/specs/shipping/spec.md"),
        &fixture("added", "delta.md"),
    );
    let notes = passes(root, &["compile"]);
    assert!(
        notes.contains("not compiled or verified: billing/tax"),
        "{notes}"
    );
    assert!(notes.contains("changes not applied: later"), "{notes}");

    fs::remove_file(root.join(".bluffproof.toml")).expect("remove config");
    fails(
        root,
        &["compile"],
        "[openspec] capabilities in .bluffproof.toml lists it",
    );
}

#[test]
fn an_incomplete_selection_fails() {
    let root = project("[openspec]\ncapabilities = [\"shipping\", \"billing\"]\n");
    let root = root.path();
    let config = |text: &str| write(&root.join(".bluffproof.toml"), text);
    fails(
        root,
        &["compile"],
        "openspec/specs/billing/spec.md does not exist",
    );

    let delta = root.join("openspec/changes/add-billing/specs/billing/spec.md");
    write(&delta, &fixture("new", "delta.md"));
    fails(root, &["compile"], "Change \"add-billing\" adds it");
    config("[openspec]\ncapabilities = \"all\"\nchanges = [\"add-billing\"]\n");
    passes(root, &["compile"]);
    assert!(root.join("formal/Specs/Billing.lean").is_file());

    write(
        &root.join("openspec/changes/add-billing/specs/notes.md"),
        "## ADDED Requirements\n",
    );
    fails(
        root,
        &["compile"],
        "OpenSpec does not read openspec/changes/add-billing/specs/notes.md",
    );
    config("[openspec]\ncapabilities = [\"shipping\"]\nchanges = [\"nope\"]\n");
    fails(root, &["compile"], "openspec/changes/nope does not exist");

    config(CONFIG);
    write(
        &root.join("openspec/specs/shipping/spec.md"),
        &fixture("added", "main.md")
            .replace("- **THEN** cents is 900", "- **THEN** the price is low"),
    );
    fails(
        root,
        &["compile"],
        "openspec/specs/shipping/spec.md: line 17: THEN has no typed value",
    );

    for bad in [
        "capabilities = []",
        "capabilities = \"some\"",
        "capabilities = [\"../x\"]",
        "capabilities = [\"a\", \"a\"]",
        "capabilities = [\"a\"]\nroot = \"/tmp\"",
        "capabilities = [\"a\"]\nchanges = [\"archive\"]",
        "changes = [\"a\"]",
        "capabilities = [\"a\"]\nextra = 1",
    ] {
        config(&format!("[openspec]\n{bad}\n"));
        assert!(!run(root, &["compile"]).status.success(), "{bad}");
    }
}

#[test]
fn module_collisions_name_both_sources() {
    let root = project("[openspec]\ncapabilities = [\"a/b-c\", \"a-b/c\"]\n");
    let root = root.path();
    for id in ["a/b-c", "a-b/c"] {
        write(
            &root.join(format!("openspec/specs/{id}/spec.md")),
            &fixture("added", "main.md"),
        );
    }
    fails(
        root,
        &["compile"],
        "\"a/b-c\" and \"a-b/c\" both compile to Lean module ABC",
    );

    write(&root.join(".bluffproof.toml"), CONFIG);
    write(
        &root.join("specs/01-shipping.feature"),
        "Feature: X\n  Rule: R\n    Scenario: S\n      Given a is 1\n      When run\n      Then b is 1\n",
    );
    fails(
        root,
        &["compile"],
        "the feature \"01-shipping\" in specs/ both compile",
    );
}

#[test]
fn passing_a_spec_path_explains_the_config() {
    let root = project(CONFIG);
    let spec = "openspec/specs/shipping/spec.md";
    fails(
        root.path(),
        &["compile", spec],
        "under [openspec] capabilities",
    );
    fails(
        root.path(),
        &["init", "--from", spec],
        "under [openspec] capabilities",
    );
}

fn hook(root: &Path, input: &Value) -> String {
    let mut child = cli(root)
        .args(["hook", "--agent", "claude", "--event", "PreToolUse"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("hook");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(json!({ "tool_input": input }).to_string().as_bytes())
        .expect("payload");
    let output = child.wait_with_output().expect("hook output");
    let response: Value = serde_json::from_slice(&output.stdout).expect("hook JSON");
    response["hookSpecificOutput"]["permissionDecision"]
        .as_str()
        .unwrap_or("allow")
        .to_owned()
}

#[test]
fn the_hook_asks_before_a_verified_requirement_changes() {
    let root = project(&format!("{CONFIG}changes = [\"listed\"]\n"));
    let root = root.path();
    let delta = fixture("added", "delta.md");
    for spec in [
        "specs/billing/spec.md",
        "changes/listed/specs/shipping/spec.md",
        "changes/other/specs/shipping/spec.md",
        "changes/unrelated/specs/billing/spec.md",
    ] {
        write(&root.join("openspec").join(spec), &delta);
    }
    for (path, expected) in [
        ("openspec/specs/shipping/spec.md", "ask"),
        ("openspec/changes/listed/specs/shipping/spec.md", "ask"),
        ("openspec/specs/billing/spec.md", "allow"),
        ("openspec/changes/other/specs/shipping/spec.md", "allow"),
        ("openspec/changes/new/specs/shipping/spec.md", "allow"),
        ("openspec/changes/listed/tasks.md", "allow"),
    ] {
        let edit = json!({"file_path": path, "old_string": "a", "new_string": "b"});
        assert_eq!(hook(root, &edit), expected, "{path}");
    }
    for (command, expected) in [
        ("rm -rf openspec/specs/shipping", "ask"),
        ("echo x > openspec/specs/shipping/spec.md", "ask"),
        ("cat openspec/specs/shipping/spec.md", "allow"),
        ("openspec validate --all --strict", "allow"),
        ("openspec list --specs", "allow"),
        ("openspec archive listed -y", "allow"),
        ("openspec archive unrelated -y", "allow"),
        ("openspec archive other -y", "ask"),
        ("openspec archive", "ask"),
        ("npx @fission-ai/openspec@latest archive other --yes", "ask"),
        ("mkdir -p openspec/changes/new/specs/shipping", "allow"),
    ] {
        assert_eq!(
            hook(root, &json!({"command": command})),
            expected,
            "{command}"
        );
    }
}

#[test]
fn agent_rules_mention_openspec_only_when_it_is_configured() {
    let root = project(CONFIG);
    passes(root.path(), &["agents"]);
    let rules = || fs::read_to_string(root.path().join("AGENTS.md")).expect("rules");
    assert!(rules().contains("[openspec] changes"));
    fs::remove_file(root.path().join(".bluffproof.toml")).expect("remove config");
    passes(root.path(), &["agents"]);
    assert!(!rules().contains("OpenSpec"));
}

fn copy(from: &Path, to: &Path) {
    fs::create_dir_all(to).expect("directory");
    for entry in fs::read_dir(from).expect("example") {
        let entry = entry.expect("entry");
        let name = entry.file_name();
        if name == ".lake" || name == "target" {
            continue;
        }
        if entry.path().is_dir() {
            copy(&entry.path(), &to.join(name));
        } else {
            fs::copy(entry.path(), to.join(name)).expect("copy");
        }
    }
}

#[test]
fn verify_proves_a_capability_and_fails_when_its_spec_moves_on() {
    let root = tempfile::tempdir().expect("project");
    let root = root.path();
    copy(&workspace_root().join("examples/openspec-shipping"), root);
    let verify = || {
        let mut command = lean_support::bluffproof(root)?;
        Some(
            command
                .args(["verify", "--proof-only", "--format", "json"])
                .output()
                .expect("verify"),
        )
    };
    let Some(output) = verify() else { return };
    let passed = report(&output);
    assert_eq!(passed["passed"], true, "{passed}");
    assert_eq!(passed["theoremsVerified"], 3);
    assert_eq!(
        passed["openspec"]["capabilities"],
        json!(["shipping/quote"])
    );

    write(&root.join("openspec/specs/billing/spec.md"), "# Unlisted\n");
    let output = verify().expect("lean");
    let passed = report(&output);
    assert_eq!(passed["passed"], true, "{passed}");
    assert_eq!(
        passed["openspec"]["unverifiedCapabilities"],
        json!(["billing"])
    );

    // A new requirement in a listed change needs its own theorem before verify passes.
    write(
        &root.join(".bluffproof.toml"),
        "[openspec]\ncapabilities = [\"shipping/quote\"]\nchanges = [\"free\"]\n",
    );
    write(
        &root.join("openspec/changes/free/specs/shipping/quote/spec.md"),
        "## ADDED Requirements\n\n### Requirement: An empty parcel costs the base price\n\nThe system SHALL charge the base price for an empty parcel.\n\n#### Scenario: Empty\n\n- **GIVEN** weightGrams is 0 and zone is domestic\n- **WHEN** a quote is requested\n- **THEN** accepted is true\n- **AND** cents is 400\n",
    );
    let failed = report(&verify().expect("lean"));
    assert_eq!(failed["passed"], false, "{failed}");
    assert!(failed.to_string().contains("out of sync"), "{failed}");
    passes(root, &["compile"]);
    let failed = report(&verify().expect("lean"));
    assert_eq!(failed["passed"], false, "a stub must not verify: {failed}");
}

/// A project with the hooks installed, where the change `edit` is listed as `changes` says, in a
/// session that has started. The capability has a nested path.
fn guarded(changes: &str) -> TempDir {
    let project = project(&format!(
        "[openspec]\ncapabilities = [\"shipping\", \"billing/tax\"]\nchanges = [{changes}]\n"
    ));
    let root = project.path();
    write(
        &root.join("openspec/specs/billing/tax/spec.md"),
        &fixture("added", "main.md"),
    );
    write(
        &root.join("openspec/changes/edit/specs/shipping/spec.md"),
        &fixture("all", "delta.md"),
    );
    passes(root, &["agents"]);
    event(root, "SessionStart", "");
    project
}

/// Runs one hook event of a session and returns what the agent is told about unapproved changes.
fn event(root: &Path, name: &str, command: &str) -> String {
    let mut child = cli(root)
        .args(["hook", "--agent", "claude", "--event", name])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("hook");
    let payload = json!({
        "cwd": root, "session_id": "S", "source": "startup",
        "tool_name": "Bash", "tool_use_id": command, "tool_input": {"command": command}
    });
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(payload.to_string().as_bytes())
        .expect("payload");
    let output = child.wait_with_output().expect("hook output");
    let reply: Value = serde_json::from_slice(&output.stdout).expect("hook JSON");
    let text = [
        &reply["hookSpecificOutput"]["additionalContext"],
        &reply["reason"],
    ]
    .into_iter()
    .filter_map(Value::as_str)
    .collect::<String>();
    if text.contains("changed without an approval") {
        text
    } else {
        String::new()
    }
}

/// Changes files behind the hook's back and returns what it reports.
fn behind(root: &Path, edit: impl FnOnce()) -> String {
    event(root, "PreToolUse", "make");
    edit();
    event(root, "PostToolUse", "make")
}

#[test]
fn the_guard_notices_script_edits_of_verified_specs() {
    let project = guarded("\"edit\"");
    let root = project.path();
    for spec in [
        "openspec/specs/billing/tax/spec.md",
        "openspec/changes/edit/specs/shipping/spec.md",
    ] {
        let path = root.join(spec);
        let text = fs::read_to_string(&path).expect("spec");
        let told = behind(root, || {
            write(
                &path,
                &text
                    .replace("cents is 2500", "cents is 1")
                    .replace("cents is 2600", "cents is 1"),
            );
        });
        assert!(told.contains(&format!("{spec} was modified")), "{told}");
        write(&path, &text);
    }
    let gone = root.join("openspec/specs/billing/tax/spec.md");
    let told = behind(root, || fs::remove_file(&gone).expect("remove"));
    assert!(told.contains("billing/tax/spec.md was deleted"), "{told}");
    assert!(event(root, "Stop", "").contains("billing/tax/spec.md was deleted"));
}

#[test]
fn the_guard_leaves_drafts_and_archived_changes_alone() {
    let project = guarded("\"edit\"");
    let root = project.path();
    let draft = root.join("openspec/changes/draft/specs/shipping/spec.md");
    for text in ["## ADDED Requirements\n", "## MODIFIED Requirements\n"] {
        assert_eq!(behind(root, || write(&draft, text)), "");
    }
    let changes = root.join("openspec/changes");
    let archive = || {
        fs::create_dir_all(changes.join("archive")).expect("archive");
        fs::rename(
            changes.join("edit"),
            changes.join("archive/2026-01-31-edit"),
        )
        .expect("move");
        write(
            &root.join("openspec/specs/shipping/spec.md"),
            &fixture("all", "archived.md"),
        );
    };
    event(root, "PreToolUse", "openspec archive edit -y");
    archive();
    assert_eq!(event(root, "PostToolUse", "openspec archive edit -y"), "");
    assert_eq!(event(root, "Stop", ""), "");
}

#[test]
fn the_guard_notices_an_archive_that_says_something_else() {
    let project = guarded("\"edit\"");
    let root = project.path();
    let told = behind(root, || {
        fs::remove_dir_all(root.join("openspec/changes/edit")).expect("remove");
        fs::create_dir_all(root.join("openspec/changes/archive/2026-01-31-edit")).expect("move");
        write(
            &root.join("openspec/specs/shipping/spec.md"),
            &fixture("all", "archived.md").replace("cents is 2600", "cents is 1"),
        );
    });
    assert!(
        told.contains("openspec/specs/shipping/spec.md was modified"),
        "{told}"
    );
}

#[test]
fn taking_a_spec_off_the_list_does_not_hide_an_edit() {
    let project = guarded("");
    let root = project.path();
    let config = root.join(".bluffproof.toml");
    let spec = root.join("openspec/specs/billing/tax/spec.md");
    let told = behind(root, || {
        write(&config, CONFIG);
        write(&spec, "# Nothing\n");
    });
    assert!(
        told.contains(".bluffproof.toml was modified")
            && told.contains("billing/tax/spec.md was modified"),
        "{told}"
    );

    // Once the user approves the shorter list, the spec is free to change.
    let project = guarded("");
    let root = project.path();
    let command = "echo x > .bluffproof.toml";
    event(root, "PreToolUse", command);
    write(&root.join(".bluffproof.toml"), CONFIG);
    assert_eq!(event(root, "PostToolUse", command), "");
    let spec = root.join("openspec/specs/billing/tax/spec.md");
    assert_eq!(behind(root, || write(&spec, "# Nothing\n")), "");
}

#[test]
fn a_struck_through_heading_is_refused() {
    let root = project("[openspec]\ncapabilities = \"all\"\n");
    let spec = fixture("added", "main.md");
    for (label, name) in [
        ("### Requirement: ", "requirement"),
        ("#### Scenario: ", "scenario"),
    ] {
        let (_, rest) = spec.split_once(label).expect(name);
        let title = rest.lines().next().expect(name);
        write(
            &root.path().join("openspec/specs/shipping/spec.md"),
            &spec.replacen(
                &format!("{label}{title}"),
                &format!("{label}~~{title}~~"),
                1,
            ),
        );
        fails(root.path(), &["compile"], "this heading is struck through");
    }
}

#[test]
fn an_indented_fence_cannot_swallow_an_unindented_tag_or_step() {
    let root = project(CONFIG);
    let spec = fixture("added", "main.md").replacen(
        "## Requirements",
        "    ```\n    example\n`@range(weightGrams, 0..100)`\n    ```\n\n## Requirements",
        1,
    );
    write(&root.path().join("openspec/specs/shipping/spec.md"), &spec);
    fails(root.path(), &["compile"], "inside an indented code fence");
}
