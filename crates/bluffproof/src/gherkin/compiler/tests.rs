use super::*;

/// A name is refused in the feature or gives a module that the forbidden scan accepts.
#[test]
fn names_the_scan_looks_for_are_quoted_or_refused() {
    let dir = tempfile::tempdir().expect("formal directory");
    let mut accepted = 0;
    for name in crate::lean_audit::scanned_words() {
        let field = format!(
            "Feature: F\n  Rule: R\n    Scenario: S\n      Given {name} is 1\n      When run\n      Then ok is true\n"
        );
        let variant = format!(
            "@enum(kind: {name}, other)\nFeature: F\n  Rule: R\n    Scenario: S\n      Given kind is {name}\n      When run\n      Then ok is true\n"
        );
        for source in [field, variant] {
            let Ok(feature) = crate::gherkin::parse_feature(Some("01-names"), &source) else {
                continue;
            };
            accepted += 1;
            let module = render_types(&feature)
                + &render_wire(&feature)
                + &render_examples(&feature).expect("examples");
            fs::write(dir.path().join("Names.lean"), module).expect("write module");
            crate::lean_audit::scan_forbidden_tokens_with_main(
                dir.path(),
                &dir.path().join("Main.lean"),
            )
            .unwrap_or_else(|err| panic!("{name}: {err}"));
        }
    }
    assert!(accepted > 50, "{accepted}");
}

#[test]
fn unchanged_files_do_not_count_toward_the_size_preflight() {
    let dir = tempfile::tempdir().expect("size dir");
    let same = dir.path().join("same");
    let changed = dir.path().join("changed");
    fs::write(&same, "x".repeat(9_000)).expect("same");
    fs::write(&changed, "y".repeat(10)).expect("changed");
    let planned = PlannedCompile {
        files: vec![(same, "x".repeat(9_000)), (changed, "z".repeat(20))],
        removals: Vec::new(),
        installation: None,
        metadata_from: BTreeMap::new(),
    };
    assert_eq!(planned_write_size(&planned, std::iter::empty()), 20);
}

#[test]
fn a_migrated_harness_source_counts_toward_the_size_preflight() {
    let dir = tempfile::tempdir().expect("size dir");
    let retired = dir.path().join("01_example_oracle.rs");
    let renumbered = dir.path().join("02_example_oracle.rs");
    fs::write(&retired, "x".repeat(9_000)).expect("retired");
    let planned = PlannedCompile {
        files: vec![(renumbered.clone(), "z".repeat(20))],
        removals: vec![retired.clone()],
        installation: None,
        metadata_from: BTreeMap::from([(renumbered, retired)]),
    };
    assert_eq!(planned_write_size(&planned, std::iter::empty()), 9_000);
}

#[cfg(unix)]
#[test]
fn an_acl_that_cannot_be_read_refuses_the_write() {
    let dir = tempfile::tempdir().expect("acl dir");
    let err = acl_verdict(&dir.path().join("missing"), Err("no such file".into()))
        .expect_err("unknown ACL is refused");
    assert!(err.contains("cannot tell"), "{err}");
}

#[cfg(unix)]
#[test]
fn staging_never_writes_through_a_symlink_at_the_staged_name() {
    let dir = tempfile::tempdir().expect("stage dir");
    let original = dir.path().join("harness");
    let victim = dir.path().join("victim");
    fs::write(&original, "old").expect("harness");
    fs::write(&victim, "victim").expect("victim");
    let planted = dir
        .path()
        .join(format!(".bluffproof-tx-{}-0", std::process::id()));
    std::os::unix::fs::symlink(&victim, &planted).expect("plant symlink");
    let project = ProjectRoot::new(dir.path());
    let held = project.open(&original).expect("original");
    let staged = stage_replacement(&project, &held, &original, &mut 0, "new").expect("staged");
    assert_ne!(staged, planted);
    assert_eq!(fs::read_to_string(&staged).expect("staged"), "new");
    assert_eq!(fs::read_to_string(&victim).expect("victim"), "victim");
    assert!(
        fs::symlink_metadata(&planted)
            .expect("planted")
            .file_type()
            .is_symlink()
    );
}

#[cfg(unix)]
#[test]
fn filling_a_replacement_refuses_a_staged_path_swapped_for_a_symlink() {
    let dir = tempfile::tempdir().expect("swap dir");
    let original = dir.path().join("harness");
    let victim = dir.path().join("victim");
    fs::write(&original, "old").expect("harness");
    fs::write(&victim, "victim").expect("victim");
    let project = ProjectRoot::new(dir.path());
    let held = project.open(&original).expect("original");
    let (staged, file) = create_staged_file(&project, &original, &mut 0).expect("staged");
    fs::remove_file(&staged).expect("unlink staged");
    std::os::unix::fs::symlink(&victim, &staged).expect("plant symlink");
    let err = fill_replacement(&project, &held, &staged, file, "new", || {})
        .expect_err("a swapped staged path is refused");
    assert_eq!(err.kind(), ErrorKind::Other, "{err}");
    assert!(err.to_string().contains("was replaced"), "{err}");
    assert_eq!(fs::read_to_string(&victim).expect("victim"), "victim");
}

#[cfg(unix)]
#[test]
fn filling_a_replacement_never_follows_a_symlink_swapped_in_after_creation() {
    let dir = tempfile::tempdir().expect("swap dir");
    let original = dir.path().join("harness");
    let victim = dir.path().join("victim");
    fs::write(&original, "old").expect("harness");
    fs::write(&victim, "victim").expect("victim");
    let project = ProjectRoot::new(dir.path());
    let held = project.open(&original).expect("original");
    let (staged, file) = create_staged_file(&project, &original, &mut 0).expect("staged");
    let err = fill_replacement(&project, &held, &staged, file, "new", || {
        fs::remove_file(&staged).expect("unlink staged");
        std::os::unix::fs::symlink(&victim, &staged).expect("plant symlink");
    })
    .expect_err("a swapped staged path is refused");
    assert_eq!(fs::read_to_string(&victim).expect("victim"), "victim");
    assert_eq!(err.kind(), ErrorKind::Other, "{err}");
    assert!(err.to_string().contains("was replaced"), "{err}");
}

fn no_hard_links(_: &Path, _: &Path) -> std::io::Result<()> {
    Err(std::io::Error::new(ErrorKind::Unsupported, "no hard links"))
}

#[test]
fn a_backup_without_hard_links_never_replaces_a_file_put_at_its_name() {
    let dir = tempfile::tempdir().expect("nolink race dir");
    let target = dir.path().join("harness");
    fs::write(&target, "old").expect("harness");
    let taken = std::cell::RefCell::new(None);
    let mut tx = WriteTransaction::new(ProjectRoot::new(dir.path()));
    let (staged, hardlinked) = tx
        .backup_original_with(&target, no_hard_links, |from, to| {
            if taken.borrow().is_none() {
                fs::write(to, "foreign")?;
                *taken.borrow_mut() = Some(to.to_path_buf());
            }
            rename_no_replace(&ProjectRoot::new(dir.path()), from, to)
        })
        .expect("backup");
    let taken = taken.into_inner().expect("the race ran");
    assert_eq!(fs::read_to_string(&taken).expect("foreign"), "foreign");
    assert!(!hardlinked);
    assert_ne!(staged, taken);
    assert_eq!(fs::read_to_string(&staged).expect("backup"), "old");
    assert!(!target.exists());
}

#[test]
fn a_backup_without_hard_links_never_leaves_a_placeholder_behind() {
    let dir = tempfile::tempdir().expect("nolink fail dir");
    let target = dir.path().join("harness");
    fs::write(&target, "old").expect("harness");
    let mut tx = WriteTransaction::new(ProjectRoot::new(dir.path()));
    tx.backup_original_with(&target, no_hard_links, |_, _| {
        Err(std::io::Error::new(ErrorKind::Unsupported, "no rename"))
    })
    .expect_err("backup fails");
    assert_eq!(fs::read_to_string(&target).expect("kept"), "old");
    let names: Vec<_> = fs::read_dir(dir.path())
        .expect("list")
        .map(|entry| entry.expect("entry").file_name())
        .collect();
    assert_eq!(names, [target.file_name().expect("name")]);
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn a_file_system_without_a_no_replace_rename_fails_with_a_named_error() {
    use rustix::io::Errno;
    let from = Path::new("harness");
    for errno in [Errno::INVAL, Errno::NOTSUP, Errno::NOSYS] {
        let err = no_replace_rename_error(from, errno);
        assert_eq!(err.kind(), ErrorKind::Unsupported, "{err}");
        assert!(
            err.to_string()
                .contains("no rename that refuses to replace an existing name"),
            "{err}"
        );
    }
    assert_eq!(
        no_replace_rename_error(from, Errno::EXIST).kind(),
        ErrorKind::AlreadyExists
    );
}

/// Plays another process that takes the first backup name between the pick and the link.
fn racing_link(
    taken: &std::cell::RefCell<Option<PathBuf>>,
    from: &Path,
    to: &Path,
) -> std::io::Result<()> {
    if taken.borrow().is_none() {
        fs::write(to, "foreign")?;
        *taken.borrow_mut() = Some(to.to_path_buf());
    }
    fs::hard_link(from, to)
}

#[test]
fn a_backup_name_another_process_takes_is_never_replaced() {
    let dir = tempfile::tempdir().expect("backup dir");
    let target = dir.path().join("harness");
    fs::write(&target, "old").expect("harness");
    let taken = std::cell::RefCell::new(None);
    let mut tx = WriteTransaction::new(ProjectRoot::new(dir.path()));
    let (staged, hardlinked) = tx
        .backup_original_with(
            &target,
            |from, to| racing_link(&taken, from, to),
            |from, to| rename_no_replace(&ProjectRoot::new(dir.path()), from, to),
        )
        .expect("backup");
    let taken = taken.into_inner().expect("the race ran");
    assert_ne!(staged, taken);
    assert_eq!(fs::read_to_string(&taken).expect("foreign"), "foreign");
    assert_eq!(fs::read_to_string(&staged).expect("backup"), "old");
    assert!(hardlinked);
    assert_eq!(fs::read_to_string(&target).expect("kept"), "old");
}

#[test]
fn a_removed_file_comes_back_on_rollback_without_stray_staged_names() {
    let dir = tempfile::tempdir().expect("removal dir");
    let target = dir.path().join("01_example_oracle.rs");
    fs::write(&target, "old").expect("harness");
    let mut tx = WriteTransaction::new(ProjectRoot::new(dir.path()));
    tx.remove_file(&target).expect("remove");
    assert!(!target.exists());
    assert_eq!(tx.rollback(), Vec::<String>::new());
    assert_eq!(fs::read_to_string(&target).expect("restored"), "old");
    let names: Vec<_> = fs::read_dir(dir.path())
        .expect("list")
        .map(|entry| entry.expect("entry").file_name())
        .collect();
    assert_eq!(names, [target.file_name().expect("name")]);
}

#[test]
fn a_backup_without_hard_links_claims_a_fresh_name_first() {
    let dir = tempfile::tempdir().expect("nolink dir");
    let target = dir.path().join("harness");
    fs::write(&target, "old").expect("harness");
    let planted = dir
        .path()
        .join(format!(".bluffproof-tx-{}-1", std::process::id()));
    let mut tx = WriteTransaction::new(ProjectRoot::new(dir.path()));
    let (staged, hardlinked) = tx
        .backup_original_with(
            &target,
            |_, _| {
                if !exists_or_symlink(&planted) {
                    fs::write(&planted, "foreign")?;
                }
                Err(std::io::Error::new(ErrorKind::Unsupported, "no hard links"))
            },
            |from, to| rename_no_replace(&ProjectRoot::new(dir.path()), from, to),
        )
        .expect("backup");
    assert!(!hardlinked);
    assert_ne!(staged, planted);
    assert_eq!(fs::read_to_string(&planted).expect("foreign"), "foreign");
    assert_eq!(fs::read_to_string(&staged).expect("backup"), "old");
    assert!(!target.exists());
}

#[cfg(unix)]
#[test]
fn owned_temp_dirs_never_reuse_an_existing_path() {
    let first = create_owned_temp_dir("owned-test").expect("first");
    let second = create_owned_temp_dir("owned-test").expect("second");
    assert_ne!(first, second);
    fs::remove_dir(first).expect("rm first");
    fs::remove_dir(second).expect("rm second");
}

#[test]
fn a_staged_backup_left_behind_fails_the_commit() {
    let dir = tempfile::tempdir().expect("commit dir");
    let target = dir.path().join("target");
    let staged = dir.path().join("staged");
    fs::write(&target, "new").expect("target");
    fs::create_dir(&staged).expect("staged dir cannot be removed as a file");
    let mut tx = WriteTransaction::new(ProjectRoot::new(dir.path()));
    tx.ops.push(RollbackOp::StagedReplace {
        target: target.clone(),
        staged: staged.clone(),
    });
    let err = tx.commit().expect_err("retained backup is an error");
    assert!(err.contains(&staged.display().to_string()), "{err}");
    assert_eq!(fs::read_to_string(target).expect("kept"), "new");
}

#[cfg(unix)]
#[test]
fn in_place_fallback_refuses_a_hard_linked_file() {
    let dir = tempfile::tempdir().expect("link dir");
    let file = dir.path().join("harness");
    let snapshot = dir.path().join("snapshot");
    fs::write(&file, "old").expect("harness");
    fs::hard_link(&file, &snapshot).expect("link");
    let held = fs::File::open(&file).expect("original");
    let mut tx = WriteTransaction::new(ProjectRoot::new(dir.path()));
    let err = tx
        .write_in_place_fallback(&file, "new", &held)
        .expect_err("hard link refused");
    assert!(err.contains("hard links"), "{err}");
    assert_eq!(fs::read_to_string(snapshot).expect("snapshot"), "old");
}

/// The way a file is written when its directory allows no new names. It is called directly, since
/// such a directory does not stop root.
#[test]
fn a_file_written_in_place_gets_its_bytes_and_mode_back() {
    use std::os::unix::fs::PermissionsExt;

    let dir = tempfile::tempdir().expect("project");
    let file = dir.path().join("harness");
    let mode = || fs::metadata(&file).expect("metadata").permissions().mode() & 0o777;
    for (source, readonly) in [("a longer text", false), ("s", false), ("other", true)] {
        fs::write(&file, "before").expect("harness");
        fs::set_permissions(&file, fs::Permissions::from_mode(0o640)).expect("mode");
        let held = fs::File::open(&file).expect("original");
        let mut tx = WriteTransaction::new(ProjectRoot::new(dir.path()));
        tx.write_in_place_fallback(&file, source, &held)
            .expect("written");
        assert_eq!(fs::read_to_string(&file).expect("new text"), source);
        // A second write keeps the first copy, which is the one to go back to.
        tx.write_in_place_fallback(&file, "again", &held)
            .expect("written twice");
        let [RollbackOp::InPlaceBackup(backup)] = tx.ops.as_mut_slice() else {
            panic!("one backup");
        };
        if readonly {
            backup.permissions.set_mode(0o440);
        }
        let recovery = backup.recovery.clone();
        assert_eq!(fs::read(&recovery).expect("copy"), b"before");
        assert_eq!(tx.rollback(), Vec::<String>::new());
        assert_eq!(fs::read_to_string(&file).expect("old text"), "before");
        assert_eq!(mode(), if readonly { 0o440 } else { 0o640 });
        assert!(!recovery.exists(), "the copy is no longer needed");
        fs::remove_file(&file).expect("next case");
    }
}

#[test]
fn a_rollback_names_what_it_could_not_restore() {
    use std::os::unix::fs::PermissionsExt;

    let dir = tempfile::tempdir().expect("project");
    let project = ProjectRoot::new(dir.path());
    let path = |name: &str| dir.path().join(name);
    fs::write(path("script"), "").expect("script");
    fs::write(path("copy"), "before").expect("copy");
    fs::create_dir(path("dir")).expect("directory");
    let chmod = |name: &str| RollbackOp::Chmod {
        path: path(name),
        permissions: fs::Permissions::from_mode(0o700),
    };
    rollback_single_op(&project, RollbackOp::Created(path("gone"))).expect("already gone");
    rollback_single_op(&project, chmod("script")).expect("mode restored");
    let mode = fs::metadata(path("script"))
        .expect("metadata")
        .permissions();
    assert_eq!(mode.mode() & 0o777, 0o700);

    let backup = FileBackup {
        path: path("gone"),
        bytes: b"before".to_vec(),
        recovery: path("copy"),
        permissions: fs::Permissions::from_mode(0o600),
    };
    let staged = RollbackOp::StagedRemoval {
        original: path("target"),
        staged: path("gone"),
    };
    for (op, expected) in [
        (RollbackOp::Created(path("dir")), "removing"),
        (staged, "from retained backup"),
        (RollbackOp::InPlaceBackup(backup), "backup preserved at"),
        (chmod("gone"), "restoring permissions on"),
    ] {
        let err = rollback_single_op(&project, op).expect_err(expected);
        assert!(err.contains(expected), "{err}");
    }
    assert!(path("copy").exists(), "the copy stays for the user");
}

#[test]
fn a_write_probe_that_cannot_be_removed_is_reported_with_its_path() {
    let dir = tempfile::tempdir().expect("probe dir");
    let create = |probe: &Path| fs::File::create_new(probe).map(drop);
    let err = probe_writable(dir.path(), create, |_| Err(std::io::Error::other("busy")))
        .expect_err("a retained probe is an error");
    let probe = dir
        .path()
        .join(format!(".bluffproof-write-probe-{}-0", std::process::id()));
    assert!(err.contains(&probe.display().to_string()), "{err}");
    assert!(probe.is_file());
    probe_writable(dir.path(), create, |probe| fs::remove_file(probe)).expect("removable probe");
}

const HEADER: &str = "import Lean.Data.Json\nimport Specs.Alpha\nimport Specs.Beta\nopen Lean\n";
const MAIN: &str = r#"def processPayload (j : Json) : Except String Json := do
  let specJson ← getObjField "envelope" "spec" j
  let slug ← specJson.getStr?
  let inputJson ← getObjField "envelope" "input" j
  dispatchSpec slug inputJson

private def processLine (line : String) : String :=
  let outcome : Except String Json := do
    let j ← Json.parse line
    processPayload j
  match outcome with
  | Except.ok out => out.compress
  | Except.error msg => (Json.mkObj [("error", toJson msg)]).compress

private partial def loop (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    pure ()
  else
    let trimmed := line.trimAscii.toString
    stdout.putStrLn (processLine trimmed)
    stdout.flush
    loop stdin stdout

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  loop stdin stdout
"#;

fn dispatcher(name: &str, arms: &str) -> String {
    format!(
        "private def {name} (slug : String) (inputJson : Json) : Except String Json :=\n  match slug with\n{arms}  | other => Except.error s!\"unknown '{{other}}'\"\n\n"
    )
}

fn project(entries: &[(&str, &str)]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("route project");
    let specs = dir.path().join("formal/Specs");
    fs::create_dir_all(&specs).expect("create formal/Specs");
    for name in ["Alpha", "Beta"] {
        fs::write(
                specs.join(format!("{name}.lean")),
                format!("namespace Specs.{name}\ndef evalWireJson (j : Lean.Json) : Except String Lean.Json := .ok j\nend Specs.{name}\n"),
            )
            .expect("write spec");
    }
    for (path, source) in entries {
        fs::write(dir.path().join(path), source).expect("write entry");
    }
    dir
}

fn route(map: &MainRouteMap, slug: &str) -> Option<String> {
    map.routes.get(slug).cloned().flatten()
}

#[test]
fn routes_come_from_the_dispatcher_main_reaches() {
    let legacy = dispatcher(
        "dispatchLegacy",
        "  | \"alpha\" => Specs.Beta.evalWireJson inputJson\n",
    );
    let current = dispatcher(
        "dispatchCurrent",
        "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n",
    );
    let source = format!(
        "{HEADER}{legacy}{current}{}",
        MAIN.replace("dispatchSpec", "dispatchCurrent")
    );
    let dir = project(&[("formal/Main.lean", &source)]);
    let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
    assert_eq!(route(&map, "alpha").as_deref(), Some("Alpha"));

    let both = format!(
        "{HEADER}{legacy}{current}{}",
        MAIN.replace(
            "dispatchSpec slug inputJson",
            "let _ := dispatchLegacy slug inputJson\n  dispatchCurrent slug inputJson"
        )
    );
    fs::write(dir.path().join("formal/Main.lean"), both).expect("rewrite Main");
    let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
    assert!(map.routes.is_empty(), "{:?}", map.routes);
    assert!(
        map.unproven
            .as_deref()
            .is_some_and(|why| why.contains("several")),
        "{:?}",
        map.unproven
    );
}

#[test]
fn a_transformed_request_slug_credits_no_route() {
    let arms = "  | \"Alpha\" => Specs.Alpha.evalWireJson inputJson\n  | \"alpha\" => Specs.Beta.evalWireJson inputJson\n";
    for call in [
        "dispatchSpec slug.toLower inputJson",
        "dispatchSpec (slug.drop 3) inputJson",
        "let s := slug.toLower\n  dispatchSpec s inputJson",
    ] {
        let source = format!(
            "{HEADER}{}{}",
            dispatcher("dispatchSpec", arms),
            MAIN.replace("dispatchSpec slug inputJson", call)
        );
        let dir = project(&[("formal/Main.lean", &source)]);
        let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
        assert!(map.routes.is_empty(), "{call}: {:?}", map.routes);
        assert!(map.unproven.is_some(), "{call}");
    }
    let transformed =
        dispatcher("dispatchSpec", arms).replace("match slug with", "match slug.toLower with");
    let dir = project(&[("formal/Main.lean", &format!("{HEADER}{transformed}{MAIN}"))]);
    let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
    assert!(map.unproven.is_some(), "{:?}", map.routes);
}

#[test]
fn helpers_behind_an_open_or_a_local_binding_are_not_credited() {
    let helper = "namespace Old\ndef runModel (j : Json) : Except String Json := Specs.Alpha.evalWireJson j\nend Old\n\n";
    let opened = format!(
        "{HEADER}open Specs.Beta\n{helper}{}{MAIN}",
        dispatcher("dispatchSpec", "  | \"alpha\" => runModel inputJson\n")
    );
    let dir = project(&[("formal/Main.lean", &opened)]);
    let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
    assert_not_a_route(&map);

    let alpha = "def helper (j : Json) := Specs.Alpha.evalWireJson j\n\n";
    let shadowed = format!(
        "{HEADER}{alpha}{}{MAIN}",
        dispatcher(
            "dispatchSpec",
            "  | \"custom\" =>\n    let helper := Specs.Beta.evalWireJson\n    helper inputJson\n"
        )
    );
    fs::write(dir.path().join("formal/Main.lean"), shadowed).expect("rewrite Main");
    let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
    assert_not_a_route(&map);
}

#[test]
fn escaped_route_literals_decode_like_lean() {
    assert_eq!(
        parse_route_literal("\"\\x72ate-limit\"").as_deref(),
        Some("rate-limit")
    );
    assert_eq!(
        parse_route_literal("\"r\\u0061te\"").as_deref(),
        Some("rate")
    );
    assert_eq!(parse_route_literal("\"rate\\q\""), None);
    assert_eq!(parse_route_literal("\"rate\\x7\""), None);
}

#[test]
fn custom_helper_arms_are_not_credited() {
    let helper = "namespace Adapters\ndef alphaImpl (j : Json) : Except String Json := Specs.Alpha.evalWireJson j\nend Adapters\n\n";
    let arms = "  | \"01-alpha\" => Adapters.alphaImpl inputJson\n  | \"alpha\" => Specs.Beta.evalWireJson inputJson\n";
    let source = format!("{HEADER}{helper}{}{MAIN}", dispatcher("dispatchSpec", arms));
    let dir = project(&[("formal/Main.lean", &source)]);
    let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
    assert_not_a_route(&map);
}

fn assert_not_a_route(map: &MainRouteMap) {
    assert!(map.routes.is_empty(), "{:?}", map.routes);
    assert_eq!(
        map.unproven.as_deref(),
        Some(
            "dispatchSpec has a branch that is not a route to a spec evaluator or the unknown-route error, so parity cannot prove that each reply comes from the evaluator in formal/Main.lean"
        )
    );
}

#[test]
fn every_branch_of_the_route_match_must_reach_an_evaluator_or_the_unknown_route_error() {
    let alpha = "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n";
    let with_branches = |arms: &str, fallback: &str| {
        let table = dispatcher("dispatchSpec", arms).replace(
            "  | other => Except.error s!\"unknown '{other}'\"",
            fallback,
        );
        format!("{HEADER}{table}{MAIN}")
    };
    let generated = "  | other => Except.error s!\"unknown spec '{other}'\"";
    let dir = project(&[]);
    let main = dir.path().join("formal/Main.lean");
    for fallback in [
        generated,
        "  | _ => Except.error \"unknown\"",
        "  | other =>\n    Except.error s!\"no route {other} here\"",
    ] {
        fs::write(&main, with_branches(alpha, fallback)).expect("write Main");
        let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
        assert_eq!(map.unproven, None, "{fallback}");
        assert_eq!(route(&map, "alpha").as_deref(), Some("Alpha"), "{fallback}");
    }
    let next_header = with_branches(alpha, generated).replace(
        "\ndef processPayload",
        "\n@[inline]\nprivate def processPayload",
    );
    fs::write(&main, next_header).expect("write Main");
    let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
    assert_eq!(
        route(&map, "alpha").as_deref(),
        Some("Alpha"),
        "{:?}",
        map.unproven
    );
    let constant = "  | \"alpha\" => .ok (Json.mkObj [(\"result\", 5)])\n";
    for (arms, fallback) in [
        (&format!("{constant}{alpha}")[..], generated),
        (&format!("{alpha}  | \"x\" => .ok Json.null\n"), generated),
        (alpha, "  | _ => .ok (Json.mkObj [(\"result\", 5)])"),
        (alpha, "  | _ => Except.ok Json.null"),
        (
            alpha,
            "  | other => if other == \"beta\" then .ok Json.null else Except.error \"unknown\"",
        ),
        (
            alpha,
            "  | other => Except.error s!\"{other}\" <|> .ok Json.null",
        ),
        (
            alpha,
            "  | other => Except.error s!\"{(Json.null).compress}\"",
        ),
        (
            alpha,
            "  | other => Except.error \"x\"\n  where helper := 5",
        ),
        (alpha, "  | _ => Except.error \"x\"\n<|> .ok Json.null"),
    ] {
        fs::write(&main, with_branches(arms, fallback)).expect("write Main");
        let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
        assert_not_a_route(&map);
    }
    for arms in [
        format!("  | \"alpha\" | \"x\" => Specs.Beta.evalWireJson inputJson\n{alpha}"),
        format!("{alpha}  | \"\\x61lpha\" => Specs.Beta.evalWireJson inputJson\n"),
    ] {
        fs::write(&main, with_branches(&arms, generated)).expect("write Main");
        let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
        assert!(map.routes.is_empty(), "{arms}: {:?}", map.routes);
        assert_eq!(
            map.unproven.as_deref(),
            Some(
                "dispatchSpec matches \"alpha\" in more than one branch, so parity cannot prove which branch replies in formal/Main.lean"
            ),
            "{arms}"
        );
    }
}

#[test]
fn only_the_generated_envelope_binding_and_input_binder_are_credited() {
    let arms = "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n";
    let generated = format!("{HEADER}{}{MAIN}", dispatcher("dispatchSpec", arms));
    let dir = project(&[("formal/Main.lean", &generated)]);
    let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
    assert_eq!(route(&map, "alpha").as_deref(), Some("Alpha"));
    let other_field = MAIN.replace("\"envelope\" \"spec\" j", "\"envelope\" \"kind\" j");
    let other_input = dispatcher(
        "dispatchSpec",
        "  | \"alpha\" => Specs.Alpha.evalWireJson slug.toJson\n",
    );
    let local_spec = "namespace Specs.Alpha\ndef evalWireJson (j : Json) : Except String Json := .ok j\nend Specs.Alpha\n\n";
    for source in [
        format!("{HEADER}{}{other_field}", dispatcher("dispatchSpec", arms)),
        format!(
            "{HEADER}{local_spec}{}{MAIN}",
            dispatcher("dispatchSpec", arms)
        ),
        format!("{HEADER}{other_input}{MAIN}"),
        format!(
            "{HEADER}namespace Inner\n{}end Inner\n{}",
            dispatcher("dispatchSpec", arms),
            MAIN.replace("dispatchSpec", "Inner.dispatchSpec")
        ),
    ] {
        fs::write(dir.path().join("formal/Main.lean"), &source).expect("rewrite Main");
        let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
        assert_eq!(route(&map, "alpha"), None, "{source}");
    }
}

#[test]
fn only_the_envelope_bindings_passed_unchanged_are_credited() {
    let arms = "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n";
    let with_call = |call: &str| {
        format!(
            "{HEADER}{}{}",
            dispatcher("dispatchSpec", arms),
            MAIN.replace("dispatchSpec slug inputJson", call)
        )
    };
    let dir = project(&[]);
    for call in [
        "dispatchSpec slug inputJson",
        "dispatchSpec (slug) (inputJson)",
        "dispatchSpec ((slug)) inputJson",
        "(dispatchSpec slug inputJson)",
        "dispatchSpec slug\n    inputJson",
    ] {
        fs::write(dir.path().join("formal/Main.lean"), with_call(call)).expect("write Main");
        let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
        assert_eq!(
            route(&map, "alpha").as_deref(),
            Some("Alpha"),
            "{call}: {:?}",
            map.unproven
        );
    }
    let spec = "`spec` string";
    let input = "`input` value";
    for (call, blamed) in [
        ("dispatchSpec (slug).flipped inputJson", spec),
        ("dispatchSpec (slug) |>.flipped inputJson", spec),
        ("dispatchSpec (slug)[0] inputJson", spec),
        ("dispatchSpec inputJson slug", spec),
        ("dispatchSpec slug (inputJson).flipped", input),
        ("dispatchSpec slug inputJson |>.map id", input),
        ("dispatchSpec slug inputJson >>= pure", input),
        ("(dispatchSpec slug inputJson).map id", input),
        ("dispatchSpec slug Json.null", input),
        ("dispatchSpec slug (Json.num 0)", input),
        ("dispatchSpec slug j", input),
        (
            "let other ← getObjField \"envelope\" \"kind\" j\n  dispatchSpec slug other",
            input,
        ),
        (
            "let inputJson := Json.null\n  dispatchSpec slug inputJson",
            input,
        ),
    ] {
        fs::write(dir.path().join("formal/Main.lean"), with_call(call)).expect("write Main");
        let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
        assert_eq!(route(&map, "alpha"), None, "{call}: {:?}", map.routes);
        let why = map.unproven.unwrap_or_default();
        assert!(why.contains(blamed), "{call}: {why}");
    }
}

#[test]
fn only_the_spec_module_that_owns_an_evaluator_answers_for_it() {
    let arms = "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n";
    let source = |header: &str| format!("{header}{}{MAIN}", dispatcher("dispatchSpec", arms));
    let dir = project(&[]);
    let specs = dir.path().join("formal/Specs");
    let alpha_in_beta = "namespace Specs.Alpha\ndef evalWireJson (j : Lean.Json) : Except String Lean.Json := .ok j\nend Specs.Alpha\n";
    fs::write(specs.join("Beta.lean"), alpha_in_beta).expect("write Beta");
    let beta_only = "import Lean.Data.Json\nimport Specs.Beta\nopen Lean\n";
    fs::write(dir.path().join("formal/Main.lean"), source(beta_only)).expect("write Main");
    let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
    assert_eq!(route(&map, "alpha"), None, "{:?}", map.routes);
    assert!(map.unproven.is_some(), "{:?}", map.routes);

    fs::write(
            specs.join("Alpha.lean"),
            "namespace Specs.Alpha\nprivate def evalWireJson (j : Lean.Json) : Except String Lean.Json := .ok j\nend Specs.Alpha\n",
        )
        .expect("write private Alpha");
    fs::write(dir.path().join("formal/Main.lean"), source(HEADER)).expect("write Main");
    let map = main_route_stems(dir.path(), Path::new("formal/Main.lean"));
    assert_eq!(route(&map, "alpha"), None, "{:?}", map.routes);
}

#[test]
fn routes_are_credited_only_when_main_prints_the_compressed_dispatcher_result() {
    let source = |main: &str| {
        format!(
            "{HEADER}{}{main}",
            dispatcher(
                "dispatchSpec",
                "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n"
            )
        )
    };
    let dir = project(&[("formal/Main.lean", &source(MAIN))]);
    let read = |main: &str| {
        fs::write(dir.path().join("formal/Main.lean"), source(main)).expect("write Main");
        main_route_stems(dir.path(), Path::new("formal/Main.lean"))
    };
    for credited in [
        MAIN.to_owned(),
        MAIN.replace("Except.ok out", ".ok out")
            .replace("Except.error msg", ".error msg"),
    ] {
        let map = read(&credited);
        assert_eq!(
            route(&map, "alpha").as_deref(),
            Some("Alpha"),
            "{:?}",
            map.unproven
        );
    }
    let no_reply = "processLine does not reply with the compressed result of processPayload, so parity cannot prove";
    let no_print =
        "loop does not print the result of processLine to standard output, so parity cannot prove";
    for (from, to, why) in [
        (
            "  | Except.ok out => out.compress",
            "  | Except.ok _ => Json.null.compress",
            no_reply,
        ),
        (
            "  | Except.ok out => out.compress",
            "  | Except.ok out => (Json.arr #[out]).compress",
            no_reply,
        ),
        (
            "    processPayload j\n",
            "    if line.isEmpty then return Json.null\n    processPayload j\n",
            no_reply,
        ),
        (
            "    let j ← Json.parse line\n",
            "    let processPayload := fun (_ : Json) => (pure Json.null : Except String Json)\n    let j ← Json.parse line\n",
            no_reply,
        ),
        (
            "    processPayload j\n",
            "    pure Json.null <*\n    processPayload j\n",
            no_reply,
        ),
        (
            "    processPayload j\n",
            "    if line.isEmpty then pure Json.null else\n    processPayload j\n",
            no_reply,
        ),
        (
            "private def processLine",
            "namespace Shadow\ndef processPayload (_ : Json) : Except String Json := .ok Json.null\nend Shadow\n\nopen Shadow in\nprivate def processLine",
            no_reply,
        ),
        (
            "    processPayload j\n  match outcome with\n  | Except.ok out => out.compress\n  | Except.error msg => (Json.mkObj [(\"error\", toJson msg)]).compress\n",
            "    Json.parse line\n  match outcome >>= processPayload with\n  | Except.ok out => out.compress\n  | Except.error msg => (Json.mkObj [(\"error\", toJson msg)]).compress\n",
            no_reply,
        ),
        (
            "  let stdin ← IO.getStdin\n",
            "  let _ := processPayload Json.null\n  let stdin ← IO.getStdin\n",
            "main does not reply with the compressed result of processPayload",
        ),
        (
            "    stdout.putStrLn (processLine trimmed)\n",
            "    let _ := processLine trimmed\n    stdout.putStrLn \"{}\"\n",
            no_print,
        ),
        (
            "  let stdout ← IO.getStdout\n",
            "  let stdout ← IO.getStderr\n",
            no_print,
        ),
        (
            "    loop stdin stdout\n\ndef",
            "    loop stdin stdin\n\ndef",
            no_print,
        ),
    ] {
        assert!(MAIN.contains(from), "{from}");
        let map = read(&MAIN.replacen(from, to, 1));
        assert!(map.routes.is_empty(), "{to}: {:?}", map.routes);
        let reason = map.unproven.unwrap_or_default();
        assert!(reason.contains(why), "{to}: {reason}");
    }
}

const PLAIN_PRINT: &str = "    let trimmed := line.trimAscii.toString\n    stdout.putStrLn (processLine trimmed)\n    stdout.flush\n";
const GUARDED_PRINT: &str = "    let trimmed := line.trimAscii.toString\n    if trimmed.isEmpty then\n      stdout.putStrLn (Json.mkObj [(\"error\", toJson \"empty request line\")]).compress\n      stdout.flush\n    else\n      stdout.putStrLn (processLine trimmed)\n      stdout.flush\n";

fn alpha_entry(main: &str) -> String {
    format!(
        "{HEADER}{}{main}",
        dispatcher(
            "dispatchSpec",
            "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n"
        )
    )
}

fn alpha_routes(dir: &tempfile::TempDir, main: &str) -> MainRouteMap {
    fs::write(dir.path().join("formal/Main.lean"), alpha_entry(main)).expect("write Main");
    main_route_stems(dir.path(), Path::new("formal/Main.lean"))
}

#[test]
fn routes_stay_credited_for_the_generated_read_loop() {
    let dir = project(&[("formal/Main.lean", &alpha_entry(MAIN))]);
    assert!(MAIN.contains(PLAIN_PRINT));
    let split = MAIN.find("private partial def loop").expect("loop");
    let (head, tail) = MAIN.split_at(split);
    let renamed = format!(
        "{head}{}",
        tail.replacen(PLAIN_PRINT, GUARDED_PRINT, 1)
            .replace("stdin", "input")
            .replace("stdout", "output")
            .replace("line", "raw")
            .replace("empty request raw", "empty request line")
            .replace("trimmed", "request")
            .replace("loop", "serve")
    );
    let mut wide = head.to_owned();
    for line in tail.lines() {
        let indent = line.len() - line.trim_start().len();
        writeln!(wide, "{}{}", " ".repeat(indent * 2), line.trim_start()).expect("indent");
    }
    for credited in [
        MAIN.to_owned(),
        MAIN.replacen(PLAIN_PRINT, GUARDED_PRINT, 1),
        renamed,
        MAIN.replace("private partial def loop", "partial def loop"),
        MAIN.replace("  loop stdin stdout\n", "  loop stdin stdout -- serve\n"),
        wide,
    ] {
        let map = alpha_routes(&dir, &credited);
        assert_eq!(
            route(&map, "alpha").as_deref(),
            Some("Alpha"),
            "{credited}\n{:?}",
            map.unproven
        );
    }
}

#[test]
fn routes_are_credited_only_when_every_request_line_reaches_the_print() {
    let dir = project(&[("formal/Main.lean", &alpha_entry(MAIN))]);
    let guarded = MAIN.replacen(PLAIN_PRINT, GUARDED_PRINT, 1);
    let unreached = "loop does not print the result of processLine for every request line, so parity cannot prove that each reply is the evaluator's result unchanged";
    let print = "    stdout.putStrLn (processLine trimmed)\n";
    // A print that shares its line with a branch was already rejected by the statement check.
    assert_unproven(
        &dir,
        MAIN,
        print,
        "    if false then stdout.putStrLn (processLine trimmed) else stdout.putStrLn \"{}\"\n",
        "loop does not print the result of processLine to standard output, so parity cannot prove",
    );
    for (base, from, to, why) in [
        (
            MAIN,
            print,
            "    if false then\n      stdout.putStrLn (processLine trimmed)\n    else\n      stdout.putStrLn \"{}\"\n",
            unreached,
        ),
        (
            MAIN,
            print,
            "    match trimmed with\n    | \"\" => stdout.putStrLn \"{}\"\n    | _ =>\n      stdout.putStrLn (processLine trimmed)\n",
            unreached,
        ),
        (
            MAIN,
            print,
            "    when false do\n      stdout.putStrLn (processLine trimmed)\n    stdout.putStrLn \"{}\"\n",
            unreached,
        ),
        (
            MAIN,
            print,
            "    unless true do\n      stdout.putStrLn (processLine trimmed)\n    stdout.putStrLn \"{}\"\n",
            unreached,
        ),
        (
            MAIN,
            print,
            "    stdout.putStrLn \"{}\"\n    if true then return\n    stdout.putStrLn (processLine trimmed)\n",
            unreached,
        ),
        (
            MAIN,
            print,
            "    for _ in [0:1] do\n      continue\n      stdout.putStrLn (processLine trimmed)\n    stdout.putStrLn \"{}\"\n",
            unreached,
        ),
        (
            MAIN,
            "    stdout.putStrLn (processLine trimmed)\n    stdout.flush\n    loop stdin stdout\n",
            "    stdout.putStrLn \"{}\"\n    loop stdin stdout\n    stdout.putStrLn (processLine trimmed)\n",
            unreached,
        ),
        (
            MAIN,
            "  if line.isEmpty then\n",
            "  if line.isEmpty || true then\n",
            unreached,
        ),
        (
            MAIN,
            "    pure ()\n",
            "    pure ()\n  else if true then\n    stdout.putStrLn \"{}\"\n    loop stdin stdout\n",
            unreached,
        ),
        (
            MAIN,
            "    let trimmed := line.trimAscii.toString\n",
            "    let trimmed := \"{}\"\n",
            unreached,
        ),
        (
            MAIN,
            "    loop stdin stdout\n\ndef",
            "    loop stdin stdout\n    stdout.putStrLn \"{}\"\n\ndef",
            unreached,
        ),
        (
            guarded.as_str(),
            "    if trimmed.isEmpty then\n",
            "    if trimmed.length < 4096 then\n",
            unreached,
        ),
        (
            guarded.as_str(),
            "toJson \"empty request line\"",
            "toJson \"busy\"",
            unreached,
        ),
    ] {
        assert_unproven(&dir, base, from, to, why);
    }
}

#[test]
fn routes_are_credited_only_when_main_runs_the_read_loop_alone() {
    let dir = project(&[("formal/Main.lean", &alpha_entry(MAIN))]);
    let bypassed = "main does not hand every request line to loop, so parity cannot prove that each reply is the evaluator's result unchanged";
    let call = "  let stdout ← IO.getStdout\n  loop stdin stdout\n";
    for (base, from, to, why) in [
        (
            MAIN,
            call,
            "  let stdout ← IO.getStdout\n  if false then\n    loop stdin stdout\n  else\n    stdout.putStrLn \"{}\"\n",
            bypassed,
        ),
        (
            MAIN,
            call,
            "  let stdout ← IO.getStdout\n  stdout.putStrLn \"{}\"\n  loop stdin stdout\n",
            bypassed,
        ),
        (
            MAIN,
            "def main : IO Unit := do\n  let stdin ← IO.getStdin\n  let stdout ← IO.getStdout\n  loop stdin stdout\n",
            "def serve (stdin stdout : IO.FS.Stream) : IO Unit := do\n  if false then loop stdin stdout\n\ndef main : IO Unit := do\n  let stdin ← IO.getStdin\n  let stdout ← IO.getStdout\n  serve stdin stdout\n",
            "does not hand every request line to loop",
        ),
    ] {
        assert_unproven(&dir, base, from, to, why);
    }
}

fn assert_unproven(dir: &tempfile::TempDir, base: &str, from: &str, to: &str, why: &str) {
    assert!(base.contains(from), "{from}");
    let map = alpha_routes(dir, &base.replacen(from, to, 1));
    assert!(map.routes.is_empty(), "{to}: {:?}", map.routes);
    let reason = map.unproven.unwrap_or_default();
    assert!(reason.contains(why), "{to}: {reason}");
}

/// Runs `read` on its own thread and aborts the test binary when it outlives `limit`: a
/// scanner that stops advancing allocates tokens without bound, so a plain failed test would
/// leave it running.
fn finishes_within<T: Send + 'static>(
    limit: std::time::Duration,
    read: impl FnOnce() -> T + Send + 'static,
) -> T {
    let (sender, receiver) = std::sync::mpsc::channel();
    std::thread::spawn(move || sender.send(read()));
    receiver.recv_timeout(limit).unwrap_or_else(|_| {
        eprintln!("route scanning did not finish within {limit:?}");
        std::process::abort()
    })
}

fn alpha_routes_in_time(dir: &tempfile::TempDir, entry: String) -> MainRouteMap {
    fs::write(dir.path().join("formal/Main.lean"), entry).expect("write Main");
    let root = dir.path().to_path_buf();
    finishes_within(std::time::Duration::from_secs(20), move || {
        main_route_stems(&root, Path::new("formal/Main.lean"))
    })
}

#[test]
fn an_unclosed_guillemet_in_a_loop_string_is_rejected_by_name() {
    let dir = project(&[("formal/Main.lean", &alpha_entry(MAIN))]);
    let loop_string = MAIN.replacen(PLAIN_PRINT, GUARDED_PRINT, 1).replacen(
        "\"empty request line\"",
        "\"empty «request line\"",
        1,
    );
    let map = alpha_routes_in_time(&dir, alpha_entry(&loop_string));
    assert!(map.routes.is_empty(), "{:?}", map.routes);
    let reason = map.unproven.unwrap_or_default();
    assert!(
        reason.contains("loop does not print the result of processLine for every request line"),
        "{reason}"
    );
}

#[test]
fn an_unclosed_guillemet_in_a_process_line_string_keeps_the_route() {
    let dir = project(&[("formal/Main.lean", &alpha_entry(MAIN))]);
    let reply = MAIN.replacen(
        "[(\"error\", toJson msg)]",
        "[(\"error «\", toJson msg)]",
        1,
    );
    let map = alpha_routes_in_time(&dir, alpha_entry(&reply));
    assert_eq!(
        route(&map, "alpha").as_deref(),
        Some("Alpha"),
        "{:?}",
        map.unproven
    );
}

#[test]
fn an_unclosed_guillemet_in_a_dispatcher_string_keeps_the_route() {
    let dir = project(&[("formal/Main.lean", &alpha_entry(MAIN))]);
    let alpha = "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n";
    for fallback in [
        "  | other => Except.error s!\"unknown «spec '{other}'\"\n\n",
        "  | _ => Except.error \"unknown «spec \\\"x\\\"\"\n\n",
    ] {
        let entry = format!(
            "{HEADER}private def dispatchSpec (slug : String) (inputJson : Json) : Except String Json :=\n  match slug with\n{alpha}{fallback}{MAIN}"
        );
        let map = alpha_routes_in_time(&dir, entry);
        assert_eq!(
            route(&map, "alpha").as_deref(),
            Some("Alpha"),
            "{fallback}: {:?}",
            map.unproven
        );
    }
}

#[test]
fn an_unclosed_guillemet_in_a_route_pattern_or_arm_string_finishes() {
    let dir = project(&[("formal/Main.lean", &alpha_entry(MAIN))]);
    for arms in [
        "  | \"al«pha\" => Specs.Alpha.evalWireJson inputJson\n",
        "  | \"alpha\" => Specs.Alpha.evalWireJson (if \"«\" == \"\" then inputJson else inputJson)\n",
        "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n  | \"beta\" => Except.error \"«\"\n",
    ] {
        let entry = format!("{HEADER}{}{MAIN}", dispatcher("dispatchSpec", arms));
        let map = alpha_routes_in_time(&dir, entry);
        assert!(
            map.unproven.is_some() == map.routes.is_empty(),
            "{arms}: {:?} {:?}",
            map.routes,
            map.unproven
        );
    }
}

#[test]
fn string_literals_are_single_tokens_and_every_scan_step_advances() {
    let code = "f \"a\\\"«b\" s!\"n{g \"«\" 1}m{x}\" r#\"«\"# '\"' '«' «unclosed y";
    let tokens = finishes_within(std::time::Duration::from_secs(20), move || {
        code_subtokens(code, 0)
            .into_iter()
            .map(|tok| match tok.kind {
                CodeTokKind::Word(text) | CodeTokKind::Op(text) => text.to_owned(),
                CodeTokKind::Open => String::from("("),
                CodeTokKind::Close => String::from(")"),
                _ => String::from("?"),
            })
            .collect::<Vec<_>>()
    });
    assert_eq!(
        tokens,
        [
            "f",
            "\"a\\\"«b\"",
            "s!",
            "\"n",
            "(",
            "g",
            "\"«\"",
            "1",
            ")",
            "m",
            "(",
            "x",
            ")",
            "\"",
            "r#\"«\"#",
            "'\"'",
            "'«'",
            "«",
            "unclosed",
            "y",
        ]
    );
}

#[test]
fn a_runtime_initializer_leaves_every_route_unproven() {
    let dir = project(&[("formal/Main.lean", &alpha_entry(MAIN))]);
    let at = "private partial def loop";
    for (before, kw) in [
        (
            "initialize do (← IO.getStdout).putStrLn \"{}\"\n\n",
            "initialize",
        ),
        (
            "builtin_initialize do (← IO.getStdout).putStrLn \"{}\"\n\n",
            "builtin_initialize",
        ),
        (
            "@[init] def canned : IO Unit := (← IO.getStdout).putStrLn \"{}\"\n\n",
            "@[init]",
        ),
        (
            "@[builtin_init canned] def cannedRef : IO Unit := pure ()\n\n",
            "@[builtin_init]",
        ),
    ] {
        let entry = MAIN.replacen(at, &format!("{before}{at}"), 1);
        let map = alpha_routes(&dir, &entry);
        assert!(map.routes.is_empty(), "{before}: {:?}", map.routes);
        assert_eq!(
                map.unproven.as_deref(),
                Some(
                    format!("formal/Main.lean declares `{kw}`, which runs before `main` and can print replies ahead of the evaluator's, so parity cannot prove that each reply is the evaluator's result unchanged").as_str()
                ),
                "{before}"
            );
    }
    fs::write(
            dir.path().join("formal/Specs/Alpha.lean"),
            "namespace Specs.Alpha\ninitialize do (← IO.getStdout).putStrLn \"{}\"\ndef evalWireJson (j : Lean.Json) : Except String Lean.Json := .ok j\nend Specs.Alpha\n",
        )
        .expect("write Alpha");
    let map = alpha_routes(&dir, MAIN);
    assert!(map.routes.is_empty(), "{:?}", map.routes);
    assert_eq!(
        map.unproven.as_deref(),
        Some(
            "formal/Specs/Alpha.lean declares `initialize`, which runs before `main` and can print replies ahead of the evaluator's, so parity cannot prove that each reply is the evaluator's result unchanged"
        ),
    );
}

#[test]
fn an_initializer_ends_the_declaration_before_it() {
    let decls = top_level_decls(
        "def a : Nat := 1\ninitialize helper\ndef b : Nat := 2\nbuiltin_initialize other\n",
    );
    let regions: Vec<(&str, usize)> = decls
        .iter()
        .map(|decl| (decl.qualified.as_str(), decl.region.end))
        .collect();
    assert_eq!(regions, [("a", 17), ("b", 52)]);
    assert!(
        decls
            .iter()
            .all(|decl| !decl.callees.iter().any(|c| c == "helper" || c == "other"))
    );
}

#[test]
fn a_read_loop_or_main_that_differs_outside_its_body_is_a_shape_mismatch() {
    let dir = project(&[("formal/Main.lean", &alpha_entry(MAIN))]);
    let loop_shape = "loop is not the read loop `bluffproof compile` generates, so parity cannot prove that each reply is the evaluator's result unchanged in formal/Main.lean";
    let main_shape = "main is not the entry point `bluffproof compile` generates, so parity cannot prove that each reply is the evaluator's result unchanged in formal/Main.lean";
    let header = "private partial def loop (stdin stdout : IO.FS.Stream) : IO Unit := do\n";
    let guarded = MAIN.replacen(PLAIN_PRINT, GUARDED_PRINT, 1);
    for (base, from, to, why) in [
        (
            MAIN,
            header,
            "private partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do\n",
            loop_shape,
        ),
        (
            guarded.as_str(),
            header,
            "private partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do\n",
            loop_shape,
        ),
        (
            MAIN,
            "    loop stdin stdout\n\ndef main",
            "    loop stdin stdout\nwhere\n  unused : Nat := 0\n\ndef main",
            loop_shape,
        ),
        (
            MAIN,
            "\ndef main",
            "\nset_option maxRecDepth 1000 in\ndef main",
            loop_shape,
        ),
        (
            MAIN,
            "def main : IO Unit := do\n",
            "def main : IO Unit :=\n do\n",
            main_shape,
        ),
    ] {
        assert!(base.contains(from), "{from}");
        let map = alpha_routes(&dir, &base.replacen(from, to, 1));
        assert!(map.routes.is_empty(), "{to}: {:?}", map.routes);
        assert_eq!(map.unproven.as_deref(), Some(why), "{to}");
    }
    let map = alpha_routes(&dir, &format!("{MAIN}where\n  unused : Nat := 0\n"));
    assert_eq!(map.unproven.as_deref(), Some(main_shape));
}

#[test]
fn shipped_oracle_entries_credit_every_route() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for root in [
        repo.clone(),
        repo.join("examples/bdd-rate-limit"),
        repo.join("examples/python-cidr-acl"),
        repo.join("examples/rust-semver"),
        repo.join("examples/typescript-lru-cache"),
    ] {
        let map = main_route_stems(&root, Path::new("formal/Main.lean"));
        assert_eq!(map.unproven, None, "{}", root.display());
        assert!(!map.routes.is_empty(), "{}", root.display());
        assert!(
            map.routes.values().all(Option::is_some),
            "{}: {:?}",
            root.display(),
            map.routes
        );
    }
}

#[test]
fn shipped_oracle_entries_have_the_generated_read_loop() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut entries = vec![(
        "template".to_owned(),
        crate::verify::render_main_lean_template("| \"alpha\" => x", "Alpha"),
    )];
    for path in [
        "formal/Main.lean",
        "examples/bdd-rate-limit/formal/Main.lean",
        "examples/python-cidr-acl/formal/Main.lean",
        "examples/rust-semver/formal/Main.lean",
        "examples/typescript-lru-cache/formal/Main.lean",
    ] {
        let source = fs::read_to_string(repo.join(path)).expect("oracle entry");
        entries.push((path.to_owned(), source));
    }
    for (label, source) in entries {
        let code = strip_comments_keep_idents(&source).expect("strip comments");
        let loop_at = code.find("def loop").expect("loop");
        let main_at = code.find("def main").expect("main");
        let names = match_layout(
            &code[loop_at..main_at],
            GENERATED_LOOP,
            BTreeMap::from([("REPLY", "processLine")]),
        )
        .unwrap_or_else(|| panic!("{label}: loop"));
        assert_eq!(names.get("LOOP"), Some(&"loop"), "{label}");
        match_layout(
            &code[main_at..],
            GENERATED_MAIN,
            BTreeMap::from([("LOOP", "loop")]),
        )
        .unwrap_or_else(|| panic!("{label}: main"));
    }
}

#[test]
fn routes_are_read_from_the_given_oracle_entry() {
    let to = |spec: &str| {
        format!(
            "{HEADER}{}{MAIN}",
            dispatcher(
                "dispatchSpec",
                &format!("  | \"alpha\" => Specs.{spec}.evalWireJson inputJson\n")
            )
        )
    };
    let dir = project(&[
        ("formal/Main.lean", &to("Beta")),
        ("formal/OracleEntry.lean", &to("Alpha")),
    ]);
    let map = main_route_stems(dir.path(), Path::new("formal/OracleEntry.lean"));
    assert_eq!(map.entry, "formal/OracleEntry.lean");
    assert_eq!(route(&map, "alpha").as_deref(), Some("Alpha"));
}

#[test]
fn outer_input_binder_stays_live_through_let_initializers_and_if_let_else() {
    for rhs in [
        "let inputJson := if True then inputJson else Json.null; Specs.Custom.evalWireJson inputJson",
        "if let some inputJson := some Json.null then Specs.Custom.evalWireJson inputJson else Specs.Custom.evalWireJson inputJson",
    ] {
        assert!(arm_uses_outer_input_json(rhs, 0), "{rhs}");
    }
    for rhs in [
        "let inputJson := Json.null; Specs.Custom.evalWireJson inputJson",
        "if let some inputJson := some Json.null then Specs.Custom.evalWireJson inputJson else Specs.Custom.evalWireJson Json.null",
        "(λ | some inputJson => Specs.Custom.evalWireJson inputJson | none => Specs.Custom.evalWireJson Json.null) none",
    ] {
        assert!(!arm_uses_outer_input_json(rhs, 0), "{rhs}");
    }
}

fn entries(dir: &Path) -> Vec<String> {
    let mut names: Vec<_> = fs::read_dir(dir)
        .expect("list")
        .map(|entry| {
            entry
                .expect("entry")
                .file_name()
                .into_string()
                .expect("name")
        })
        .collect();
    names.sort();
    names
}

#[test]
fn a_replacement_whose_backup_fails_removes_the_staged_file() {
    let dir = tempfile::tempdir().expect("backup failure dir");
    let target = dir.path().join("missing.rs");
    let staged = dir.path().join("staged.rs");
    fs::write(&staged, "new").expect("write");
    let mut tx = WriteTransaction::new(ProjectRoot::new(dir.path()));
    let err = tx.replace_with(&target, &staged).expect_err("no backup");
    assert!(err.starts_with("backing up "), "{err}");
    assert_eq!(entries(dir.path()), Vec::<String>::new());
    assert!(tx.seen.is_empty() && tx.ops.is_empty());
}

#[test]
fn a_replacement_that_cannot_be_moved_leaves_the_original_and_no_backup() {
    let dir = tempfile::tempdir().expect("rename failure dir");
    let target = dir.path().join("kept.rs");
    fs::write(&target, "old").expect("write");
    let mut tx = WriteTransaction::new(ProjectRoot::new(dir.path()));
    let err = tx
        .replace_with(&target, &dir.path().join("never-staged.rs"))
        .expect_err("nothing to move");
    assert!(err.starts_with("writing "), "{err}");
    assert_eq!(fs::read_to_string(&target).expect("kept"), "old");
    assert_eq!(entries(dir.path()), ["kept.rs"]);
    assert!(tx.seen.is_empty() && tx.ops.is_empty());
}

#[cfg(target_os = "linux")]
mod copying_xattrs {
    use super::*;
    use rustix::fs::{Mode, OFlags, XattrFlags};
    use std::os::unix::fs::PermissionsExt;

    const NAME: &str = "user.bluffproof.owner";

    fn tagged(path: &Path) -> Option<fs::File> {
        fs::write(path, "old").expect("write");
        match rustix::fs::setxattr(path, NAME, b"parity", XattrFlags::empty()) {
            Ok(()) => Some(fs::File::open(path).expect("open")),
            Err(err) => {
                eprintln!("skipping xattr regression: setting {NAME} failed: {err}");
                None
            }
        }
    }

    #[test]
    fn attributes_that_cannot_be_listed_stop_the_copy() {
        let dir = tempfile::tempdir().expect("list failure dir");
        let path = dir.path().join("source");
        fs::write(&path, "old").expect("write");
        // A descriptor opened only for the path refuses every attribute call.
        let source = fs::File::from(
            rustix::fs::open(&path, OFlags::PATH, Mode::empty()).expect("open path"),
        );
        let staged = fs::File::open(&path).expect("staged");
        let err = copy_xattrs(&source, &staged).expect_err("no list");
        assert_eq!(err.kind(), ErrorKind::Other);
        assert!(
            err.to_string()
                .starts_with("cannot list its extended attributes ("),
            "{err}"
        );
    }

    #[test]
    fn an_attribute_that_cannot_be_set_stops_the_copy() {
        let dir = tempfile::tempdir().expect("set failure dir");
        let Some(source) = tagged(&dir.path().join("source")) else {
            return;
        };
        // Character devices take no `user.` attributes, not even as root.
        let device = fs::File::open("/dev/null").expect("open device");
        let err = copy_xattrs(&source, &device).expect_err("refused");
        assert_eq!(err.kind(), ErrorKind::Other);
        assert!(
            err.to_string().starts_with(&format!(
                "extended attribute {NAME} cannot be copied to the regenerated file ("
            )),
            "{err}"
        );
    }

    #[test]
    fn an_attribute_the_staged_file_already_holds_is_accepted() {
        let dir = tempfile::tempdir().expect("same value dir");
        let Some(source) = tagged(&dir.path().join("source")) else {
            return;
        };
        let path = dir.path().join("staged");
        let Some(staged) = tagged(&path) else {
            return;
        };
        // Without write permission setting the attribute fails, except for root.
        fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).expect("read only");
        copy_xattrs(&source, &staged).expect("same value");
    }
}
