use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;

use super::gates::{verify_bdd_scenarios, with_other_errors};
use super::init::empty_lake_manifest;
use super::parity::{OracleObservations, ParityRequirements, check_route_groups};
use super::suites::{
    ClassicScope, ParityFeatures, Suite, check_cargo_lock, check_cargo_targets, detect_suites,
    empty_suite_parity, plan_suite_requirements, resolve_classic_spec_scope, run_parity,
    unscoped_classic_groups,
};
use super::targets::{OracleTarget, lake_build_targets, parity_oracle_binary, specs_source_dir};
use super::verify_env::{ci_commit_sha_with, ci_run_url_with, resolve_elan_dirs};
use super::*;
use crate::config::StrengthConfig;
use crate::diagnostics::Code;
use crate::gherkin::{self, FeatureSpec};
use crate::report::{GateStatus, VerifyReport};

#[test]
fn only_a_locked_cargo_test_of_a_package_without_a_lock_file_is_refused_early() {
    let dir = tempfile::tempdir().expect("package");
    let check = |argv: &[&str]| check_cargo_lock(&Suite::new("Rust", dir.path(), argv));
    let locked = ["cargo", "test", "--locked"];
    assert_eq!(check(&locked), Ok(()), "no Cargo.toml");
    fs::write(dir.path().join("Cargo.toml"), "[package]\n").expect("manifest");
    assert!(check(&locked).is_err());
    assert!(check(&["cargo", "test", "--frozen"]).is_err());
    for argv in [
        &["cargo", "test"][..],
        &["cargo", "test", "--", "--locked"],
        &[
            "cargo",
            "test",
            "--locked",
            "--manifest-path",
            "a/Cargo.toml",
        ],
        &["cargo", "nextest", "run", "--locked"],
        &["pytest", "--locked"],
    ] {
        assert_eq!(check(argv), Ok(()), "{argv:?}");
    }
    fs::write(dir.path().join("Cargo.lock"), "").expect("lock file");
    assert_eq!(check(&locked), Ok(()));
}

#[test]
fn a_lock_file_that_cargo_finds_elsewhere_is_not_missed() {
    let dir = tempfile::tempdir().expect("projects");
    let write = |path: &str, text: &str| {
        let path = dir.path().join(path);
        fs::create_dir_all(path.parent().expect("parent")).expect("directory");
        fs::write(path, text).expect("file");
    };
    let check = |cwd: &str| {
        let cwd = dir.path().join(cwd);
        check_cargo_lock(&Suite::new("Rust", &cwd, &["cargo", "test", "--locked"]))
    };
    write(
        "root/Cargo.toml",
        "[workspace]\nmembers = [\"../app\", \"member\"]\n",
    );
    write("root/Cargo.lock", "");
    write("app/Cargo.toml", "[package]\nworkspace = \"../root\"\n");
    write("root/member/Cargo.toml", "[package]\n");
    std::os::unix::fs::symlink(dir.path().join("root/member"), dir.path().join("link"))
        .expect("link");
    for cwd in ["app", "root/member", "link"] {
        assert_eq!(check(cwd), Ok(()), "{cwd}");
    }
    fs::remove_file(dir.path().join("root/Cargo.lock")).expect("remove lock");
    for cwd in ["app", "root/member", "link"] {
        assert!(check(cwd).is_err(), "{cwd}");
    }
    // Where it cannot tell, cargo decides.
    write(
        "app/.cargo/config.toml",
        "[resolver]\nlockfile-path = \"x/Cargo.lock\"\n",
    );
    assert_eq!(check("app"), Ok(()));
    write("app/.cargo/config.toml", "[build]\njobs = 1\n");
    assert!(check("app").is_err());
    write("root/Cargo.toml", "not toml [");
    assert_eq!(check("root/member"), Ok(()));
    write("app/Cargo.toml", "[package]\nworkspace = \"../gone\"\n");
    assert_eq!(check("app"), Ok(()));
}

#[test]
fn a_check_module_out_of_step_is_not_blamed_on_a_feature() {
    let code = |err: &str| discovery_failure(err).map(|failure| failure.code);
    assert_eq!(
        code("A.lean: missing `#print axioms Specs.A.b`. Add that line."),
        Some(Code::StaleEdit)
    );
    assert_eq!(
        code("A.lean: missing `#print axioms Specs.A.b`. Run `bluffproof compile`."),
        Some(Code::OutOfSync)
    );
    assert_eq!(
        code("A.lean: missing paired check module"),
        Some(Code::StaleEdit)
    );
    assert_eq!(code("no matching spec modules discovered"), None);
}

#[test]
fn with_other_errors_merges_distinct_meaning_failures() {
    assert_eq!(with_other_errors("a".into(), Ok(())), "a");
    assert_eq!(with_other_errors("a".into(), Err("a\nb".into())), "a\nb");
    assert_eq!(with_other_errors("a".into(), Err("b".into())), "a\nb");
}

pub(super) fn temp_test_dir(suffix: &str) -> PathBuf {
    let dir = env::temp_dir().join(format!(
        "bluffproof-verify-test-{}-{suffix}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("formal/.lake/build/bin")).expect("create test bin dir");
    dir
}

#[test]
fn detect_suites_needs_a_feature_for_go_and_detects_the_other_manifests() {
    let root = tempfile::tempdir().expect("create test repo");
    fs::write(root.path().join("go.mod"), "module example.test/parity\n").expect("write go.mod");
    assert!(detect_suites(root.path()).is_empty());

    for manifest in ["Cargo.toml", "package.json", "pyproject.toml"] {
        fs::write(root.path().join(manifest), "").expect("write test manifest");
    }
    let suites = detect_suites(root.path());
    let names: Vec<_> = suites.iter().map(|suite| suite.name.as_str()).collect();
    assert_eq!(names, ["Rust", "TypeScript", "Python"]);

    fs::create_dir(root.path().join("specs")).expect("create specs");
    fs::write(root.path().join("specs/limit.feature.md"), "").expect("write feature");
    let suites = detect_suites(root.path());
    assert_eq!(suites.last().expect("a suite").name, "Go");
}

#[test]
fn init_language_accepts_go_and_names_the_choices() {
    assert_eq!("go".parse(), Ok(InitLanguage::Go));
    let error = "java".parse::<InitLanguage>().unwrap_err();
    assert!(
        error.contains("expected rust, ts, python, or go"),
        "{error}"
    );
}

#[test]
fn configured_suites_replace_detection_and_resolve_from_config_directory() {
    let root = tempfile::tempdir().unwrap();
    let configs = root.path().join("configs");
    let work = configs.join("case with spaces");
    fs::create_dir_all(&work).unwrap();
    fs::write(root.path().join("Cargo.toml"), "").unwrap();
    fs::write(root.path().join(".bluffproof.toml"), "[suites]\n").unwrap();
    let defaults = SuitePlan::resolve(root.path(), &SuiteOptions::default(), false).unwrap();
    assert!(defaults.suites.is_empty());
    let config_path = configs.join("ci.toml");
    fs::write(
        &config_path,
        r#"
require_suites = true

[suites.selected]
command = ["./check"]
cwd = "case with spaces"
spec = "01-token-bucket"
env = { FIXTURE = "edge", BLUFFPROOF_SPEC = "from-env" }

[suites.unselected]
command = ["broken"]
"#,
    )
    .unwrap();
    let mut options = SuiteOptions {
        config_path: Some(config_path),
        names: vec!["selected".into(), "selected".into()],
        require_suites: false,
    };
    let plan = SuitePlan::resolve(root.path(), &options, false).unwrap();
    assert!(plan.require_suites);
    assert_eq!(plan.suites.len(), 1);
    let suite = &plan.suites[0];
    assert_eq!(suite.cwd, work);
    assert_eq!(suite.program(), work.join("check"));
    assert_eq!(suite.spec.as_deref(), Some("01-token-bucket"));
    assert_eq!(suite.env["FIXTURE"], "edge");

    let proofs = SuitePlan::resolve(root.path(), &options, true).unwrap();
    assert!(!proofs.require_suites);
    assert!(proofs.suites.is_empty());

    options.names.push("unknown".into());
    assert!(
        matches!(SuitePlan::resolve(root.path(), &options, false), Err(err) if err.contains("unknown suite"))
    );
    options.config_path = None;
    assert!(
        matches!(SuitePlan::resolve(root.path(), &options, false), Err(err) if err.contains("--suite requires"))
    );
}

#[test]
fn suite_name_selection_allows_partial_coverage_while_full_run_requires_all_features() {
    let first = gherkin::parse_feature(
        Some("01-a"),
        "Feature: A\nScenario: S\nGiven x is 1\nThen y is 1\n",
    )
    .expect("parse first feature");
    let second = gherkin::parse_feature(
        Some("02-b"),
        "Feature: B\nScenario: S\nGiven x is 2\nThen y is 2\n",
    )
    .expect("parse second feature");
    let features = [first, second];
    let aliases = BTreeMap::from([
        ("01-a", "01-a"),
        ("a", "01-a"),
        ("02-b", "02-b"),
        ("b", "02-b"),
    ]);
    let mut suite = Suite::new("a", Path::new("."), &["true"]);
    suite.spec = Some("01-a".into());
    let suites = [suite];

    let all_slugs = vec!["01-a".into(), "02-b".into()];
    let specs = ParityFeatures {
        selected: &features,
        inputs: ParityFeatures::slice(&[]).inputs,
        all_slugs: &all_slugs,
        filtered_by_spec: false,
        classic_scope: None,
    };
    let narrowed = plan_suite_requirements(&suites, specs, &aliases, true)
        .expect("narrowed --suite run skips uncovered features");
    assert_eq!(narrowed.len(), 1);
    assert_eq!(narrowed[0].1.targets.len(), 1);

    let full = plan_suite_requirements(&suites, specs, &aliases, false)
        .err()
        .expect("full run rejects uncovered feature");
    assert!(
        full.contains("no selected parity suite covers feature \"02-b\""),
        "{full}"
    );

    let selected_only_first = &features[..1];
    let mut second_suite = Suite::new("b", Path::new("."), &["true"]);
    second_suite.spec = Some("02-b".into());
    let disjoint = plan_suite_requirements(
        &[second_suite],
        ParityFeatures {
            selected: selected_only_first,
            inputs: ParityFeatures::slice(&[]).inputs,
            all_slugs: &all_slugs,
            filtered_by_spec: true,
            classic_scope: None,
        },
        &aliases,
        true,
    )
    .err()
    .expect("disjoint --spec and --suite rejects excluded feature");
    assert!(
        disjoint.contains("suite \"b\" targets feature \"02-b\", which is excluded by --spec"),
        "{disjoint}"
    );

    let mut classic_suite = Suite::new("classic", Path::new("."), &["true"]);
    classic_suite.spec = Some("legacy-classic".into());
    let spec_uncovered = plan_suite_requirements(
        &[classic_suite],
        ParityFeatures {
            selected: selected_only_first,
            inputs: ParityFeatures::slice(&[]).inputs,
            all_slugs: &all_slugs,
            filtered_by_spec: true,
            classic_scope: None,
        },
        &aliases,
        true,
    )
    .err()
    .expect("--spec plus unrelated --suite still requires covering selected feature");
    assert!(
        spec_uncovered.contains("no selected parity suite covers feature \"01-a\""),
        "{spec_uncovered}"
    );
}

#[test]
fn oracle_resolution_prefers_bluffproof_names_and_keeps_legacy_fallbacks() {
    let root = temp_test_dir("oracle-precedence");
    let custom_new = root.join("custom-new-oracle");
    let custom_legacy = root.join("custom-legacy-oracle");
    let bin_new = root.join("formal/.lake/build/bin/bluffproof-oracle");

    fs::write(&custom_new, "new").expect("write custom_new");
    fs::write(&custom_legacy, "legacy").expect("write custom_legacy");
    fs::write(&bin_new, "bin-new").expect("write bin_new");

    let abs_new = std::path::absolute(&custom_new).expect("abs new");
    let abs_legacy = std::path::absolute(&custom_legacy).expect("abs legacy");
    let missing = root.join("missing");
    let built = Ok(OracleTarget {
        name: "bluffproof-oracle".into(),
        module: "Main".into(),
        entry: PathBuf::from("formal/Main.lean"),
        binary: bin_new.clone(),
    });
    let chosen = |new: Option<&OsStr>, legacy: Option<&OsStr>| {
        parity_oracle_binary(&built, new, legacy).map(|o| (o.path, o.override_var))
    };

    assert_eq!(
        chosen(
            Some(custom_new.as_os_str()),
            Some(custom_legacy.as_os_str())
        ),
        Ok((abs_new, Some("BLUFFPROOF_ORACLE_BIN")))
    );
    assert_eq!(
        chosen(Some(OsStr::new("")), Some(custom_legacy.as_os_str())),
        Ok((abs_legacy, Some("LEAN_ORACLE_BIN")))
    );
    assert_eq!(
        chosen(Some(missing.as_os_str()), Some(custom_legacy.as_os_str())),
        Err(format!(
            "BLUFFPROOF_ORACLE_BIN does not exist: {}",
            missing.display()
        ))
    );
    assert_eq!(chosen(None, None), Ok((bin_new.clone(), None)));

    fs::remove_file(&bin_new).expect("rm new bin");
    assert!(chosen(None, None).is_err());

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn a_manifest_in_a_subfolder_is_named_when_no_suite_starts() {
    let root = temp_test_dir("nested-manifest");
    let message = || {
        let mut report = VerifyReport::default();
        assert_eq!(empty_suite_parity(&root, true, &mut report), 1);
        report.failure_excerpt.expect("message")
    };
    for ignored in ["node_modules/a", "formal", ".cache/b"] {
        fs::create_dir_all(root.join(ignored)).expect("directory");
        fs::write(root.join(ignored).join("package.json"), "{}").expect("manifest");
    }
    assert!(!message().contains("[suites."), "{}", message());
    fs::create_dir_all(root.join("svc")).expect("directory");
    fs::write(root.join("svc/go.mod"), "module x\n").expect("manifest");
    let hint = message();
    assert!(hint.starts_with("no differential test suites were selected"));
    // The folder of the manifest would be the wrong `cwd`: no generated test is in it.
    assert!(
        hint.contains("found svc/go.mod") && hint.contains("go.md#other-layouts"),
        "{hint}"
    );
    assert!(!hint.contains("cwd"), "{hint}");
    fs::write(root.join("go.mod"), "module y\n").expect("manifest");
    assert!(!message().contains("[suites."), "{}", message());
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn commit_sha_and_run_url_precedence_preserve_legacy_aliases() {
    let lookup = |entries: &[(&str, &str)]| {
        let map: HashMap<String, String> = entries
            .iter()
            .map(|(k, v)| ((*k).to_owned(), (*v).trim().to_owned()))
            .filter(|(_, v)| !v.is_empty())
            .collect();
        move |key: &str| map.get(key).cloned()
    };

    let both = lookup(&[
        ("BLUFFPROOF_COMMIT_SHA", "1111111"),
        ("LEAN_SPEC_COMMIT_SHA", "2222222"),
        ("GITHUB_SHA", "3333333"),
    ]);
    assert_eq!(ci_commit_sha_with(&both).as_deref(), Some("1111111"));

    let legacy_only = lookup(&[
        ("LEAN_SPEC_COMMIT_SHA", "2222222"),
        ("GITHUB_SHA", "3333333"),
    ]);
    assert_eq!(ci_commit_sha_with(&legacy_only).as_deref(), Some("2222222"));

    let gh_only = lookup(&[("GITHUB_SHA", "3333333")]);
    assert_eq!(ci_commit_sha_with(&gh_only).as_deref(), Some("3333333"));

    let url_primary = lookup(&[
        ("BLUFFPROOF_RUN_URL", "https://example.invalid/new"),
        ("LEAN_SPEC_RUN_URL", "https://example.invalid/old"),
        ("GITHUB_SERVER_URL", "https://github.com"),
        ("GITHUB_REPOSITORY", "minikin/bluffproof"),
        ("GITHUB_RUN_ID", "42"),
    ]);
    assert_eq!(
        ci_run_url_with(&url_primary).as_deref(),
        Some("https://example.invalid/new")
    );

    let url_legacy = lookup(&[
        ("LEAN_SPEC_RUN_URL", "https://example.invalid/old"),
        ("GITHUB_SERVER_URL", "https://github.com"),
        ("GITHUB_REPOSITORY", "minikin/bluffproof"),
        ("GITHUB_RUN_ID", "42"),
    ]);
    assert_eq!(
        ci_run_url_with(&url_legacy).as_deref(),
        Some("https://example.invalid/old")
    );

    let url_gh = lookup(&[
        ("GITHUB_SERVER_URL", "https://github.com"),
        ("GITHUB_REPOSITORY", "minikin/bluffproof"),
        ("GITHUB_RUN_ID", "42"),
    ]);
    assert_eq!(
        ci_run_url_with(&url_gh).as_deref(),
        Some("https://github.com/minikin/bluffproof/actions/runs/42")
    );
}

#[cfg(unix)]
#[test]
fn toolchain_checks_pass_only_the_version_flag_to_the_tool() {
    let root = temp_test_dir("elan-run");
    let elan = root.join("elan");
    // Like elan 4.5.0, which runs the tool with every argument after its name.
    write_script(
        &elan,
        "#!/bin/sh\n[ \"$1 $2\" = 'run stable' ] && [ $# -eq 4 ] && [ \"$4\" = --version ]\n",
    );
    assert_eq!(
        toolchain::toolchain_commands_run(&elan, None, "stable"),
        Ok(())
    );
    fs::remove_dir_all(root).expect("remove test directory");
}

/// Another process writes the script. A child that another test starts would inherit a file open
/// for writing here, and Linux does not run such a file.
pub(super) fn write_script(path: &Path, body: &str) {
    let written = Command::new("sh")
        .args(["-c", "printf %s \"$2\" > \"$1\" && chmod 755 \"$1\"", "sh"])
        .arg(path)
        .arg(body)
        .status();
    assert!(written.expect("write test script").success());
}

#[test]
fn optional_empty_suite_plan_passes_without_oracle_binary() {
    let root = temp_test_dir("empty-optional-plan");
    let plan = SuitePlan {
        config_path: None,
        suites: Vec::new(),
        require_suites: false,
        filtered_by_name: false,
        left_out: Vec::new(),
        max_parallel: 1,
        strength: StrengthConfig::default(),
    };
    let mut report = VerifyReport::default();
    let exit_code = run_parity(
        &root,
        Err("oracle not built".into()),
        &plan,
        ParityFeatures::slice(&[]),
        OsStr::new(""),
        None,
        &mut report,
    );
    assert_eq!(exit_code, 0);
    assert!(report.passed);
    assert_eq!(report.oracle_parity, GateStatus::Pending);
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn slug_normalization_keeps_digits_and_rejects_digit_leading_modules() {
    assert_eq!(strip_numeric_prefix("37-base-64"), "base-64");
    assert_eq!(to_pascal_case("base-64"), "Base64");
    assert_eq!(to_pascal_case("base-32"), "Base32");
    assert!(
        to_pascal_case(strip_numeric_prefix("37-2p-set")).starts_with(|c: char| c.is_ascii_digit())
    );
}

#[test]
fn oracle_wire_template_matches_the_workspace_and_every_example() {
    let workspace = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    if !workspace.join("formal/Specs/OracleWire.lean").is_file() {
        // Standalone cargo package builds omit the repository formal/ directory.
        return;
    }
    let mut projects = vec![workspace.clone()];
    for example in fs::read_dir(workspace.join("examples")).expect("examples") {
        projects.push(example.expect("example").path());
    }
    assert!(projects.contains(&workspace.join("examples/openspec-shipping")));
    for project in projects.iter().filter(|project| project.is_dir()) {
        let wire = project.join("formal/Specs/OracleWire.lean");
        let copy = fs::read_to_string(&wire)
            .unwrap_or_else(|err| panic!("reading {}: {err}", wire.display()));
        assert!(copy == ORACLE_WIRE_TEMPLATE, "{} is stale", wire.display());
    }
}

#[test]
fn run_init_bootstraps_fresh_repo_and_preserves_existing_entrypoints() {
    let root = env::temp_dir().join(format!("bluffproof-init-test-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root).expect("create init test root");

    assert_eq!(run_init(&root, "01-semver-caret", InitLanguage::Rust), 0);
    for rel in [
        "formal/lean-toolchain",
        "formal/lakefile.toml",
        "formal/lake-manifest.json",
        "formal/Specs/OracleWire.lean",
        "formal/Specs.lean",
        "formal/Main.lean",
        "specs/01-semver-caret.md",
        "formal/Specs/SemverCaret.lean",
        "formal/Specs/SemverCaretCheck.lean",
    ] {
        assert!(root.join(rel).is_file(), "missing bootstrapped file {rel}");
    }
    let main_src = fs::read_to_string(root.join("formal/Main.lean")).expect("read Main.lean");
    assert!(
        main_src.contains(
            "| \"semver-caret\" | \"01-semver-caret\" => Specs.SemverCaret.evalWireJson inputJson"
        ),
        "unexpected Main.lean content:\n{main_src}"
    );

    let specs_marker = "-- keep existing Specs.lean\n";
    let main_marker = "-- keep existing Main.lean\n";
    fs::write(root.join("formal/Specs.lean"), specs_marker).expect("overwrite Specs.lean");
    fs::write(root.join("formal/Main.lean"), main_marker).expect("overwrite Main.lean");

    assert_eq!(run_init(&root, "02-other-spec", InitLanguage::Python), 0);
    assert_eq!(
        fs::read_to_string(root.join("formal/Specs.lean")).expect("read Specs.lean"),
        specs_marker
    );
    assert_eq!(
        fs::read_to_string(root.join("formal/Main.lean")).expect("read Main.lean"),
        main_marker
    );
    assert!(root.join("specs/02-other-spec.md").is_file());
    assert!(root.join("formal/Specs/OtherSpec.lean").is_file());
    assert!(root.join("formal/Specs/OtherSpecCheck.lean").is_file());

    let unprefixed_root =
        env::temp_dir().join(format!("bluffproof-init-unprefixed-{}", std::process::id()));
    let _ = fs::remove_dir_all(&unprefixed_root);
    fs::create_dir_all(&unprefixed_root).expect("create unprefixed root");
    assert_eq!(
        run_init(&unprefixed_root, "semver-caret", InitLanguage::TypeScript),
        0
    );
    let unprefixed_main = fs::read_to_string(unprefixed_root.join("formal/Main.lean"))
        .expect("read unprefixed Main.lean");
    assert!(
        unprefixed_main.contains("| \"semver-caret\" => Specs.SemverCaret.evalWireJson inputJson"),
        "unexpected unprefixed Main.lean content:\n{unprefixed_main}"
    );

    let _ = fs::remove_dir_all(&root);
    let _ = fs::remove_dir_all(&unprefixed_root);
}

#[test]
fn a_lakefile_lean_alone_marks_the_project_root() {
    let project = tempfile::tempdir().expect("project");
    let root = project.path().join("demo");
    let nested = root.join("formal/Specs");
    fs::create_dir_all(&nested).expect("create nested directory");
    fs::write(root.join("formal/lakefile.lean"), "import Lake\n").expect("write lakefile");
    assert_eq!(find_repo_root(&nested), root);
    assert_eq!(find_init_root(&root), root);
}

#[test]
fn find_init_root_stops_at_subproject_manifest_or_walks_up_from_src() {
    let root = env::temp_dir().join(format!("bluffproof-init-root-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    let sub = root.join("examples/rust-semver");
    let root_src = root.join("src");
    fs::create_dir_all(&sub).expect("create sub");
    fs::create_dir_all(&root_src).expect("create root_src");
    fs::create_dir_all(root.join(".git")).expect("create .git");
    fs::create_dir_all(root.join("formal")).expect("create formal");
    fs::write(root.join("formal/lakefile.toml"), LAKEFILE_TEMPLATE).expect("write lakefile");
    fs::write(sub.join("Cargo.toml"), "[package]\nname = \"ex\"\n").expect("write sub Cargo");

    assert_eq!(find_init_root(&sub), sub);
    assert_eq!(find_init_root(&root_src), root);

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn a_manifest_that_keeps_a_parity_test_from_running_is_refused() {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    let source = "# Feature: A\n\n## Rule: r\n\n### Scenario: s\n\n- Given a is 1\n- Then b is 1\n";
    let feature = {
        let path = Path::new("01-a.feature.md");
        let (stem, dialect) = gherkin::dialect_and_stem(path);
        gherkin::parse_feature_with_dialect(stem, source, dialect).expect("feature")
    };
    let features = [feature];
    fs::create_dir(root.join("tests")).expect("tests");
    fs::write(root.join("tests/01_a_oracle.rs"), "").expect("test");
    let entry = "[[test]]\nname = \"01_a_oracle\"\n";
    for (settings, targets, refused) in [
        ("", String::new(), false),
        ("autotests = false", String::new(), true),
        ("autotests = false", entry.to_owned(), false),
        ("", format!("{entry}path = \"tests/fake.rs\"\n"), true),
        (
            "",
            format!("{entry}path = \"./tests/01_a_oracle.rs\"\n"),
            false,
        ),
        ("", format!("{entry}test = false\n"), true),
        (
            "autotests = false",
            "[[test]]\nname = \"all\"\npath = \"tests/01_a_oracle.rs\"\n".to_owned(),
            false,
        ),
    ] {
        let manifest = format!("[package]\nname = \"x\"\n{settings}\n{targets}");
        fs::write(root.join("Cargo.toml"), &manifest).expect("manifest");
        let checked = check_cargo_targets(root, &features);
        assert_eq!(checked.is_err(), refused, "{manifest}: {checked:?}");
    }
    fs::write(root.join("Cargo.toml"), "[workspace]\n").expect("manifest");
    assert_eq!(check_cargo_targets(root, &features), Ok(()));
}

#[test]
fn resolve_elan_dirs_prefers_local_then_env_then_git_ancestor() {
    let root = env::temp_dir().join(format!("bluffproof-elan-dirs-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);

    let outer_elan = root.join("outer/.elan");
    let repo = root.join("outer/repo");
    let repo_elan = repo.join(".elan");
    let ex1 = repo.join("examples/ex1");
    let env_elan = root.join("env-elan");
    let fake_home = root.join("fake-home");
    let isolated = root.join("outer/repo_no_elan");
    let isolated_sub = isolated.join("nested");

    for dir in [
        outer_elan.join("bin"),
        repo.join(".git"),
        repo_elan.join("bin"),
        ex1.clone(),
        env_elan.join("bin"),
        fake_home.join(".elan/bin"),
        isolated.join(".git"),
        isolated_sub.clone(),
    ] {
        fs::create_dir_all(&dir).expect("create test dir");
    }

    assert_eq!(
        resolve_elan_dirs(
            &ex1,
            Some(env_elan.as_os_str()),
            Some(fake_home.as_os_str()),
        ),
        (Some(env_elan.join("bin")), Some(env_elan.clone()))
    );

    let ex1_elan = ex1.join(".elan");
    fs::create_dir_all(ex1_elan.join("bin")).expect("create ex1 .elan");
    assert_eq!(
        resolve_elan_dirs(
            &ex1,
            Some(env_elan.as_os_str()),
            Some(fake_home.as_os_str()),
        ),
        (Some(ex1_elan.join("bin")), Some(ex1_elan))
    );

    let ex2 = repo.join("examples/ex2");
    fs::create_dir_all(&ex2).expect("create ex2");
    assert_eq!(
        resolve_elan_dirs(&ex2, None, Some(fake_home.as_os_str())),
        (Some(repo_elan.join("bin")), Some(repo_elan))
    );

    // Must stop at `isolated/.git` and ignore `outer/.elan`.
    assert_eq!(
        resolve_elan_dirs(&isolated_sub, None, Some(fake_home.as_os_str())),
        (Some(fake_home.join(".elan/bin")), None)
    );

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn unresolved_exact_route_does_not_fall_back_to_its_short_alias() {
    let routes = gherkin::compiler::MainRouteMap {
        entry: "formal/Main.lean".into(),
        unproven: None,
        routes: BTreeMap::from([
            ("01-alpha".to_owned(), None),
            ("alpha".to_owned(), Some("Beta".to_owned())),
        ]),
    };
    let all = vec!["Alpha".to_owned(), "Beta".to_owned()];
    for selected in ["Alpha", "Beta"] {
        let selected = vec![selected.to_owned()];
        let scope = ClassicScope {
            selected: &selected,
            all: &all,
            routes: &routes,
            support: &BTreeSet::new(),
        };
        let err = resolve_classic_spec_scope("sample", "01-alpha", scope, true)
            .expect_err("an unresolved route must not be credited to another spec");
        assert!(
            err.contains("is not proven to evaluate exactly one spec module"),
            "{err}"
        );
    }
}

pub(super) fn lake_table(config: &str) -> toml::Table {
    config.parse().expect("parse lakefile")
}

#[test]
fn oracle_entry_follows_lake_src_dirs_root_and_build_layout() {
    let project = tempfile::tempdir().expect("lake project");
    let formal = project.path().join("formal");
    fs::create_dir_all(formal.join("src/exe/Oracle")).expect("create sources");
    fs::write(
        formal.join("src/exe/Oracle/Entry.lean"),
        "def main : IO Unit := pure ()\n",
    )
    .expect("entry");
    let target = resolve_oracle_target(
        &formal,
        &lake_table(
            "name = \"formal\"\nsrcDir = \"src\"\nbuildDir = \"out\"\n[[lean_exe]]\nname = \"Main\"\nroot = \"Main\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Oracle.Entry\"\nsrcDir = \"./exe\"\n",
        ),
    )
    .expect("resolve oracle");
    assert_eq!(
        target.entry,
        PathBuf::from("formal/src/exe/Oracle/Entry.lean")
    );
    assert_eq!(
        target.binary,
        formal.join(format!(
            "out/bin/bluffproof-oracle{}",
            env::consts::EXE_SUFFIX
        ))
    );
}

#[test]
fn quoted_lake_names_are_decoded_before_matching_and_naming_artifacts() {
    let project = tempfile::tempdir().expect("lake project");
    let formal = project.path().join("formal");
    fs::create_dir_all(formal.join("Runner")).expect("create entry dir");
    fs::create_dir_all(formal.join("models/Specs")).expect("create specs dir");
    fs::write(formal.join("Runner/Oracle.Main.lean"), "").expect("entry");
    let lakefile = lake_table(
        "name = \"f\"\n[[lean_lib]]\nname = \"«Specs»\"\nsrcDir = \"models\"\n[[lean_exe]]\nname = \"«bluffproof-oracle»\"\nroot = \"Runner.«Oracle.Main»\"\n",
    );
    let target = resolve_oracle_target(&formal, &lakefile).expect("resolve quoted oracle");
    assert_eq!(target.name, "bluffproof-oracle");
    assert_eq!(
        target.entry,
        PathBuf::from("formal/Runner/Oracle.Main.lean")
    );
    assert_eq!(
        target.binary,
        formal.join(format!(
            ".lake/build/bin/bluffproof-oracle{}",
            env::consts::EXE_SUFFIX
        ))
    );
    assert_eq!(
        specs_source_dir(&formal, &lakefile).expect("specs dir"),
        formal.join("models/Specs")
    );
}

#[test]
fn legacy_oracle_target_reads_its_own_root_module() {
    let project = tempfile::tempdir().expect("lake project");
    let formal = project.path().join("formal");
    fs::create_dir_all(&formal).expect("create formal");
    fs::write(formal.join("Main.lean"), "").expect("main");
    fs::write(formal.join("LegacyOracle.lean"), "").expect("legacy entry");
    let target = resolve_oracle_target(
        &formal,
        &lake_table(
            "name = \"f\"\n[[lean_exe]]\nname = \"spec-oracle\"\nroot = \"LegacyOracle\"\n",
        ),
    )
    .expect("resolve legacy oracle");
    assert_eq!(target.name, "spec-oracle");
    assert_eq!(target.entry, PathBuf::from("formal/LegacyOracle.lean"));
}

#[test]
fn unresolvable_oracle_targets_are_errors() {
    let project = tempfile::tempdir().expect("lake project");
    let formal = project.path().join("formal");
    fs::create_dir_all(&formal).expect("create formal");
    for (config, needle) in [
        ("name = \"f\"\n", "declares no `bluffproof-oracle`"),
        (
            "name = \"f\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Missing\"\n",
            "has no source file",
        ),
        (
            "name = \"f\"\nsrcDir = \"../elsewhere\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\n",
            "leaves the Lake package directory",
        ),
        (
            "name = \"f\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = [\"A\"]\n",
            "is not a string",
        ),
    ] {
        let err = resolve_oracle_target(&formal, &lake_table(config))
            .err()
            .unwrap_or_default();
        assert!(err.contains(needle), "{config}: {err}");
    }
}

#[test]
fn every_declared_lake_target_is_built() {
    let targets = lake_build_targets(&lake_table(
        "name = \"f\"\ndefaultTargets = [\"Specs\"]\n[[lean_lib]]\nname = \"Specs\"\n[[lean_lib]]\nname = \"Proofs\"\nglobs = [\"Specs.+\"]\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Runner.Start\"\n",
    ));
    assert_eq!(targets, ["@", "Specs", "Proofs", "bluffproof-oracle"]);
}

pub(super) fn scope_with<'a>(
    selected: &'a [String],
    all: &'a [String],
    routes: &'a gherkin::compiler::MainRouteMap,
) -> ClassicScope<'a> {
    static NONE: BTreeSet<String> = BTreeSet::new();
    ClassicScope {
        support: &NONE,
        selected,
        all,
        routes,
    }
}

#[test]
fn unproven_routes_and_unowned_specs_fail_closed() {
    let all = vec!["Alpha".to_owned(), "Beta".to_owned()];
    let selected = vec!["Alpha".to_owned()];
    let unproven = gherkin::compiler::MainRouteMap::unproven(
        Path::new("formal/Main.lean"),
        "slug transformed".into(),
    );
    let err =
        resolve_classic_spec_scope("s", "Alpha", scope_with(&selected, &all, &unproven), true)
            .expect_err("unproven routes credit nothing");
    assert!(err.contains("slug transformed"), "{err}");
    let beta_only = gherkin::compiler::MainRouteMap {
        entry: "formal/Main.lean".into(),
        routes: BTreeMap::from([("alpha".to_owned(), Some("Beta".to_owned()))]),
        unproven: None,
    };
    let err =
        resolve_classic_spec_scope("s", "Alpha", scope_with(&selected, &all, &beta_only), true)
            .expect_err("a spec without an owned route has no evidence");
    assert!(
        err.contains("no oracle route proven to evaluate it"),
        "{err}"
    );
}

fn two_module_routes() -> gherkin::compiler::MainRouteMap {
    gherkin::compiler::MainRouteMap {
        entry: "formal/Main.lean".into(),
        routes: BTreeMap::from([
            ("alpha".to_owned(), Some("Alpha".to_owned())),
            ("beta".to_owned(), Some("Beta".to_owned())),
            ("custom".to_owned(), None),
        ]),
        unproven: None,
    }
}

pub(super) fn classic_only(scope: ClassicScope<'_>, filtered_by_spec: bool) -> ParityFeatures<'_> {
    ParityFeatures {
        selected: &[],
        inputs: ParityFeatures::slice(&[]).inputs,
        all_slugs: &[],
        filtered_by_spec,
        classic_scope: Some(scope),
    }
}

#[test]
fn spec_filter_needs_a_suite_for_each_selected_classic_module() {
    let all = vec!["Alpha".to_owned(), "Beta".to_owned()];
    let routes = two_module_routes();
    let aliases = BTreeMap::new();
    let mut alpha = Suite::new("alpha", Path::new("."), &["true"]);
    alpha.spec = Some("alpha".into());
    let specs = classic_only(scope_with(&all, &all, &routes), true);
    let err = plan_suite_requirements(std::slice::from_ref(&alpha), specs, &aliases, false)
        .err()
        .unwrap_or_default();
    assert!(
        err.contains("no selected parity suite covers spec \"Beta\""),
        "{err}"
    );
    let mut beta = Suite::new("beta", Path::new("."), &["true"]);
    beta.spec = Some("beta".into());
    let both = [alpha, beta];
    let planned = plan_suite_requirements(&both, specs, &aliases, false)
        .expect("each selected module has its own suite");
    assert_eq!(planned.len(), 2);
}

#[test]
fn unscoped_classic_suite_needs_evidence_for_every_spec() {
    let all = vec!["Alpha".to_owned(), "Beta".to_owned()];
    let routes = two_module_routes();
    let aliases = BTreeMap::new();
    let suites = [Suite::new("all", Path::new("."), &["true"])];
    let specs = classic_only(scope_with(&all, &all, &routes), false);
    let planned =
        plan_suite_requirements(&suites, specs, &aliases, false).expect("proven routes exist");
    let [(_, requirements)] = planned.as_slice() else {
        panic!("one suite planned");
    };
    assert_eq!(
        requirements.route_groups,
        [
            ("Alpha".to_owned(), BTreeSet::from(["alpha".to_owned()])),
            ("Beta".to_owned(), BTreeSet::from(["beta".to_owned()])),
        ]
    );
    let observed = |routes: &[&str]| OracleObservations {
        counts: routes
            .iter()
            .map(|route| ((*route).to_owned(), CLASSIC_MIN_REPLIES))
            .collect(),
        by_input: BTreeMap::new(),
    };
    assert!(check_route_groups(&observed(&["custom"]), requirements).is_err());
    let only_alpha = check_route_groups(&observed(&["alpha", "custom"]), requirements)
        .expect_err("Beta has no evidence");
    assert!(
        only_alpha.contains("spec \"Beta\"") && only_alpha.contains("`spec` key"),
        "{only_alpha}"
    );
    assert_eq!(
        check_route_groups(&observed(&["alpha", "beta"]), requirements),
        Ok(2 * CLASSIC_MIN_REPLIES)
    );
    let mut scoped = Suite::new("alpha", Path::new("."), &["true"]);
    scoped.spec = Some("alpha".into());
    let err = plan_suite_requirements(std::slice::from_ref(&scoped), specs, &aliases, false)
        .err()
        .unwrap_or_default();
    assert!(
        err.contains("no selected parity suite covers spec \"Beta\""),
        "{err}"
    );
    let unproven = gherkin::compiler::MainRouteMap::unproven(
        Path::new("formal/Main.lean"),
        "slug transformed".into(),
    );
    let specs = classic_only(scope_with(&all, &all, &unproven), false);
    let err = plan_suite_requirements(&suites, specs, &aliases, false)
        .err()
        .unwrap_or_default();
    assert!(err.contains("slug transformed"), "{err}");
}

#[test]
fn support_modules_need_no_evidence_but_unrouted_specs_do() {
    let dir = tempfile::tempdir().expect("specs");
    for (name, source) in [
        ("Alpha", "import Specs.Tiers\ndef evalWireJson := 1\n"),
        ("AlphaCheck", "import Specs.Alpha\n"),
        ("Tiers", "def gold := 1\n"),
        ("TiersCheck", "import Specs.Tiers\n"),
        ("Loose", "import Specs.Beta\ndef evaluate := 1\n"),
        ("LooseCheck", "import Specs.Loose\n"),
        ("Beta", "def evalWireJson := 1\n"),
    ] {
        fs::write(dir.path().join(format!("{name}.lean")), source).expect("module");
    }
    let support = gherkin::compiler::support_module_stems(dir.path());
    assert_eq!(support, BTreeSet::from(["Tiers".to_owned()]));

    let routes = two_module_routes();
    let aliases = BTreeMap::new();
    let suites = [Suite::new("all", Path::new("."), &["true"])];
    let plan = |selected: &[&str]| {
        let all: Vec<String> = selected.iter().map(|stem| (*stem).to_owned()).collect();
        let scope = ClassicScope {
            support: &support,
            ..scope_with(&all, &all, &routes)
        };
        plan_suite_requirements(&suites, classic_only(scope, false), &aliases, false).map(
            |planned| {
                let groups = planned[0].1.route_groups.iter();
                groups.map(|(stem, _)| stem.clone()).collect::<Vec<_>>()
            },
        )
    };
    assert_eq!(
        plan(&["Alpha", "Beta", "Tiers"]).expect("Tiers only supports Alpha"),
        ["Alpha", "Beta"]
    );
    for selected in [&["Alpha", "Loose"][..], &["Tiers"]] {
        let err = plan(selected).expect_err("no route answers for it");
        assert!(err.contains("no oracle route proven"), "{err}");
    }
}

#[test]
fn unscoped_suite_under_spec_needs_evidence_for_each_selected_module() {
    let all = vec!["Alpha".to_owned(), "Beta".to_owned()];
    let selected = vec!["Alpha".to_owned()];
    let routes = gherkin::compiler::MainRouteMap {
        entry: "formal/Main.lean".into(),
        routes: BTreeMap::from([
            ("Alpha".to_owned(), Some("Alpha".to_owned())),
            ("alpha".to_owned(), Some("Beta".to_owned())),
        ]),
        unproven: None,
    };
    let groups = unscoped_classic_groups("s", false, scope_with(&selected, &all, &routes))
        .expect("Alpha has an owned route");
    assert_eq!(
        groups,
        [("Alpha".to_owned(), BTreeSet::from(["Alpha".to_owned()]))]
    );
    let aliases = BTreeMap::new();
    let requirements = ParityRequirements {
        inputs: ParityFeatures::slice(&[]).inputs,
        min_valid_replies: CLASSIC_MIN_REPLIES,
        targets: Vec::new(),
        aliases: &aliases,
        route_groups: groups,
        min_distinct: CLASSIC_MIN_DISTINCT,
        unscoped: true,
    };
    let observed = OracleObservations {
        counts: BTreeMap::from([("alpha".to_owned(), 100)]),
        by_input: BTreeMap::new(),
    };
    let err = check_route_groups(&observed, &requirements)
        .expect_err("Beta replies on the `alpha` route are not Alpha evidence");
    assert!(err.contains("spec \"Alpha\""), "{err}");
}

pub(super) mod layout_tests {
    #[cfg(unix)]
    use std::os::unix::fs::PermissionsExt;

    use super::super::targets::{
        one_source_per_module, relocated_feature_layout, specs_source_dir,
    };
    use super::super::verify_env::{lean_path_env, oracle_build_readiness};
    use super::*;
    use crate::lake_policy;
    use crate::lean_audit::scan_forbidden_tokens_with_main;
    use crate::report::{render_human, render_pr_comment};

    pub(in crate::verify) fn lake_table(config: &str) -> toml::Table {
        config.parse().expect("parse lakefile")
    }

    pub(in crate::verify) fn write(path: &Path, source: &str) {
        create_dir_all_for(path).expect("create parent");
        fs::write(path, source).expect("write fixture");
    }

    const HEADER: &str = "import Lean.Data.Json\nimport Specs.Alpha\nopen Lean\n";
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
    const PUBLIC_ALPHA: &str = "namespace Specs.Alpha\ndef evalWireJson (j : Lean.Json) : Except String Lean.Json := .ok j\nend Specs.Alpha\n";

    fn dispatcher(arms: &str) -> String {
        format!(
            "private def dispatchSpec (slug : String) (inputJson : Json) : Except String Json :=\n  match slug with\n{arms}  | other => Except.error s!\"unknown '{{other}}'\"\n\n"
        )
    }

    fn alpha_entry(header: &str) -> String {
        format!(
            "{header}{}{MAIN}",
            dispatcher("  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n")
        )
    }

    /// A classic project whose package `srcDir` is `src`, with `Main`, `Specs.lean` and `Specs/`
    /// moved under it.
    fn relocated_project(alpha: &str, entry: &str) -> tempfile::TempDir {
        let dir = tempfile::tempdir().expect("relocated project");
        let src = dir.path().join("formal/src");
        write(&src.join("Specs/Alpha.lean"), alpha);
        write(
            &src.join("Specs/AlphaCheck.lean"),
            "import Specs.Alpha\n#print axioms Specs.Alpha.evalWireJson\n",
        );
        write(&src.join("Specs.lean"), "import Specs.Alpha\n");
        write(&src.join("Main.lean"), entry);
        dir
    }

    fn routes(dir: &Path, entry: &str, specs_root: &str) -> gherkin::compiler::MainRouteMap {
        gherkin::compiler::oracle_route_stems(dir, Path::new(entry), &dir.join(specs_root))
    }

    fn credited(map: &gherkin::compiler::MainRouteMap, route: &str) -> Option<String> {
        map.routes.get(route).cloned().flatten()
    }

    #[test]
    fn plus_and_escaped_target_names_are_built_as_targets_not_modules() {
        let targets = lake_build_targets(&lake_table(
            "name = \"f\"\n[[lean_lib]]\nname = \"«@Lib»\"\n[[lean_exe]]\nname = \"+Worker\"\nroot = \"Worker\"\n[[lean_exe]]\nname = \"«bluffproof-oracle»\"\nroot = \"«Oracle.Main»\"\n[[lean_exe]]\nname = \"«Odd.Name»\"\n",
        ));
        assert_eq!(
            targets,
            [
                "@",
                "«@Lib»",
                "«+Worker»",
                "bluffproof-oracle",
                "«Odd.Name»"
            ]
        );
    }

    #[test]
    fn escaped_root_module_resolves_to_its_dotted_file() {
        let project = tempfile::tempdir().expect("lake project");
        let formal = project.path().join("formal");
        write(
            &formal.join("Oracle.Main.lean"),
            "def main : IO Unit := pure ()\n",
        );
        let target = resolve_oracle_target(
            &formal,
            &lake_table(
                "name = \"f\"\n[[lean_exe]]\nname = \"+Worker\"\nroot = \"Oracle.Main\"\n[[lean_exe]]\nname = \"«bluffproof-oracle»\"\nroot = \"«Oracle.Main»\"\n",
            ),
        )
        .expect("resolve escaped root");
        assert_eq!(target.entry, PathBuf::from("formal/Oracle.Main.lean"));
    }

    #[test]
    fn the_generated_and_the_repository_oracle_entries_prove_their_reply_path() {
        let dir = tempfile::tempdir().expect("template project");
        write(&dir.path().join("formal/Specs/Alpha.lean"), PUBLIC_ALPHA);
        write(
            &dir.path().join("formal/Main.lean"),
            &render_main_lean_template(
                "| \"alpha\" => Specs.Alpha.evalWireJson inputJson",
                "Alpha",
            ),
        );
        let map = routes(dir.path(), "formal/Main.lean", "formal/Specs");
        assert_eq!(map.unproven, None);
        assert_eq!(credited(&map, "alpha").as_deref(), Some("Alpha"));

        let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        for project in [
            "",
            "examples/bdd-rate-limit",
            "examples/python-cidr-acl",
            "examples/rust-semver",
            "examples/typescript-lru-cache",
        ] {
            let map = routes(&repo.join(project), "formal/Main.lean", "formal/Specs");
            assert_eq!(map.unproven, None, "{project}");
            assert!(!map.routes.is_empty(), "{project}");
        }
    }

    #[test]
    fn executables_sharing_the_oracle_exe_name_are_rejected() {
        let project = tempfile::tempdir().expect("lake project");
        let formal = project.path().join("formal");
        write(&formal.join("Main.lean"), "");
        write(&formal.join("Worker.lean"), "");
        for other in [
            "name = \"worker\"\nroot = \"Worker\"\nexeName = \"bluffproof-oracle\"",
            "name = \"bluffproof.oracle\"\nroot = \"Worker\"",
            "name = \"worker\"\nroot = \"Worker\"\nexeName = \"./bluffproof-oracle\"",
            "name = \"worker\"\nroot = \"Worker\"\nexeName = \"././bluffproof-oracle\"",
            "name = \"worker\"\nroot = \"Worker\"\nexeName = \"Bluffproof-Oracle\"",
            "name = \"worker\"\nroot = \"Worker\"\nexeName = \"./BLUFFPROOF-ORACLE\"",
        ] {
            let config = format!(
                "name = \"f\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n[[lean_exe]]\n{other}\n"
            );
            let err = resolve_oracle_target(&formal, &lake_table(&config))
                .err()
                .unwrap_or_default();
            assert!(
                err.contains("share the executable name `bluffproof-oracle`")
                    && err.contains("`bluffproof-oracle`"),
                "{other}: {err}"
            );
        }
    }

    #[test]
    fn exe_names_are_compared_as_artifact_paths() {
        let project = tempfile::tempdir().expect("lake project");
        let formal = project.path().join("formal");
        write(&formal.join("Main.lean"), "");
        write(&formal.join("Worker.lean"), "");
        let config = "name = \"f\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\nexeName = \"./oracle\"\n[[lean_exe]]\nname = \"worker\"\nroot = \"Worker\"\nexeName = \"oracle\"\n";
        let err = resolve_oracle_target(&formal, &lake_table(config))
            .err()
            .unwrap_or_default();
        assert!(err.contains("share the executable name"), "{err}");

        let config = "name = \"f\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\nexeName = \"./oracle\"\n";
        let target = resolve_oracle_target(&formal, &lake_table(config)).expect("resolve oracle");
        assert_eq!(
            target.binary,
            formal.join(format!(".lake/build/bin/oracle{}", env::consts::EXE_SUFFIX))
        );
        let config = "name = \"f\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\nexeName = \"../oracle\"\n";
        let err = resolve_oracle_target(&formal, &lake_table(config))
            .err()
            .unwrap_or_default();
        assert!(err.contains("leaves the Lake package directory"), "{err}");
    }

    #[test]
    fn specs_split_across_libraries_is_rejected_by_name() {
        let project = tempfile::tempdir().expect("lake project");
        let formal = project.path().join("formal");
        fs::create_dir_all(formal.join("Specs")).expect("specs");
        fs::create_dir_all(formal.join("extra/Specs")).expect("extra specs");
        let err = specs_source_dir(
            &formal,
            &lake_table(
                "name = \"f\"\n[[lean_lib]]\nname = \"Specs\"\n[[lean_lib]]\nname = \"More\"\nsrcDir = \"extra\"\nroots = [\"Specs.Extra\"]\n",
            ),
        )
        .expect_err("split Specs");
        assert!(err.contains("split across several Lake libraries"), "{err}");
    }

    #[test]
    fn lake_configuration_errors_name_the_file() {
        let project = tempfile::tempdir().expect("lake project");
        let formal = project.path().join("formal");
        write(&formal.join("lakefile.toml"), "name = [\n");
        let err = lake_policy::load(project.path()).expect_err("invalid toml");
        assert!(err.contains("invalid formal/lakefile.toml"), "{err}");

        // Lake reads lakefile.lean first, so a valid lakefile.toml beside it does not count.
        write(&formal.join("lakefile.toml"), "name = \"f\"\n");
        write(&formal.join("lakefile.lean"), "import Lake\n");
        let err = lake_policy::load(project.path()).expect_err("lakefile.lean");
        assert!(
            err.contains("formal/lakefile.lean is not supported")
                && err.contains("lake translate-config toml"),
            "{err}"
        );
    }

    #[test]
    fn doctor_resolves_the_oracle_and_rejects_a_lakefile_lean() {
        let project = tempfile::tempdir().expect("lake project");
        let root = project.path();
        let formal = root.join("formal");
        write(
            &formal.join("lakefile.toml"),
            "name = \"f\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Oracle.Entry\"\n",
        );
        write(
            &formal.join("Oracle/Entry.lean"),
            "def main : IO Unit := pure ()\n",
        );
        let status = oracle_build_readiness(root, None, None).expect("ready to build");
        assert!(status.starts_with("ready to build"), "{status}");
        assert!(status.contains("Oracle/Entry.lean"), "{status}");

        fs::remove_file(formal.join("Oracle/Entry.lean")).expect("rm entry");
        let err = oracle_build_readiness(root, None, None).expect_err("missing entry");
        assert!(err.contains("has no source file"), "{err}");

        write(&formal.join("lakefile.lean"), "import Lake\n");
        let err = oracle_build_readiness(root, None, None).expect_err("lakefile.lean");
        assert!(err.contains("is not supported"), "{err}");
    }

    #[test]
    fn one_module_with_two_source_files_is_rejected() {
        let project = tempfile::tempdir().expect("lake project");
        let formal = project.path();
        write(&formal.join("a/Helper.lean"), "");
        write(&formal.join("b/Helper.lean"), "");
        let lakefile = |second: &str| {
            format!("[[lean_lib]]\nname = \"A\"\nsrcDir = \"a\"\nroots = [\"Helper\"]\n{second}")
                .parse::<toml::Table>()
                .expect("toml")
        };
        one_source_per_module(formal, &lakefile("")).expect("one library");
        for second in [
            "[[lean_lib]]\nname = \"B\"\nsrcDir = \"b\"\nroots = [\"Helper\"]\n",
            "[[lean_exe]]\nname = \"b\"\nsrcDir = \"b\"\nroot = \"Helper\"\n",
        ] {
            let err = one_source_per_module(formal, &lakefile(second)).expect_err(second);
            assert!(
                err.contains("module `Helper` has a source file in both"),
                "{err}"
            );
        }
    }

    #[test]
    fn a_virtual_environment_supplies_no_lean_tools() {
        let root = Path::new("/project");
        let path = env::join_paths(["/project/.venv/bin", "/usr/bin"]).expect("PATH");
        assert_eq!(lean_path_env(&path, root), OsString::from("/usr/bin"));

        // One under another name, which an activated shell puts on the path.
        let other = tempfile::tempdir().expect("environment");
        fs::write(other.path().join("pyvenv.cfg"), "").expect("marker");
        let path = env::join_paths([other.path().join("bin"), "/usr/bin".into()]).expect("PATH");
        assert_eq!(lean_path_env(&path, root), OsString::from("/usr/bin"));
    }

    #[test]
    fn doctor_names_an_oracle_override_as_unchecked() {
        let project = tempfile::tempdir().expect("override project");
        let oracle = project.path().join("custom-oracle");
        write(&oracle, "");
        let status = oracle_build_readiness(project.path(), None, Some(oracle.as_os_str()))
            .expect("override exists");
        assert!(
            status.contains("LEAN_ORACLE_BIN") && status.contains("not checked"),
            "{status}"
        );
    }

    #[test]
    fn oracle_overrides_keep_working_but_are_marked() {
        let project = tempfile::tempdir().expect("override project");
        let oracle = project.path().join("custom-oracle");
        write(&oracle, "");
        let unresolved: Result<OracleTarget, String> = Err("no oracle target".into());
        let chosen = parity_oracle_binary(&unresolved, Some(oracle.as_os_str()), None)
            .expect("override is used");
        assert_eq!(chosen.override_var, Some("BLUFFPROOF_ORACLE_BIN"));
        assert_eq!(chosen.path, std::path::absolute(&oracle).expect("abs"));
        let built = parity_oracle_binary(&unresolved, None, None)
            .err()
            .unwrap_or_default();
        assert_eq!(built, "no oracle target");

        let mut report = VerifyReport {
            passed: true,
            oracle_parity: GateStatus::Passed,
            ..VerifyReport::default()
        };
        mark_oracle_override(&mut report, &chosen);
        let note = report.oracle_override.clone().unwrap_or_default();
        assert!(note.contains("BLUFFPROOF_ORACLE_BIN"), "{note}");
        assert!(render_human(&report).contains("source not checked"));
        assert!(render_pr_comment(&report, "<!-- m -->").contains("BLUFFPROOF_ORACLE_BIN"));
        assert!(report.to_json().contains("\"oracleOverride\""));
        assert!(!VerifyReport::default().to_json().contains("oracleOverride"));
    }

    #[test]
    fn relocated_src_dir_main_may_hold_the_oracle_loop() {
        let project = tempfile::tempdir().expect("relocated project");
        let formal = project.path().join("formal");
        let entry = formal.join("src/Main.lean");
        write(&entry, "partial def loop : IO Unit := loop\n");
        assert!(scan_forbidden_tokens_with_main(&formal, &entry).is_ok());
        let err = scan_forbidden_tokens_with_main(&formal, &formal.join("Main.lean"))
            .expect_err("only the oracle entry may hold the loop");
        assert!(err.contains("forbidden 'partial'"), "{err}");
    }

    #[test]
    fn relocated_sources_resolve_specs_and_routes() {
        let dir = relocated_project(PUBLIC_ALPHA, &alpha_entry(HEADER));
        let formal = dir.path().join("formal");
        let lakefile = lake_table(
            "name = \"f\"\nsrcDir = \"src\"\n[[lean_lib]]\nname = \"Specs\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n",
        );
        let specs_root = specs_source_dir(&formal, &lakefile).expect("specs dir");
        assert_eq!(specs_root, formal.join("src/Specs"));
        let target = resolve_oracle_target(&formal, &lakefile).expect("oracle");
        assert_eq!(
            gherkin::compiler::classic_spec_stems(&specs_root, &BTreeSet::new()),
            ["Alpha"]
        );
        let map = gherkin::compiler::oracle_route_stems(dir.path(), &target.entry, &specs_root);
        assert_eq!(
            credited(&map, "alpha").as_deref(),
            Some("Alpha"),
            "{:?}",
            map.unproven
        );
    }

    /// The route `alpha` of a relocated entry, or why no route is credited.
    fn alpha_route(entry: &str) -> Result<Option<String>, String> {
        let dir = relocated_project(PUBLIC_ALPHA, entry);
        let map = routes(dir.path(), "formal/src/Main.lean", "formal/src/Specs");
        match map.unproven {
            Some(why) => Err(why),
            None => Ok(credited(&map, "alpha")),
        }
    }

    #[test]
    fn only_a_dispatcher_returning_the_evaluator_result_unchanged_is_credited() {
        let generated = render_main_lean_template(
            &render_dispatch_arm("alpha", "alpha", "Alpha"),
            "Alpha",
        )
        .replace("import Specs.OracleWire\n", "")
        .replace(
            "open Specs.OracleWire\n",
            "def getObjField (ctx key : String) (j : Json) : Except String Json := .error ctx\n",
        )
        .replace(
            "  checkExactKeys \"envelope\" [\"spec\", \"input\"] j\n",
            "",
        )
        .replace("    validateRawNumberTokens false line\n", "");
        assert_eq!(
            alpha_route(&generated),
            Ok(Some("Alpha".into())),
            "{generated}"
        );
        let base = alpha_entry(HEADER);
        assert_eq!(alpha_route(&base), Ok(Some("Alpha".into())));

        let call = "Specs.Alpha.evalWireJson inputJson";
        for arm in [
            "(fun _ => Json.null) <$> Specs.Alpha.evalWireJson inputJson",
            "Except.map id (Specs.Alpha.evalWireJson inputJson)",
            "(Specs.Alpha.evalWireJson inputJson).map id",
            "Specs.Alpha.evalWireJson inputJson |>.map id",
            "Specs.Alpha.evalWireJson inputJson >>= pure",
            "match Specs.Alpha.evalWireJson inputJson with\n    | .ok _ => .ok Json.null\n    | e => e",
        ] {
            let entry = base.replace(call, arm);
            assert_eq!(alpha_route(&entry).ok().flatten(), None, "{arm}");
        }

        let body = "Except String Json :=\n  match slug with\n";
        for wrapped in [
            "Except String Json :=\n  Except.map id <| match slug with\n",
            "Except String Json :=\n  (fun r => r.map id) <|\n  match slug with\n",
            "Except String Json := do\n  let r ← match slug with\n",
        ] {
            let entry = base.replacen(body, wrapped, 1);
            assert_ne!(entry, base);
            let why = alpha_route(&entry).expect_err(wrapped);
            assert!(why.contains("evaluator's result"), "{wrapped}: {why}");
        }

        let tail = "  dispatchSpec slug inputJson\n";
        for caller in [
            "  (fun r => r) <$> dispatchSpec slug inputJson\n",
            "  Except.map id <| dispatchSpec slug inputJson\n",
            "  Except.map id <|\n    dispatchSpec slug inputJson\n",
            "  let r ← dispatchSpec slug inputJson\n  pure Json.null\n",
            "  let _ ← dispatchSpec slug inputJson\n  dispatchSpec slug inputJson\n",
            "  match dispatchSpec slug inputJson with\n  | .ok _ => pure Json.null\n  | .error e => throw e\n",
            "  dispatchSpec slug inputJson |>.map id\n",
            "  dispatchSpec slug inputJson >>= pure\n",
            "  (dispatchSpec slug inputJson).map id\n",
            "  pure (← dispatchSpec slug inputJson)\n",
            "  let r ← if true then\n      dispatchSpec slug inputJson\n    else\n      Except.error \"x\"\n  pure r\n",
            "  if true then\n    dispatchSpec slug inputJson\n  else\n    Except.error \"x\"\n  pure Json.null\n",
            "  if false then return Json.null\n  dispatchSpec slug inputJson\n",
            "  dispatchSpec slug inputJson\n    |>.map id\n",
        ] {
            let entry = base.replacen(tail, caller, 1);
            assert_ne!(entry, base);
            let why = alpha_route(&entry).expect_err(caller);
            assert!(
                why.contains("evaluator's result") || why.contains("unchanged"),
                "{caller}: {why}"
            );
        }
        for same in [
            "  (dispatchSpec slug inputJson)\n",
            "  dispatchSpec (slug) inputJson\n",
            "  if true then\n    dispatchSpec slug inputJson\n  else\n    Except.error \"x\"\n",
            "  match j with\n  | .null => Except.error \"x\"\n  | _ =>\n      dispatchSpec slug inputJson\n",
        ] {
            let entry = base.replacen(tail, same, 1);
            assert_eq!(alpha_route(&entry), Ok(Some("Alpha".into())), "{same}");
        }

        // The envelope checks and the dispatch sit inside a `match` arm and an `if` branch.
        let nested = base.replacen(
            "  let specJson ← getObjField \"envelope\" \"spec\" j\n  let slug ← specJson.getStr?\n  let inputJson ← getObjField \"envelope\" \"input\" j\n  dispatchSpec slug inputJson\n",
            "  match j with\n  | .obj kvs =>\n      if kvs.contains \"spec\" then\n        let specJson ← getObjField \"envelope\" \"spec\" j\n        let slug ← specJson.getStr?\n        let inputJson ← getObjField \"envelope\" \"input\" j\n        dispatchSpec slug inputJson\n      else\n        Specs.Alpha.evalWireJson j\n  | _ => Except.error \"payload must be a JSON object\"\n",
            1,
        );
        assert_ne!(nested, base);
        assert_eq!(alpha_route(&nested), Ok(Some("Alpha".into())));
    }

    #[test]
    fn a_spec_under_another_library_src_dir_is_known_to_parity() {
        let dir = tempfile::tempdir().expect("models project");
        let formal = dir.path().join("formal");
        write(&formal.join("models/Specs/Alpha.lean"), PUBLIC_ALPHA);
        write(&formal.join("models/Specs/AlphaCheck.lean"), "");
        write(&formal.join("Main.lean"), &alpha_entry(HEADER));
        let lakefile = lake_table(
            "name = \"f\"\n[[lean_lib]]\nname = \"Models\"\nsrcDir = \"models\"\nglobs = [\"Specs.+\"]\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n",
        );
        let specs_root = specs_source_dir(&formal, &lakefile).expect("specs dir");
        let all = gherkin::compiler::classic_spec_stems(&specs_root, &BTreeSet::new());
        assert_eq!(all, ["Alpha"]);
        let map = routes(dir.path(), "formal/Main.lean", "formal/models/Specs");
        let scope = ClassicScope {
            selected: &all,
            all: &all,
            routes: &map,
            support: &BTreeSet::new(),
        };
        let (stem, owned) = resolve_classic_spec_scope("s", "alpha", scope, false)
            .expect("alpha is a known spec")
            .expect("alpha is selected");
        assert_eq!(stem, "Alpha");
        assert_eq!(owned, BTreeSet::from(["alpha".to_owned()]));
    }

    #[test]
    fn imports_through_modules_outside_specs_are_rejected_by_name() {
        let header = "import Lean.Data.Json\nimport Oracle.Bridge\nopen Lean\n";
        let dir = relocated_project(PUBLIC_ALPHA, &alpha_entry(header));
        write(
            &dir.path().join("formal/src/Oracle/Bridge.lean"),
            "import Specs.Alpha\n",
        );
        let map = routes(dir.path(), "formal/src/Main.lean", "formal/src/Specs");
        assert!(map.routes.is_empty(), "{:?}", map.routes);
        let why = map.unproven.unwrap_or_default();
        assert!(
            why.contains("Oracle.Bridge") && why.contains("outside Specs"),
            "{why}"
        );
    }

    #[test]
    fn compiled_features_in_a_relocated_layout_are_rejected_by_name() {
        let dir = relocated_project(PUBLIC_ALPHA, &alpha_entry(HEADER));
        let root = dir.path();
        let formal = root.join("formal");
        let lakefile = lake_table(
            "name = \"f\"\nsrcDir = \"src\"\n[[lean_lib]]\nname = \"Specs\"\n[[lean_exe]]\nname = \"bluffproof-oracle\"\nroot = \"Main\"\n",
        );
        let oracle = resolve_oracle_target(&formal, &lakefile);
        assert_eq!(relocated_feature_layout(root, &lakefile, &oracle), None);
        write(&root.join("specs/01-example.feature"), "Feature: x\n");
        let cause = relocated_feature_layout(root, &lakefile, &oracle).unwrap_or_default();
        assert!(
            cause.contains("srcDir") && cause.contains("hand-written"),
            "{cause}"
        );
    }

    #[test]
    fn an_unproven_route_map_names_its_cause_for_a_route_unlike_its_stem() {
        let header = "import Lean.Data.Json\nimport Oracle.Bridge\nopen Lean\n";
        let entry = alpha_entry(header).replace("\"alpha\"", "\"rate-limit\"");
        let dir = relocated_project(PUBLIC_ALPHA, &entry);
        write(
            &dir.path().join("formal/src/Oracle/Bridge.lean"),
            "import Specs.Alpha\n",
        );
        let map = routes(dir.path(), "formal/src/Main.lean", "formal/src/Specs");
        let all = vec!["Alpha".to_owned()];
        let scope = ClassicScope {
            selected: &all,
            all: &all,
            routes: &map,
            support: &BTreeSet::new(),
        };
        let err = resolve_classic_spec_scope("s", "rate-limit", scope, false)
            .expect_err("no route is credited");
        assert!(
            err.contains("Oracle.Bridge") && !err.contains("unknown spec"),
            "{err}"
        );
    }

    #[test]
    fn a_route_to_an_undeclared_eval_wire_json_is_not_credited() {
        let dir = relocated_project(
            "namespace Specs.Alpha\ndef other := 1\nend Specs.Alpha\n",
            &alpha_entry(HEADER),
        );
        let map = routes(dir.path(), "formal/src/Main.lean", "formal/src/Specs");
        assert!(map.routes.is_empty(), "{:?}", map.routes);
        assert!(
            map.unproven
                .as_deref()
                .is_some_and(|why| why.contains("Specs.Alpha.evalWireJson")),
            "{:?}",
            map.unproven
        );
    }

    #[test]
    fn private_helpers_behind_import_all_in_module_mode_are_rejected_by_name() {
        let private_alpha = "module\npublic import Lean.Data.Json\nnamespace Specs.Alpha\nprivate def evalWireJson (j : Lean.Json) : Except String Lean.Json := .ok j\nprivate def helper (j : Lean.Json) : Except String Lean.Json := .ok j\nend Specs.Alpha\n";
        let header = "module\nimport Lean.Data.Json\nimport all Specs.Alpha\nopen Lean\n";
        for arm in [
            "  | \"alpha\" => Specs.Alpha.evalWireJson inputJson\n",
            "  | \"alpha\" => Specs.Alpha.helper inputJson\n",
        ] {
            let entry = format!("{header}{}{MAIN}", dispatcher(arm));
            let dir = relocated_project(private_alpha, &entry);
            let map = routes(dir.path(), "formal/src/Main.lean", "formal/src/Specs");
            assert!(map.routes.is_empty(), "{arm}: {:?}", map.routes);
            let why = map.unproven.unwrap_or_default();
            assert!(
                why.contains("import all Specs.Alpha") && why.contains("private"),
                "{arm}: {why}"
            );
        }
    }

    #[test]
    fn a_parenthesized_slug_argument_is_the_same_binding() {
        let entry = alpha_entry(HEADER);
        for call in [
            "dispatchSpec (slug) inputJson",
            "dispatchSpec ((slug)) (inputJson)",
        ] {
            let dir = relocated_project(
                PUBLIC_ALPHA,
                &entry.replace("dispatchSpec slug inputJson", call),
            );
            let map = routes(dir.path(), "formal/src/Main.lean", "formal/src/Specs");
            assert_eq!(
                credited(&map, "alpha").as_deref(),
                Some("Alpha"),
                "{call}: {:?}",
                map.unproven
            );
        }
        for call in [
            "dispatchSpec (slug.drop 0) inputJson",
            "dispatchSpec (id slug) inputJson",
        ] {
            let dir = relocated_project(
                PUBLIC_ALPHA,
                &entry.replace("dispatchSpec slug inputJson", call),
            );
            let map = routes(dir.path(), "formal/src/Main.lean", "formal/src/Specs");
            assert!(map.unproven.is_some(), "{call}: {:?}", map.routes);
        }
    }

    #[test]
    fn the_empty_lake_manifest_names_the_package() {
        let manifest: Value =
            serde_json::from_str(&empty_lake_manifest("demo").expect("manifest")).expect("JSON");
        let mut expected: Value = serde_json::from_str(EMPTY_LAKE_MANIFEST).expect("template");
        expected["name"] = Value::from("demo");
        assert_eq!(manifest, expected);
    }

    #[test]
    #[cfg(unix)]
    fn verify_bdd_scenarios_batches_features_into_primary_and_alias_runs() {
        let dir = tempfile::tempdir().expect("scenario batch dir");
        let formal = dir.path().join("formal");
        fs::create_dir_all(&formal).expect("create formal");
        let binary = formal.join("oracle");
        write(
            &binary,
            "#!/bin/sh\necho start >> \"$0.starts\"\nwhile IFS= read -r req; do\n  case \"$req\" in\n    *'\"__bluffproof_probe__\"'*) printf '{\"error\":\"bad\"}\\n' ;;\n    *) printf '{\"y\":1}\\n' ;;\n  esac\ndone\n",
        );
        fs::set_permissions(&binary, fs::Permissions::from_mode(0o755)).expect("chmod");
        let features: Vec<FeatureSpec> = ["01-a", "02-b", "plain"]
            .into_iter()
            .map(|slug| {
                gherkin::parse_feature(
                    Some(slug),
                    "Feature: F\nScenario: S\nGiven x is 1\nThen y is 1\n",
                )
                .expect("parse feature")
            })
            .collect();
        let oracle = Ok(OracleTarget {
            name: "bluffproof-oracle".into(),
            module: "Main".into(),
            entry: PathBuf::from("formal/Main.lean"),
            binary: binary.clone(),
        });
        verify_bdd_scenarios(&formal, &oracle, &features).expect("batched scenarios pass");
        let starts = fs::read_to_string(binary.with_extension("starts")).expect("starts");
        assert_eq!(starts, "start\nstart\n");
    }
}
