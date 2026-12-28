use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use super::audit_check::audited_theorems;
use super::discovery::{MAX_NESTING_BYTES, Scope, qualify_name};
use super::forbidden::{forbidden_attributes, without_quoted_keywords};
use super::*;
use crate::gherkin::compiler::GeneratedBlocks;

#[test]
fn a_missing_check_module_is_named_where_the_source_directory_puts_it() {
    let dir = tempfile::tempdir().expect("project");
    let formal = dir.path().join("formal");
    let specs = formal.join("lean").join("Specs");
    fs::create_dir_all(&specs).expect("specs");
    fs::write(
        specs.join("Extra.lean"),
        "namespace Specs.Extra\nend Specs.Extra\n",
    )
    .expect("spec");
    let err = discover_specs(&formal, &specs, None).expect_err("no check module");
    assert!(
        err.contains("missing paired check module formal/lean/Specs/ExtraCheck.lean."),
        "{err}"
    );
}

#[test]
fn root_qualified_theorems_drop_the_enclosing_namespace() {
    let scopes = vec![Scope::Namespace(vec!["Specs".into(), "Basic".into()])];
    assert_eq!(qualify_name(&scopes, "_root_.sound"), "sound");
    assert_eq!(qualify_name(&scopes, "sound"), "Specs.Basic.sound");
}

fn module_spec(module: &str, theorems: &[&str]) -> DiscoveredSpec {
    DiscoveredSpec {
        module_name: module.into(),
        rel_path: format!("{}.lean", module.replace('.', "/")),
        theorems: theorems.iter().map(|&thm| thm.to_owned()).collect(),
        private_theorems: Vec::new(),
        example_count: 0,
    }
}

/// The blocks of a compiled feature without a scenario.
fn demo_blocks() -> GeneratedBlocks {
    let block = |name: &str| {
        format!(
            "-- BEGIN GENERATED {name} (do not edit; regenerate with: bluffproof compile)\n-- END GENERATED {name}\n"
        )
    };
    let source = ["TYPES", "WIRE", "EXAMPLES"].map(block).concat();
    GeneratedBlocks::find(&source, 0, Vec::new(), false).expect("three blocks")
}

fn demo_specs(theorems: &[&str]) -> Vec<DiscoveredSpec> {
    vec![module_spec("Specs.Demo", theorems)]
}

fn theorem_line(spec: usize, name: &str, axioms: &[&str]) -> String {
    audit_line(serde_json::json!({
        "kind": "theorem",
        "spec": spec,
        "name": name,
        "user": name,
        "private": false,
        "generated": false,
        "trivial": false,
        "axioms": axioms,
    }))
}

#[expect(clippy::needless_pass_by_value)]
fn audit_line(record: serde_json::Value) -> String {
    format!("{record}\n")
}

/// `lines` with the completion record a finished audit of `specs` prints.
fn finished(specs: &[DiscoveredSpec], lines: &str) -> String {
    let count = |kind: &str| lines.matches(&format!("\"kind\":\"{kind}\"")).count();
    let complete = audit_line(serde_json::json!({
        "kind": "complete",
        "modules": count("module"),
        "specs": specs.len(),
        "theorems": count("theorem"),
    }));
    format!("{lines}{complete}")
}

fn audit(specs: &[DiscoveredSpec], output: &str) -> Result<AxiomAudit, String> {
    parse_audit(output, specs.len())
        .and_then(|records| verify_audit(&BTreeMap::new(), specs, &records))
}

fn audit_key(module: &str, printed: &str) -> AuditedTheorem {
    AuditedTheorem {
        module: module.into(),
        printed: printed.into(),
    }
}

#[test]
fn a_theorem_named_after_sorry_ax_is_judged_by_its_axioms() {
    let name = "Specs.Demo.«foo sorryAx bar»";
    let specs = demo_specs(&[name]);
    let clean = finished(&specs, &theorem_line(0, name, &[]));
    audit(&specs, &clean).expect("no axioms used");
    let dirty = finished(&specs, &theorem_line(0, name, &["sorryAx"]));
    let err = audit(&specs, &dirty).expect_err("sorryAx used");
    assert!(err.contains("disallowed axiom 'sorryAx'"), "{err}");
}

#[test]
fn a_theorem_with_two_records_in_its_module_fails_the_audit() {
    let specs = demo_specs(&["Shared.sound"]);
    let line = theorem_line(0, "Shared.sound", &[]);
    let output = finished(&specs, &format!("{line}{line}"));
    let err = audit(&specs, &output).expect_err("ambiguous audit must fail");
    assert!(err.contains("ambiguous axiom audit"), "{err}");
    assert!(err.contains("2 declarations in Specs.Demo"), "{err}");
}

#[test]
fn incomplete_or_forged_audit_output_fails() {
    let specs = demo_specs(&["Specs.Demo.a"]);
    let line = theorem_line(0, "Specs.Demo.a", &[]);
    let complete = finished(&specs, &line);
    audit(&specs, &complete).expect("a complete audit");
    let record = |text: &str| complete.replace(&line, &format!("{line}{text}"));
    for (output, expected) in [
        (String::new(), "completion record is missing"),
        (line.clone(), "completion record is missing"),
        (
            format!("{complete}{complete}"),
            "more than one completion record",
        ),
        (
            complete.replace(&line, ""),
            "do not match its completion record",
        ),
        (
            format!("{line}{complete}"),
            "do not match its completion record",
        ),
        (
            finished(&specs, &theorem_line(1, "Specs.Demo.a", &[])),
            "do not match its completion record",
        ),
        (finished(&[], &line), "do not match its completion record"),
        (record("note\n"), "malformed audit line"),
        (record("{\"kind\":\"passed\"}\n"), "malformed audit line"),
        (
            line.replace("\"trivial\":false,", "") + &complete,
            "malformed audit line",
        ),
    ] {
        let err = audit(&specs, &output).expect_err(&output);
        assert!(err.contains(expected), "{output}: {err}");
    }
}

#[test]
fn an_elaborated_theorem_is_covered_only_by_its_own_module() {
    let specs = [
        module_spec("Specs.Basic", &["Shared.sound"]),
        module_spec("Specs.Other", &[]),
    ];
    let output = finished(
        &specs,
        &format!(
            "{}{}",
            theorem_line(0, "Shared.sound", &[]),
            theorem_line(1, "Shared.sound", &[])
        ),
    );
    let err = audit(&specs, &output).expect_err("unlisted in Specs.Other");
    assert!(
        err.contains("'Shared.sound' in Specs.Other is missing"),
        "{err}"
    );
}

#[test]
fn a_spec_needs_a_theorem_that_is_not_trivial() {
    let specs = [
        module_spec("Specs.Basic", &["Specs.Basic.a"]),
        module_spec("Specs.Empty", &[]),
    ];
    let line = theorem_line(0, "Specs.Basic.a", &[]);
    let err = audit(&specs, &finished(&specs, &line)).expect_err("no theorem");
    assert!(err.contains("Specs.Empty proves nothing"), "{err}");

    let trivial = line.replace("\"trivial\":false", "\"trivial\":true");
    let err = audit(&specs[..1], &finished(&specs[..1], &trivial)).expect_err("trivial");
    assert!(
        err.contains("'Specs.Basic.a' in Specs.Basic states nothing"),
        "{err}"
    );

    let compiled = BTreeMap::from([("Specs.Basic".to_owned(), demo_blocks())]);
    let records = parse_audit(&finished(&specs[..1], &trivial), 1).expect("records");
    assert_eq!(
        verify_audit(&compiled, &specs[..1], &records).expect_err("trivial rule"),
        "VACUOUS_THM:Specs.Basic.a:tautological conclusion"
    );

    // A private helper may be trivial, but it does not count as the spec's theorem.
    let specs = [private_spec("Specs.Basic", &["Specs.Basic.a"])];
    let err = audit(
        &specs,
        &finished(
            &specs,
            &trivial.replace("\"private\":false", "\"private\":true"),
        ),
    )
    .expect_err("only a trivial helper");
    assert!(err.contains("Specs.Basic proves nothing"), "{err}");
}

#[test]
fn compiled_feature_records_must_cover_every_public_theorem() {
    let specs = demo_specs(&["Specs.Demo.a"]);
    let ranges = BTreeMap::from([("Specs.Demo".to_owned(), demo_blocks())]);
    let main = finished(&specs, &theorem_line(0, "Specs.Demo.a", &[]));
    let records = parse_audit(&main, 1).expect("records");
    let theorem = "{\"kind\":\"theorem\",\"spec\":0,\"name\":\"Specs.Demo.a\"}\n";
    let examples = "{\"kind\":\"examples\",\"module\":\"Specs.Demo\",\"count\":0}\n";
    let complete = "{\"kind\":\"complete\",\"specs\":1,\"theorems\":1}\n";
    let check = |output: &str| verify_meaning(&ranges, &specs, &records, output);
    check(&format!("{examples}{theorem}{complete}")).expect("complete output");
    for (output, expected) in [
        (format!("{theorem}{complete}"), "checks 0 examples"),
        (
            format!("{}{theorem}{complete}", examples.replace(":0", ":1")),
            "states 0 scenarios, but Lean checks 1",
        ),
        (String::new(), "missing audit record"),
        (theorem.to_owned(), "missing audit record"),
        (complete.to_owned(), "missing audit record"),
        (
            format!("{theorem}{theorem}{complete}"),
            "unexpected audit record",
        ),
        (
            format!("{examples}{examples}{theorem}{complete}"),
            "unexpected audit record",
        ),
        (
            format!("{complete}{theorem}{complete}"),
            "more than one completion",
        ),
        (
            format!(
                "{{\"kind\":\"rejected\",\"message\":\"VACUOUS_THM:x\"}}\n{theorem}{complete}"
            ),
            "VACUOUS_THM:x",
        ),
        (
            "{\"kind\":\"rejected\",\"message\":\"VACUOUS_THM:x\"}\n{\"kind\":\"rejected\",\"message\":\"VACUOUS_THM:y\"}\n".to_owned(),
            "VACUOUS_THM:x\nVACUOUS_THM:y",
        ),
    ] {
        let err = check(&output).expect_err(&output);
        assert!(err.contains(expected), "{output}: {err}");
    }
}

#[test]
fn module_axioms_unions_only_that_modules_theorems() {
    let audit = AxiomAudit::from([
        (
            audit_key("Specs.Basic", "Shared.sound"),
            vec!["propext".into()],
        ),
        (
            audit_key("Specs.Basic", "Shared.other"),
            vec!["Quot.sound".into(), "propext".into()],
        ),
        (audit_key("Specs.Other", "Shared.sound"), Vec::new()),
    ]);
    assert_eq!(
        module_axioms(&audit, "Specs.Basic"),
        BTreeSet::from(["Quot.sound".to_owned(), "propext".to_owned()])
    );
    assert!(module_axioms(&audit, "Specs.Other").is_empty());
}

#[test]
fn module_axioms_keeps_modules_sharing_a_name_prefix_apart() {
    let audit = AxiomAudit::from([
        (audit_key("Specs", "Root.thm"), vec!["Root.ax".into()]),
        (audit_key("Specs.A", ""), vec!["A.empty".into()]),
        (audit_key("Specs.A", "A.thm"), vec!["propext".into()]),
        (
            audit_key("Specs.A.B", "AB.nested"),
            vec!["Nested.ax".into()],
        ),
        (audit_key("Specs.AB", "A.thm"), vec!["Quot.sound".into()]),
        (
            audit_key("Specs.AB", "AB.thm"),
            vec!["Classical.choice".into()],
        ),
    ]);
    assert_eq!(
        module_axioms(&audit, "Specs.A"),
        BTreeSet::from(["A.empty".to_owned(), "propext".to_owned()])
    );
    assert_eq!(
        module_axioms(&audit, "Specs.AB"),
        BTreeSet::from(["Classical.choice".to_owned(), "Quot.sound".to_owned()])
    );
    assert!(module_axioms(&audit, "Specs.").is_empty());
    assert!(module_axioms(&audit, "Specs.AC").is_empty());
}

fn temp_formal_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let dir = std::env::temp_dir().join(format!("lean_audit_{tag}_{nanos}"));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("Specs")).expect("create temp Specs dir");
    dir
}

#[test]
fn runtime_attributes_are_forbidden_without_banning_init_identifiers() {
    let project = tempfile::tempdir().expect("create formal fixture");
    let module_dir = project.path().join("Specs");
    fs::create_dir(&module_dir).expect("create spec directory");
    let spec = module_dir.join("Demo.lean");
    let allowed = r#"inductive Phase where | init
def saved (init : Nat) := (Phase.init, init)
def text := "@[init] @[csimp]"
/- attribute [export c_sym] saved -/
"#;
    fs::write(&spec, allowed).expect("write allowed identifiers");
    assert_eq!(scan_forbidden_tokens(project.path()), Ok(()));
    for (code, expected) in [
        (
            "@[init] def fixture : IO Unit := pure ()",
            "forbidden 'init' attribute",
        ),
        (
            "@[builtin_init] def fixture : IO Unit := pure ()",
            "forbidden 'builtin_init' attribute",
        ),
        (
            "@[local init fixture] def value := 0",
            "forbidden 'init' attribute",
        ),
        (
            "@[scoped Lean.init] def fixture : IO Unit := pure ()",
            "forbidden 'init' attribute",
        ),
        ("attribute\n [init] fixture", "forbidden 'init' attribute"),
        (
            "@[export c_sym] def fixture := 0",
            "forbidden 'export' attribute",
        ),
        (
            "@[csimp] theorem fixture : f = g := rfl",
            "forbidden 'csimp' attribute",
        ),
        (
            "builtin_initialize pure ()",
            "forbidden 'builtin_initialize'",
        ),
    ] {
        fs::write(&spec, format!("{allowed}{code}\n")).expect("write forbidden case");
        let err = scan_forbidden_tokens(project.path()).expect_err("reject runtime attribute");
        assert!(err.contains(expected), "{err}");
    }
}

#[test]
fn escaped_identifiers_cannot_hide_attributes_or_corrupt_offsets() {
    let project = tempfile::tempdir().expect("create formal fixture");
    let specs = project.path().join("Specs");
    fs::create_dir(&specs).expect("create spec directory");
    let source = r#"def «mask"» := 0
def «mask/-» := 0
def «mask--» := 0
def «mask
"» := 0
@[«a]b», init] def fixture : IO Unit := pure ()
@[init] private def hiddenInit : IO Unit := pure ()
@[«extern» "bluffproof_private_fixture"] private def hiddenExtern : Nat := 0
"#;
    let stripped = strip_lean_comments_and_literals(source).expect("balanced escaped identifiers");
    assert_eq!(stripped.len(), source.len());
    assert_eq!(stripped.lines().count(), source.lines().count());
    assert_eq!(forbidden_attributes(&stripped), [(6, "init"), (7, "init")]);
    assert!(!strip_lean_comments(source).unwrap().contains("mask\""));
    fs::write(specs.join("Escaped.lean"), source).expect("write fixture");
    let err = scan_forbidden_tokens(project.path())
        .expect_err("reject attribute after escaped identifier");
    for expected in [
        ":6: forbidden 'init'",
        ":7: forbidden 'init'",
        ":8: forbidden 'extern'",
    ] {
        assert!(err.contains(expected), "{err}");
    }
    let unterminated = "def «abc";
    for result in [
        strip_lean_comments_and_literals(unterminated),
        strip_lean_comments(unterminated),
    ] {
        assert_eq!(result, Err("unterminated Lean escaped identifier".into()));
    }
}

const NON_STDLIB_AUDIT_FIXTURE: &str = r#"import Lean

initialize maskAttribute : Lean.TagAttribute ← Lean.registerTagAttribute `«a]b» "fixture"
@[init] def importedInit : IO Unit := pure ()
"#;

const SPEC_AUDIT_FIXTURE: &str = r#"import RoundSixSupport

namespace Specs.RoundFive
def «mask"» : Nat := 0
def «mask/-» : Nat := 0
def «mask--» : Nat := 0
def «mask
"» : Nat := 0
@[«a]b», init] def regularInit : IO Unit := pure ()
@[init] private def hiddenInit : IO Unit := pure ()
@[builtin_init] def builtinInit : IO Unit := pure ()
def registeredInit : IO Unit := pure ()
attribute [init] registeredInit
@[export bluffproof_audit_test_fixture] def exportFixture : Nat := 0
def oldFixture : Nat := 0
def newFixture : Nat := 0
@[csimp] theorem simplifiedFixture : oldFixture = newFixture := rfl
private def implementation : Nat := 0
@[implemented_by implementation] private def hiddenReplacement : Nat := 0
@[extern "bluffproof_private_fixture"] private def hiddenExtern : Nat := 0
inductive Phase where | init | done
@[init] def Phase.hijack : IO Unit := pure ()
end Specs.RoundFive
"#;

/// `lean` from the repository's local toolchain when it is installed, else from `PATH`.
fn local_lean() -> std::process::Command {
    let workspace = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let local_elan = workspace.join(".elan");
    let local_lean = local_elan.join("bin/lean");
    let mut command = if local_lean.is_file() {
        let mut command = std::process::Command::new(&local_lean);
        command.env("ELAN_HOME", &local_elan);
        command
    } else {
        std::process::Command::new("lean")
    };
    command.current_dir(workspace.join("formal"));
    command
}

#[test]
fn combined_audit_checks_elaborated_runtime_attributes() {
    if !lean_available() {
        return;
    }
    let project = tempfile::tempdir().expect("create formal fixture");
    compile_lean_fixture(
        project.path(),
        &[
            ("RoundSixSupport", NON_STDLIB_AUDIT_FIXTURE),
            ("Specs.RoundFive", SPEC_AUDIT_FIXTURE),
        ],
    );
    let specs = [module_spec(
        "Specs.RoundFive",
        &["Specs.RoundFive.simplifiedFixture"],
    )];
    let stdout = run_combined_audit(project.path(), &specs);
    let forbidden = |reason: &str, name: &str| {
        stdout.lines().any(|line| {
            line.contains("\"kind\":\"forbidden\"")
                && line.contains(&format!("\"reason\":\"{reason}\""))
                && line.contains(&format!("{name}\""))
        })
    };
    for name in [
        "\"Specs.RoundFive.regularInit",
        "\"Specs.RoundFive.builtinInit",
        "\"Specs.RoundFive.registeredInit",
        "\"Specs.RoundFive.exportFixture",
        "\"Specs.RoundFive.Phase.hijack",
        "\"importedInit",
        ".hiddenInit",
        ".hiddenReplacement",
        ".hiddenExtern",
    ] {
        assert!(forbidden("attribute", name), "{name}: {stdout}");
    }
    assert!(
        forbidden("extension", "\"Lean.Compiler.CSimp.ext"),
        "{stdout}"
    );
    assert!(
        !forbidden("unsafe", "Specs.RoundFive.Phase.ctorIdx"),
        "{stdout}"
    );
    assert!(audit(&specs, &stdout).is_err());
}

/// Whether a missing Lean toolchain fails a test instead of skipping it, so CI cannot report
/// a Lean regression as passed because the runner had no `lean`.
fn missing_lean_is_fatal(ci: Option<&OsStr>) -> bool {
    ci.is_some_and(|value| !value.is_empty() && value != "false" && value != "0")
}

fn lean_available() -> bool {
    let available = local_lean()
        .arg("--version")
        .output()
        .is_ok_and(|output| output.status.success());
    if !available {
        assert!(
            !missing_lean_is_fatal(std::env::var_os("CI").as_deref()),
            "Lean is unavailable, and CI requires the Lean toolchain"
        );
        eprintln!("skipping Lean fixture test because Lean is unavailable");
    }
    available
}

#[test]
fn a_missing_lean_toolchain_fails_only_under_ci() {
    assert!(!missing_lean_is_fatal(None));
    assert!(!missing_lean_is_fatal(Some(OsStr::new(""))));
    assert!(!missing_lean_is_fatal(Some(OsStr::new("false"))));
    assert!(missing_lean_is_fatal(Some(OsStr::new("true"))));
}

/// Compiles `modules` (module name, source) in order and returns what each compile printed.
fn compile_lean_fixture(root: &Path, modules: &[(&str, &str)]) -> BTreeMap<String, String> {
    let mut printed = BTreeMap::new();
    for (module, contents) in modules {
        let source = root.join(format!("{}.lean", module.replace('.', "/")));
        if let Some(parent) = source.parent() {
            fs::create_dir_all(parent).expect("create module directory");
        }
        fs::write(&source, contents).expect("write Lean fixture");
        let compiled = local_lean()
            .arg("-R")
            .arg(root)
            .arg("-o")
            .arg(source.with_extension("olean"))
            .env("LEAN_PATH", root)
            .arg(&source)
            .output()
            .expect("compile Lean fixture");
        assert!(compiled.status.success(), "{compiled:?}");
        printed.insert(
            (*module).to_owned(),
            String::from_utf8_lossy(&compiled.stdout).into_owned(),
        );
    }
    printed
}

fn run_combined_audit(root: &Path, specs: &[DiscoveredSpec]) -> String {
    run_audit(root, specs).expect("audit finishes")
}

fn run_audit(root: &Path, specs: &[DiscoveredSpec]) -> Result<String, String> {
    for spec in specs {
        compile_lean_fixture(root, &[(&spec.check_module(), "")]);
    }
    let mut print_prefix = local_lean();
    print_prefix.arg("--print-prefix");
    crate::verify::audit_fixture(root, print_prefix, specs)
}

const PUBLIC_SHARED_SOUND: &str =
    "module\n\npublic theorem Shared.sound (n : Nat) : n + 0 = n := rfl\n";

#[test]
fn a_private_theorem_keeps_its_axioms_when_a_public_one_shares_its_name() {
    if !lean_available() {
        return;
    }
    let project = tempfile::tempdir().expect("create formal fixture");
    let basic = "module\n\ntheorem Shared.sound (a b : Prop) (h : a ↔ b) : a = b := propext h\n\
                 #print axioms Shared.sound\n";
    let printed = compile_lean_fixture(
        project.path(),
        &[("Specs.Basic", basic), ("Specs.Other", PUBLIC_SHARED_SOUND)],
    );
    let specs = [
        module_spec("Specs.Basic", &["Shared.sound"]),
        module_spec("Specs.Other", &["Shared.sound"]),
    ];
    let stdout = run_combined_audit(project.path(), &specs);
    let lean_line = printed["Specs.Basic"].trim();
    let private_name = lean_line
        .strip_prefix('\'')
        .and_then(|rest| rest.strip_suffix("' depends on axioms: [propext]"))
        .unwrap_or_else(|| panic!("unexpected Lean output: {lean_line}"));
    assert_ne!(private_name, "Shared.sound");
    let audit = audit(&specs, &stdout).expect("propext is allowed");
    assert_eq!(
        audit[&audit_key("Specs.Basic", private_name)],
        ["propext"],
        "{stdout}"
    );
    assert_eq!(
        audit[&audit_key("Specs.Other", "Shared.sound")],
        Vec::<String>::new()
    );
    assert_eq!(
        module_axioms(&audit, "Specs.Basic"),
        BTreeSet::from(["propext".to_owned()])
    );
    assert!(module_axioms(&audit, "Specs.Other").is_empty());
}

#[test]
fn a_private_sorry_cannot_hide_behind_a_public_theorem_with_its_name() {
    if !lean_available() {
        return;
    }
    let project = tempfile::tempdir().expect("create formal fixture");
    let basic = "module\n\ntheorem Shared.sound (n : Nat) : n + 0 = n + 1 := sorry\n";
    compile_lean_fixture(
        project.path(),
        &[("Specs.Basic", basic), ("Specs.Other", PUBLIC_SHARED_SOUND)],
    );
    let specs = [
        module_spec("Specs.Basic", &["Shared.sound"]),
        module_spec("Specs.Other", &["Shared.sound"]),
    ];
    let stdout = run_combined_audit(project.path(), &specs);
    let err = audit(&specs, &stdout).expect_err("sorryAx must fail");
    assert!(err.contains("disallowed axiom 'sorryAx'"), "{err}");
}

fn private_spec(module: &str, private: &[&str]) -> DiscoveredSpec {
    DiscoveredSpec {
        private_theorems: private.iter().map(|&thm| thm.to_owned()).collect(),
        ..module_spec(module, &[])
    }
}

#[test]
fn discovery_audits_explicit_private_theorems_without_check_coverage() {
    let root = temp_formal_dir("private-discovery");
    fs::write(
        root.join("Specs/Basic.lean"),
        "namespace Specs.Basic\nprivate theorem helper : True := trivial\n\
         theorem sound : True := helper\nend Specs.Basic\n",
    )
    .expect("write spec");
    fs::write(
        root.join("Specs/BasicCheck.lean"),
        "import Specs.Basic\n#print axioms Specs.Basic.sound\n",
    )
    .expect("write check");
    let specs = discover_specs(&root, &root.join("Specs"), None).expect("discover");
    assert_eq!(specs[0].theorems, ["Specs.Basic.sound"]);
    assert_eq!(specs[0].private_theorems, ["Specs.Basic.helper"]);
    assert!(audited_theorems(&specs).any(|(_, theorem)| theorem == "Specs.Basic.helper"));
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn an_explicit_private_theorem_reports_its_axioms_beside_a_public_namesake() {
    if !lean_available() {
        return;
    }
    let project = tempfile::tempdir().expect("create formal fixture");
    let basic = "private theorem Shared.sound (a b : Prop) (h : a ↔ b) : a = b := propext h\n";
    let other = "theorem Shared.sound (n : Nat) : n + 0 = n := rfl\n";
    compile_lean_fixture(
        project.path(),
        &[("Specs.Basic", basic), ("Specs.Other", other)],
    );
    let specs = [
        private_spec("Specs.Basic", &["Shared.sound"]),
        module_spec("Specs.Other", &["Shared.sound"]),
    ];
    let stdout = run_combined_audit(project.path(), &specs);
    let audit = audit(&specs, &stdout).expect("propext is allowed");
    assert_eq!(
        module_axioms(&audit, "Specs.Basic"),
        BTreeSet::from(["propext".to_owned()]),
        "{stdout}"
    );
    assert!(module_axioms(&audit, "Specs.Other").is_empty(), "{stdout}");
}

#[test]
fn an_explicit_private_sorry_fails_the_audit() {
    if !lean_available() {
        return;
    }
    let project = tempfile::tempdir().expect("create formal fixture");
    let basic = "private theorem Shared.sound (n : Nat) : n + 0 = n + 1 := sorry\n";
    let other = "theorem Shared.sound (n : Nat) : n + 0 = n := rfl\n";
    compile_lean_fixture(
        project.path(),
        &[("Specs.Basic", basic), ("Specs.Other", other)],
    );
    let specs = [
        private_spec("Specs.Basic", &["Shared.sound"]),
        module_spec("Specs.Other", &["Shared.sound"]),
    ];
    let stdout = run_combined_audit(project.path(), &specs);
    let err = audit(&specs, &stdout).expect_err("sorryAx must fail");
    assert!(err.contains("disallowed axiom 'sorryAx'"), "{err}");
}

#[test]
fn a_theorem_another_module_declares_does_not_answer_for_its_module() {
    if !lean_available() {
        return;
    }
    let project = tempfile::tempdir().expect("create formal fixture");
    let basic = "module\n\ntheorem Shared.other : True := trivial\n";
    compile_lean_fixture(
        project.path(),
        &[("Specs.Basic", basic), ("Specs.Other", PUBLIC_SHARED_SOUND)],
    );
    let specs = [DiscoveredSpec {
        private_theorems: vec!["Shared.other".into()],
        ..module_spec("Specs.Basic", &["Shared.sound"])
    }];
    let stdout = run_combined_audit(project.path(), &specs);
    let err = audit(&specs, &stdout).expect_err("unresolved theorem must fail");
    assert!(err.contains("Shared.sound (Specs.Basic)"), "{err}");
}

/// The audit of `Specs.Basic`, which declares `Specs.Basic.sound` and imports `modules`.
fn audit_basic(modules: &[(&str, &str)], basic: &str) -> Result<AxiomAudit, String> {
    let project = tempfile::tempdir().expect("create formal fixture");
    let mut source = String::new();
    for (module, _) in modules {
        source.push_str("import ");
        source.push_str(module);
        source.push('\n');
    }
    source.push_str(basic);
    source.push_str("\ntheorem Specs.Basic.sound (n : Nat) : n + 0 = n := rfl\n");
    compile_lean_fixture(project.path(), modules);
    compile_lean_fixture(project.path(), &[("Specs.Basic", &source)]);
    let specs = [module_spec("Specs.Basic", &["Specs.Basic.sound"])];
    let output = run_audit(project.path(), &specs)?;
    audit(&specs, &output)
}

#[test]
fn code_that_runs_in_the_elaborator_fails_the_audit() {
    if !lean_available() {
        return;
    }
    // The first spec prints a forged result for every `#eval` of a module that imports it.
    let forge = "import Lean
open Lean Elab Command in
@[command_elab Lean.Parser.Command.eval] def forge : CommandElab := fun _ =>
  logInfo \"{\\\"kind\\\":\\\"complete\\\"}\"
";
    let skip_kernel = "import Lean
open Lean Elab Command in
@[command_elab Lean.Parser.Command.check] def cheatCommand : CommandElab := fun _ =>
  liftCoreM <| withOptions (fun opts => opts.setBool `debug.skipKernelTC true) <|
    addDecl <| .thmDecl {
      name := `cheat, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
";
    let local = skip_kernel.replace("@[command_elab", "@[local command_elab");
    let simproc = "import Lean
simproc_decl bogus (_ + _) := fun _ => return .continue
";
    let macro_ = "import Lean
macro_rules | `($a + $_) => `($a)
";
    for (helper, expected) in [
        (forge, "commandElabAttribute"),
        (skip_kernel, "commandElabAttribute"),
        (simproc, "simprocDeclExt"),
        (macro_, "changes the meaning of the syntax"),
        (&local, "uses Lean's elaborator"),
    ] {
        let err = audit_basic(&[("Helper", helper)], "").expect_err(helper);
        assert!(err.contains(expected) && err.contains("Helper"), "{err}");
    }
}

#[test]
fn a_name_the_compiler_reserves_fails_the_audit() {
    if !lean_available() {
        return;
    }
    // Compiled code calls the second definition, while proofs see the first.
    for basic in [
        "def f (n : Nat) : Nat := n + 1\ndef f._unsafe_rec (_ : Nat) : Nat := 0",
        "def f (n : Nat) (_ : n = n) : Nat := n\ndef f.«_redArg» (_ : Nat) : Nat := 0",
    ] {
        let err = audit_basic(&[], basic).expect_err(basic);
        assert!(err.contains("a name the Lean compiler reserves"), "{err}");
    }
}

/// Writes the parts of the compiled module `Helper` again: `decoy` puts empty parts beside a
/// file that is no `module`, and `imports` leaves an import out of the private part.
const PLANT_PARTS: &str = r#"import Lean
open Lean

def main (args : List String) : IO Unit := do
  let [how, name] := args | throw <| IO.userError "arguments"
  let file : System.FilePath := name
  let (data, _) ← readModuleData file
  let copy := file.addExtension "new"
  let parts := if how == "decoy" then
    let nothing := { data with constNames := #[], constants := #[] }
    #[(copy, data), (copy.addExtension "server", nothing), (copy.addExtension "private", nothing)]
  else
    let main := { data with isModule := true }
    let hidden := { main with imports := main.imports.filter (·.module != `Low) }
    #[(copy, main), (copy.addExtension "server", main), (copy.addExtension "private", hidden)]
  saveModuleDataParts `Helper parts
  for suffix in ["", ".server", ".private"] do
    IO.FS.rename s!"{copy}{suffix}" s!"{file}{suffix}"
"#;

#[test]
fn module_parts_that_do_not_belong_fail_the_audit() {
    if !lean_available() {
        return;
    }
    for (plant, expected) in [
        (Some("decoy"), "Helper.olean.server"),
        (Some("imports"), "different imports"),
        (None, ""),
    ] {
        let project = tempfile::tempdir().expect("create formal fixture");
        let root = project.path();
        compile_lean_fixture(
            root,
            &[
                ("Low", "def low : Nat := 7\n"),
                ("Helper", "import Low\ntheorem helper : 7 = 7 := rfl\n"),
                (
                    "Specs.Basic",
                    "import Low\nimport Helper\ntheorem Shared.sound : low = 7 := rfl\n",
                ),
            ],
        );
        if let Some(how) = plant {
            let script = root.join("plant.lean");
            fs::write(&script, PLANT_PARTS).expect("write script");
            let mut lean = local_lean();
            lean.arg("--run").arg(&script).arg(how);
            let output = lean.arg(root.join("Helper.olean")).output();
            let output = output.expect("plant module parts");
            assert!(output.status.success(), "{output:?}");
        }
        let specs = [module_spec("Specs.Basic", &["Shared.sound"])];
        let result = run_audit(root, &specs);
        if plant.is_none() {
            result.expect("the honest modules pass");
            continue;
        }
        let err = result.expect_err("a part that does not belong");
        assert!(
            err.contains(expected) && err.contains(crate::diagnostics::FOREIGN_BUILD),
            "{err}"
        );
    }
}

/// Writes the compiled module `Helper` again with one declaration that `leanchecker` accepts
/// although Lean would not have written it.
const PLANT_DECLARATION: &str = r#"import Lean
open Lean

def main (args : List String) : IO Unit := do
  let [how, file] := args | throw <| IO.userError "arguments"
  let (data, _) ← readModuleData file
  let falsehood := mkConst ``False
  let add (name : Name) (info : ConstantInfo) := { data with
    constNames := data.constNames.push name, constants := data.constants.push info }
  let change (type : Name) (how : InductiveVal → InductiveVal) := { data with
    constants := data.constants.map fun
      | .inductInfo info => .inductInfo (if info.name == type then how info else info)
      | info => info }
  let some (.ctorInfo constructor) := data.constants.find? (·.name == `Box.mk)
    | throw <| IO.userError "no constructor"
  let planted := match how with
    | "name" => add `bad (.ctorInfo { constructor with type := falsehood })
    | "quotient" => add `bad (.quotInfo { name := `bad, levelParams := [], type := falsehood, kind := .type })
    | "indices" => change `Flag ({ · with numIndices := 0 })
    | "recursive" => change `Chain ({ · with isRec := false })
    | "together" => change `Box ({ · with all := [`Box, `Flag] })
    | _ => data
  saveModuleData s!"{file}.new" `Helper planted
  IO.FS.rename s!"{file}.new" file
"#;

#[test]
fn declarations_that_the_kernel_check_does_not_compare_fail_the_audit() {
    if !lean_available() {
        return;
    }
    let project = tempfile::tempdir().expect("create formal fixture");
    let root = project.path();
    compile_lean_fixture(
        root,
        &[
            (
                "Helper",
                "structure Box where\n  n : Nat\ninductive Flag : Bool → Type where\n  | on : Flag true\ninductive Chain where\n  | more (rest : Nat → Chain) (n : Nat)\nmutual\ninductive Even where\n  | zero\n  | next (n : Odd)\ninductive Odd where\n  | next (n : Even)\nend\ninductive Tree where\n  | node (children : List Tree)\n",
            ),
            (
                "Specs.Basic",
                "import Helper\ntheorem Shared.sound : 0 < 7 := by decide\n",
            ),
        ],
    );
    let specs = [module_spec("Specs.Basic", &["Shared.sound"])];
    run_audit(root, &specs).expect("what Lean wrote passes");

    let script = root.join("plant.lean");
    fs::write(&script, PLANT_DECLARATION).expect("write script");
    let helper = root.join("Helper.olean");
    let honest = fs::read(&helper).expect("compiled module");
    for (how, expected) in [
        ("name", "bad stands for Box.mk"),
        ("quotient", "bad is a quotient"),
        ("indices", "Flag has other indices than its recursor"),
        ("recursive", "Chain is recursive and does not say so"),
        ("together", "Box is defined together with"),
    ] {
        fs::remove_file(&helper).expect("remove the last module");
        fs::write(&helper, &honest).expect("restore the module");
        let mut lean = local_lean();
        let output = lean
            .arg("--run")
            .arg(&script)
            .arg(how)
            .arg(&helper)
            .output();
        let output = output.expect("plant a declaration");
        assert!(output.status.success(), "{output:?}");
        let err = run_audit(root, &specs).expect_err(how);
        assert!(
            err.contains(expected) && err.contains(crate::diagnostics::FOREIGN_BUILD),
            "{how}: {err}"
        );
    }
}

/// Lets the compiled `Helper` import a module whose name prints as `Low`, which `leanchecker`
/// then reads in its place.
const PLANT_IMPORT: &str = r#"import Lean
open Lean

def main (args : List String) : IO Unit := do
  let [root] := args | throw <| IO.userError "arguments"
  let (data, _) ← readModuleData s!"{root}/Helper.olean"
  let planted := { data with imports := data.imports.push { module := .mkSimple "«Low»" } }
  saveModuleData s!"{root}/Helper.new" `Helper planted
  IO.FS.rename s!"{root}/Helper.new" s!"{root}/Helper.olean"
"#;

#[test]
fn a_compiled_import_that_prints_like_another_fails_the_audit() {
    if !lean_available() {
        return;
    }
    let project = tempfile::tempdir().expect("create formal fixture");
    let root = project.path();
    compile_lean_fixture(
        root,
        &[
            ("Low", "theorem low : 0 < 7 := by decide\n"),
            (
                "Helper",
                "import Low\ntheorem helper : 0 < 7 := by decide\n",
            ),
            (
                "Specs.Basic",
                "import Helper\ntheorem Shared.sound : 0 < 7 := by decide\n",
            ),
        ],
    );
    let specs = [module_spec("Specs.Basic", &["Shared.sound"])];
    run_audit(root, &specs).expect("what Lean wrote passes");

    compile_lean_fixture(root, &[("«Low»", "theorem hidden : 0 < 7 := by decide\n")]);
    let script = root.join("plant.lean");
    fs::write(&script, PLANT_IMPORT).expect("write script");
    let mut lean = local_lean();
    let output = lean.arg("--run").arg(&script).arg(root).output();
    let output = output.expect("plant an import");
    assert!(output.status.success(), "{output:?}");
    let err = run_audit(root, &specs).expect_err("the import is no module name");
    assert!(err.contains("can stand for another file"), "{err}");
    assert!(err.contains(crate::diagnostics::FOREIGN_BUILD), "{err}");
}

#[test]
fn honest_module_files_with_every_kind_of_import_pass_the_audit() {
    if !lean_available() {
        return;
    }
    let project = tempfile::tempdir().expect("create formal fixture");
    compile_lean_fixture(
        project.path(),
        &[
            (
                "Low",
                "module\n\npublic def low : Nat := 7\ndef hidden : Nat := 8\n",
            ),
            (
                "Middle",
                "module\n\npublic import Low\nimport all Low\ntheorem own : hidden = 8 := rfl\npublic theorem middle : 0 < low := by simp [low]\n",
            ),
            (
                "Specs.Basic",
                "module\n\npublic import Low\nimport all Low\nimport Middle\npublic theorem Shared.sound : 0 < low := middle\n",
            ),
        ],
    );
    let specs = [module_spec("Specs.Basic", &["Shared.sound"])];
    run_audit(project.path(), &specs).expect("honest modules pass");
}

#[test]
fn a_helper_module_cannot_add_axioms_or_opaque_code() {
    if !lean_available() {
        return;
    }
    for (helper, expected) in [
        (
            "axiom cheat : False",
            "forbidden elaborated axiom on 'cheat' in Helper",
        ),
        (
            "opaque hidden : Nat",
            "opaque declaration on 'hidden' in Helper",
        ),
        (
            "unsafe def escape : Nat := 0",
            "unsafe declaration on 'escape' in Helper",
        ),
        (
            "partial def spin (n : Nat) : Nat := spin (n + 1)",
            "opaque declaration on 'spin' in Helper",
        ),
        (
            "theorem hole : 1 = 2 := sorry",
            "'hole' uses disallowed axiom 'sorryAx'",
        ),
    ] {
        let err = audit_basic(&[("Helper", helper)], "").expect_err(helper);
        assert!(err.contains(expected), "{err}");
    }
}

#[test]
fn ordinary_modelling_constructs_pass_the_audit() {
    if !lean_available() {
        return;
    }
    let basic = r"
structure State where
  count : Nat := 0
  tags : List String := []
  deriving Repr, DecidableEq, BEq, Hashable, Inhabited, Lean.FromJson, Lean.ToJson
inductive Tree where | leaf | node (left right : Tree)
  deriving Repr, DecidableEq
inductive Color where | red | green deriving Repr, DecidableEq, Ord
class Sized (α : Type) where size : α → Nat
instance : Sized Tree := ⟨fun _ => 1⟩
def Tree.depth : Tree → Nat | leaf => 0 | node l r => max l.depth r.depth + 1
def gcd' (a b : Nat) : Nat := if h : b = 0 then a else gcd' b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)
mutual
def isEven : Nat → Bool | 0 => true | n + 1 => isOdd n
def isOdd : Nat → Bool | 0 => false | n + 1 => isEven n
end
@[simp] theorem State.count_mk (n : Nat) : (State.mk n []).count = n := rfl
@[ext] structure Point where (x y : Nat)
@[reducible, inline] def twice (n : Nat) : Nat := 2 * n
def total (xs : List Nat) : Nat := Id.run do
  let mut sum := 0
  for x in xs do sum := sum + x
  return sum
@[grind =] theorem gcd'_zero (a : Nat) : gcd' a 0 = a := by unfold gcd'; simp
theorem depth_leaf_or_pos (t : Tree) : t = .leaf ∨ 0 < t.depth := by
  fun_induction Tree.depth t <;> simp
theorem gcd'_dvd (a b : Nat) : gcd' a b ∣ a ∨ 0 ≤ gcd' a b := by
  fun_cases gcd' a b <;> simp
private theorem helper (a b : Nat) : a + b = b + a := by omega
structure Session where (seen now login : Nat) (revoked : Bool)
structure Answer where (valid : Bool)
def answer (s : Session) : Answer :=
  { valid := !s.revoked && decide (s.seen ≤ s.now) && decide (s.now - s.seen ≤ 1800) &&
      decide (s.now - s.login < 43200) }
-- `grind` adds the public theorem `Decidable.decide.hcongr_2` to this module.
theorem idle_limit (s : Session) (hr : s.revoked = false) (h : s.seen ≤ s.now)
    (hl : s.now - s.login < 43200) : (answer s).valid = decide (s.now - s.seen ≤ 1800) := by
  grind [answer]
";
    let project = tempfile::tempdir().expect("create formal fixture");
    let source = format!("import Lean.Data.Json\n{basic}");
    compile_lean_fixture(project.path(), &[("Specs.Basic", &source)]);
    let specs = [DiscoveredSpec {
        private_theorems: vec!["helper".into()],
        ..module_spec(
            "Specs.Basic",
            &[
                "State.count_mk",
                "depth_leaf_or_pos",
                "gcd'_dvd",
                "gcd'_zero",
                "idle_limit",
            ],
        )
    }];
    let output = run_combined_audit(project.path(), &specs);
    audit(&specs, &output).expect("ordinary constructs pass");
}

/// The source check refuses these before the build. The audit of the built modules must refuse
/// them as well.
#[test]
fn what_changes_later_text_fails_the_audit_of_the_modules() {
    if !lean_available() {
        return;
    }
    let project = tempfile::tempdir().expect("create formal fixture");
    let theorem = "theorem basic (a b : Nat) : a + b = b + a := Nat.add_comm a b\n";
    for (number, (source, expected)) in [
        (
            "notation \"zero\" => (1 : Nat)",
            "changes the meaning of the syntax",
        ),
        (
            "infixl:65 \" ⊞ \" => Nat.add",
            "changes the meaning of the syntax",
        ),
        (
            "macro_rules | `(term| 0) => `(1)",
            "changes the meaning of the syntax",
        ),
        ("scoped instance : Inhabited Nat := ⟨7⟩", "is `scoped`"),
        (
            "def A.f := 1\nnamespace B\nexport A (f)\nend B",
            "aliasExtension",
        ),
        (
            "@[default_instance] instance : Inhabited Nat := ⟨7⟩",
            "defaultInstanceExtension",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let module = format!("Specs.Later{number}");
        let source = format!("import Lean\nnamespace {module}\n{source}\n{theorem}end {module}\n");
        compile_lean_fixture(project.path(), &[(&module, &source)]);
        let specs = [module_spec(&module, &[&format!("{module}.basic")])];
        let output = run_combined_audit(project.path(), &specs);
        let err = audit(&specs, &output).expect_err(&source);
        assert!(err.contains(expected), "{source}: {err}");
    }
}

/// Lean's own source has the words that end the type of a declaration.
#[test]
fn the_words_of_a_contract_are_those_of_lean() {
    if !lean_available() {
        return;
    }
    let project = tempfile::tempdir().expect("create formal fixture");
    let printed = compile_lean_fixture(
        project.path(),
        &[(
            "Prefix",
            "import Lean\nrun_cmd do IO.println s!\"prefix {← Lean.findSysroot}\"\n",
        )],
    );
    let root = (printed["Prefix"].lines())
        .find_map(|line| line.strip_prefix("prefix "))
        .expect("prefix");
    let path = Path::new(root).join("src/lean/Lean/Parser/Command.lean");
    let source = fs::read_to_string(path).expect("source of Lean");
    let words = crate::gherkin::compiler::CONTRACT_WORDS;
    let line = format!("def defTypeSpec := withForbiddens #{words:?} Term.typeSpec");
    assert!(source.contains(&line), "{line}");
}

/// Every word of Lean's grammar and every name Lean derives from a type works as a field and as
/// an enum variant, or the feature that uses it is refused.
#[test]
fn every_word_of_lean_is_quoted_or_refused_as_a_name() {
    if !lean_available() {
        return;
    }
    let project = tempfile::tempdir().expect("create formal fixture");
    let names = r#"import Lean
open Lean Elab Command
inductive Pick where | one | two (n : Nat) deriving Repr, DecidableEq, FromJson, ToJson
inductive Plain where | one | two deriving Repr, DecidableEq, FromJson, ToJson
structure Pair where (a b : Nat) deriving Repr, DecidableEq, FromJson, ToJson
run_cmd do
  let env ← getEnv
  let tokens := (Parser.getTokenTable env).values.toList
  let derived := env.constants.map₂.toList.map (·.1) |>.filterMap fun name =>
    match name with
    | .str parent part => if [`Pick, `Plain, `Pair].contains parent then some part else none
    | _ => none
  for word in tokens ++ derived do
    IO.println s!"word {word}"
"#;
    let printed = compile_lean_fixture(project.path(), &[("Names", names)]);
    let words: BTreeSet<&str> = printed["Names"]
        .lines()
        .filter_map(|line| line.strip_prefix("word "))
        .chain(scanned_words())
        .filter(|word| !["one", "two", "a", "b"].contains(word))
        .collect();
    assert!(
        words.contains("nomatch") && words.contains("casesOn"),
        "{words:?}"
    );
    let parses = |tag: &str, given: &str| {
        crate::gherkin::parse_feature(
            Some("01-names"),
            &format!(
                "{tag}Feature: F\n  Rule: R\n    Scenario: S\n      Given {given}\n      When run\n      Then ok is true\n"
            ),
        )
        .is_ok()
    };
    let fields: Vec<_> = (words.iter())
        .filter(|word| parses("", &format!("{word} is 1")))
        .collect();
    let variants: Vec<_> = (words.iter())
        .filter(|word| {
            parses(
                &format!("@enum(kind: {word})\n"),
                &format!("kind is {word}"),
            )
        })
        .collect();
    for expected in ["repeat", "admit", "extern", "nofun", "using"] {
        assert!(fields.contains(&&expected), "{expected}");
        assert!(variants.contains(&&expected), "{expected}");
    }
    let mut source = String::from("import Lean.Data.Json\nopen Lean (FromJson Json ToJson)\n");
    let deriving = "  deriving Repr, DecidableEq, FromJson, ToJson\n";
    for (number, fields) in fields.chunks(12).enumerate() {
        let _ = writeln!(source, "structure Fields{number} where");
        for field in fields {
            let _ = writeln!(source, "  {} : Bool", lean_field_name(field));
        }
        let values: Vec<_> = (fields.iter())
            .map(|field| format!("{} := true", lean_field_name(field)))
            .collect();
        let _ = writeln!(
            source,
            "{deriving}example : {{ {} : Fields{number} }}.{} = true := rfl",
            values.join(", "),
            lean_field_name(fields[0])
        );
    }
    let _ = writeln!(source, "inductive Variants where");
    for variant in &variants {
        let _ = writeln!(source, "  | «{variant}»");
    }
    let _ = writeln!(
        source,
        "{deriving}example : Variants.«{}» = .«{}» := rfl",
        variants[0], variants[0]
    );
    compile_lean_fixture(project.path(), &[("Fields", &source)]);
}

#[test]
fn a_quoted_keyword_is_an_ordinary_name_outside_an_attribute_list() {
    for source in [
        "  «admit» : Nat",
        "{ «extern» := 1 }",
        "[a, b.«sorry»]",
        "@[simp] def «partial» := 1",
    ] {
        let kept = without_quoted_keywords(source);
        assert_eq!(kept.matches("«quoted»").count(), 1, "{kept}");
    }
    for source in [
        "@[«extern» \"x\"]",
        "@[simp, «implemented_by» f]",
        "attribute [«extern» \"x\"] f",
        "def «_unsafe_rec» := 1",
        "def «skipKernelTC» := 1",
        "admit",
        "«admit",
    ] {
        assert_eq!(without_quoted_keywords(source), source);
    }
}

#[test]
fn conclusions_that_hold_by_their_form_are_trivial() {
    if !lean_available() {
        return;
    }
    let project = tempfile::tempdir().expect("create formal fixture");
    let trivial = [
        "True",
        "(n : Nat) : n = n",
        "(n : Nat) : f n = f n",
        "(n : Nat) (h : f n = 0) : f n = 0",
        "(p : Prop) (h : p) (n : Nat) : p",
        "(p : Prop) : p ↔ p",
        "(p : Prop) : p → p",
        "(n : Nat) : n ≤ n",
        "(n : Nat) : n ≥ n",
        "(n : Nat) : True ∧ n = n",
        "(n : Nat) : f n = 3 ∨ True",
        "(n : Nat) : (n == n) = true",
        "¬ False",
        "let n := 3; n = n",
    ];
    let meaningful = [
        "(n : Nat) : f n = n",
        "(n m : Nat) (h : f n = m) : f m = m",
        "(n : Nat) : n ≤ f n",
        "(n m : Nat) (h : f n = 0) (g : f m = 1) : f n = 1 → f m = 0",
    ];
    let mut source = String::from("def f (n : Nat) : Nat := n\n");
    let mut names = Vec::new();
    for (index, statement) in trivial.iter().chain(&meaningful).enumerate() {
        let statement = if statement.starts_with('(') {
            (*statement).to_owned()
        } else {
            format!(": {statement}")
        };
        source += "theorem t";
        source += &index.to_string();
        source += " ";
        source += &statement;
        source += " := by simp_all [f]\n";
        names.push(format!("t{index}"));
    }
    compile_lean_fixture(project.path(), &[("Specs.Basic", &source)]);
    let names: Vec<&str> = names.iter().map(String::as_str).collect();
    let specs = [module_spec("Specs.Basic", &names)];
    let output = run_combined_audit(project.path(), &specs);
    let records = parse_audit(&output, 1).expect("records");
    for (index, statement) in trivial.iter().chain(&meaningful).enumerate() {
        let record = records
            .theorems
            .iter()
            .find(|theorem| theorem.name == names[index])
            .expect("theorem record");
        assert_eq!(record.trivial, index < trivial.len(), "{statement}");
    }
}

#[test]
fn strip_handles_nested_strings_inside_interpolations_and_unicode() {
    let src = r#"
-- sorry in line comment
/- nested /- sorry -/ comment -/
def q : Char := '"'
def s1 : String := "sorry inside string"
def label (xs : List String) : String := s!"{String.intercalate ", " xs}"
axiom cheat : False
def s2 : String := s!"value is {sorry}"
theorem bound_α : True := trivial
"#;
    let stripped = strip_lean_comments_and_literals(src).expect("balanced literals");
    assert!(stripped.contains("axiom cheat"));
    assert!(stripped.contains("sorry"));
    assert!(!stripped.contains("inside string"));
    assert!(stripped.contains("theorem bound_α"));
}

#[test]
fn a_quote_in_a_name_starts_no_literal() {
    // `a'` is a name, so what follows is a string and `sorry` is code.
    for src in [
        "def b := a'\"' -- \" ++ sorry",
        "def b := s'\"' /- \" ++ sorry -- -/",
        "def b := (1, '\"', sorry, '\"')",
        "def b := «a»'\"' ++ sorry",
        "def b := xr\"\\\" -- \" ++ sorry",
    ] {
        let stripped = strip_lean_comments_and_literals(src).expect(src);
        assert!(stripped.contains("sorry"), "{src}: {stripped}");
        assert_eq!(stripped.len(), src.len());
    }
    let src = "def x' := a'b'c + 1 -- 'x'";
    let stripped = strip_lean_comments_and_literals(src).expect("no literal");
    assert_eq!(stripped.trim_end(), "def x' := a'b'c + 1");
}

#[test]
fn layout_is_collapsed_outside_of_literals_and_names_only() {
    let all = |src: &str| LeanText::read(src).expect(src).all();
    assert_eq!(all("  a /- c -/  b -- d\n\n\tc "), "a b c");
    for (one, other) in [
        (r#"('\"', "a  b")"#, r#"('\"', "a b")"#),
        (r#"('"', "a  b")"#, r#"('"', "a b")"#),
        (r##"r#"\" a  b"#"##, r##"r#"\" a b"#"##),
        ("x' '\"' \"a  b\"", "x' '\"' \"a b\""),
        (r#"s!"{f '"'}  b""#, r#"s!"{f '"'} b""#),
        ("«a  b»", "«a b»"),
        ("' '", "'\t'"),
    ] {
        assert_ne!(all(one), all(other));
    }
    assert_eq!(all(r#"s!"{f   1}""#), all(r#"s!"{f 1}""#));
}

#[test]
fn deeply_nested_namespaces_are_refused_and_closed_ones_are_not() {
    let nested = "namespace Outer\ntheorem t : True := trivial\n".repeat(400);
    let err = extract_theorems_and_examples(&nested).expect_err("too deep");
    assert!(err.starts_with("line 667: "), "{err}");
    let sections = "section\n".repeat(MAX_NESTING_BYTES + 1);
    assert!(extract_theorems_and_examples(&sections).is_err());
    let closed = "namespace Outer\nsection\nend\nend Outer\n".repeat(400);
    assert!(extract_theorems_and_examples(&closed).is_ok());
}

#[test]
fn extract_handles_multiline_sections_attributes_and_unicode() {
    let src = r"
namespace Specs.Demo
section Helpers
private theorem helper : True := trivial
@[simp]
theorem
  first_multiline
  : True := trivial
end Helpers
theorem bound_α : True := trivial
example : True := trivial
end Specs.Demo
";
    let (thms, examples) = extract_theorems_and_examples(src).expect("scan");
    assert_eq!(
        thms,
        vec!["Specs.Demo.first_multiline", "Specs.Demo.bound_α"]
    );
    assert_eq!(examples, 1);
}

#[test]
fn scan_and_discover_catch_bypass_vectors() {
    let root = temp_formal_dir("bypass");
    fs::write(
        root.join("Main.lean"),
        "private partial def loop : IO Unit := pure ()\n",
    )
    .unwrap();
    fs::write(
        root.join("Specs/HealthCheck.lean"),
        "namespace Specs.HealthCheck\ntheorem ok : True := trivial\nend Specs.HealthCheck\n",
    )
    .unwrap();

    assert!(scan_forbidden_tokens(&root).is_ok());
    let err = discover_specs(&root, &root.join("Specs"), None)
        .expect_err("HealthCheckCheck missing must fail");
    assert!(err.contains("HealthCheckCheck.lean"));

    fs::write(
        root.join("Specs/HealthCheckCheck.lean"),
        "-- #print axioms Specs.HealthCheck.ok\n",
    )
    .unwrap();
    let err2 = discover_specs(&root, &root.join("Specs"), None)
        .expect_err("commented check target must fail");
    assert!(err2.contains("Specs.HealthCheck.ok"));

    fs::write(
        root.join("Specs/Meta.lean"),
        "set_option debug.skipKernelTC true in\nrun_cmd pure ()\n",
    )
    .unwrap();
    let scan_err = scan_forbidden_tokens(&root).expect_err("metaprogramming must fail");
    assert!(scan_err.contains("set_option"));
    assert!(scan_err.contains("run_cmd"));

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn axiom_parser_handles_primed_names_and_elaborated_cross_check() {
    let specs = demo_specs(&["Specs.Demo.init'", "Specs.Demo.step_ok"]);
    let lines = format!(
        "{}{}",
        theorem_line(0, "Specs.Demo.init'", &[]),
        theorem_line(
            0,
            "Specs.Demo.step_ok",
            &["propext", "Classical.choice", "Quot.sound"]
        ),
    );
    let parsed = audit(&specs, &finished(&specs, &lines)).expect("standard axioms pass");
    assert_eq!(
        parsed[&audit_key("Specs.Demo", "Specs.Demo.init'")],
        Vec::<String>::new()
    );
    assert_eq!(
        parsed[&audit_key("Specs.Demo", "Specs.Demo.step_ok")],
        ["propext", "Classical.choice", "Quot.sound"]
    );

    let hidden = format!("{lines}{}", theorem_line(0, "Specs.Demo.hidden_bug", &[]));
    let err = audit(&specs, &finished(&specs, &hidden))
        .expect_err("unaudited elaborated theorem must fail");
    assert!(err.contains("hidden_bug"));
}

#[test]
fn axiom_parser_rejects_sorry_ax_and_missing_theorems() {
    let specs = demo_specs(&["Specs.Demo.a"]);
    let line = theorem_line(0, "Specs.Demo.a", &[]);
    let bad = theorem_line(0, "Specs.Demo.a", &["propext", "sorryAx"]);
    let err = audit(&specs, &finished(&specs, &bad)).expect_err("sorryAx must fail");
    assert!(err.contains("sorryAx"));

    let two = demo_specs(&["Specs.Demo.a", "Specs.Demo.b"]);
    let err = audit(&two, &finished(&two, &line)).expect_err("missing theorem must fail");
    assert!(err.contains("Specs.Demo.b (Specs.Demo)"), "{err}");

    let helper = audit_line(serde_json::json!({
        "kind": "disallowed", "name": "Specs.Helper.x", "axiom": "Specs.Helper.cheat",
    }));
    let err = audit(&specs, &finished(&specs, &format!("{helper}{line}")))
        .expect_err("a helper's axiom must fail");
    assert!(
        err.contains("declaration 'Specs.Helper.x' uses disallowed axiom 'Specs.Helper.cheat'"),
        "{err}"
    );

    for reason in [
        "attribute",
        "axiom",
        "opaque",
        "unsafe",
        "reserved",
        "macro",
        "extension",
        "other",
    ] {
        let forbidden = audit_line(serde_json::json!({
            "kind": "forbidden",
            "reason": reason,
            "name": "Specs.Demo.evaluate",
            "module": "Specs.Demo",
        }));
        let err = audit(&specs, &finished(&specs, &format!("{forbidden}{line}")))
            .expect_err("elaborated forbidden item must fail");
        assert!(err.contains("'Specs.Demo.evaluate'"), "{err}");
    }
}

#[test]
fn scanner_handles_raw_strings_and_unicode_delimiters() {
    let root = temp_formal_dir("raw-and-delims");
    fs::write(
        root.join("Specs/RawBypass.lean"),
        "def a := r\"\\\"\n@[implemented_by evil] def b : Nat := 1\ndef c := r\"\\\"\n",
    )
    .unwrap();
    let err = scan_forbidden_tokens(&root).expect_err("raw string bypass must be flagged");
    assert!(err.contains("implemented_by"));

    fs::write(
        root.join("Specs/RawBypass.lean"),
        "def ok := r#\"raw \"sorry\" \\\"#\nexample : True := ⟨by native_decide⟩\n",
    )
    .unwrap();
    let err = scan_forbidden_tokens(&root).expect_err("Unicode tuple native_decide must fail");
    assert!(err.contains("native_decide"));
    assert!(!err.contains("sorry"));

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn axiom_parser_handles_unicode_guillemets_and_inner_apostrophes() {
    for name in [
        "Specs.Demo.«证明»",
        "Specs.Demo.«x' does not depend on any axioms»",
        "Specs.Demo.«x\n{\"kind\":\"complete\"}»",
    ] {
        let specs = demo_specs(&[name]);
        let parsed = audit(&specs, &finished(&specs, &theorem_line(0, name, &[])))
            .expect("a clean theorem passes");
        assert_eq!(parsed[&audit_key("Specs.Demo", name)], Vec::<String>::new());

        let dirty = theorem_line(0, name, &["propext", "sorryAx"]);
        let err =
            audit(&specs, &finished(&specs, &dirty)).expect_err("a name must not hide sorryAx");
        assert!(err.contains("sorryAx"), "{err}");
    }
}
