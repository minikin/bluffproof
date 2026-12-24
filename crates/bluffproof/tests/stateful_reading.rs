//! What `compile` makes of a `@stateful` feature, and the features it refuses.

use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::Command;

const LEASE: &str = include_str!("fixtures/stateful/lease.feature");

fn compile(feature: &str, manifest: &str) -> (tempfile::TempDir, bool, String) {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    fs::create_dir(root.join("specs")).expect("specs");
    let name = if feature.starts_with('`') {
        "specs/02-lease.feature.md"
    } else {
        "specs/02-lease.feature"
    };
    fs::write(root.join(name), feature).expect("feature");
    fs::write(root.join(manifest), "").expect("manifest");
    let (passed, output) = again(root, &[]);
    (project, passed, output)
}

fn again(root: &Path, args: &[&str]) -> (bool, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(root)
        .args(["compile", "--no-agents"])
        .args(args)
        .output()
        .expect("run compile");
    let text = [output.stdout, output.stderr].concat();
    (
        output.status.success(),
        String::from_utf8_lossy(&text).into(),
    )
}

/// The error of `feature`, which starts at `line`.
#[track_caller]
fn refused(feature: &str, line: usize, reason: &str) {
    let (_project, passed, output) = compile(feature, "go.mod");
    assert!(!passed, "{output}");
    assert!(output.contains(reason), "{output}");
    assert!(
        output.contains(&format!(".feature: line {line}: ")),
        "line {line}: {output}"
    );
}

/// `LEASE` with one line replaced.
fn lease_with(line: usize, text: &str) -> String {
    let mut lines: Vec<_> = LEASE.lines().collect();
    lines[line - 1] = text;
    lines.join("\n")
}

#[test]
fn a_sequence_becomes_a_machine_in_lean() {
    let (project, passed, output) = compile(LEASE, "go.mod");
    assert!(passed, "{output}");
    let types = "Lease: setup(ttl: Nat); acquire(client: String, now: Nat) => granted: Bool; release(client: String) => released: Bool; state(held: Bool)";
    assert!(output.contains(types), "{output}");
    let lean = fs::read_to_string(project.path().join("formal/Specs/Lease.lean")).expect("module");
    for part in [
        "def onAcquire (setup : Setup) (state : State) (args : AcquireArgs) : State × AcquireResult :=\n  sorry",
        "inductive Reachable (setup : Setup) : State → Prop where",
        "  | next {state : State} (command : Command) (before : Reachable setup state) :",
        "commands := [.acquire { client := \"a\", now := 0 : AcquireArgs }, ",
        "    (h : Reachable setup state) :",
    ] {
        assert!(lean.contains(part), "{part}\n{lean}");
    }
    assert!(again(project.path(), &["--check"]).0);
}

#[test]
fn markdown_tables_outlines_and_background_give_the_same_machine() {
    let markdown = "`@slug(02-lease)` `@stateful`

# Feature: Lease lock

### Background:

- Given ttl is 30

## Rule: A held lease blocks other clients

### Scenario Outline: <who>

- When acquire: client is \"a\" and now is 0
- Then granted is true
- And state: held is true
- When acquire:

  | field  | value |
  | ------ | ----- |
  | client | <who> |
  | now    | 29    |

- Then granted is <granted>
- And state: held is true
- When release: client is \"a\"
- Then released is true
- And state: held is false

#### Examples:

| who | granted |
| --- | ------- |
| \"b\" | false |
| \"c\" | false |

## Rule: Only the holder releases the lease

### Scenario: A stranger releases nothing

- When release: client is \"b\"
- Then released is false
- And state: held is false
";
    let (project, passed, output) = compile(markdown, "go.mod");
    assert!(passed, "{output}");
    let read = |root: &Path| {
        let lean = fs::read_to_string(root.join("formal/Specs/Lease.lean")).expect("module");
        lean.split_once("-- END GENERATED TYPES")
            .expect("types")
            .0
            .to_owned()
    };
    let (classic, ..) = compile(LEASE, "go.mod");
    assert_eq!(read(project.path()), read(classic.path()));
}

#[test]
fn a_command_without_values_and_a_feature_without_setup_or_state_work() {
    let feature = "@slug(02-lease) @stateful @enum(level: low, high)
Feature: Counter
  Rule: It counts
    Scenario: Twice
      When increment
      When read
      Then count is 1
      And level is \"low\"
      When set: level is \"high\"
      When read
      Then count is 1
      And level is \"high\"
";
    let (project, passed, output) = compile(feature, "go.mod");
    assert!(passed, "{output}");
    let lean = fs::read_to_string(project.path().join("formal/Specs/Lease.lean")).expect("module");
    for part in [
        "def init : State :=",
        "def onIncrement (state : State) : State :=",
        "def onRead (state : State) : State × ReadResult :=",
        "def onSet (state : State) (args : SetArgs) : State :=",
        "inductive Reachable : State → Prop where",
    ] {
        assert!(lean.contains(part), "{part}\n{lean}");
    }
    assert!(!lean.contains("observe"), "{lean}");
}

#[test]
fn a_step_that_would_be_lost_is_refused_with_its_line() {
    // The state after one command is left out.
    refused(
        &LEASE.replacen("      And state: held is true\n", "", 1),
        8,
        "state",
    );
    // Prose where a command belongs.
    refused(
        &lease_with(8, "      When the client a acquires the lease"),
        8,
        "write one command with its values",
    );
    refused(
        &lease_with(8, "      When state: held is true"),
        8,
        "cannot be the name",
    );
    // A command with other fields than before.
    refused(
        &lease_with(11, "      When acquire: client is \"b\""),
        11,
        "acquire",
    );
    refused(&lease_with(12, "      Then granted is 3"), 11, "granted");
    // A setup in the middle, and a result before every command.
    refused(
        &lease_with(11, "      Given ttl is 4"),
        11,
        "before the first When",
    );
    refused(
        &lease_with(8, "      Then granted is true"),
        8,
        "no When yet",
    );
}

/// The range of a field holds in every command and in the setup.
#[test]
fn a_number_outside_its_range_is_refused_with_the_line_of_its_command() {
    let ranged = |tag: &str| lease_with(2, &format!("@stateful @range({tag})"));
    refused(&ranged("now, 0..28"), 11, "outside its range 0..28");
    refused(&ranged("ttl, 0..29"), 7, "outside its range 0..29");
    refused(&ranged("later, 0..29"), 7, "has no binding");
    let (project, passed, output) = compile(&ranged("now, 0..29"), "go.mod");
    assert!(passed, "{output}");
    assert!(output.contains("now: Nat from 0 to 29"), "{output}");
    let module = project.path().join("formal/Specs/Lease.lean");
    let module = std::fs::read_to_string(module).expect("module");
    assert!(module.contains("field 'acquire.args.now' is {number}, outside its range 0..29"));
}

#[test]
fn a_sequence_without_the_tag_is_refused_and_names_it() {
    let feature = LEASE.replace("@stateful\n", "");
    refused(&feature, 10, "@stateful");
}

/// The part that a person wrote for the other kind of test would not compile.
#[test]
fn an_adapter_for_the_other_kind_of_feature_is_not_kept_silently() {
    let stateless = "@slug(02-lease)
Feature: Lease
  Rule: One
    Scenario: One
      Given value is 3
      Then result is 6
";
    let (project, passed, output) = compile(stateless, "Cargo.toml");
    assert!(passed, "{output}");
    let root = project.path();
    fs::write(root.join("specs/02-lease.feature"), LEASE).expect("feature");
    let (passed, output) = again(root, &[]);
    assert!(!passed && output.contains("is @stateful now"), "{output}");
    let (passed, output) = again(root, &["--force-tests"]);
    assert!(passed, "{output}");
    let test = fs::read_to_string(root.join("tests/02_lease_oracle.rs")).expect("test");
    assert!(
        test.contains("fn acquire(&mut self, args: &Json) -> Json {"),
        "{test}"
    );
}

const CAPABILITY: &str = "# lease

## Purpose

Lets one client at a time work on a job.

`@stateful`

## Requirements

### Requirement: A held lease blocks other clients

The system SHALL refuse a lease that another client holds.

#### Scenario: A second client waits, then gets the lease

- **GIVEN** ttl is 30
- **WHEN** acquire: client is \"a\" and now is 0
- **THEN** granted is true
- **AND** state: held is true
- **WHEN** acquire:

| field  | value |
| ------ | ----- |
| client | \"b\"   |
| now    | 29    |

- **THEN** granted is false
- **AND** state: held is true
- **WHEN** release: client is \"a\"
- **THEN** released is true
- **AND** state: held is false

### Requirement: Only the holder releases the lease

The system SHALL let only the holder release.

#### Scenario: A stranger releases nothing

- **GIVEN** ttl is 30
- **WHEN** acquire: client is \"a\" and now is 5
- **THEN** granted is true
- **AND** state: held is true
- **WHEN** release: client is \"b\"
- **THEN** released is false
- **AND** state: held is true
";

fn capability(spec: &str) -> (tempfile::TempDir, bool, String) {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    fs::create_dir_all(root.join("openspec/specs/lease")).expect("openspec");
    fs::write(root.join("openspec/specs/lease/spec.md"), spec).expect("spec");
    let config = "[openspec]\ncapabilities = [\"lease\"]\n";
    fs::write(root.join(".bluffproof.toml"), config).expect("config");
    fs::write(root.join("go.mod"), "module example.com/lease\n\ngo 1.21\n").expect("manifest");
    let (passed, output) = again(root, &[]);
    (project, passed, output)
}

#[test]
fn an_openspec_capability_gives_the_same_model() {
    let (project, passed, output) = capability(CAPABILITY);
    assert!(passed, "{output}");
    let (feature, ..) = compile(LEASE, "go.mod");
    let module =
        |root: &Path| fs::read_to_string(root.join("formal/Specs/Lease.lean")).expect("module");
    assert_eq!(module(project.path()), module(feature.path()));
}

#[test]
fn a_sequence_in_openspec_is_checked_like_a_feature() {
    let refused = |from: &str, to: &str, reason: &str| {
        assert!(CAPABILITY.contains(from), "{from}");
        let (_project, passed, output) = capability(&CAPABILITY.replacen(from, to, 1));
        assert!(!passed && output.contains(reason), "{output}");
    };
    refused("`@stateful`\n\n", "", "WHEN text is not checked");
    refused("`@stateful`", "@stateful please", "@stateful");
    refused(
        "- **WHEN** release: client is \"b\"\n",
        "- **WHEN** a stranger releases it\n",
        "write one command with its values",
    );
    refused(
        "| field  | value |\n| ------ | ----- |\n",
        "",
        "| field | value |",
    );
    let tag = "The system SHALL let only the holder release.";
    let moved = CAPABILITY.replace("`@stateful`\n\n", "");
    let (_project, passed, output) =
        capability(&moved.replace(tag, &format!("{tag}\n\n`@stateful`")));
    assert!(!passed, "{output}");
}

/// Every keyword of Rust, Python, TypeScript and Go that starts with a small letter and
/// is none of Lean, and the other names in an adapter.
const KEYWORDS: &str = "abstract and any assert async await become boolean box break case catch chan const constructor continue crate debugger declare default defer del delete dyn elif enum except extern fallthrough final finally fn func function gen get global go goto impl implements instanceof interface is lambda loop map mod module move mut never new nonlocal not null number object of or override package pass priv pub raise range readonly ref require select self set static string struct super switch symbol this throw trait try type typeof undefined unique unknown unsized use var virtual void yield observe start";

/// Neither the names nor the missing results of commands may break the generated test.
#[test]
fn commands_named_like_a_keyword_give_a_test_that_compiles() {
    let mut feature = String::from(
        "@slug(02-lease)\n@stateful\nFeature: Words\n\n  Rule: Every word is a command\n\n    Scenario: All\n",
    );
    for (index, word) in KEYWORDS.split(' ').enumerate() {
        let args = if index % 3 == 0 { "" } else { ": kind is 3" };
        let _ = writeln!(feature, "      When {word}{args}");
        if index % 3 == 2 {
            feature.push_str("      Then count is 1\n");
        }
    }
    let (project, passed, output) = compile(&feature, "Cargo.toml");
    assert!(passed, "{output}");
    let check = |program: &str, args: &[&str]| {
        let output = Command::new(program)
            .current_dir(project.path())
            .args(args)
            .output()
            .expect(program);
        let text = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{program}: {text}");
    };
    let rust = ["--test", "--edition", "2024", "--emit", "metadata"];
    let rust = [&rust[..], &["-D", "warnings", "tests/02_lease_oracle.rs"]].concat();
    check("rustc", &rust);

    let (project, passed, output) = compile(&feature, "pyproject.toml");
    assert!(passed, "{output}");
    let test = project.path().join("tests/test_02_lease_oracle.py");
    let read = "import ast, sys; ast.parse(open(sys.argv[1], encoding='utf-8').read())";
    let output = Command::new("python3")
        .args(["-c", read])
        .arg(test)
        .output();
    let output = output.expect("python3");
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn a_function_without_a_space_before_its_parameters_is_found() {
    let (project, passed, output) = compile(LEASE, "go.mod");
    assert!(passed, "{output}");
    let path = project.path().join("formal/Specs/Lease.lean");
    let lean = fs::read_to_string(&path).expect("module");
    let lean = lean
        .replace("def onRelease (", "def onRelease(")
        .replace("  sorry\n", "  default\n");
    fs::write(&path, &lean).expect("module");
    let (passed, output) = again(project.path(), &[]);
    assert!(passed && !output.contains("onRelease"), "{output}");
}
