//! `bluffproof diff` against temporary Git repositories. A comparison that cannot be made must
//! exit 2 and must never read as "no changes".

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::Value;

const FEATURE: &str = "\
`@slug(01-access)` `@enum(scope: read, write)`
# Feature: API token

## Rule: A read token is issued

Reading is always allowed.

### Scenario: Read token

- Given scope is read and confirmed is false
- When the token is requested
- Then issued is true

## Rule: A write token requires confirmation

### Scenario: Unconfirmed write token

- Given scope is write and confirmed is false
- When the token is requested
- Then issued is false
";

const LEAN: &str = "\
namespace Specs.Access

def limit : Nat := 10

/-- A comment := with a colon. -/
theorem bounded (x : Nat) (h : x < limit) : let y := x + 1; y ≤ limit := by
  simpa using h

theorem named : \"a := b\".length = 6 := by rfl

private theorem helper : True := trivial

end Specs.Access
";

const CONFIG: &str = "\
require_suites = true

[suites.rust]
command = [\"cargo\", \"test\"]

[suites.web]
command = [\"npm\", \"test\"]
";

struct Repo {
    dir: tempfile::TempDir,
}

fn git(root: &Path, args: &[&str]) -> String {
    let output = Command::new("git")
        .current_dir(root)
        .args([
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.com",
            "-c",
            "commit.gpgsign=false",
            "-c",
            "init.defaultBranch=main",
        ])
        .args(args)
        .env_remove("GIT_DIR")
        .env_remove("GIT_WORK_TREE")
        .env_remove("GIT_INDEX_FILE")
        .output()
        .expect("run git");
    assert!(output.status.success(), "git {args:?}: {output:?}");
    String::from_utf8_lossy(&output.stdout).trim().to_owned()
}

fn write(root: &Path, path: &str, text: impl AsRef<[u8]>) {
    let path = root.join(path);
    fs::create_dir_all(path.parent().expect("parent")).expect("create parent");
    fs::write(path, text).expect("write file");
}

fn commit(root: &Path) -> String {
    git(root, &["add", "-A"]);
    git(root, &["commit", "-q", "--allow-empty", "-m", "change"]);
    git(root, &["rev-parse", "HEAD"])
}

fn diff_in(root: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .current_dir(root)
        .arg("diff")
        .args(args)
        .output()
        .expect("run bluffproof diff")
}

impl Repo {
    /// A repository whose `base` branch holds a small project and whose `main` is checked out.
    fn new() -> Self {
        let repo = Self::empty();
        for (path, text) in [
            ("specs/01-access.feature.md", FEATURE),
            (
                "specs/02-clamp.md",
                "# Clamp\n\nThe result is at most ten.\n",
            ),
            ("specs/corpus/01-access.jsonl", "{\"a\":1}\n{\"a\":2}\n"),
            ("formal/Specs/Access.lean", LEAN),
            ("formal/lean-toolchain", "leanprover/lean4:v4.36.0\n"),
            ("formal/lakefile.toml", "name = \"formal\"\n"),
            ("formal/lake-manifest.json", "{\"packages\": []}\n"),
            ("openspec/specs/access/spec.md", "# Access\n"),
            ("openspec/changes/one/proposal.md", "# One\n"),
            (".bluffproof.toml", CONFIG),
        ] {
            write(repo.root(), path, text);
        }
        repo.mark_base();
        repo
    }

    fn empty() -> Self {
        let dir = tempfile::tempdir().expect("temp dir");
        git(dir.path(), &["init", "-q"]);
        Self { dir }
    }

    fn mark_base(&self) {
        commit(self.root());
        git(self.root(), &["branch", "-f", "base"]);
    }

    fn root(&self) -> &Path {
        self.dir.path()
    }

    fn edit(&self, path: &str, from: &str, to: &str) {
        let text = fs::read_to_string(self.root().join(path)).expect("read file");
        assert!(text.contains(from), "{path} lacks {from:?}");
        write(self.root(), path, text.replacen(from, to, 1));
    }

    fn json(&self) -> Value {
        json(&diff_in(
            self.root(),
            &["--base", "base", "--format", "json"],
        ))
    }

    /// Each change as `class action kind name-or-path`.
    fn changes(&self) -> Vec<String> {
        lines(&self.json())
    }
}

fn json(output: &Output) -> Value {
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    serde_json::from_slice(&output.stdout).expect("JSON report")
}

fn lines(report: &Value) -> Vec<String> {
    report["changes"]
        .as_array()
        .expect("changes")
        .iter()
        .map(|change| {
            let field = |name: &str| change[name].as_str().unwrap_or_default();
            let name = change["name"].as_str().unwrap_or_else(|| field("path"));
            format!(
                "{} {} {} {name}",
                field("class"),
                field("action"),
                field("kind")
            )
        })
        .collect()
}

#[track_caller]
fn unavailable(output: &Output) -> String {
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    stderr
}

#[test]
fn an_unchanged_tree_reports_no_changes() {
    let repo = Repo::new();
    let report = repo.json();
    assert_eq!(report["schemaVersion"], 1);
    assert_eq!(report["status"], "unchanged");
    assert_eq!(report["head"]["workingTree"], true);
    assert_eq!(lines(&report), Vec::<String>::new());
    let human = diff_in(repo.root(), &["--base", "base", "--fail-on-weakening"]);
    assert_eq!(human.status.code(), Some(0), "{human:?}");
    let human = String::from_utf8_lossy(&human.stdout).into_owned();
    assert!(human.contains("Spec diff: no changes"), "{human}");
    assert!(human.contains("does not judge"), "{human}");
}

#[test]
fn line_endings_and_ignored_build_output_are_not_changes() {
    let repo = Repo::new();
    let crlf = FEATURE.replace('\n', "\r\n");
    write(repo.root(), "specs/01-access.feature.md", crlf);
    write(
        repo.root(),
        "formal/.lake/build/X.lean",
        "theorem x : True := trivial\n",
    );
    assert_eq!(repo.changes(), Vec::<String>::new());
}

#[test]
fn a_deleted_rule_with_a_recompiled_model_is_a_weakening() {
    let repo = Repo::empty();
    let root = repo.root();
    let compile = || {
        let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
            .current_dir(root)
            .args(["compile", "--lang", "rust", "--no-agents"])
            .output()
            .expect("compile");
        assert!(output.status.success(), "{output:?}");
    };
    write(root, "specs/01-access.feature.md", FEATURE);
    compile();
    repo.mark_base();

    // The rule, its scenario and the whole derived model go, as an agent that recompiles leaves it.
    let kept = FEATURE
        .split("## Rule: A write")
        .next()
        .expect("first rule");
    fs::remove_dir_all(root.join("formal")).expect("remove model");
    write(root, "specs/01-access.feature.md", kept);
    compile();
    commit(root);

    let changes = repo.changes();
    for expected in [
        "weakening removed rule A write token requires confirmation",
        "weakening removed scenario Unconfirmed write token",
    ] {
        assert!(changes.iter().any(|c| c == expected), "{changes:#?}");
    }
    assert!(
        changes
            .iter()
            .any(|c| c.starts_with("weakening removed theorem Specs.Access.")),
        "{changes:#?}"
    );
    let blocked = diff_in(root, &["--base", "base", "--fail-on-weakening"]);
    assert_eq!(blocked.status.code(), Some(14), "{blocked:?}");
}

#[test]
fn edited_rules_scenarios_and_enums_are_listed_by_name() {
    let repo = Repo::new();
    let path = "specs/01-access.feature.md";
    repo.edit(path, "always allowed", "sometimes allowed");
    repo.edit(path, "issued is false", "issued is true");
    repo.edit(path, "read, write)", "read, write, admin)");
    let report = repo.json();
    assert_eq!(
        lines(&report),
        [
            "weakening changed enum scope",
            "weakening changed rule A read token is issued",
            "weakening changed scenario Unconfirmed write token",
            "other changed feature specs/01-access.feature.md",
        ]
    );
    assert_eq!(report["changes"][1]["before"], "Reading is always allowed.");

    write(
        repo.root(),
        path,
        FEATURE.replace("Rule: A read token is", "Rule: Read tokens are"),
    );
    assert_eq!(
        repo.changes(),
        [
            "weakening removed rule A read token is issued",
            "addition added rule Read tokens are issued",
        ]
    );

    write(
        repo.root(),
        path,
        FEATURE.replace("token is requested", "page loads"),
    );
    assert_eq!(repo.changes(), [format!("other changed feature {path}")]);
}

#[test]
fn a_type_tag_that_appears_or_goes_away_is_a_weakening() {
    let repo = Repo::empty();
    let path = "specs/01-change.feature";
    let feature = |tags: &str| {
        format!(
            "{tags}Feature: Change\n  Scenario: One\n    Given delta is 1 and note is x\n    Then ok is true\n"
        )
    };
    write(repo.root(), path, feature("@int(delta)\n"));
    repo.mark_base();
    write(repo.root(), path, feature("@optional(note, delta)\n"));
    let report = repo.json();
    assert_eq!(
        lines(&report)[..2],
        [
            "weakening changed type delta",
            "weakening changed type note"
        ]
    );
    assert_eq!(report["changes"][0]["before"], "@int");
    assert_eq!(report["changes"][0]["after"], "@optional");
    assert_eq!(report["changes"][1]["before"], "no type tag");

    write(repo.root(), path, feature(""));
    let report = repo.json();
    assert_eq!(lines(&report)[0], "weakening changed type delta");
    assert_eq!(report["changes"][0]["after"], "no type tag");

    let repo = openspec_repo("[openspec]\ncapabilities = [\"shipping\"]\n");
    repo.edit(
        SHIPPING,
        "Price parcels.",
        "`@int(grams)`\n\nPrice parcels.",
    );
    assert!(
        repo.changes()
            .contains(&"weakening changed type grams".to_owned()),
        "{:?}",
        repo.changes()
    );
}

/// Dropping the state from every scenario leaves a feature that compiles and checks less.
#[test]
fn a_sequence_that_checks_less_is_a_weakening() {
    let repo = Repo::empty();
    let path = "specs/02-lease.feature";
    let feature = include_str!("fixtures/stateful/lease.feature");
    write(repo.root(), path, feature);
    repo.mark_base();
    let states = |line: &&str| !line.trim_start().starts_with("And state:");
    let without: Vec<_> = feature.lines().filter(states).collect();
    write(repo.root(), path, without.join("\n"));
    let report = repo.json();
    let changed = "weakening changed scenario A stranger releases nothing";
    assert!(lines(&report).contains(&changed.to_owned()), "{report:#}");
    let before = report["changes"][0]["before"].as_str().expect("before");
    assert!(before.contains("\"state\":{\"held\":true}"), "{before}");

    let stateless = "@slug(02-lease)\nFeature: Lease lock\n  Scenario: One\n    Given ttl is 3\n    Then held is true\n";
    write(repo.root(), path, stateless);
    let report = repo.json();
    let gone = "weakening changed type commands";
    assert!(lines(&report).contains(&gone.to_owned()), "{report:#}");
}

/// The range stays, and only the sides of the feature that have the field change.
#[test]
fn a_range_of_a_field_that_moves_says_what_changed() {
    let repo = Repo::empty();
    let path = "specs/01-timer.feature";
    let sides = |given: &str, then: &str| {
        format!(
            "@range(left, 0..60)\nFeature: Timer\n  Scenario: One\n    Given {given}\n    Then {then}\n"
        )
    };
    let input = sides("left is 5", "ok is true");
    let output = sides("on is true", "left is 5");
    let both = sides("left is 5", "left is 5");
    for (old, new, class, detail) in [
        (
            &output,
            &both,
            "weakening",
            "numbers outside the range are not compared",
        ),
        (
            &input,
            &both,
            "weakening",
            "the model must stay inside the range",
        ),
        (
            &both,
            &input,
            "weakening",
            "the output no longer has the field, so its range is not checked",
        ),
        (&both, &output, "other", "the input no longer has the field"),
    ] {
        write(repo.root(), path, old);
        repo.mark_base();
        write(repo.root(), path, new);
        let report = repo.json();
        let changes = report["changes"].as_array().expect("changes");
        let change = changes.iter().find(|change| change["kind"] == "range");
        let change = change.expect("range");
        assert_eq!(
            (&change["class"], &change["detail"]),
            (&class.into(), &detail.into())
        );
    }
}

#[test]
fn a_new_or_narrower_range_is_a_weakening() {
    let repo = Repo::empty();
    let path = "specs/01-timer.feature";
    let feature = |tags: &str| {
        format!(
            "{tags}Feature: Timer\n  Scenario: One\n    Given minutes is 5 and note is x\n    Then left is 5\n"
        )
    };
    let (none, narrow, moved, wide) = (
        feature(""),
        feature("@range(minutes, 0..60)\n"),
        feature("@range(minutes, 5..90)\n"),
        feature("@range(minutes, 0..90)\n"),
    );
    let output = feature("@range(left, 0..60)\n");
    for (old, new, class, before, after) in [
        (
            &none,
            &narrow,
            "weakening",
            "no range",
            "0..60 for the input",
        ),
        (
            &wide,
            &narrow,
            "weakening",
            "0..90 for the input",
            "0..60 for the input",
        ),
        (
            &narrow,
            &moved,
            "weakening",
            "0..60 for the input",
            "5..90 for the input",
        ),
        (
            &narrow,
            &wide,
            "other",
            "0..60 for the input",
            "0..90 for the input",
        ),
        (&narrow, &none, "other", "0..60 for the input", "no range"),
        (
            &none,
            &output,
            "weakening",
            "no range",
            "0..60 for the output",
        ),
        (
            &output,
            &none,
            "weakening",
            "0..60 for the output",
            "no range",
        ),
    ] {
        write(repo.root(), path, old);
        repo.mark_base();
        write(repo.root(), path, new);
        let report = repo.json();
        let change = &report["changes"].as_array().expect("changes").iter();
        let change = (change.clone().find(|change| change["kind"] == "range")).expect("range");
        assert_eq!(change["class"], class, "{before} to {after}");
        assert_eq!(
            (&change["before"], &change["after"]),
            (&before.into(), &after.into())
        );
        assert!(change["detail"].is_string(), "{change}");
    }

    let repo = openspec_repo("[openspec]\ncapabilities = [\"shipping\"]\n");
    repo.edit(
        SHIPPING,
        "Price parcels.",
        "`@range(grams, 0..40000)`\n\nPrice parcels.",
    );
    let changes = repo.changes();
    let expected = "weakening changed range grams".to_owned();
    assert!(changes.contains(&expected), "{changes:?}");
}

#[test]
fn a_weakened_theorem_statement_is_shown_with_both_texts() {
    let repo = Repo::new();
    let path = "formal/Specs/Access.lean";
    repo.edit(path, "y ≤ limit := by", "y ≤ limit + 1 := by");
    let report = repo.json();
    assert_eq!(
        lines(&report),
        [
            "weakening changed theorem Specs.Access.bounded".to_owned(),
            format!("other changed lean {path}"),
        ]
    );
    let change = &report["changes"][0];
    assert_eq!(
        change["before"],
        "bounded (x : Nat) (h : x < limit) : let y := x + 1; y ≤ limit"
    );
    assert_eq!(
        change["after"],
        "bounded (x : Nat) (h : x < limit) : let y := x + 1; y ≤ limit + 1"
    );

    // A theorem by pattern matching has no `:=` to end its statement.
    let matching = "theorem zero : ∀ n : Nat, n < 5\n  | 0 => rfl\n\nprivate theorem helper";
    let base = LEAN.replace("private theorem helper", matching);
    write(repo.root(), path, &base);
    repo.mark_base();
    write(repo.root(), path, base.replace("n < 5", "n < 6"));
    assert_eq!(
        repo.changes()[0],
        "weakening changed theorem Specs.Access.zero"
    );
    write(repo.root(), path, LEAN);
    repo.mark_base();

    // Text inside a literal is part of the statement.
    write(repo.root(), path, LEAN.replace("a := b", "a := c"));
    assert_eq!(
        repo.changes()[0],
        "weakening changed theorem Specs.Access.named"
    );
    write(
        repo.root(),
        path,
        LEAN.replace("theorem named", "private theorem named"),
    );
    assert_eq!(
        repo.changes()[0],
        "weakening removed theorem Specs.Access.named"
    );
}

#[test]
fn proofs_definitions_and_comments_are_other_changes() {
    let repo = Repo::new();
    let path = "formal/Specs/Access.lean";
    for (from, to) in [("simpa using h", "exact h"), ("Nat := 10", "Nat := 99")] {
        write(repo.root(), path, LEAN.replace(from, to));
        assert_eq!(repo.changes(), [format!("other changed lean {path}")]);
    }
    let respaced = LEAN.replace("A comment", "Another comment");
    write(
        repo.root(),
        path,
        respaced.replace("(h : x", "\n    (h : x"),
    );
    let report = repo.json();
    assert_eq!(lines(&report), [format!("other changed lean {path}")]);
    let detail = report["changes"][0]["detail"].as_str().expect("detail");
    assert!(detail.starts_with("only comments"), "{detail}");
    write(repo.root(), path, LEAN.replace("a := b", "a  := b"));
    assert_eq!(
        repo.changes()[0],
        "weakening changed theorem Specs.Access.named"
    );
}

#[test]
fn removed_suites_and_loosened_settings_are_weakenings() {
    let repo = Repo::new();
    let path = ".bluffproof.toml";
    write(
        repo.root(),
        path,
        "[suites.rust]\ncommand = [\"true\"]\n\n[hook]\nunsure = \"allow\"\n",
    );
    assert_eq!(
        repo.changes(),
        [
            "weakening removed setting require_suites",
            "weakening removed suite web",
            "weakening changed suite rust",
            "weakening added setting hook.unsure",
        ]
    );

    write(repo.root(), path, "[suites]\n");
    repo.mark_base();
    write(repo.root(), path, CONFIG);
    assert_eq!(
        repo.changes(),
        [
            "addition added setting require_suites",
            "addition added suite rust",
            "addition added suite web",
        ]
    );

    fs::remove_file(repo.root().join(path)).expect("remove config");
    repo.mark_base();
    write(repo.root(), path, "[suites]\n");
    assert_eq!(repo.changes(), ["weakening added setting suites"]);
}

#[test]
fn running_more_or_fewer_suites_at_once_is_not_a_weakening() {
    let repo = Repo::new();
    let path = ".bluffproof.toml";
    for (limit, change) in [(1, "added"), (4, "changed")] {
        write(
            repo.root(),
            path,
            format!("max_parallel_suites = {limit}\n{CONFIG}"),
        );
        assert_eq!(
            repo.changes(),
            [format!("other {change} setting max_parallel_suites")]
        );
        repo.mark_base();
    }
}

#[test]
fn asking_for_a_lower_strength_score_is_a_weakening() {
    let repo = Repo::new();
    let path = ".bluffproof.toml";
    for (strength, changes) in [
        (
            "min_percent = 80",
            vec!["addition added setting strength.min_percent"],
        ),
        (
            "min_percent = 90",
            vec!["addition changed setting strength.min_percent"],
        ),
        (
            "min_percent = 70",
            vec!["weakening changed setting strength.min_percent"],
        ),
        (
            "enabled = false",
            vec![
                "weakening removed setting strength.min_percent",
                "weakening added setting strength.enabled",
            ],
        ),
        (
            "enabled = true",
            vec!["addition changed setting strength.enabled"],
        ),
    ] {
        write(
            repo.root(),
            path,
            format!("{CONFIG}\n[strength]\n{strength}\n"),
        );
        assert_eq!(repo.changes(), changes, "{strength}");
        repo.mark_base();
    }
}

#[test]
fn a_config_file_named_on_the_command_line_is_compared() {
    let repo = Repo::new();
    let root = repo.root();
    write(root, "ci/strict.toml", CONFIG);
    repo.mark_base();
    write(root, "ci/strict.toml", "require_suites = true\n");
    assert_eq!(repo.changes(), Vec::<String>::new());
    let args = ["--base", "base", "--format", "json", "--config"];
    let output = diff_in(root, &[&args[..], &["ci/strict.toml"]].concat());
    assert_eq!(
        lines(&json(&output)),
        [
            "weakening removed suite rust",
            "weakening removed suite web"
        ]
    );
    let missing = diff_in(root, &["--base", "base", "--config", "ci/none.toml"]);
    assert!(unavailable(&missing).contains("ci/none.toml"));
}

#[test]
fn build_files_specs_and_corpus_lines_are_compared() {
    let repo = Repo::new();
    let root = repo.root();
    write(root, "formal/lean-toolchain", "leanprover/lean4:v4.0.0\n");
    write(root, "formal/lakefile.lean", "import Lake\n");
    write(root, "formal/lake-manifest.json", "{}\n");
    write(
        root,
        "specs/corpus/01-access.jsonl",
        "{\"a\":3}\n{\"a\":2}\n",
    );
    fs::remove_file(root.join("specs/02-clamp.md")).expect("remove spec");
    write(root, "openspec/specs/access/spec.md", "# Less\n");
    write(root, "openspec/changes/one/proposal.md", "# Two\n");
    let report = repo.json();
    assert_eq!(
        lines(&report),
        [
            "weakening removed corpus specs/corpus/01-access.jsonl",
            "weakening removed spec specs/02-clamp.md",
            "weakening changed manifest formal/lake-manifest.json",
            "weakening changed openspec openspec/specs/access/spec.md",
            "weakening changed toolchain formal/lean-toolchain",
            "weakening added lakefile formal/lakefile.lean",
            "other changed openspec openspec/changes/one/proposal.md",
            "addition added corpus specs/corpus/01-access.jsonl",
        ]
    );
    assert_eq!(report["changes"][4]["before"], "leanprover/lean4:v4.36.0");
}

#[test]
fn an_unparseable_side_falls_back_to_the_whole_file() {
    let repo = Repo::new();
    let root = repo.root();
    let path = "specs/01-access.feature.md";
    write(root, path, "# Feature: Broken\n\n### Scenario: No steps\n");
    write(root, "formal/Specs/Access.lean", "/- never closed\n");
    write(root, ".bluffproof.toml", "= broken\n");
    repo.mark_base();
    assert_eq!(repo.changes(), Vec::<String>::new());

    write(root, path, FEATURE);
    write(root, "formal/Specs/Access.lean", LEAN);
    write(root, ".bluffproof.toml", CONFIG);
    let report = repo.json();
    assert_eq!(
        lines(&report),
        [
            "weakening changed config .bluffproof.toml",
            "weakening changed feature specs/01-access.feature.md",
            "weakening changed lean formal/Specs/Access.lean",
        ]
    );
    for change in report["changes"].as_array().expect("changes") {
        let detail = change["detail"].as_str().expect("detail");
        assert!(detail.contains("base version does not parse"), "{detail}");
        assert!(change["error"].is_string(), "{change}");
    }
}

#[test]
fn a_spec_directory_replaced_by_a_symlink_loses_its_files() {
    let repo = Repo::new();
    let root = repo.root();
    fs::rename(root.join("specs"), root.join("elsewhere")).expect("move specs");
    std::os::unix::fs::symlink("elsewhere", root.join("specs")).expect("link specs");
    let changes = repo.changes();
    for expected in [
        "weakening removed feature specs/01-access.feature.md",
        "weakening added file specs",
    ] {
        assert!(changes.iter().any(|c| c == expected), "{changes:#?}");
    }
}

#[test]
fn only_changes_since_the_merge_base_count() {
    let repo = Repo::new();
    let root = repo.root();
    // The base branch moves on with a rule this branch never had.
    git(root, &["checkout", "-q", "base"]);
    write(root, "specs/03-new.md", "# New\n");
    commit(root);
    git(root, &["checkout", "-q", "main"]);
    let report = repo.json();
    assert_eq!(lines(&report), Vec::<String>::new());
    // It is not a change of this branch, and it is not kept quiet either.
    assert_eq!(report["status"], "behind");
    assert_eq!(report["summary"]["behind"], 1);
    assert_eq!(report["behind"][0]["path"], "specs/03-new.md");
    let strict = ["--base", "base", "--fail-on-weakening"];
    let human = diff_in(root, &strict);
    assert_eq!(human.status.code(), Some(0), "{human:?}");
    let text = String::from_utf8_lossy(&human.stdout).into_owned();
    assert!(
        text.starts_with("Spec diff: lacks 1 change of the base\n"),
        "{text}"
    );
    assert!(text.contains("- Added spec specs/03-new.md"), "{text}");

    // Merging it and dropping the new spec is a removal.
    git(root, &["merge", "-q", "--no-ff", "-m", "merge", "base"]);
    fs::remove_file(root.join("specs/03-new.md")).expect("remove spec");
    assert_eq!(repo.changes(), ["weakening removed spec specs/03-new.md"]);
    // A commit is compared without the edit on disk.
    let args = ["--base", "base", "--head", "main", "--format", "json"];
    assert_eq!(json(&diff_in(root, &args))["status"], "unchanged");
}

#[test]
fn bad_refs_exit_2_and_never_reach_git_as_options() {
    let repo = Repo::new();
    let root = repo.root();
    let stderr = unavailable(&diff_in(root, &["--base", "origin/release"]));
    assert!(stderr.contains("git fetch origin release"), "{stderr}");
    let stderr = unavailable(&diff_in(root, &["--base", "x;touch pwned"]));
    assert!(stderr.ends_with("git fetch origin\n"), "{stderr}");
    for bad in ["-h1", "-n", "a\nb"] {
        let stderr = unavailable(&diff_in(root, &["--base", bad]));
        assert!(stderr.contains("must name a branch"), "{stderr}");
        let stderr = unavailable(&diff_in(root, &["--base", "base", "--head", bad]));
        assert!(stderr.contains("must name a branch"), "{stderr}");
    }
    unavailable(&diff_in(root, &["--base", "--output=pwned"]));
    unavailable(&diff_in(root, &[]));
    assert!(!root.join("pwned").exists());

    let output = diff_in(root, &["--base", "none", "--format", "json"]);
    assert_eq!(output.status.code(), Some(2));
    let report: Value = serde_json::from_slice(&output.stdout).expect("JSON error");
    assert_eq!(report["status"], "unavailable");
}

#[test]
fn unrelated_histories_and_projects_without_specs_exit_2() {
    let repo = Repo::new();
    let root = repo.root();
    git(root, &["checkout", "-q", "--orphan", "island"]);
    write(root, "specs/03-new.md", "# New\n");
    commit(root);
    let stderr = unavailable(&diff_in(root, &["--base", "base"]));
    assert!(stderr.contains("no merge base"), "{stderr}");

    let empty = Repo::empty();
    empty.mark_base();
    let stderr = unavailable(&diff_in(empty.root(), &["--base", "base"]));
    assert!(stderr.contains("found no Bluffproof files"), "{stderr}");

    let plain = tempfile::tempdir().expect("temp dir");
    let stderr = unavailable(&diff_in(plain.path(), &["--base", "base"]));
    assert!(stderr.contains("Git working tree"), "{stderr}");
}

#[test]
fn a_shallow_clone_exits_2_with_the_fetch_command() {
    let repo = Repo::new();
    let root = repo.root();
    git(root, &["checkout", "-q", "base"]);
    write(root, "specs/03-new.md", "# New\n");
    commit(root);
    git(root, &["checkout", "-q", "main"]);
    fs::remove_file(root.join("specs/02-clamp.md")).expect("remove spec");
    commit(root);

    let clone = tempfile::tempdir().expect("clone dir");
    let url = format!("file://{}", root.display());
    git(
        clone.path(),
        &["clone", "-q", "--depth=1", "--no-single-branch", &url, "."],
    );
    let stderr = unavailable(&diff_in(clone.path(), &["--base", "origin/base"]));
    assert!(
        stderr.contains("git fetch --unshallow origin base"),
        "{stderr}"
    );
    git(
        clone.path(),
        &["fetch", "-q", "--unshallow", "origin", "base"],
    );
    let args = ["--base", "origin/base", "--format", "json"];
    assert_eq!(
        lines(&json(&diff_in(clone.path(), &args))),
        ["weakening removed spec specs/02-clamp.md"]
    );
}

#[test]
fn spaces_and_non_ascii_names_survive() {
    let repo = Repo::empty();
    let top = repo.root();
    let root = top.join("my projekt ü");
    let files = ["specs/01 größe.md", "specs/ünï/02-日本.md", "specs/[x]*.md"];
    for file in files {
        write(&root, file, "# Spec\n");
    }
    write(top, "specs/outside.md", "# Outside the project\n");
    repo.mark_base();
    for file in files {
        fs::remove_file(root.join(file)).expect("remove spec");
    }
    fs::remove_file(top.join("specs/outside.md")).expect("remove spec");
    write(&root, "formal/lakefile.toml", "name = \"formal\"\n");
    let output = diff_in(&root, &["--base", "base", "--format", "json"]);
    assert_eq!(
        lines(&json(&output)),
        [
            "weakening removed spec my projekt ü/specs/01 größe.md",
            "weakening removed spec my projekt ü/specs/[x]*.md",
            "weakening removed spec my projekt ü/specs/ünï/02-日本.md",
            "addition added lakefile my projekt ü/formal/lakefile.toml",
        ]
    );
}

/// The text of all code spans. Outside of them, nothing of the repository may be there.
#[track_caller]
fn code_spans(markdown: &str) -> String {
    let mut spans = String::new();
    for event in pulldown_cmark::Parser::new_ext(markdown, pulldown_cmark::Options::all()) {
        use pulldown_cmark::{Event, Tag};
        match event {
            Event::Code(text) => spans.push_str(&text),
            Event::Text(text) => assert!(!text.contains('@'), "{text}"),
            Event::Html(html) | Event::InlineHtml(html) => {
                assert!(!html.contains("img") && !html.contains("<!--"), "{html}");
            }
            Event::Start(Tag::Link { .. } | Tag::Image { .. } | Tag::CodeBlock(_)) => {
                panic!("injected {event:?} in {markdown}")
            }
            _ => {}
        }
    }
    spans
}

#[test]
fn spec_text_cannot_inject_markdown_or_terminal_codes() {
    let hostile = "``` @octocat </details><img src=x> [a](https://e.example) <!-- bluffproof-report --> \u{202e}#1";
    let repo = Repo::new();
    let root = repo.root();
    write(
        root,
        "specs/01-access.feature.md",
        FEATURE.replace("Unconfirmed write token", hostile),
    );
    write(root, "specs/a`b\n::error::x @team.md", "# Name\n");
    repo.mark_base();
    write(root, "specs/01-access.feature.md", FEATURE);
    fs::remove_file(root.join("specs/a`b\n::error::x @team.md")).expect("remove");

    let output = diff_in(root, &["--base", "base", "--format", "github"]);
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let markdown = String::from_utf8(output.stdout).expect("UTF-8");
    assert!(markdown.contains("\\u{202e}"), "{markdown}");
    let spans = code_spans(&markdown);
    assert!(spans.contains("@octocat </details><img"), "{markdown}");

    let human = diff_in(root, &["--base", "base"]);
    let human = String::from_utf8(human.stdout).expect("UTF-8");
    assert!(!human.contains('\u{202e}'), "{human}");
    assert!(
        !human
            .lines()
            .any(|line| line.trim_start().starts_with("::"))
    );
}

#[test]
fn the_github_format_is_capped_and_says_so() {
    let repo = Repo::new();
    for index in 0..400 {
        let name = format!("specs/{index:03}-{}.md", "long".repeat(30));
        write(repo.root(), &name, "# Spec\n");
    }
    repo.mark_base();
    fs::remove_dir_all(repo.root().join("specs")).expect("remove specs");
    let output = diff_in(repo.root(), &["--base", "base", "--format", "github"]);
    assert!(output.stdout.len() < 21_000, "{}", output.stdout.len());
    let markdown = String::from_utf8(output.stdout).expect("UTF-8");
    assert!(markdown.contains("more not shown"), "{markdown}");
    assert!(markdown.contains("possible weakenings"), "{markdown}");
}

// The Action's script, in the checkouts `actions/checkout` makes.

fn action_script() -> Option<PathBuf> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../scripts/action/spec-diff.sh");
    path.is_file().then_some(path)
}

/// The result and Markdown of the Action script in a depth-1 clone of `revision`.
fn run_action(script: &Path, origin: &Path, revision: &str, base: &str) -> (String, String) {
    let work = tempfile::tempdir().expect("work dir");
    let clone = work.path().join("clone");
    let temp = work.path().join("runner temp");
    fs::create_dir_all(&clone).expect("clone dir");
    fs::create_dir_all(&temp).expect("runner temp");
    let url = format!("file://{}", origin.display());
    git(&clone, &["init", "-q"]);
    git(&clone, &["remote", "add", "origin", &url]);
    git(&clone, &["fetch", "-q", "--depth=1", "origin", revision]);
    git(&clone, &["checkout", "-q", "FETCH_HEAD"]);
    let output_file = work.path().join("output");
    let output = Command::new("bash")
        .arg(script)
        .current_dir(&clone)
        .env("CLI", env!("CARGO_BIN_EXE_bluffproof"))
        .env("RUNNER_TEMP", &temp)
        .env("GITHUB_OUTPUT", &output_file)
        .env("GITHUB_SHA", git(origin, &["rev-parse", "merge"]))
        .env("BASE_SHA", base)
        .env("CONFIG", "")
        .output()
        .expect("run script");
    assert!(output.status.success(), "{output:?}");
    let outputs = fs::read_to_string(output_file).expect("outputs");
    let value = |name: &str| {
        outputs
            .lines()
            .find_map(|line| line.strip_prefix(name)?.strip_prefix('='))
            .expect("output value")
            .to_owned()
    };
    let markdown = fs::read_to_string(value("path")).expect("markdown");
    let warned = String::from_utf8_lossy(&output.stdout).contains("::warning");
    assert_eq!(warned, value("result") != "clean", "{output:?}");
    (value("result"), markdown)
}

#[test]
fn the_action_script_compares_a_depth_1_merge_checkout() {
    let Some(script) = action_script() else {
        return;
    };
    let repo = Repo::new();
    let root = repo.root();
    git(root, &["config", "uploadpack.allowAnySHA1InWant", "true"]);
    let stale_base = git(root, &["rev-parse", "base"]);
    git(root, &["checkout", "-q", "-b", "feature"]);
    fs::remove_file(root.join("specs/02-clamp.md")).expect("remove spec");
    let head = commit(root);
    // The base branch moves on after the event recorded its commit.
    git(root, &["checkout", "-q", "base"]);
    write(root, "specs/03-new.md", "# New\n");
    commit(root);
    git(root, &["checkout", "-q", "-b", "merge"]);
    git(root, &["merge", "-q", "--no-ff", "-m", "merge", "feature"]);

    let (result, markdown) = run_action(&script, root, "merge", &stale_base);
    assert_eq!(result, "weakening", "{markdown}");
    assert!(markdown.contains("`specs/02-clamp.md`"), "{markdown}");
    assert!(!markdown.contains("03-new"), "{markdown}");

    // The pull request head alone, with a base that is not its parent.
    let base = git(root, &["rev-parse", "base"]);
    let (result, markdown) = run_action(&script, root, &head, &base);
    assert_eq!(result, "unavailable", "{markdown}");
    assert!(markdown.contains("fetch-depth: 0"), "{markdown}");
    for bad in ["", "$(touch pwned)", "--upload-pack=x"] {
        assert_eq!(run_action(&script, root, &head, bad).0, "unavailable");
    }
}

const OPENSPEC: &str = "\
# Shipping

## Purpose

Price parcels.

`@enum(zone: home, abroad)`

## Requirements

### Requirement: Heavy parcels are refused

The system SHALL refuse a parcel over 30000 grams.

#### Scenario: Too heavy

- **GIVEN** grams is 30001 and zone is home
- **WHEN** a quote is requested
- **THEN** accepted is false

### Requirement: Light parcels ship

The system SHALL accept a light parcel.

#### Scenario: Light

- **GIVEN** grams is 1 and zone is abroad
- **WHEN** a quote is requested
- **THEN** accepted is true
";

const SHIPPING: &str = "openspec/specs/shipping/spec.md";

fn openspec_repo(config: &str) -> Repo {
    let repo = Repo::empty();
    write(repo.root(), ".bluffproof.toml", config);
    write(repo.root(), SHIPPING, OPENSPEC);
    repo.mark_base();
    repo
}

#[test]
fn listed_openspec_capabilities_are_compared_by_requirement() {
    let repo = openspec_repo("[openspec]\ncapabilities = [\"shipping\"]\n");
    repo.edit(SHIPPING, "over 30000 grams", "that looks heavy");
    repo.edit(SHIPPING, "accepted is true", "accepted is false");
    repo.edit(SHIPPING, "home, abroad", "home, abroad, moon");
    let report = repo.json();
    assert_eq!(
        lines(&report),
        [
            "weakening changed enum zone",
            "weakening changed requirement Heavy parcels are refused",
            "weakening changed scenario Light",
        ]
    );
    assert_eq!(report["changes"][1]["path"], SHIPPING);
    assert!(
        report["changes"][1]["before"]
            .as_str()
            .is_some_and(|text| text.contains("over 30000 grams"))
    );

    let start = OPENSPEC.find("### Requirement: Light").expect("section");
    write(repo.root(), SHIPPING, &OPENSPEC[..start]);
    assert_eq!(
        repo.changes(),
        [
            "weakening removed requirement Light parcels ship",
            "weakening removed scenario Light",
        ]
    );

    write(
        repo.root(),
        SHIPPING,
        OPENSPEC.replace("Price parcels.", "Price all parcels."),
    );
    assert_eq!(
        repo.changes(),
        [format!("other changed openspec {SHIPPING}")]
    );
}

#[test]
fn a_capability_taken_off_the_list_is_a_weakening() {
    let repo = openspec_repo("[openspec]\ncapabilities = [\"shipping\"]\n");
    let root = repo.root();
    write(root, "openspec/specs/billing/spec.md", OPENSPEC);
    repo.mark_base();
    let config = |capabilities: &str| {
        let text = format!("[openspec]\ncapabilities = {capabilities}\n");
        write(root, ".bluffproof.toml", text);
    };
    config("[\"billing\"]");
    let changes = repo.changes();
    for expected in [
        "weakening changed setting openspec.capabilities",
        "weakening removed requirement Light parcels ship",
        "addition added requirement Light parcels ship",
    ] {
        assert!(changes.iter().any(|line| line == expected), "{changes:?}");
    }
    config("\"all\"");
    let changes = repo.changes();
    assert!(
        changes[0].starts_with("addition changed setting"),
        "{changes:?}"
    );
    write(root, ".bluffproof.toml", "");
    assert!(
        repo.changes()
            .contains(&"weakening removed setting openspec.capabilities".to_owned())
    );
    assert_eq!(
        diff_in(root, &["--base", "base", "--fail-on-weakening"])
            .status
            .code(),
        Some(14)
    );
}

#[test]
fn archiving_a_listed_openspec_change_weakens_nothing() {
    let repo = openspec_repo(
        "[openspec]\nroot = \"product/spec\"\ncapabilities = [\"shipping\"]\nchanges = [\"edit\"]\n",
    );
    let root = repo.root();
    let main = "product/spec/specs/shipping/spec.md";
    write(root, main, OPENSPEC);
    let added = "### Requirement: Empty parcels ship\n\nThe system SHALL accept one.\n\n#### Scenario: Empty\n\n- **GIVEN** grams is 0 and zone is home\n- **THEN** accepted is true\n";
    let delta = "product/spec/changes/edit/specs/shipping/spec.md";
    write(root, delta, format!("## ADDED Requirements\n\n{added}"));
    repo.mark_base();

    fs::create_dir_all(root.join("product/spec/changes/archive")).expect("archive");
    fs::rename(
        root.join("product/spec/changes/edit"),
        root.join("product/spec/changes/archive/2026-01-31-edit"),
    )
    .expect("archive the change");
    let changes = repo.changes();
    assert!(
        changes.contains(&"weakening removed requirement Empty parcels ship".to_owned()),
        "{changes:?}"
    );

    write(root, main, format!("{OPENSPEC}\n{added}"));
    let changes = repo.changes();
    assert!(
        !changes.is_empty() && !changes.iter().any(|line| line.starts_with("weakening")),
        "{changes:?}"
    );
}

#[test]
fn an_openspec_side_that_cannot_be_read_is_a_weakening() {
    let repo = openspec_repo("[openspec]\ncapabilities = [\"shipping\"]\n");
    repo.edit(SHIPPING, "#### Scenario: Light", "**Scenario: Light**");
    let report = repo.json();
    assert_eq!(
        lines(&report),
        [
            "weakening changed openspec .bluffproof.toml".to_owned(),
            format!("weakening changed openspec {SHIPPING}"),
        ]
    );
    let error = report["changes"][0]["error"].as_str().expect("error");
    assert!(error.contains("spec.md: line 25: "), "{error}");
}

/// Rewrites the loose object `name` with the content of the object `other`.
fn forge(root: &Path, name: &str, other: &str) {
    let object = |oid: &str| root.join(".git/objects").join(&oid[..2]).join(&oid[2..]);
    let _ = fs::remove_file(object(name));
    fs::copy(object(other), object(name)).expect("forge an object");
}

#[test]
fn an_older_checkout_says_what_it_lacks() {
    let repo = Repo::new();
    let root = repo.root();
    let old = git(root, &["rev-parse", "HEAD"]);
    repo.edit("specs/02-clamp.md", "ten", "nine");
    repo.mark_base();
    git(root, &["checkout", "-q", &old]);
    let report = repo.json();
    assert_eq!(report["status"], "behind", "{report:#}");
    assert_eq!(report["behind"][0]["path"], "specs/02-clamp.md");
    let github = diff_in(root, &["--base", "base", "--format", "github"]);
    let text = String::from_utf8_lossy(&github.stdout).into_owned();
    assert!(
        text.contains("### Spec diff: lacks 1 change of the base"),
        "{text}"
    );
    assert!(text.contains("specs/02-clamp.md"), "{text}");
}

#[test]
fn the_same_edit_on_both_sides_is_not_lacking() {
    let repo = Repo::new();
    let root = repo.root();
    let start = git(root, &["rev-parse", "HEAD"]);
    repo.edit("specs/02-clamp.md", "ten", "nine");
    commit(root);
    git(root, &["checkout", "-q", "-B", "base", &start]);
    repo.edit("specs/02-clamp.md", "ten", "nine");
    write(root, "unrelated.txt", "x");
    commit(root);
    git(root, &["checkout", "-q", "main"]);
    let report = repo.json();
    assert_eq!(lines(&report), ["weakening changed spec specs/02-clamp.md"]);
    assert_eq!(report["behind"], serde_json::json!([]));
    // Another edit of the same file is not the same edit.
    repo.edit("specs/02-clamp.md", "nine", "eight");
    assert_eq!(repo.json()["summary"]["behind"], 1);
}

#[test]
fn new_files_count_also_when_git_ignores_them() {
    let repo = Repo::new();
    let root = repo.root();
    write(root, ".git/info/exclude", "*.lean\n03-*\n");
    write(root, "formal/Specs/Sneaky.lean", "axiom x : False\n");
    write(root, "specs/03-new.md", "# New\n");
    git(
        root,
        &["update-index", "--assume-unchanged", "specs/02-clamp.md"],
    );
    repo.edit("specs/02-clamp.md", "ten", "nine");
    let changes = repo.changes();
    for expected in [
        "addition added lean formal/Specs/Sneaky.lean",
        "addition added spec specs/03-new.md",
        "weakening changed spec specs/02-clamp.md",
    ] {
        assert!(changes.iter().any(|c| c == expected), "{changes:#?}");
    }
}

#[test]
fn lean_packages_outside_formal_are_compared() {
    let repo = Repo::new();
    let root = repo.root();
    write(
        root,
        "formal/lakefile.toml",
        "name = \"formal\"\n[[require]]\nname = \"helper\"\npath = \"../lib-helper\"\n",
    );
    write(root, "lib-helper/lakefile.toml", "name = \"helper\"\n");
    write(
        root,
        "lib-helper/Helper.lean",
        "def limit := 10\ntheorem low : limit < 11 := by decide\n",
    );
    repo.mark_base();
    assert_eq!(repo.changes(), Vec::<String>::new());
    write(root, "lib-helper/.lake/build/Helper.olean", "");
    assert_eq!(repo.changes(), Vec::<String>::new());
    write(
        root,
        "lib-helper/Helper.lean",
        "def limit := 99\ntheorem low : limit < 100 := by decide\n",
    );
    write(root, "lib-helper/lakefile.lean", "");
    assert_eq!(
        repo.changes(),
        [
            "weakening changed theorem low",
            "weakening added lakefile lib-helper/lakefile.lean",
            "other changed lean lib-helper/Helper.lean",
        ]
    );
}

#[test]
fn tampered_objects_are_an_error() {
    let repo = Repo::new();
    let root = repo.root();
    let base = git(root, &["rev-parse", "base"]);
    repo.edit("specs/02-clamp.md", "ten", "nine");
    let head = commit(root);
    for what in ["", "^{tree}", ":specs", ":specs/02-clamp.md"] {
        let copy = tempfile::tempdir().expect("temp dir");
        let status = Command::new("cp")
            .arg("-r")
            .arg(root.join("."))
            .arg(copy.path())
            .status()
            .expect("copy");
        assert!(status.success());
        let oid = |commit: &str| git(root, &["rev-parse", &format!("{commit}{what}")]);
        forge(copy.path(), &oid(&base), &oid(&head));
        let stderr = unavailable(&diff_in(copy.path(), &["--base", "base"]));
        assert!(
            stderr.contains("does not match its name"),
            "{what}: {stderr}"
        );
    }
}

#[test]
fn a_tampered_commit_between_the_two_is_an_error() {
    let repo = Repo::new();
    let root = repo.root();
    write(root, "x", "1");
    let middle = commit(root);
    write(root, "x", "2");
    commit(root);
    write(root, "x", "3");
    let other = commit(root);
    forge(root, &middle, &other);
    let stderr = unavailable(&diff_in(root, &["--base", "base"]));
    assert!(stderr.contains("does not match its name"), "{stderr}");
}

#[test]
fn grafts_replacements_and_a_planted_shallow_file_do_not_move_the_merge_base() {
    let repo = Repo::new();
    let root = repo.root();
    let base = git(root, &["rev-parse", "base"]);
    repo.edit("specs/02-clamp.md", "ten", "nine");
    let head = commit(root);
    let expected = ["weakening changed spec specs/02-clamp.md"];
    write(root, ".git/info/grafts", format!("{base} {head}\n"));
    assert_eq!(repo.changes(), expected);
    fs::remove_file(root.join(".git/info/grafts")).expect("remove");
    write(root, ".git/shallow", format!("{head}\n"));
    assert_eq!(repo.changes(), expected);
    fs::remove_file(root.join(".git/shallow")).expect("remove");
    git(root, &["replace", &base, &head]);
    assert_eq!(repo.changes(), expected);
}

#[test]
fn several_merge_bases_are_all_compared() {
    let repo = Repo::new();
    let root = repo.root();
    git(root, &["checkout", "-q", "-B", "base", "main"]);
    write(root, "specs/04-b.md", "# B\n");
    let left = commit(root);
    git(root, &["checkout", "-q", "main"]);
    write(root, "specs/05-m.md", "# M\n");
    let right = commit(root);
    git(root, &["merge", "-q", "-m", "one", &left]);
    git(root, &["checkout", "-q", "base"]);
    git(root, &["merge", "-q", "-m", "two", &right]);
    git(root, &["checkout", "-q", "main"]);
    let report = repo.json();
    let mut expected = [left, right];
    expected.sort();
    assert_eq!(report["mergeBases"], serde_json::json!(expected));
}

#[test]
fn names_with_steps_and_annotated_tags_are_commits() {
    let repo = Repo::new();
    let root = repo.root();
    git(root, &["tag", "-a", "-m", "tag", "v1"]);
    repo.edit("specs/02-clamp.md", "ten", "nine");
    let head = commit(root);
    for name in [
        "v1",
        "HEAD~1",
        "HEAD^",
        "HEAD^1",
        "main~",
        &format!("{head}~1"),
    ] {
        let output = diff_in(root, &["--base", name, "--format", "json"]);
        assert_eq!(
            lines(&json(&output)),
            ["weakening changed spec specs/02-clamp.md"],
            "{name}"
        );
    }
    unavailable(&diff_in(root, &["--base", "HEAD^{tree}"]));
    unavailable(&diff_in(root, &["--base", "HEAD~9"]));
}

#[test]
fn files_in_a_submodule_are_compared_when_it_is_checked_out() {
    let library = Repo::empty();
    write(library.root(), "X.lean", "def x := 1\n");
    commit(library.root());
    let repo = Repo::new();
    let root = repo.root();
    git(
        root,
        &[
            "-c",
            "protocol.file.allow=always",
            "submodule",
            "add",
            "-q",
            library.root().to_str().unwrap(),
            "formal/sub",
        ],
    );
    repo.mark_base();
    assert_eq!(repo.changes(), Vec::<String>::new());
    write(root, "formal/sub/X.lean", "def x := 2\n");
    assert_eq!(repo.changes(), ["other changed lean formal/sub/X.lean"]);
    git(&root.join("formal/sub"), &["checkout", "-q", "."]);
    // Not checked out on either side.
    git(root, &["submodule", "-q", "deinit", "-f", "formal/sub"]);
    assert_eq!(repo.changes(), Vec::<String>::new());
}

#[test]
fn a_symlinked_parent_is_shown_and_not_followed() {
    let repo = Repo::new();
    let root = repo.root();
    fs::rename(root.join("formal/Specs"), root.join("elsewhere")).expect("move");
    std::os::unix::fs::symlink("../elsewhere", root.join("formal/Specs")).expect("link");
    let changes = repo.changes();
    for expected in [
        "weakening added file formal/Specs",
        "weakening removed lean formal/Specs/Access.lean",
    ] {
        assert!(changes.iter().any(|c| c == expected), "{changes:#?}");
    }
}

#[test]
fn a_string_after_a_quote_character_is_compared() {
    let repo = Repo::new();
    let path = "formal/Specs/Access.lean";
    // `'\\"'` is a character. Read as the start of a string, it hides the real one after it.
    let lean =
        |text: &str| format!("def quote (c : Char) := if c = '\\\"' then \"{text}\" else \"\"\n");
    write(repo.root(), path, lean("deny  all"));
    repo.mark_base();
    write(repo.root(), path, lean("deny all"));
    let report = repo.json();
    assert_eq!(lines(&report), [format!("other changed lean {path}")]);
    let detail = report["changes"][0]["detail"].as_str().expect("detail");
    assert!(detail.starts_with("definitions"), "{detail}");
}

#[test]
fn every_file_with_other_bytes_is_listed() {
    let repo = Repo::new();
    for (path, kind) in [
        (".bluffproof.toml", "config"),
        ("specs/01-access.feature.md", "feature"),
        ("formal/lakefile.toml", "lakefile"),
        ("openspec/specs/access/spec.md", "openspec"),
    ] {
        let text = fs::read_to_string(repo.root().join(path)).expect("read file");
        write(repo.root(), path, format!("\n\n{text}"));
        let changes = repo.changes();
        assert!(
            matches!(&changes[..], [only] if only.ends_with(&format!("changed {kind} {path}"))),
            "{changes:?}"
        );
        write(repo.root(), path, text);
    }
}

#[test]
fn directory_names_cannot_inject_markdown_through_a_note() {
    let repo = Repo::new();
    let name = "a <img src=x onerror=y> [click](www.example.com) `@team`";
    write(repo.root(), &format!("{name}/formal/lean-toolchain"), "x\n");
    write(repo.root(), &format!("{name}/specs/01-a.md"), "# A\n");
    write(
        repo.root(),
        &format!("{name}/formal/lakefile.toml"),
        "name = \n",
    );
    write(repo.root(), &format!("{name}/.bluffproof.toml"), "");
    commit(repo.root());
    let project = repo.root().join(name);
    let note = |format: &str| {
        let output = diff_in(&project, &["--base", "base", "--format", format]);
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        String::from_utf8_lossy(&output.stdout).into_owned()
    };
    let markdown = note("github");
    assert!(markdown.contains("may be missing here: ``"), "{markdown}");
    assert!(code_spans(&markdown).contains("<img src=x"), "{markdown}");
    // The other formats show the name as it is.
    let human = note("human");
    let expected = format!("missing here: {name}/formal");
    assert!(human.contains(&expected), "{human}");
    let report: Value = serde_json::from_str(&note("json")).expect("JSON");
    let first = report["notes"][0].as_str().expect("a note is text");
    assert!(first.contains(&expected), "{first}");
}

#[test]
fn a_lean_toolchain_in_the_project_is_a_weakening() {
    let repo = Repo::new();
    let root = repo.root();
    let blocked = |args: &[&str]| {
        let args = [&["--base", "base", "--fail-on-weakening"], args].concat();
        let output = diff_in(root, &args);
        (
            output.status.code(),
            String::from_utf8_lossy(&output.stdout).into_owned(),
        )
    };
    // Installed locally and not in a commit: listed, but no reason to fail.
    write(root, ".gitignore", ".elan/\n");
    write(root, ".elan/bin/lean", "#!/bin/sh\n");
    let (code, text) = blocked(&[]);
    assert_eq!(code, Some(0), "{text}");
    assert!(text.contains("0 possible weakenings, 1 other"), "{text}");
    assert_eq!(repo.changes(), ["other added toolchain .elan"]);

    git(root, &["add", "-f", ".elan"]);
    commit(root);
    for args in [&[][..], &["--head", "HEAD"]] {
        let (code, text) = blocked(args);
        assert_eq!(code, Some(14), "{text}");
        assert!(text.contains("Added toolchain .elan/bin/lean"), "{text}");
    }

    // The same toolchain on both sides is no change, and another file in it is one.
    git(root, &["branch", "-f", "base"]);
    assert_eq!(repo.changes(), Vec::<String>::new());
    write(root, ".elan/bin/lake", "#!/bin/sh\n");
    write(root, ".elan/bin/lean", "#!/bin/sh\nexit 0\n");
    assert_eq!(
        repo.changes(),
        [
            "weakening changed toolchain .elan/bin/lean",
            "weakening added toolchain .elan/bin/lake",
        ]
    );
    fs::remove_dir_all(root.join(".elan")).expect("remove toolchain");
    assert_eq!(repo.changes(), ["other removed toolchain .elan/bin/lean"]);
}

#[test]
fn a_toolchain_above_the_project_counts() {
    let repo = Repo::new();
    write(repo.root(), "app/specs/01-a.md", "# A\n");
    write(repo.root(), "app/formal/lean-toolchain", "x\n");
    write(repo.root(), "app/formal/lakefile.toml", "name = \"a\"\n");
    repo.mark_base();
    write(repo.root(), ".elan/bin/lean", "#!/bin/sh\n");
    commit(repo.root());
    let output = diff_in(
        &repo.root().join("app"),
        &["--base", "base", "--fail-on-weakening"],
    );
    assert_eq!(output.status.code(), Some(14), "{output:?}");
}

/// Commits a tree in which every name on each of `levels` levels leads to the same directory.
fn commit_bomb(root: &Path, levels: usize) {
    let blob = git(root, &["hash-object", "-w", "specs/02-clamp.md"]);
    let mut entry = format!("100644 blob {blob}");
    for _ in 0..levels {
        let lines: Vec<String> = (0..10).map(|n| format!("{entry}\t{n}\n")).collect();
        let tree = lines.concat();
        write(root, "tree.txt", tree);
        let input = fs::File::open(root.join("tree.txt")).expect("open");
        let output = Command::new("git")
            .current_dir(root)
            .arg("mktree")
            .stdin(input)
            .output()
            .expect("git mktree");
        let tree = String::from_utf8(output.stdout).expect("UTF-8");
        entry = format!("040000 tree {}", tree.trim());
    }
    let tree = entry.rsplit(' ').next().expect("tree");
    let commit = git(root, &["commit-tree", tree, "-p", "base", "-m", "x"]);
    git(root, &["branch", "-f", "bomb", &commit]);
}

#[test]
fn a_small_commit_that_expands_without_end_is_refused() {
    let repo = Repo::new();
    commit_bomb(repo.root(), 30);
    let bomb = git(repo.root(), &["rev-parse", "bomb"]);
    for args in [
        &["diff", "--base", "base", "--head", "bomb"][..],
        &["plan", "--base", "bomb"],
        &["check-approved", "--commit", &bomb],
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
            .current_dir(repo.root())
            .args(args)
            .output()
            .expect("run bluffproof");
        assert_eq!(output.status.code(), Some(2), "{args:?}: {output:?}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("too many files"), "{args:?}: {stderr}");
    }
}

#[test]
fn nested_namespaces_do_not_make_a_small_file_slow() {
    let repo = Repo::new();
    let path = "formal/Specs/Access.lean";
    let nested: Vec<String> = (0..20_000)
        .map(|n| format!("namespace N{n}\ntheorem t : True := trivial\n"))
        .collect();
    write(repo.root(), path, nested.concat());
    let started = std::time::Instant::now();
    let report = repo.json();
    assert!(started.elapsed().as_secs() < 30, "{:?}", started.elapsed());
    assert_eq!(lines(&report), [format!("weakening changed lean {path}")]);
    let error = report["changes"][0]["error"].as_str().expect("error");
    assert!(error.contains("nested too deeply"), "{error}");
}

#[test]
fn many_equal_scenarios_are_compared_quickly() {
    let repo = Repo::new();
    let path = "formal/Specs/Access.lean";
    let theorems = |text: &str| -> String {
        let lines: Vec<String> = (0..20_000)
            .map(|n| format!("theorem t : {text}{n} := x\n"))
            .collect();
        lines.concat()
    };
    write(repo.root(), path, theorems("a"));
    repo.mark_base();
    let same_last = theorems("b") + "theorem t : a7 := x\n";
    write(repo.root(), path, same_last);
    let started = std::time::Instant::now();
    let report = repo.json();
    assert!(started.elapsed().as_secs() < 30, "{:?}", started.elapsed());
    // 19,999 pairs, one theorem more on the new side, and the file.
    assert_eq!(lines(&report).len(), 20_001);
}
