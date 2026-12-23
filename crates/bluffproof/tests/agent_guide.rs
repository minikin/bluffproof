//! The guide for coding agents: its commands and links exist, and its worked example is copied
//! out of the text and verified.

mod lean_support;

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::process::Command;

use lean_support::{bluffproof, workspace_root, write};
use pulldown_cmark::{CodeBlockKind, Event, Options, Parser, Tag, TagEnd};

const GUIDE: &str = include_str!("../src/agent_guide.md");
const GUIDE_PATH: &str = "crates/bluffproof/src/agent_guide.md";
const RAW: &str = "https://raw.githubusercontent.com/minikin/bluffproof/main/";
const MODULE: &str = "formal/Specs/Withdrawal.lean";

/// The code blocks of `markdown` with their language, in order.
fn blocks(markdown: &str) -> Vec<(String, String)> {
    let mut blocks = Vec::new();
    let mut open = false;
    for event in Parser::new_ext(markdown, Options::ENABLE_GFM) {
        match event {
            Event::Start(Tag::CodeBlock(CodeBlockKind::Fenced(language))) => {
                blocks.push((language.into_string(), String::new()));
                open = true;
            }
            Event::End(TagEnd::CodeBlock) => open = false,
            Event::Text(text) if open => blocks.last_mut().expect("open block").1.push_str(&text),
            _ => {}
        }
    }
    blocks
}

/// The one block in `language` that contains `needle`.
fn block(language: &str, needle: &str) -> String {
    let found: Vec<_> = blocks(GUIDE)
        .into_iter()
        .filter(|(name, text)| name == language && text.contains(needle))
        .collect();
    assert_eq!(found.len(), 1, "one {language} block with {needle}");
    found[0].1.clone()
}

/// Every `bluffproof ...` command in the code blocks and inline code of `markdown`.
fn commands(markdown: &str) -> Vec<String> {
    let mut code: Vec<_> = blocks(markdown)
        .iter()
        .flat_map(|(_, text)| text.lines().map(str::to_owned).collect::<Vec<_>>())
        .collect();
    code.extend(
        Parser::new_ext(markdown, Options::ENABLE_GFM).filter_map(|event| match event {
            Event::Code(text) => Some(text.into_string()),
            _ => None,
        }),
    );
    code.iter()
        .filter_map(|line| line.strip_prefix("bluffproof "))
        .map(|line| line.split('#').next().unwrap_or_default().trim().to_owned())
        .collect()
}

fn help(command: &str) -> Option<String> {
    let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .args(["help", command])
        .output()
        .expect("run bluffproof");
    output
        .status
        .success()
        .then(|| String::from_utf8(output.stdout).expect("UTF-8 help"))
}

#[test]
fn guide_prints_the_embedded_file_and_nothing_else() {
    let empty = tempfile::tempdir().expect("directory");
    let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .arg("guide")
        .current_dir(empty.path())
        .output()
        .expect("run bluffproof");
    assert!(output.status.success());
    assert_eq!(String::from_utf8(output.stdout).expect("UTF-8"), GUIDE);
    assert_eq!(String::from_utf8_lossy(&output.stderr), "");
}

#[test]
fn the_guide_stays_short_enough_to_read_in_one_go() {
    let words = GUIDE.split_whitespace().count();
    assert!(words < 2_600, "{words} words");
}

#[test]
fn commands_and_flags_in_the_guide_exist() {
    let commands = commands(GUIDE);
    assert!(commands.len() > 10, "{commands:?}");
    for command in commands {
        let mut words = command.split_whitespace();
        let name = words.next().expect("a command");
        if matches!(name, "--version" | "help") {
            continue;
        }
        let help = help(name).unwrap_or_else(|| panic!("no command {name}"));
        for flag in words.filter(|word| word.starts_with("--")) {
            assert!(
                help.split_whitespace().any(|word| word == flag),
                "bluffproof {name} has no {flag}"
            );
        }
    }
}

#[test]
fn the_messages_in_the_guide_are_the_ones_the_tool_prints() {
    fn sources(directory: &Path, text: &mut String) {
        for entry in fs::read_dir(directory).expect("source directory") {
            let path = entry.expect("source entry").path();
            if path.is_dir() {
                sources(&path, text);
            } else if path.extension().is_some_and(|extension| extension == "rs") {
                text.push_str(&fs::read_to_string(&path).expect("source"));
            }
        }
    }
    let mut source = String::new();
    sources(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("src"),
        &mut source,
    );
    for message in [
        "is out of sync",
        "missing `#print axioms",
        "missing a distinct public theorem for Rule",
        "has a tautological conclusion",
        "VACUOUS_THM",
        "uses the scaffolded SCENARIOS lookup",
        "no differential test suites were selected",
        "The process ended with ",
    ] {
        assert!(GUIDE.contains(message), "the guide lacks {message}");
        assert!(source.contains(message), "the tool never prints {message}");
    }
}

#[test]
fn addresses_for_agents_lead_to_files_of_this_repository() {
    let root = workspace_root();
    let mut checked = 0;
    // Cargo packages carry neither the README nor the index.
    for path in [GUIDE_PATH, "README.md", "llms.txt", "docs/guides/agents.md"] {
        let Ok(markdown) = fs::read_to_string(root.join(path)) else {
            continue;
        };
        for rest in markdown.split(RAW).skip(1) {
            let end = rest
                .find(|c: char| c.is_whitespace() || "),`>\"".contains(c))
                .unwrap_or(rest.len());
            let target = rest[..end].trim_end_matches('.');
            assert!(
                root.join(target).is_file(),
                "{path} links to a missing {target}"
            );
            checked += 1;
        }
    }
    assert!(checked > 0 || !root.join("README.md").is_file());
}

#[test]
fn the_readme_prompt_and_the_index_name_the_guide_first() {
    let root = workspace_root();
    let Ok(readme) = fs::read_to_string(root.join("README.md")) else {
        return;
    };
    let prompt = blocks(&readme)
        .into_iter()
        .map(|(_, text)| text)
        .find(|text| text.contains(RAW))
        .expect("the README has a prompt with the address of the guide");
    assert!(prompt.contains(&format!("{RAW}{GUIDE_PATH}")), "{prompt}");
    assert!(prompt.contains("bluffproof guide"), "{prompt}");

    if let Ok(index) = fs::read_to_string(root.join("llms.txt")) {
        let first = index.split("](").nth(1).expect("a link");
        assert!(first.starts_with(&format!("{RAW}{GUIDE_PATH}")), "{first}");
    }
}

/// Replaces the text from `from` up to `to` in a file.
fn replace_between(path: &Path, from: &str, to: &str, new: &str) {
    let text = fs::read_to_string(path).expect("generated file");
    let start = text
        .find(from)
        .unwrap_or_else(|| panic!("{from} in {}", path.display()));
    let end = start
        + text[start..]
            .find(to)
            .unwrap_or_else(|| panic!("{to} in {}", path.display()));
    write(path, &format!("{}{new}\n{}", &text[..start], &text[end..]));
}

fn node_runs_typescript() -> bool {
    Command::new("node")
        .args(["-e", "process.exit(process.features.typescript ? 0 : 1)"])
        .status()
        .is_ok_and(|status| status.success())
}

const PYTHON: &str = "def withdraw(balance, amount, frozen):\n    if frozen or amount > balance:\n        return False, balance\n    return True, balance - amount\n";

/// Writes the production code and the adapters of the guide.
fn connect_the_code(root: &Path, typescript: bool) {
    replace_between(
        &root.join("tests/test_01_withdrawal_oracle.py"),
        "def evaluate(",
        "# BEGIN GENERATED PARITY TESTS",
        &block("python", "def evaluate("),
    );
    replace_between(
        &root.join("tests/01_withdrawal_oracle.rs"),
        "fn evaluate(",
        "// BEGIN GENERATED PARITY TESTS",
        &block("rust", "fn evaluate("),
    );
    write(&root.join("src/withdrawal.py"), PYTHON);
    write(
        &root.join("src/lib.rs"),
        "pub fn withdraw(balance: u64, amount: u64, frozen: bool) -> (bool, u64) {\n    if frozen || amount > balance { (false, balance) } else { (true, balance - amount) }\n}\n",
    );
    if typescript {
        replace_between(
            &root.join("tests/01_withdrawal.oracle.test.ts"),
            "function evaluate(",
            "// BEGIN GENERATED PARITY TESTS",
            &block("ts", "function evaluate("),
        );
        write(
            &root.join("src/withdrawal.ts"),
            "export function withdraw(balance: number, amount: number, frozen: boolean) {\n  return frozen || amount > balance ? { paid: false, left: balance } : { paid: true, left: balance - amount };\n}\n",
        );
    }
}

/// Follows the steps of the guide with the text of its code blocks.
#[test]
fn the_worked_example_verifies_and_its_mistake_is_found() {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    let run = |args: &[&str]| {
        let output = bluffproof(root)?
            .args(args)
            .env("CARGO_TARGET_DIR", root.join("target"))
            .output()
            .expect("run bluffproof");
        let text = [output.stdout, output.stderr].concat();
        Some((
            output.status.success(),
            String::from_utf8(text).expect("UTF-8"),
        ))
    };

    write(
        &root.join("specs/01-withdrawal.feature.md"),
        &block("markdown", "# Feature: Withdrawal"),
    );
    let init = commands(GUIDE)
        .into_iter()
        .find(|command| command.starts_with("init 01-withdrawal"))
        .expect("the init command");
    let Some((ok, text)) = run(&init.split_whitespace().collect::<Vec<_>>()) else {
        return;
    };
    assert!(ok, "{text}");
    write(
        &root.join("Cargo.toml"),
        "[package]\nname = \"my_crate\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n",
    );
    write(
        &root.join("Cargo.lock"),
        "version = 4\n\n[[package]]\nname = \"my_crate\"\nversion = \"0.1.0\"\n",
    );
    let typescript = node_runs_typescript();
    if typescript {
        write(&root.join("package.json"), "{\"type\":\"module\"}\n");
    } else {
        eprintln!("skipping the TypeScript adapter: Node with TypeScript support is required");
    }
    let (ok, text) = run(&["compile"]).expect("Lean toolchain");
    assert!(ok, "{text}");

    let module = root.join(MODULE);
    replace_between(
        &module,
        "  def evaluate",
        "-- BEGIN GENERATED WIRE",
        &block("lean", "def evaluate"),
    );
    replace_between(
        &module,
        "-- Rule 1:",
        "end Specs.Withdrawal",
        &block("lean", "theorem rule_1"),
    );
    connect_the_code(root, typescript);

    let (ok, text) =
        run(&["verify", "--proof-only", "--spec", "Withdrawal"]).expect("Lean toolchain");
    assert!(ok, "{text}");
    assert!(
        text.contains("Lean proofs passed. Oracle parity skipped."),
        "{text}"
    );
    let (ok, text) = run(&["verify", "--require-suites"]).expect("Lean toolchain");
    assert!(ok, "{text}");
    let languages: BTreeSet<_> = text
        .lines()
        .filter_map(|line| line.trim().strip_prefix("[ok] "))
        .filter_map(|line| line.split_whitespace().next())
        .collect();
    assert_eq!(languages.len(), if typescript { 3 } else { 2 }, "{text}");

    // The mistake that step 7 describes gives the report that step 7 shows.
    write(
        &root.join("src/withdrawal.py"),
        &PYTHON.replace("amount > balance", "amount >= balance"),
    );
    let (ok, text) = run(&["verify", "--require-suites"]).expect("Lean toolchain");
    assert!(!ok, "{text}");
    let report = block("text", "Counterexample");
    assert!(text.contains(report.trim_end()), "{report}\n{text}");
}
