#[path = "../src/config.rs"]
mod config;
#[path = "../src/project_fs.rs"]
#[allow(dead_code)]
mod project_fs;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use config::Config;
use pulldown_cmark::{CodeBlockKind, Event, Options, Parser, Tag, TagEnd};

const MARKER_OPEN: &str = "<!-- output:";

fn workspace() -> Option<&'static Path> {
    let candidate = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(2)?;
    // Cargo packages carry the CLI sources without the proof workspace.
    candidate
        .join("formal/lakefile.toml")
        .is_file()
        .then_some(candidate)
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|err| panic!("reading {}: {err}", path.display()))
}

fn bluffproof() -> Command {
    Command::new(env!("CARGO_BIN_EXE_bluffproof"))
}

fn help(args: &[&str]) -> String {
    let out = bluffproof().args(args).arg("--help").output().unwrap();
    assert!(out.status.success());
    String::from_utf8(out.stdout).unwrap()
}

fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !c.is_ascii_alphanumeric() && c != '-')
        .filter(|word| !word.is_empty())
}

fn long_flags(text: &str) -> impl Iterator<Item = &str> {
    words(text).filter(|word| {
        word.strip_prefix("--")
            .and_then(|name| name.as_bytes().first())
            .is_some_and(u8::is_ascii_alphabetic)
    })
}

#[test]
fn cli_reference_uses_real_flags_and_subcommands() {
    let Some(root) = workspace() else { return };
    let path = root.join("docs/reference/cli.md");
    if !path.is_file() {
        return;
    }
    let markdown = read(&path);
    let primary_help = help(&[]);
    let commands = primary_help
        .lines()
        .skip_while(|line| *line != "COMMANDS")
        .skip(1)
        .take_while(|line| !line.is_empty())
        .filter_map(|line| line.split_whitespace().next().map(str::to_owned))
        .collect::<BTreeSet<_>>();
    for command in [
        "guide",
        "prove",
        "verify",
        "doctor",
        "toolchain",
        "init",
        "compile",
        "diff",
        "check-approved",
        "plan",
        "agents",
        "hook",
    ] {
        assert!(commands.contains(command), "missing {command} in --help");
        assert!(
            words(&markdown).any(|word| word == command),
            "CLI reference lacks {command}"
        );
    }
    let full_help = [
        primary_help,
        help(&["guide"]),
        help(&["prove"]),
        help(&["verify"]),
        help(&["doctor"]),
        help(&["init"]),
        help(&["toolchain"]),
        help(&["compile"]),
        help(&["diff"]),
        help(&["check-approved"]),
        help(&["plan"]),
        help(&["agents"]),
        help(&["hook"]),
    ]
    .join("\n");
    let known_flags = long_flags(&full_help).collect::<BTreeSet<_>>();
    for flag in long_flags(&markdown) {
        assert!(
            known_flags.contains(flag),
            "unknown flag {flag} in {}",
            path.display()
        );
    }

    let subcommand_flags = commands
        .iter()
        .map(|command| {
            let usage = help(&[command]);
            let mut flags = long_flags(&usage)
                .map(str::to_owned)
                .collect::<BTreeSet<_>>();
            flags.insert("--help".into());
            (command.as_str(), flags)
        })
        .collect::<BTreeMap<_, _>>();
    for invocation in invocations(&markdown) {
        let Some(command) = invocation.split_whitespace().next() else {
            continue;
        };
        assert!(
            commands.contains(command)
                || matches!(command, "-h" | "--help" | "-V" | "--version" | "help"),
            "unknown subcommand {command} in {}",
            path.display()
        );
        let Some(allowed) = subcommand_flags.get(command) else {
            continue;
        };
        for flag in long_flags(&invocation) {
            assert!(
                allowed.contains(flag),
                "`bluffproof {invocation}` in {} uses {flag}, which `bluffproof {command} --help` does not list",
                path.display()
            );
        }
    }
}

fn invocations(markdown: &str) -> Vec<String> {
    let mut candidates: Vec<String> = markdown.lines().map(str::to_owned).collect();
    let mut in_code_block = false;
    for event in Parser::new_ext(markdown, Options::ENABLE_GFM) {
        match event {
            Event::Start(Tag::CodeBlock(_)) => in_code_block = true,
            Event::End(TagEnd::CodeBlock) => in_code_block = false,
            Event::Text(text) if in_code_block => {
                candidates.extend(text.lines().map(str::to_owned));
            }
            Event::Code(code) => candidates.push(code.into_string()),
            _ => {}
        }
    }
    candidates
        .iter()
        .filter_map(|line| {
            line.trim()
                .trim_start_matches(['$', ' '])
                .strip_prefix("bluffproof ")
                .map(str::to_owned)
        })
        .collect()
}

fn toml_examples(markdown: &str) -> Vec<String> {
    let mut examples = Vec::new();
    let mut block = None::<String>;
    for event in Parser::new(markdown) {
        match event {
            Event::Start(Tag::CodeBlock(CodeBlockKind::Fenced(info))) if info.trim() == "toml" => {
                block = Some(String::new());
            }
            Event::Text(text) => {
                if let Some(block) = &mut block {
                    block.push_str(&text);
                }
            }
            Event::End(TagEnd::CodeBlock) => examples.extend(block.take()),
            _ => {}
        }
    }
    examples
}

#[test]
fn documented_config_round_trips() {
    let sample = r#"
require_suites = true

[suites.rust]
command = ["cargo", "test", "--locked"]
cwd = "crates/app"
spec = "01-token-bucket"

[suites.rust.env]
RUST_LOG = "warn"
"#;
    let mut examples = vec![sample.to_owned()];
    if let Some(root) = workspace() {
        let path = root.join("docs/reference/config.md");
        if path.is_file() {
            let from_docs = toml_examples(&read(&path));
            assert!(
                !from_docs.is_empty(),
                "{} needs a TOML example",
                path.display()
            );
            examples.extend(from_docs);
        }
    }
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join(".bluffproof.toml");
    for example in examples {
        fs::write(&path, &example).unwrap();
        let (_, config) = Config::load(temp.path(), None)
            .unwrap_or_else(|err| panic!("{err}\n{example}"))
            .expect("discovered the config");
        let serialized = toml::to_string(&config).unwrap();
        assert_eq!(Config::parse(&serialized).unwrap(), config);
    }
}

fn files_with_extension(dir: &Path, extension: &str) -> Vec<PathBuf> {
    let mut files = Vec::new();
    let mut dirs = vec![dir.to_path_buf()];
    while let Some(dir) = dirs.pop() {
        for entry in fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|ext| ext == extension) {
                files.push(path);
            }
        }
    }
    files.sort();
    files
}

#[test]
fn corpus_counts_match_sources_and_documentation() {
    let Some(root) = workspace() else { return };
    let mut corpus = BTreeMap::new();
    let specs_dir = root.join("formal/Specs");
    for path in files_with_extension(&specs_dir, "lean") {
        let name = path.file_stem().unwrap().to_str().unwrap();
        if name == "OracleWire" || name.ends_with("Check") {
            continue;
        }
        let source = read(&path);
        let module = path.strip_prefix(&specs_dir).unwrap().with_extension("");
        let module = format!(
            "Specs.{}",
            module.to_string_lossy().replace(['/', '\\'], ".")
        );
        let theorems = source
            .lines()
            .filter(|line| line.starts_with("theorem "))
            .count();
        let examples = source
            .lines()
            .filter(|line| line.starts_with("example "))
            .count();
        assert!(corpus.insert(module, (theorems, examples)).is_none());
    }
    let specs = corpus.len();
    let theorems = corpus.values().map(|(theorems, _)| theorems).sum::<usize>();
    let examples = corpus.values().map(|(_, examples)| examples).sum::<usize>();
    assert_eq!((specs, theorems, examples), (36, 316, 139));

    let spec_docs = files_with_extension(&root.join("specs"), "md")
        .into_iter()
        .filter(|path| {
            let name = path.file_name().unwrap().to_string_lossy();
            !name.ends_with(".feature.md")
                && name
                    .split_once('-')
                    .is_some_and(|(prefix, _)| prefix.parse::<usize>().is_ok())
        })
        .count();
    assert_eq!(spec_docs, specs);

    let fixtures: serde_json::Value = serde_json::from_str(&read(
        &root.join("tests/fixtures/shared_wire_rejections.json"),
    ))
    .unwrap();
    assert_eq!(fixtures["rejections"].as_array().unwrap().len(), 42);
    assert_eq!(fixtures["acceptances"].as_array().unwrap().len(), 2);

    let readme_path = root.join("README.md");
    let markdown = read(&readme_path);
    for count in [specs, theorems, examples] {
        let count = count.to_string();
        assert!(
            words(&markdown).any(|word| word == count),
            "{} is missing the corpus count {count}",
            readme_path.display()
        );
    }

    let index = root.join("specs/README.md");
    if index.is_file() {
        let markdown = read(&index);
        let indexed = index_counts(&markdown);
        assert_eq!(indexed, corpus, "Lean corpus vs {}", index.display());
    }
}

fn index_counts(markdown: &str) -> BTreeMap<String, (usize, usize)> {
    let mut index = BTreeMap::new();
    for row in markdown.lines().filter(|line| line.starts_with('|')) {
        let cells = row
            .trim_matches('|')
            .split('|')
            .map(str::trim)
            .collect::<Vec<_>>();
        if let [_, _, _, module, theorems, examples] = cells.as_slice() {
            let module = module.trim_matches('`');
            if module.starts_with("Specs.") {
                let metrics = (theorems.parse().unwrap(), examples.parse().unwrap());
                assert!(
                    index.insert(module.to_owned(), metrics).is_none(),
                    "duplicate index entry {module}"
                );
            }
        }
    }
    index
}

fn documentation_files(root: &Path) -> Vec<PathBuf> {
    let mut files: Vec<_> = [
        "README.md",
        "CONTRIBUTING.md",
        "SECURITY.md",
        "specs/README.md",
    ]
    .map(|path| root.join(path))
    .into_iter()
    .filter(|path| path.is_file())
    .collect();
    if let Ok(examples) = fs::read_dir(root.join("examples")) {
        files.extend(
            examples
                .map(|entry| entry.unwrap().path().join("README.md"))
                .filter(|path| path.is_file()),
        );
    }
    let docs = root.join("docs");
    if docs.is_dir() {
        files.extend(files_with_extension(&docs, "md"));
    }
    files
}

fn heading_slug(text: &str) -> String {
    text.trim()
        .to_lowercase()
        .chars()
        .filter_map(|ch| match ch {
            ' ' => Some('-'),
            ch if ch.is_alphanumeric() || ch == '-' || ch == '_' => Some(ch),
            _ => None,
        })
        .collect()
}

fn attribute_values<'a>(html: &'a str, name: &str) -> Vec<&'a str> {
    let pattern = format!("{name}=\"");
    let mut values = Vec::new();
    let mut rest = html;
    while let Some(index) = rest.find(&pattern) {
        let standalone = rest[..index]
            .chars()
            .next_back()
            .is_none_or(char::is_whitespace);
        rest = &rest[index + pattern.len()..];
        let Some(end) = rest.find('"') else { break };
        if standalone {
            values.push(&rest[..end]);
        }
        rest = &rest[end..];
    }
    values
}

// GitHub numbers repeated heading slugs as `slug`, `slug-1`, `slug-2` in document order.
fn anchors(markdown: &str) -> BTreeSet<String> {
    let mut anchors = BTreeSet::new();
    let mut seen = BTreeMap::<String, usize>::new();
    let mut heading = None::<String>;
    for event in Parser::new_ext(markdown, Options::ENABLE_GFM) {
        match event {
            Event::Start(Tag::Heading { .. }) => heading = Some(String::new()),
            Event::Text(text) | Event::Code(text) => {
                if let Some(heading) = &mut heading {
                    heading.push_str(&text);
                }
            }
            Event::End(TagEnd::Heading(_)) => {
                if let Some(text) = heading.take() {
                    let slug = heading_slug(&text);
                    let count = seen.entry(slug.clone()).or_default();
                    anchors.insert(if *count == 0 {
                        slug
                    } else {
                        format!("{slug}-{count}")
                    });
                    *count += 1;
                }
            }
            Event::Html(html) | Event::InlineHtml(html) => {
                for name in ["id", "name"] {
                    anchors.extend(attribute_values(&html, name).into_iter().map(str::to_owned));
                }
            }
            _ => {}
        }
    }
    anchors
}

fn link_targets(markdown: &str) -> Vec<String> {
    let mut targets = Vec::new();
    for event in Parser::new_ext(markdown, Options::ENABLE_GFM) {
        match event {
            Event::Start(Tag::Link { dest_url, .. } | Tag::Image { dest_url, .. }) => {
                targets.push(dest_url.into_string());
            }
            Event::Html(html) | Event::InlineHtml(html) => {
                targets.extend(
                    attribute_values(&html, "href")
                        .into_iter()
                        .map(str::to_owned),
                );
            }
            _ => {}
        }
    }
    targets
}

#[test]
fn relative_markdown_links_resolve() {
    let Some(root) = workspace() else { return };
    let mut known_anchors = BTreeMap::<PathBuf, BTreeSet<String>>::new();
    let mut broken = Vec::new();
    for file in documentation_files(root) {
        for destination in link_targets(&read(&file)) {
            let (target, fragment) = destination
                .split_once('#')
                .map_or((destination.as_str(), None), |(target, fragment)| {
                    (target, Some(fragment))
                });
            let target = target.split('?').next().unwrap();
            let scheme = target.split('/').next().unwrap();
            if scheme.contains(':') || target.starts_with('/') {
                continue;
            }
            let resolved = if target.is_empty() {
                file.clone()
            } else {
                file.parent().unwrap().join(target.replace("%20", " "))
            };
            if !resolved.exists() {
                broken.push(format!("{} -> {destination}", file.display()));
                continue;
            }
            let Some(fragment) = fragment.filter(|fragment| !fragment.is_empty()) else {
                continue;
            };
            if resolved
                .extension()
                .is_none_or(|extension| extension != "md")
            {
                continue;
            }
            let anchors = known_anchors
                .entry(resolved.clone())
                .or_insert_with(|| anchors(&read(&resolved)));
            if !anchors.contains(&fragment.replace("%20", " ")) {
                broken.push(format!(
                    "{} -> {destination} (no heading or id for #{fragment})",
                    file.display()
                ));
            }
        }
    }
    assert!(
        broken.is_empty(),
        "unresolved links:\n{}",
        broken.join("\n")
    );
}

fn output_examples(markdown: &str) -> Vec<(&str, String)> {
    let mut examples = Vec::new();
    let mut lines = markdown.lines();
    while let Some(line) = lines.next() {
        let Some(command) = line
            .trim()
            .strip_prefix(MARKER_OPEN)
            .and_then(|rest| rest.strip_suffix("-->"))
            .map(str::trim)
        else {
            continue;
        };
        let open = lines
            .by_ref()
            .find(|line| !line.trim().is_empty())
            .expect("missing output code fence");
        let fence: String = open
            .trim_start()
            .chars()
            .take_while(|c| *c == '`')
            .collect();
        assert!(fence.len() >= 3, "missing output code fence after {line}");
        let mut expected = String::new();
        loop {
            let line = lines.next().expect("unclosed output code fence");
            if line.trim() == fence {
                break;
            }
            expected.push_str(line);
            expected.push('\n');
        }
        examples.push((command, expected));
    }
    examples
}

#[test]
fn marked_output_matches_cli() {
    let Some(root) = workspace() else { return };
    // A verification example can start Cargo, which runs this integration test again.
    if std::env::var_os("BLUFFPROOF_DOCS_RUNNING").is_some() {
        return;
    }
    for file in documentation_files(root) {
        for (command, expected) in output_examples(&read(&file)) {
            let words = shlex::split(command).expect("invalid CLI arguments in output marker");
            let args = words.strip_prefix(&["bluffproof".into()]).unwrap_or(&words);
            assert!(
                !args.is_empty(),
                "empty output marker in {}",
                file.display()
            );
            let out = bluffproof()
                .args(args)
                .current_dir(root)
                .env("NO_COLOR", "1")
                .env("BLUFFPROOF_DOCS_RUNNING", "1")
                .output()
                .unwrap();
            assert!(
                !out.stdout.is_empty(),
                "{}: {command}: {}",
                file.display(),
                String::from_utf8_lossy(&out.stderr)
            );
            let actual = String::from_utf8(out.stdout).unwrap().replace("\r\n", "\n");
            assert_eq!(actual, expected, "{}: {command}", file.display());
        }
    }
}
