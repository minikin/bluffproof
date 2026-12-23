//! Reads every Lean file of the project and its dependencies with Lean's own parser before the
//! build, and allows only commands that cannot change what other text means.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use super::lean_tools::{LeanTools, Sources};
use super::{LeanCheck, lake_name};
use crate::lake_policy;
use crate::lean_audit::{
    AuditedModule, DiscoveredSpec, collect_lean_files, restore_escaped_idents,
    strip_lean_comments_and_literals,
};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub(super) struct SourceFile {
    path: PathBuf,
    /// Whether it is the oracle entry, which may hold one `partial` loop.
    entry: bool,
}

/// The files the check accepted.
pub(super) struct CheckedSources {
    files: Vec<SourceFile>,
    /// Why the check did not read every file to its end. The build reports a missing toolchain and
    /// text that does not parse better, so this counts only once the build has passed.
    unfinished: Option<String>,
    options: serde_json::Map<String, serde_json::Value>,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
enum Record {
    Refused {
        file: usize,
        line: usize,
        construct: String,
        fix: String,
    },
    File {
        file: usize,
        examples: usize,
    },
    /// A file that does not parse.
    Unparsed {
        file: usize,
        line: usize,
        error: String,
    },
    Complete {
        files: usize,
    },
}

pub(super) fn run(
    check: &LeanCheck<'_>,
    path_env: &OsStr,
    elan_home: Option<&Path>,
) -> Result<CheckedSources, String> {
    let files = source_files(check)?;
    let mut refused = refuse_misleading_text(&files)?;
    let options = lake_policy::lean_options(check.lakefile);
    let tools = match LeanTools::resolve(check.repo_root, check.packages, path_env, elan_home) {
        Ok(tools) => tools,
        Err(err) if refused.is_empty() => {
            return Ok(CheckedSources {
                files,
                unfinished: Some(err),
                options,
            });
        }
        Err(_) => return Err(refused.trim_end().to_owned()),
    };
    let output = tools.check_sources(&files)?;
    let mut unparsed = String::new();
    let examples = read_records(&files, &output, &mut refused, &mut unparsed)?;
    if !refused.is_empty() {
        return Err(refused.trim_end().to_owned());
    }
    if unparsed.is_empty() {
        check_example_counts(check.specs, &files, &examples)?;
    }
    Ok(CheckedSources {
        files,
        unfinished: (!unparsed.is_empty()).then(|| {
            format!(
                "Lean built the project, but its parser stopped in a file:\n{}",
                unparsed.trim_end()
            )
        }),
        options,
    })
}

/// Every Lean file of the project and its dependencies, each once.
fn source_files(check: &LeanCheck<'_>) -> Result<Vec<SourceFile>, String> {
    let same = |one: &Path, other: &Path| {
        one == other
            || matches!((one.canonicalize(), other.canonicalize()), (Ok(a), Ok(b)) if a == b)
    };
    let mut paths = BTreeSet::new();
    for package in check.packages {
        paths.extend(collect_lean_files(&package.dir)?);
    }
    let files = paths.into_iter().map(|path| SourceFile {
        entry: same(&path, check.entry_path),
        path,
    });
    Ok(files.collect())
}

/// A line for each file whose text does not mean what a reader sees.
fn refuse_misleading_text(files: &[SourceFile]) -> Result<String, String> {
    let mut refused = String::new();
    for file in files {
        let source = fs::read_to_string(&file.path)
            .map_err(|err| format!("failed to read {}: {err}", file.path.display()))?;
        if let Some((line, reason)) = misleading_text(&source)? {
            let _ = writeln!(refused, "{}:{line}: {reason}", file.path.display());
        }
    }
    Ok(refused)
}

/// Fails when Lean checks fewer examples in a spec than its text seems to hold.
fn check_example_counts(
    specs: &[DiscoveredSpec],
    files: &[SourceFile],
    examples: &[usize],
) -> Result<(), String> {
    for spec in specs {
        let suffix = Path::new(&spec.rel_path);
        let parsed = (files.iter().zip(examples))
            .filter(|(file, _)| file.path.ends_with(suffix))
            .map(|(_, &examples)| examples)
            .max();
        if parsed.is_none_or(|parsed| parsed < spec.example_count) {
            return Err(format!(
                "formal/{}: it seems to hold {} examples, but Lean checks {}. Write each `example` as a command of its own.",
                spec.rel_path,
                spec.example_count,
                parsed.unwrap_or(0)
            ));
        }
    }
    Ok(())
}

/// Adds what the check refused to `refused` and returns the number of examples in each file.
fn read_records(
    files: &[SourceFile],
    output: &str,
    refused: &mut String,
    unparsed: &mut String,
) -> Result<Vec<usize>, String> {
    let unfinished = || String::from("the source check did not finish: its records are incomplete");
    let mut examples = BTreeMap::new();
    let mut complete = None;
    for line in output.lines() {
        if complete.is_some() {
            return Err(unfinished());
        }
        match serde_json::from_str(line)
            .map_err(|err| format!("malformed source check line: {line} ({err})"))?
        {
            Record::Refused {
                file,
                line,
                construct,
                fix,
            } => {
                let path = &files.get(file).ok_or_else(unfinished)?.path;
                let fix = fix.lines().map(str::trim).collect::<Vec<_>>().join(" ");
                let entry = format!(
                    "{}:{line}: {construct} is not allowed in a project's Lean file. {fix}\n",
                    path.display()
                );
                if !refused.contains(&entry) {
                    refused.push_str(&entry);
                }
            }
            Record::Unparsed { file, line, error } => {
                let path = &files.get(file).ok_or_else(unfinished)?.path;
                let _ = writeln!(unparsed, "{}:{line}: {error}", path.display());
            }
            Record::File {
                file,
                examples: count,
            } => {
                examples.insert(file, count);
            }
            Record::Complete { files } => complete = Some(files),
        }
    }
    if complete != Some(files.len()) || !examples.keys().copied().eq(0..files.len()) {
        return Err(unfinished());
    }
    Ok(examples.into_values().collect())
}

impl CheckedSources {
    pub(super) fn input(&self) -> Sources<'_> {
        Sources {
            files: &self.files,
            options: &self.options,
        }
    }

    /// Fails when a built module does not come from a file this check read to its end.
    pub(super) fn cover(&self, modules: &[AuditedModule]) -> Result<(), String> {
        if let Some(err) = &self.unfinished {
            return Err(err.clone());
        }
        for module in modules {
            let parts = lake_name(&module.name);
            let covered = parts.is_some_and(|parts| {
                let mut suffix: PathBuf = parts.iter().collect();
                suffix.as_mut_os_string().push(".lean");
                self.files.iter().any(|file| file.path.ends_with(&suffix))
            });
            if !covered {
                return Err(format!(
                    "the module {} was built from a file that the source check did not read. Keep the Lean files in the directories of their Lake packages, and delete stale build output with `lake clean`.",
                    module.name
                ));
            }
        }
        Ok(())
    }
}

/// The first place in `source` that a reader sees as something else, and what is wrong with it.
fn misleading_text(source: &str) -> Result<Option<(usize, String)>, String> {
    // Blanked text can end a character early, so count bytes.
    let line = |offset: usize| {
        String::from_utf8_lossy(&source.as_bytes()[..offset])
            .matches('\n')
            .count()
            + 1
    };
    let code = strip_lean_comments_and_literals(source)?;
    let code = restore_escaped_idents(source, &code);
    let hidden = source.char_indices().find(|&(_, ch)| reorders(ch));
    let hidden = hidden.or_else(|| code.char_indices().find(|&(_, ch)| is_invisible(ch)));
    if let Some((offset, ch)) = hidden {
        return Ok(Some((
            line(offset),
            format!(
                "the invisible character U+{:04X} is not allowed in a project's Lean file. Remove it, or write it as an escape in a string.",
                u32::from(ch)
            ),
        )));
    }
    let mut offset = 0;
    for word in code.split_inclusive(|ch: char| !(ch.is_alphanumeric() || ch == '_')) {
        let quoted = code[..offset].ends_with('«');
        let alike = word.contains(looks_ascii);
        let mixed = word.contains(|ch: char| ch.is_ascii_alphabetic());
        let whole = !quoted && !word.contains(|ch: char| ch.is_alphabetic() && !looks_ascii(ch));
        if alike && (mixed || whole) {
            return Ok(Some((
                line(offset),
                format!(
                    "the name `{}` has letters of another alphabet that look like ASCII letters, which is not allowed in a project's Lean file. Write it in ASCII.",
                    word.trim_end_matches(|ch: char| !ch.is_alphanumeric())
                ),
            )));
        }
        offset += word.len();
    }
    Ok(None)
}

/// Characters that change the order in which text is shown, also from inside a comment.
fn reorders(ch: char) -> bool {
    matches!(ch, '\u{202a}'..='\u{202e}' | '\u{2066}'..='\u{2069}')
}

/// Characters a reader does not see. A comment or a string may hold them.
fn is_invisible(ch: char) -> bool {
    matches!(ch,
        '\u{ad}' | '\u{61c}' | '\u{180e}' | '\u{200b}'..='\u{200f}' | '\u{2060}'..='\u{2065}'
        | '\u{206a}'..='\u{206f}' | '\u{feff}' | '\u{e0000}'..='\u{e007f}')
}

/// Greek, Cyrillic and full-width letters that look like an ASCII letter.
fn looks_ascii(ch: char) -> bool {
    "ΑΒΕΖΗΙΚΜΝΟΡΤΥΧοаеорсухіјѕһԁԛԝӏАВЕКМНОРСТУХІЈЅԌҮ".contains(ch)
        || ('\u{ff21}'..='\u{ff5a}').contains(&ch)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn text_that_looks_like_other_text_is_found() {
        for (source, expected) in [
            ("def a := 1\n-- x\u{202e}y\n", Some((2, "U+202E"))),
            ("def a := 1\ndef «evаluate» := 2\n", Some((2, "`evаluate`"))),
            ("def Τrue := 2\n", Some((1, "`Τrue`"))),
            ("def f (A Α : Nat) := A\n", Some((1, "`Α`"))),
            ("def «оплачено» := 1\ndef hα₁ := 1 -- evаluate\n", None),
            ("def s := \"≺\"\ndef t := 1\n", None),
            ("def s := \"evаluate\u{200d}\"\n", None),
            ("def «a\u{200b}» := 1\n", Some((1, "U+200B"))),
        ] {
            let found = misleading_text(source).expect("valid text");
            match (&found, expected) {
                (None, None) => {}
                (Some((line, reason)), Some((at, text))) => {
                    assert_eq!(*line, at, "{source}");
                    assert!(reason.contains(text), "{reason}");
                }
                _ => panic!("{source}: {found:?}"),
            }
        }
    }

    #[test]
    fn incomplete_records_fail() {
        let files = [SourceFile {
            path: PathBuf::from("A.lean"),
            entry: false,
        }];
        let read =
            |output: &str| read_records(&files, output, &mut String::new(), &mut String::new());
        let file = r#"{"kind":"file","file":0,"examples":2}"#;
        let complete = r#"{"kind":"complete","files":1}"#;
        assert_eq!(read(&format!("{file}\n{complete}")), Ok(vec![2]));
        for output in [
            String::new(),
            complete.to_owned(),
            file.to_owned(),
            format!("{complete}\n{file}"),
            format!("{file}\n{complete}\n{complete}"),
        ] {
            assert!(read(&output).is_err(), "{output}");
        }
    }
}
