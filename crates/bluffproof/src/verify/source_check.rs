//! Reads every Lean file of the project and its dependencies with Lean's own parser before the
//! build, and allows only commands that cannot change what other text means.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use super::lean_tools::{LeanTools, Sources};
use super::{LeanCheck, lake_name, target_modules};
use crate::gherkin::is_invisible;
use crate::lake_policy::{self, LakePackage};
use crate::lean_audit::{
    AuditedModule, DiscoveredSpec, canonical_lean_name, collect_lean_files, restore_escaped_idents,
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
    theorems: Vec<ParsedTheorem>,
    options: serde_json::Map<String, serde_json::Value>,
}

/// A `theorem` command as Lean's parser reads it.
#[derive(Debug, Clone, PartialEq, Eq)]
struct ParsedTheorem {
    file: usize,
    line: usize,
    name: String,
    private: bool,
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
    Theorem {
        file: usize,
        line: usize,
        name: String,
        private: bool,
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
    let mut refused = refuse_misleading_text(&files, check.feature_modules)?;
    let options = lake_policy::lean_options(check.lakefile);
    let tools = match LeanTools::resolve(check, check.packages, path_env, elan_home) {
        Ok(tools) => tools,
        Err(err) if refused.is_empty() => {
            return Ok(CheckedSources {
                files,
                unfinished: Some(err),
                theorems: Vec::new(),
                options,
            });
        }
        Err(_) => return Err(refused.trim_end().to_owned()),
    };
    let output = tools.check_sources(&files)?;
    let mut unparsed = String::new();
    let mut theorems = Vec::new();
    let examples = read_records(&files, &output, &mut refused, &mut unparsed, &mut theorems)?;
    if !refused.is_empty() {
        return Err(refused.trim_end().to_owned());
    }
    if unparsed.is_empty() {
        check_example_counts(check.specs, &files, &examples)?;
    }
    Ok(CheckedSources {
        files,
        theorems,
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
fn refuse_misleading_text(
    files: &[SourceFile],
    feature_modules: &BTreeSet<String>,
) -> Result<String, String> {
    let mut sources = Vec::with_capacity(files.len());
    let mut feature_names = BTreeSet::new();
    let mut all_names = BTreeSet::new();
    for file in files {
        let source = fs::read_to_string(&file.path)
            .map_err(|err| format!("failed to read {}: {err}", file.path.display()))?;
        if is_feature_module(&file.path, feature_modules) {
            feature_names.extend(names_of_feature(&source)?);
        }
        let code = strip_lean_comments_and_literals(&source)?;
        let code = restore_escaped_idents(&source, &code);
        all_names.extend(quoted_names(&code).map(|(_, name)| name.to_owned()));
        sources.push(source);
    }
    let mut refused = String::new();
    for (file, source) in files.iter().zip(&sources) {
        if let Some((line, reason)) = misleading_text(source, &feature_names, &all_names)? {
            let _ = writeln!(refused, "{}:{line}: {reason}", file.path.display());
        }
    }
    Ok(refused)
}

fn is_feature_module(path: &Path, feature_modules: &BTreeSet<String>) -> bool {
    path.parent().is_some_and(|dir| dir.ends_with("Specs"))
        && path
            .file_stem()
            .and_then(OsStr::to_str)
            .is_some_and(|stem| feature_modules.contains(&stem.to_ascii_lowercase()))
}

/// The names in «» that `compile` took from a feature. `verify` compares this block with the
/// feature.
fn names_of_feature(source: &str) -> Result<Vec<String>, String> {
    let block = source
        .split_once("-- BEGIN GENERATED TYPES")
        .and_then(|(_, rest)| rest.split_once("-- END GENERATED TYPES"));
    let Some((block, _)) = block else {
        return Ok(Vec::new());
    };
    let block = format!("--{block}");
    let code = restore_escaped_idents(&block, &strip_lean_comments_and_literals(&block)?);
    Ok(quoted_names(&code)
        .map(|(_, name)| name.to_owned())
        .collect())
}

/// The names in «», without the quotes, and where each starts.
fn quoted_names(code: &str) -> impl Iterator<Item = (usize, &str)> {
    code.match_indices('«').filter_map(|(at, quote)| {
        let start = at + quote.len();
        let len = code[start..].find('»')?;
        Some((start, &code[start..start + len]))
    })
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
    theorems: &mut Vec<ParsedTheorem>,
) -> Result<Vec<usize>, String> {
    let mut examples = BTreeMap::new();
    let mut complete = None;
    for line in output.lines() {
        if complete.is_some() {
            return Err(unfinished_records());
        }
        match serde_json::from_str(line)
            .map_err(|err| format!("malformed source check line: {line} ({err})"))?
        {
            Record::Refused {
                file,
                line,
                construct,
                fix,
            } => add_refusal(refused, record_file(files, file)?, line, &construct, &fix),
            Record::Unparsed { file, line, error } => {
                let path = &record_file(files, file)?.path;
                let _ = writeln!(unparsed, "{}:{line}: {error}", path.display());
            }
            Record::File {
                file,
                examples: count,
            } => {
                examples.insert(file, count);
            }
            Record::Theorem {
                file,
                line,
                name,
                private,
            } => {
                record_file(files, file)?;
                theorems.push(ParsedTheorem {
                    file,
                    line,
                    name: canonical_lean_name(&name).unwrap_or(name),
                    private,
                });
            }
            Record::Complete { files } => complete = Some(files),
        }
    }
    counts_of_every_file(files.len(), complete, examples)
}

fn unfinished_records() -> String {
    String::from("the source check did not finish: its records are incomplete")
}

/// The file a record points at.
fn record_file(files: &[SourceFile], index: usize) -> Result<&SourceFile, String> {
    files.get(index).ok_or_else(unfinished_records)
}

/// Lists a refused construct once.
fn add_refusal(refused: &mut String, file: &SourceFile, line: usize, construct: &str, fix: &str) {
    let fix = fix.lines().map(str::trim).collect::<Vec<_>>().join(" ");
    let entry = format!(
        "{}:{line}: {construct} is not allowed in a project's Lean file. {fix}\n",
        file.path.display()
    );
    if !refused.contains(&entry) {
        refused.push_str(&entry);
    }
}

/// The example counts in file order, when the check says it read all `files` and counted each.
fn counts_of_every_file(
    files: usize,
    complete: Option<usize>,
    examples: BTreeMap<usize, usize>,
) -> Result<Vec<usize>, String> {
    if complete != Some(files) || !examples.keys().copied().eq(0..files) {
        return Err(unfinished_records());
    }
    Ok(examples.into_values().collect())
}

/// Fails unless one library holds each module that a module imports, so that Lake built what Lean
/// loaded. Lake finds no import in an executable. Lean still finds a compiled file of its root, also
/// one from an older source, because Lake builds the two in any order.
pub(super) fn one_library_each(
    modules: &[AuditedModule],
    packages: &[LakePackage],
    entry: Option<&str>,
) -> Result<(), String> {
    let mut targets = Vec::new();
    for package in packages {
        targets.extend(target_modules(&package.dir, &package.config)?);
    }
    for module in modules {
        let name = &module.name;
        // Nothing imports the entry of the oracle unless a spec does.
        if entry == Some(name.as_str()) && !module.proves {
            continue;
        }
        let parts = lake_name(name).unwrap_or_default();
        let libraries = targets.iter().filter(|target| target.library);
        let sources: BTreeSet<_> = libraries
            .filter_map(|target| target.source(&parts))
            .collect();
        if sources.is_empty() {
            return Err(format!(
                "the module {name} is imported, but no library of the project holds it. Lake builds an import only from a library, so Lean took an older compiled file. Add {name} to a `[[lean_lib]]` in its package's lakefile.toml."
            ));
        }
        if sources.len() > 1 {
            let shown: Vec<_> = sources
                .iter()
                .map(|path| path.display().to_string())
                .collect();
            return Err(format!(
                "the module {name} has a source file in more than one library: {}. Rename one.",
                shown.join(", ")
            ));
        }
    }
    Ok(())
}

/// The modules that `one_library_each` accepts, as the parts of their names. A program that runs what
/// it loads has to know them before it loads anything.
pub(super) fn library_modules(packages: &[LakePackage]) -> Result<Vec<Vec<String>>, String> {
    let mut sources: BTreeMap<Vec<String>, BTreeSet<PathBuf>> = BTreeMap::new();
    for package in packages {
        let targets = target_modules(&package.dir, &package.config)?;
        for target in targets.iter().filter(|target| target.library) {
            for module in target.modules.under(&target.dir)? {
                let source = target.source(&module);
                sources.entry(module).or_default().extend(source);
            }
        }
    }
    sources.retain(|_, found| found.len() == 1);
    Ok(sources.into_keys().collect())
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

    /// Fails unless discovery found the same theorems as Lean's parser. What discovery lists is
    /// audited and can count for a rule, whatever the names, so a theorem it misses would not be.
    pub(super) fn list_theorems(&self, specs: &[DiscoveredSpec]) -> Result<(), String> {
        for spec in specs {
            let suffix = Path::new(&spec.rel_path);
            for theorem in &self.theorems {
                let path = &self.files[theorem.file].path;
                let listed = if theorem.private {
                    &spec.private_theorems
                } else {
                    &spec.theorems
                };
                if path.ends_with(suffix) && !listed.contains(&theorem.name) {
                    return Err(format!(
                        "{}:{}: the theorem `{}` is missing from the list of theorems to audit. Write `theorem` at the start of a line, with `open ... in` on a line of its own.",
                        path.display(),
                        theorem.line,
                        theorem.name
                    ));
                }
            }
        }
        Ok(())
    }
}

/// The first place in `source` that a reader sees as something else, and what is wrong with it.
/// Inside «» only the names of a feature may hold anything but visible ASCII.
fn misleading_text(
    source: &str,
    feature_names: &BTreeSet<String>,
    all_names: &BTreeSet<String>,
) -> Result<Option<(usize, String)>, String> {
    // Blanked text can end a character early, so count bytes.
    let line = |offset: usize| {
        String::from_utf8_lossy(&source.as_bytes()[..offset])
            .matches('\n')
            .count()
            + 1
    };
    let code = strip_lean_comments_and_literals(source)?;
    let code = restore_escaped_idents(source, &code);
    let found = hidden_character(source, &code, feature_names)
        .or_else(|| lookalike_name(&code))
        .or_else(|| foreign_name(&code, feature_names, all_names));
    Ok(found.map(|(offset, reason)| (line(offset), reason)))
}

/// A character that shows nowhere, outside the names of the features and, unless it reorders the
/// text around it, outside comments and strings.
fn hidden_character(
    source: &str,
    code: &str,
    feature_names: &BTreeSet<String>,
) -> Option<(usize, String)> {
    let from_feature: Vec<_> = quoted_names(code)
        .filter(|(_, name)| feature_names.contains(*name))
        .map(|(start, name)| start..start + name.len())
        .collect();
    let (offset, ch) = source
        .char_indices()
        .find(|&(_, ch)| reorders(ch))
        .or_else(|| {
            code.char_indices().find(|(at, ch)| {
                is_invisible(*ch) && !from_feature.iter().any(|range| range.contains(at))
            })
        })?;
    Some((
        offset,
        format!(
            "the invisible character U+{:04X} is not allowed in a project's Lean file. Remove it, or write it as an escape in a string.",
            u32::from(ch)
        ),
    ))
}

/// A quoted name that could pass for another one and is not a name of a feature.
fn foreign_name(
    code: &str,
    feature_names: &BTreeSet<String>,
    all_names: &BTreeSet<String>,
) -> Option<(usize, String)> {
    let same_words = |name: &str, other: &str| {
        name != other
            && name
                .split(' ')
                .filter(|word| !word.is_empty())
                .eq(other.split(' ').filter(|word| !word.is_empty()))
    };
    let (offset, name) = quoted_names(code).find(|(_, name)| {
        !feature_names.contains(*name)
            && (name.contains(|ch: char| ch != ' ' && !ch.is_ascii_graphic())
                || name.trim() != *name
                || all_names.iter().any(|other| same_words(name, other)))
    })?;
    Some((
        offset,
        format!(
            "the name «{name}» has a letter outside ASCII, a space at an end or the words of another name, and no feature uses it, so it could pass for another name. Use a name of the feature, or write it in ASCII."
        ),
    ))
}

fn lookalike_name(code: &str) -> Option<(usize, String)> {
    let mut offset = 0;
    for word in code.split_inclusive(|ch: char| !(ch.is_alphanumeric() || ch == '_')) {
        let quoted = code[..offset].ends_with('«');
        let alike = word.contains(looks_ascii);
        let mixed = word.contains(|ch: char| ch.is_ascii_alphabetic());
        let whole = !quoted && !word.contains(|ch: char| ch.is_alphabetic() && !looks_ascii(ch));
        if alike && (mixed || whole) {
            return Some((
                offset,
                format!(
                    "the name `{}` has letters of another alphabet that look like ASCII letters, which is not allowed in a project's Lean file. Write it in ASCII.",
                    word.trim_end_matches(|ch: char| !ch.is_alphanumeric())
                ),
            ));
        }
        offset += word.len();
    }
    None
}

/// Characters that change the order in which text is shown, also from inside a comment.
fn reorders(ch: char) -> bool {
    matches!(ch, '\u{202a}'..='\u{202e}' | '\u{2066}'..='\u{2069}')
}

/// Greek, Cyrillic and full-width letters that look like an ASCII letter.
fn looks_ascii(ch: char) -> bool {
    "ΑΒΕΖΗΙΚΜΝΟΡΤΥΧοаеорсухіјѕһԁԛԝӏАВЕКМНОРСТУХІЈЅԌҮı".contains(ch)
        || ('\u{ff21}'..='\u{ff5a}').contains(&ch)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_import_belongs_to_one_library() {
        let root = tempfile::tempdir().expect("project");
        for source in ["Main.lean", "Low/Def.lean", "a/Two.lean", "b/Two.lean"] {
            let path = root.path().join(source);
            fs::create_dir_all(path.parent().expect("parent")).expect("create parent");
            fs::write(path, "").expect("write source");
        }
        let check = |lakefile: &str, module: &str, proves: bool| {
            let packages = [LakePackage {
                dir: root.path().to_path_buf(),
                lib_dir: root.path().join("lib"),
                ir_dir: root.path().join("ir"),
                config: lakefile.parse().expect("toml"),
            }];
            let module = AuditedModule {
                name: module.to_owned(),
                proves,
                declarations: 1,
                imports: Vec::new(),
            };
            let parts = lake_name(&module.name).expect("a name");
            let checked = one_library_each(&[module], &packages, Some("Main"));
            if proves {
                let listed = library_modules(&packages).expect("modules");
                assert_eq!(listed.contains(&parts), checked.is_ok(), "{parts:?}");
            }
            checked
        };
        let library = "[[lean_lib]]\nname = \"Low\"\nglobs = [\"Low.+\"]\n";
        let executables = "[[lean_exe]]\nname = \"low\"\nroot = \"Low.Def\"\n[[lean_exe]]\nname = \"main\"\nroot = \"Main\"\n";
        let two = ["a", "b"].map(|dir| {
            format!("[[lean_lib]]\nname = \"{dir}\"\nsrcDir = \"{dir}\"\nroots = [\"Two\"]\n")
        });
        assert_eq!(check(library, "Low.Def", true), Ok(()));
        assert_eq!(check(executables, "Main", false), Ok(()));
        for (lakefile, module, proves, reason) in [
            (executables, "Low.Def", true, "no library"),
            (executables, "Low.Def", false, "no library"),
            (executables, "Main", true, "no library"),
            (library, "Low.Gone", true, "no library"),
            (two.concat().as_str(), "Two", true, "more than one library"),
        ] {
            let err = check(lakefile, module, proves).expect_err(module);
            assert!(err.contains(reason), "{err}");
        }
    }

    #[test]
    fn text_that_looks_like_other_text_is_found() {
        let block = "-- BEGIN GENERATED TYPES (x)\n  | «оплачено»\n  | «👩\u{200d}💻»\n-- END GENERATED TYPES\n";
        let names: BTreeSet<_> = (names_of_feature(block).expect("valid text"))
            .into_iter()
            .collect();
        assert_eq!(names.len(), 2);
        let all = ["a b".to_owned()].into();
        for (source, expected) in [
            ("def a := 1\n-- x\u{202e}y\n", Some((2, "U+202E"))),
            ("def a := 1\ndef «evаluate» := 2\n", Some((2, "`evаluate`"))),
            ("def Τrue := 2\n", Some((1, "`Τrue`"))),
            ("def f (A Α : Nat) := A\n", Some((1, "`Α`"))),
            ("def «оплачено» := 1\ndef hα₁ := 1 -- evаluate\n", None),
            ("def «👩\u{200d}💻» := 1\n", None),
            ("def «оплaчено» := 1\n", Some((1, "`оплaчено`"))),
            ("def «оплачен» := 1\n", Some((1, "no feature uses it"))),
            ("def «admin » := 1\n", Some((1, "«admin »"))),
            ("def «a  b» := 1\n", Some((1, "«a  b»"))),
            ("theorem «a b» : 1 = 1 := rfl\n", None),
            ("theorem «c  d» : 1 = 1 := rfl\n", None),
            ("def «admin\u{fe00}» := 1\n", Some((1, "U+FE00"))),
            ("def «admin\u{115f}» := 1\n", Some((1, "U+115F"))),
            ("def lımit := 1\n", Some((1, "`lımit`"))),
            ("def s := \"≺\"\ndef t := 1\n", None),
            ("def s := \"evаluate\u{200d}\"\n", None),
            ("def «a\u{200b}» := 1\n", Some((1, "U+200B"))),
        ] {
            let found = misleading_text(source, &names, &all).expect("valid text");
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
        let read = |output: &str| {
            read_records(
                &files,
                output,
                &mut String::new(),
                &mut String::new(),
                &mut Vec::new(),
            )
        };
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
