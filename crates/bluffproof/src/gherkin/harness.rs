use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs;
use std::io::ErrorKind;
use std::ops::Range;
use std::path::{Path, PathBuf};

use serde_json::{Value, json};

use super::compiler::{
    block_offsets, exists_or_symlink, generated_markers, out_of_sync, read_optional,
};
use super::inputs::Constants;
use super::machine::{self, stateful};
use super::ranges::end_inputs;
use super::{FeatureSpec, Fields, KnownWireType, catch_all, go};
use crate::digest::{Algorithm, Digest};
use crate::verify::{InitLanguage, canonical_target};

const RUST: &str = concat!(
    include_str!("templates/parity.rs.txt"),
    include_str!("templates/parity-json.rs.txt"),
    include_str!("templates/parity-end.rs.txt")
);
const PYTHON: &str = include_str!("templates/parity.py.txt");
const TYPESCRIPT: &str = include_str!("templates/parity.ts.txt");
const RUST_SAMPLER: &str = include_str!("templates/parity-sampler.rs.txt");
const RUST_RUNNER: &str = include_str!("templates/parity-runner.rs.txt");
const RUST_PROPTEST_RUNNER: &str = concat!(
    include_str!("templates/parity-proptest.rs.txt"),
    include_str!("templates/parity-runner.rs.txt")
);
const PYTHON_SAMPLER: &str = include_str!("templates/parity-sampler.py.txt");
const PYTHON_HYPOTHESIS_SAMPLER: &str = concat!(
    include_str!("templates/parity-sampler.py.txt"),
    include_str!("templates/parity-hypothesis.py.txt")
);
const PYTHON_RUNNER: &str = include_str!("templates/parity-runner.py.txt");
const TS_RUNNER: &str = include_str!("templates/parity-runner.ts.txt");

/// Generated parity enumerates every input of a boolean and enum domain up to this
/// size, and draws this many samples for every larger or unbounded domain. The templates
/// draw half of them from a fixed seed and half from a seed that is new in each run.
const GENERATED_INPUTS: usize = 1_000;

/// The distinct inputs a sampled domain must reach, when it has that many to offer.
const DISTINCT_FLOOR: usize = 200;

const LANGUAGES: [InitLanguage; 4] = [
    InitLanguage::Rust,
    InitLanguage::TypeScript,
    InitLanguage::Python,
    InitLanguage::Go,
];

/// The file at the root of a project in each of `LANGUAGES`.
pub(crate) const MANIFESTS: [&str; 4] = ["Cargo.toml", "package.json", "pyproject.toml", "go.mod"];

pub(super) fn path_for_slug(root: &Path, slug: &str, language: InitLanguage) -> PathBuf {
    let snake = slug.replace('-', "_");
    root.join(match language {
        InitLanguage::Rust => format!("tests/{snake}_oracle.rs"),
        InitLanguage::TypeScript => format!("tests/{snake}.oracle.test.ts"),
        InitLanguage::Python => format!("tests/test_{snake}_oracle.py"),
        InitLanguage::Go => return go::generated_path(root, slug),
    })
}

pub(super) fn path(root: &Path, feature: &FeatureSpec, language: InitLanguage) -> PathBuf {
    path_for_slug(root, &feature.slug, language)
}

fn required_languages(
    root: &Path,
    config_path: Option<&Path>,
) -> Result<Vec<InitLanguage>, String> {
    if crate::config::Config::load(root, config_path)?
        .is_some_and(|(_, config)| config.suites.is_some())
    {
        return Ok(Vec::new());
    }
    Ok(MANIFESTS
        .into_iter()
        .zip(LANGUAGES)
        .filter_map(|(manifest, language)| root.join(manifest).is_file().then_some(language))
        .collect())
}

pub(super) fn compile_languages(
    root: &Path,
    language: Option<InitLanguage>,
) -> Result<Vec<InitLanguage>, String> {
    let mut languages = required_languages(root, None)?;
    if let Some(language) = language
        && !languages.contains(&language)
    {
        languages.push(language);
    }
    if languages.is_empty() {
        languages = generated_languages(root)?;
    }
    if languages.is_empty() {
        languages.push(crate::verify::bdd_language(root));
    }
    Ok(languages)
}

/// The languages that already have a generated parity test. With a `[suites]` table these are
/// the ones the project tests, so `compile` does not bring back a test somebody deleted.
fn generated_languages(root: &Path) -> Result<Vec<InitLanguage>, String> {
    let tests = root.join("tests");
    let entries = match fs::read_dir(&tests) {
        Ok(entries) => entries,
        Err(err) if matches!(err.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => {
            return Ok(Vec::new());
        }
        Err(err) => return Err(format!("reading {}: {err}", tests.display())),
    };
    let mut found = Vec::new();
    for entry in entries {
        let path = harness_file(
            entry
                .map_err(|err| format!("reading {}: {err}", tests.display()))?
                .path(),
        );
        if let Some(language) = harness_filename_language(&path)
            && !found.contains(&language)
            && fs::read(&path).is_ok_and(|bytes| has_live_harness_marker(&bytes, language))
        {
            found.push(language);
        }
    }
    Ok(LANGUAGES
        .into_iter()
        .filter(|language| found.contains(language))
        .collect())
}

fn missing_markers(path: &Path) -> String {
    format!(
        "{} is missing valid Bluffproof parity markers. Run `bluffproof compile --force-tests`.",
        path.display()
    )
}

pub(super) struct RetiredHarness {
    pub(super) path: PathBuf,
    pub(super) language: InitLanguage,
    pub(super) slug: String,
    pub(super) module: String,
    pub(super) source: String,
}

/// The generated file that an entry of `tests/` stands for. A Go test is in a directory.
fn harness_file(entry: PathBuf) -> PathBuf {
    go::generated_file_in(&entry).unwrap_or(entry)
}

fn harness_filename_language(path: &Path) -> Option<InitLanguage> {
    let name = path.file_name()?.to_str()?;
    if go::is_generated_name(path) {
        Some(InitLanguage::Go)
    } else if name.ends_with("_oracle.rs") {
        Some(InitLanguage::Rust)
    } else if name.ends_with(".oracle.test.ts") {
        Some(InitLanguage::TypeScript)
    } else if name.starts_with("test_") && name.ends_with("_oracle.py") {
        Some(InitLanguage::Python)
    } else {
        None
    }
}

pub(super) fn embedded_slug(source: &str, language: InitLanguage) -> Option<&str> {
    let [header, _] = regions(source, language)?;
    if !blocks_are_live(source, std::slice::from_ref(&header), language) {
        return None;
    }
    for line in source[header].lines() {
        let trimmed = line.trim();
        let slug = match language {
            InitLanguage::Rust => trimmed
                .strip_prefix("const SLUG: &str = \"")
                .and_then(|s| s.strip_suffix("\";")),
            InitLanguage::TypeScript => trimmed
                .strip_prefix("const SLUG = '")
                .and_then(|s| s.strip_suffix("';")),
            InitLanguage::Python => trimmed
                .strip_prefix("SLUG = \"")
                .and_then(|s| s.strip_suffix('"')),
            InitLanguage::Go => trimmed
                .strip_prefix("const paritySlug = \"")
                .and_then(|s| s.strip_suffix('"')),
        };
        if slug.is_some() {
            return slug;
        }
    }
    None
}

pub(super) fn existing_active_languages(root: &Path, feature: &FeatureSpec) -> Vec<InitLanguage> {
    LANGUAGES
        .into_iter()
        .filter(|&language| exists_or_symlink(&path(root, feature, language)))
        .collect()
}

/// The `harness` value the generated parity test of `language` writes in each report row.
pub(crate) fn report_tag(language: InitLanguage) -> &'static str {
    match language {
        InitLanguage::Rust => "rust",
        InitLanguage::TypeScript => "typescript",
        InitLanguage::Python => "python",
        InitLanguage::Go => "go",
    }
}

/// The generated parity tests of `feature`: the report tag of each, and its path.
pub(crate) fn generated_tests(root: &Path, feature: &FeatureSpec) -> Vec<(&'static str, PathBuf)> {
    existing_active_languages(root, feature)
        .into_iter()
        .map(|language| (report_tag(language), path(root, feature, language)))
        .collect()
}

/// Whether `compile` has written a Go test here, or has to. A Go project that has only
/// hand-written specs needs a suite of its own.
pub(crate) fn has_go_tests(root: &Path) -> bool {
    generated_languages(root).is_ok_and(|found| found.contains(&InitLanguage::Go))
        || super::compiler::specs_dir_state(root)
            == super::compiler::SpecsDirState::HasRegularFeatures
}

/// Where the generated adapter of `feature` is, relative to `root`, when there is one: the
/// directory of the Go test, or for a stateful feature the test in any language.
pub(crate) fn adapter_directory(root: &Path, feature: &FeatureSpec) -> Option<String> {
    if feature.machine.is_some() {
        let mut paths = (existing_active_languages(root, feature).into_iter())
            .map(|language| path(root, feature, language));
        let path = paths.next()?;
        return Some(
            path.strip_prefix(root)
                .unwrap_or(&path)
                .display()
                .to_string(),
        );
    }
    let test = go::generated_path(root, &feature.slug);
    test.is_file().then(|| go::directory(&feature.slug))
}

fn has_raw_harness_marker(bytes: &[u8], language: InitLanguage) -> bool {
    let comment = if matches!(language, InitLanguage::Python) {
        "#"
    } else {
        "//"
    };
    // Match on bytes so a non-UTF-8 annotation after the ASCII marker cannot hide it, and skip a
    // leading UTF-8 byte order mark the way `regions` does.
    let bytes = bytes.strip_prefix(UTF8_BOM.as_bytes()).unwrap_or(bytes);
    bytes.split(|&b| b == b'\n').any(|raw_line| {
        let Some(name) = raw_line
            .trim_ascii()
            .strip_prefix(comment.as_bytes())
            .and_then(|s| s.strip_prefix(b" BEGIN GENERATED PARITY HARNESS"))
        else {
            return false;
        };
        name.is_empty() || name.starts_with(b" (")
    })
}

/// A UTF-16 or UTF-32 encoding declared by a byte order mark.
#[derive(Clone, Copy)]
enum WideEncoding {
    Utf32Le,
    Utf32Be,
    Utf16Le,
    Utf16Be,
}

impl WideEncoding {
    fn detect(bytes: &[u8]) -> Option<Self> {
        // The UTF-32LE mark starts with the UTF-16LE one, so it has to be tested first.
        const MARKS: [(&[u8], WideEncoding); 4] = [
            (&[0xFF, 0xFE, 0, 0], WideEncoding::Utf32Le),
            (&[0, 0, 0xFE, 0xFF], WideEncoding::Utf32Be),
            (&[0xFF, 0xFE], WideEncoding::Utf16Le),
            (&[0xFE, 0xFF], WideEncoding::Utf16Be),
        ];
        MARKS
            .into_iter()
            .find_map(|(mark, encoding)| bytes.starts_with(mark).then_some(encoding))
    }

    fn name(self) -> &'static str {
        match self {
            Self::Utf32Le => "UTF-32LE",
            Self::Utf32Be => "UTF-32BE",
            Self::Utf16Le => "UTF-16LE",
            Self::Utf16Be => "UTF-16BE",
        }
    }

    /// Decodes everything after the byte order mark, replacing invalid units, which is enough
    /// to find the ASCII parity markers.
    fn decode_lossy(self, bytes: &[u8]) -> String {
        match self {
            Self::Utf32Le | Self::Utf32Be => bytes[4..]
                .as_chunks::<4>()
                .0
                .iter()
                .map(|&unit| {
                    let code = if matches!(self, Self::Utf32Le) {
                        u32::from_le_bytes(unit)
                    } else {
                        u32::from_be_bytes(unit)
                    };
                    char::from_u32(code).unwrap_or(char::REPLACEMENT_CHARACTER)
                })
                .collect(),
            Self::Utf16Le | Self::Utf16Be => {
                let units = bytes[2..].as_chunks::<2>().0.iter().map(|&unit| {
                    if matches!(self, Self::Utf16Le) {
                        u16::from_le_bytes(unit)
                    } else {
                        u16::from_be_bytes(unit)
                    }
                });
                char::decode_utf16(units)
                    .map(|ch| ch.unwrap_or(char::REPLACEMENT_CHARACTER))
                    .collect()
            }
        }
    }
}

fn has_live_harness_marker(bytes: &[u8], language: InitLanguage) -> bool {
    has_raw_harness_marker(&erase_code_spans_bytes(bytes, language, false), language)
}

pub(super) fn scan_retired_harnesses(
    root: &Path,
    active_slugs: &BTreeSet<&str>,
) -> Result<Vec<RetiredHarness>, String> {
    let tests_dir = root.join("tests");
    match fs::metadata(&tests_dir) {
        Ok(meta) if meta.is_dir() => {}
        Ok(_) => return Ok(Vec::new()),
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(Vec::new()),
        Err(err) => return Err(format!("reading {}: {err}", tests_dir.display())),
    }
    let mut paths: Vec<_> = fs::read_dir(&tests_dir)
        .map_err(|err| format!("reading {}: {err}", tests_dir.display()))?
        .collect::<Result<Vec<_>, _>>()
        .map_err(|err| format!("reading {}: {err}", tests_dir.display()))?
        .into_iter()
        .map(|entry| harness_file(entry.path()))
        .collect();
    paths.sort();
    let mut retired = Vec::new();
    for path in paths {
        let Some(language) = harness_filename_language(&path) else {
            continue;
        };
        if let Some(source) = live_harness_source(&path, language)? {
            retired.extend(retired_harness(root, active_slugs, path, language, source));
        }
    }
    Ok(retired)
}

/// The text of the file at `path`, when it is a file that holds a live parity marker.
fn live_harness_source(path: &Path, language: InitLanguage) -> Result<Option<String>, String> {
    let failed = |err: &dyn std::fmt::Display| format!("reading {}: {err}", path.display());
    let meta = fs::symlink_metadata(path).map_err(|err| failed(&err))?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Ok(None);
    }
    let bytes = fs::read(path).map_err(|err| failed(&err))?;
    // A wide-encoded file is owned only when its decoded text carries a live marker. One that
    // does is refused rather than parsed, since every later step reads UTF-8.
    if let Some(encoding) = WideEncoding::detect(&bytes) {
        if has_live_harness_marker(encoding.decode_lossy(&bytes).as_bytes(), language) {
            return Err(format!(
                "{} is encoded as {}, which hides its parity markers. Convert it to UTF-8, then run the command again.",
                path.display(),
                encoding.name()
            ));
        }
        return Ok(None);
    }
    if !has_live_harness_marker(&bytes, language) {
        return Ok(None);
    }
    String::from_utf8(bytes)
        .map(Some)
        .map_err(|err| failed(&err))
}

/// The harness with the text `source`, when it stands where `compile` puts it and its slug is
/// not in use.
fn retired_harness(
    root: &Path,
    active_slugs: &BTreeSet<&str>,
    path: PathBuf,
    language: InitLanguage,
    source: String,
) -> Option<RetiredHarness> {
    let slug = embedded_slug(&source, language)?.to_owned();
    if active_slugs.contains(slug.as_str()) {
        return None;
    }
    let canonical_or_self =
        |path: &Path| canonical_target(path).unwrap_or_else(|| path.to_path_buf());
    if canonical_or_self(&path) != canonical_or_self(&path_for_slug(root, &slug, language)) {
        return None;
    }
    let module = super::module_name(&slug).ok()?;
    Some(RetiredHarness {
        path,
        language,
        slug,
        module,
        source,
    })
}

/// The files that compile removes when a feature gets a new slug.
pub(super) fn files_of(root: &Path, retired: &RetiredHarness) -> Vec<PathBuf> {
    let mut files = vec![retired.path.clone()];
    if retired.language == InitLanguage::Go {
        let adapter = go::adapter_path(root, &retired.slug);
        files.extend(adapter.exists().then_some(adapter));
    }
    files
}

pub(super) fn orphan_harness_error(root: &Path, retired: &RetiredHarness) -> String {
    let path = match (retired.language, retired.path.parent()) {
        (InitLanguage::Go, Some(directory)) => directory,
        _ => &retired.path,
    };
    let display = path.strip_prefix(root).unwrap_or(path).display();
    format!(
        "{display} is an orphaned generated parity test for slug {:?} without a matching feature in specs/. Delete {display}, then run `bluffproof compile`.",
        retired.slug
    )
}

pub(crate) fn check_no_orphan_harnesses(
    root: &Path,
    active_slugs: &BTreeSet<&str>,
) -> Result<(), String> {
    if let Some(first) = scan_retired_harnesses(root, active_slugs)?.first() {
        return Err(orphan_harness_error(root, first));
    }
    Ok(())
}

pub(super) fn plan_with_fallback(
    root: &Path,
    feature: &FeatureSpec,
    language: InitLanguage,
    force: bool,
    fallback_source: Option<&str>,
) -> Result<(PathBuf, String), String> {
    let path = path(root, feature, language);
    let on_disk = read_optional(&path)?;
    let existing = on_disk.as_deref().or(fallback_source).filter(|_| !force);
    let generated = || render(root, feature, language);
    if language == InitLanguage::Go {
        // The whole file is generated. Only a file that somebody else wrote is kept.
        let own = existing.is_none_or(|source| regions(source, language).is_some());
        return if own {
            Ok((path, generated()))
        } else {
            Err(missing_markers(&path))
        };
    }
    let updated = match existing {
        Some(source) => {
            let [header, footer] =
                regions(source, language).ok_or_else(|| missing_markers(&path))?;
            if !blocks_are_live(source, &[header.clone(), footer.clone()], language) {
                return Err(missing_markers(&path));
            }
            let generated = generated();
            if stateful::is_stateful_test(source) != feature.machine.is_some() {
                return Err(stateful::changed_kind(&path, feature.machine.is_some()));
            }
            let [new_header, new_footer] =
                regions(&generated, language).ok_or("invalid generated parity template")?;
            format!(
                "{}{}{}{}{}",
                &source[..header.start],
                &generated[new_header],
                &source[header.end..footer.start],
                &generated[new_footer],
                &source[footer.end..],
            )
        }
        None => generated(),
    };
    Ok((path, updated))
}

pub(super) fn check(
    root: &Path,
    feature: &FeatureSpec,
    config_path: Option<&Path>,
    extra_language: Option<InitLanguage>,
) -> Result<(), String> {
    let required = required_languages(root, config_path)?;
    for language in LANGUAGES {
        let path = path(root, feature, language);
        let Some(source) = read_optional(&path)? else {
            if required.contains(&language) || extra_language == Some(language) {
                return Err(out_of_sync(&path));
            }
            continue;
        };
        let current = regions(&source, language).ok_or_else(|| missing_markers(&path))?;
        let generated = render(root, feature, language);
        if language == InitLanguage::Go {
            let adapter = go::adapter_path(root, &feature.slug);
            for (current, path) in [(source == generated, &path), (adapter.is_file(), &adapter)] {
                if !current {
                    return Err(out_of_sync(path));
                }
            }
            continue;
        }
        let matched = blocks_are_live(&source, &current, language)
            && regions(&generated, language).is_some_and(|expected| {
                current
                    .into_iter()
                    .zip(expected)
                    .all(|(a, b)| source[a] == generated[b])
            });
        if !matched {
            return Err(out_of_sync(&path));
        }
    }
    Ok(())
}

/// Refuses an adapter that answers from the scaffold or the oracle. Returns a warning for each one
/// that hides errors.
pub(crate) fn check_production_adapters(
    root: &Path,
    features: &[&FeatureSpec],
    config_path: Option<&Path>,
) -> Result<Vec<String>, String> {
    let custom = crate::config::Config::load(root, config_path)?
        .is_some_and(|(_, config)| config.suites.is_some());
    let required = required_languages(root, config_path)?;
    let mut warnings = Vec::new();
    for &feature in features {
        for language in LANGUAGES {
            let path = path(root, feature, language);
            if !(custom && path.exists() || required.contains(&language)) {
                continue;
            }
            warnings.extend(check_production_adapter(root, feature, language, &path)?);
        }
    }
    Ok(warnings)
}

/// Checks one adapter, and returns a warning for each place that hides errors.
fn check_production_adapter(
    root: &Path,
    feature: &FeatureSpec,
    language: InitLanguage,
    path: &Path,
) -> Result<Vec<String>, String> {
    if language == InitLanguage::Go {
        return go::check_adapter(root, feature);
    }
    let source =
        fs::read_to_string(path).map_err(|err| format!("reading {}: {err}", path.display()))?;
    let [header, footer] = regions(&source, language).ok_or_else(|| missing_markers(path))?;
    let unconnected = stateful::unconnected(feature, language);
    if let Some(problem) = scaffold_use(&source, &header, &footer, language, unconnected) {
        return Err(format!("{} {problem}", path.display()));
    }
    let line = catch_all_line(&source, &header, &footer, language);
    let warning = line.map(|line| {
        let shown = path.strip_prefix(root).unwrap_or(path).display();
        format!(
            "{shown}:{line}: this code catches every error, so a crash of the implementation can pass for an answer. Let errors through, because the generated test reports them, or catch only the errors that the rules describe."
        )
    });
    Ok(warning.into_iter().collect())
}

/// The text of a generated test outside its generated blocks, or all of it when it has none.
pub(super) fn adapter_source(source: &str, language: InitLanguage) -> String {
    regions(source, language).map_or_else(
        || source.to_owned(),
        |[header, footer]| {
            let parts = [
                &source[..header.start],
                &source[header.end..footer.start],
                &source[footer.end..],
            ];
            parts.join("\n")
        },
    )
}

/// The first line outside the generated blocks that catches every error.
fn catch_all_line(
    source: &str,
    header: &Range<usize>,
    footer: &Range<usize>,
    language: InitLanguage,
) -> Option<usize> {
    let mut code = erase_comments_and_literals(source, language);
    for generated in [header, footer] {
        for byte in &mut code[generated.clone()] {
            if *byte != b'\n' {
                *byte = b' ';
            }
        }
    }
    let code = std::str::from_utf8(&code).ok()?;
    let at = catch_all::find(code, language)?;
    Some(1 + code[..at].matches('\n').count())
}

/// What the code outside the generated blocks takes from the scaffold or the oracle, which would
/// compare the model with itself. A definition after the last block counts too, because it can
/// replace the one between the blocks.
fn scaffold_use(
    source: &str,
    header: &Range<usize>,
    footer: &Range<usize>,
    language: InitLanguage,
    unconnected: Option<&str>,
) -> Option<&'static str> {
    let code = erase_comments_and_literals(source, language);
    let with_line_comments = erase_code_spans_bytes(source.as_bytes(), language, false);
    let names_oracle_binary = |outside: &Range<usize>| {
        let start = outside.start;
        source[outside.clone()]
            .match_indices("ORACLE_BIN")
            .any(|(at, _)| {
                let line_comment =
                    code[start + at] == b' ' && with_line_comments[start + at] != b' ';
                !line_comment
            })
    };
    let has_token = |outside: &Range<usize>, wanted: &[u8]| {
        code[outside.clone()]
            .split(|byte| !(byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'$')))
            .any(|token| token == wanted)
    };
    let outside = [
        0..header.start,
        header.end..footer.start,
        footer.end..source.len(),
    ];
    let is_unconnected = |name: &str| outside.iter().any(|part| has_token(part, name.as_bytes()));
    if unconnected.is_some_and(is_unconnected) {
        return Some(
            "has an Adapter that is not connected yet, so it does not test your code. Let every method of Adapter call the production implementation.",
        );
    }
    if outside.iter().any(|part| has_token(part, b"SCENARIOS")) {
        return Some(
            "uses the scaffolded SCENARIOS lookup. Replace it in evaluate with a call to the production implementation.",
        );
    }
    outside
        .iter()
        .any(|part| has_token(part, b"Oracle") || names_oracle_binary(part))
        .then_some(
            "uses the oracle outside the generated blocks, so evaluate could return the model's own answer. Call only the production implementation there, and keep other tests that ask the oracle in a file of their own.",
        )
}

pub(crate) fn generated_case_count(feature: &FeatureSpec) -> usize {
    exhaustive_inputs(feature).map_or(GENERATED_INPUTS, |cells| cells.len())
}

/// Every input of a domain made only of booleans, enums, numbers with a range, and objects and
/// optional values of those, when that domain has between 1 and 1,000 values. `None` keeps
/// sampling.
pub(crate) fn exhaustive_inputs(feature: &FeatureSpec) -> Option<Vec<Value>> {
    if feature.machine.is_some() {
        return None;
    }
    let count = finite_input_count(&feature.input)?;
    let cells = enumerate_fields(&feature.input);
    (cells.len() == count).then_some(cells)
}

fn finite_input_count(fields: &Fields) -> Option<usize> {
    let mut size = 1usize;
    for field in fields.values() {
        size = size.checked_mul(finite_type_size(field)?)?;
        if size > GENERATED_INPUTS {
            return None;
        }
    }
    (1..=GENERATED_INPUTS).contains(&size).then_some(size)
}

fn finite_type_size(ty: &KnownWireType) -> Option<usize> {
    match ty {
        KnownWireType::Bool => Some(2),
        KnownWireType::Ranged { range, .. } => range.size(),
        KnownWireType::Enum { variants, .. } => Some(variants.len()).filter(|len| *len > 0),
        KnownWireType::Object { fields, .. } => finite_input_count(fields),
        KnownWireType::Option(inner) => finite_type_size(inner)?.checked_add(1),
        KnownWireType::Nat
        | KnownWireType::Int
        | KnownWireType::String
        | KnownWireType::Array(_) => None,
    }
}

fn enumerate_fields(fields: &Fields) -> Vec<Value> {
    let mut rows = vec![serde_json::Map::new()];
    for (key, ty) in fields {
        let values = enumerate_type(ty);
        let mut next = Vec::with_capacity(rows.len().saturating_mul(values.len()));
        for row in &rows {
            for value in &values {
                let mut copy = row.clone();
                copy.insert(key.clone(), value.clone());
                next.push(copy);
            }
        }
        rows = next;
    }
    rows.into_iter().map(Value::Object).collect()
}

fn enumerate_type(ty: &KnownWireType) -> Vec<Value> {
    match ty {
        KnownWireType::Bool => vec![Value::Bool(false), Value::Bool(true)],
        KnownWireType::Ranged { range, .. } => range.values().collect(),
        KnownWireType::Enum { variants, .. } => variants
            .iter()
            .map(|variant| Value::String(variant.clone()))
            .collect(),
        KnownWireType::Object { fields, .. } => enumerate_fields(fields),
        KnownWireType::Option(inner) => std::iter::once(Value::Null)
            .chain(enumerate_type(inner))
            .collect(),
        KnownWireType::Nat
        | KnownWireType::Int
        | KnownWireType::String
        | KnownWireType::Array(_) => Vec::new(),
    }
}

/// The number of values in a sampled domain, counted up to twice the distinct-input floor.
/// Arrays are sampled up to 15 elements long.
pub(super) fn sampled_domain_size(fields: &Fields) -> usize {
    fields.values().fold(1, |size, field| {
        size.saturating_mul(sampled_type_size(field))
            .min(2 * DISTINCT_FLOOR)
    })
}

fn sampled_type_size(ty: &KnownWireType) -> usize {
    match ty {
        KnownWireType::Bool => 2,
        KnownWireType::Ranged { range, .. } => {
            range.size().unwrap_or(usize::MAX).min(2 * DISTINCT_FLOOR)
        }
        KnownWireType::Enum { variants, .. } => variants.len(),
        KnownWireType::Object { fields, .. } => sampled_domain_size(fields),
        KnownWireType::Nat | KnownWireType::Int | KnownWireType::String => 2 * DISTINCT_FLOOR,
        KnownWireType::Option(inner) => sampled_type_size(inner).saturating_add(1),
        KnownWireType::Array(element) => {
            let element = sampled_type_size(element);
            (0..15).fold(1, |size: usize, _| {
                size.saturating_mul(element)
                    .saturating_add(1)
                    .min(2 * DISTINCT_FLOOR)
            })
        }
    }
}

/// Every input of a domain with at most 64 of them, half of a larger one, and never more than
/// `DISTINCT_FLOOR`, so a random sample of a domain just above the floor cannot fall short.
fn sampled_distinct_floor(fields: &Fields) -> usize {
    let size = sampled_domain_size(fields);
    size.min((size / 2).max(64)).min(DISTINCT_FLOOR)
}

pub(crate) fn min_distinct_bdd_inputs(feature: &FeatureSpec) -> usize {
    if let Some(machine) = &feature.machine {
        return machine::sequences::distinct_floor(machine);
    }
    exhaustive_inputs(feature).map_or_else(
        || sampled_distinct_floor(&feature.input),
        |cells| cells.len(),
    )
}

fn blocks_are_live(source: &str, ranges: &[Range<usize>], language: InitLanguage) -> bool {
    let live = erase_comments_and_literals(source, language);
    ranges.iter().all(|range| {
        live[range.clone()] == erase_comments_and_literals(&source[range.clone()], language)
    })
}

fn erase_comments_and_literals(source: &str, language: InitLanguage) -> Vec<u8> {
    erase_code_spans_bytes(source.as_bytes(), language, true)
}

/// `source` with blanks for its comments, and for its literals too when `literals` is set. Every
/// line stays where it is.
pub(super) fn live_code(source: &str, literals: bool, language: InitLanguage) -> String {
    let code = erase_spans(source.as_bytes(), language, |span| {
        literals || span != Span::Literal
    });
    String::from_utf8_lossy(&code).into_owned()
}

fn erase_code_spans_bytes(
    bytes: &[u8],
    language: InitLanguage,
    mask_line_comments: bool,
) -> Vec<u8> {
    erase_spans(bytes, language, |span| {
        mask_line_comments || span != Span::LineComment
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Span {
    LineComment,
    BlockComment,
    Literal,
}

/// The place after the literal whose text starts at `index`.
fn literal_end(bytes: &[u8], mut index: usize, end: &[u8], escapes: bool) -> usize {
    while index < bytes.len() {
        if bytes[index..].starts_with(end) {
            return index + end.len();
        }
        let escape = escapes && bytes[index] == b'\\' && index + 1 < bytes.len();
        index += if escape { 2 } else { 1 };
    }
    index
}

/// `bytes` with blanks for the spans that `erased` names.
fn erase_spans(bytes: &[u8], language: InitLanguage, erased: impl Fn(Span) -> bool) -> Vec<u8> {
    let mut masked = bytes.to_vec();
    let mut index = 0;
    while index < bytes.len() {
        let start = index;
        let rest = &bytes[index..];
        let python = language == InitLanguage::Python;
        let span;
        if (python && rest.starts_with(b"#")) || (!python && rest.starts_with(b"//")) {
            index += rest
                .iter()
                .position(|byte| *byte == b'\n')
                .unwrap_or(rest.len());
            span = Span::LineComment;
        } else if !python && rest.starts_with(b"/*") {
            index = block_comment_end(bytes, index, language == InitLanguage::Rust);
            span = Span::BlockComment;
        } else if let Some((opening, end, escapes)) = literal_delimiter(bytes, index, language) {
            span = Span::Literal;
            index = literal_end(bytes, index + opening, &end, escapes);
        } else {
            index += 1;
            continue;
        }
        if !erased(span) {
            continue;
        }
        for byte in &mut masked[start..index] {
            if *byte != b'\n' {
                *byte = b' ';
            }
        }
    }
    masked
}

pub(super) fn block_comment_end(bytes: &[u8], mut index: usize, nested: bool) -> usize {
    let mut depth = 1;
    index += 2;
    while index < bytes.len() && depth > 0 {
        if bytes[index..].starts_with(b"*/") {
            depth -= 1;
            index += 2;
        } else if nested && bytes[index..].starts_with(b"/*") {
            depth += 1;
            index += 2;
        } else {
            index += 1;
        }
    }
    index
}

/// How the literal at `index` starts and ends: the length of its opening, its end, and whether a
/// backslash escapes a character.
fn literal_delimiter(
    bytes: &[u8],
    index: usize,
    language: InitLanguage,
) -> Option<(usize, Vec<u8>, bool)> {
    let rest = &bytes[index..];
    let quote = rest[0];
    match language {
        InitLanguage::Rust => raw_rust_string(rest).or_else(|| {
            let is_char =
                quote == b'\'' && (rest.get(2) == Some(&b'\'') || rest.get(1) == Some(&b'\\'));
            (quote == b'"' || is_char).then(|| (1, vec![quote], true))
        }),
        InitLanguage::Python => python_string(bytes, index),
        InitLanguage::Go if quote == b'`' => Some((1, vec![quote], false)),
        InitLanguage::Go => matches!(quote, b'"' | b'\'').then(|| (1, vec![quote], true)),
        InitLanguage::TypeScript => {
            matches!(quote, b'"' | b'\'' | b'`').then(|| (1, vec![quote], true))
        }
    }
}

/// A raw string such as `r#"..."#` at the start of `rest`.
fn raw_rust_string(rest: &[u8]) -> Option<(usize, Vec<u8>, bool)> {
    let hashes = rest
        .strip_prefix(b"r")?
        .iter()
        .take_while(|byte| **byte == b'#')
        .count();
    if rest.get(1 + hashes) != Some(&b'"') {
        return None;
    }
    let mut end = vec![b'#'; 1 + hashes];
    end[0] = b'"';
    Some((2 + hashes, end, false))
}

/// A string at `index` with one or three quotes, and with its prefix, such as `rb"..."`.
fn python_string(bytes: &[u8], index: usize) -> Option<(usize, Vec<u8>, bool)> {
    let rest = &bytes[index..];
    let in_word =
        index > 0 && (bytes[index - 1].is_ascii_alphanumeric() || bytes[index - 1] == b'_');
    let is_prefix = |byte: &&u8| b"rRbBfFuU".contains(byte);
    // A letter inside a word starts no string.
    let prefix = if in_word {
        0
    } else {
        rest.iter().take(2).take_while(is_prefix).count()
    };
    let &quote @ (b'\'' | b'"') = rest.get(prefix)? else {
        return None;
    };
    let quotes = if rest[prefix..].starts_with(&[quote; 3]) {
        3
    } else {
        1
    };
    Some((prefix + quotes, vec![quote; quotes], true))
}

const UTF8_BOM: &str = "\u{FEFF}";

fn regions(source: &str, language: InitLanguage) -> Option<[Range<usize>; 2]> {
    if let Some(rest) = source.strip_prefix(UTF8_BOM) {
        let bom = UTF8_BOM.len();
        return regions(rest, language).map(|ranges| ranges.map(|r| r.start + bom..r.end + bom));
    }
    let comment = if matches!(language, InitLanguage::Python) {
        "#"
    } else {
        "//"
    };
    let markers = generated_markers(source, comment);
    let [
        (super::compiler::Marker::Begin("PARITY HARNESS"), _),
        (super::compiler::Marker::End("PARITY HARNESS"), _),
        (super::compiler::Marker::Begin("PARITY TESTS"), _),
        (super::compiler::Marker::End("PARITY TESTS"), _),
    ] = markers.as_slice()
    else {
        return None;
    };
    block_offsets(&markers)?.try_into().ok()
}

/// Keeps the template lines that fit the types of `feature`. A line can start with `@int@` or
/// `@option@`, which keeps it when the feature has such a type, and with `@no-int@` or
/// `@no-option@`, which keeps it when the feature has none. `@range@` and `@no-range@` do the same
/// for a number with a range. Generated tests of features without these types so hold no code
/// for them.
pub(super) fn typed_lines(feature: &FeatureSpec, template: &str) -> String {
    let (int, option) = (feature.uses_int(), feature.uses_option());
    let ranged = feature.uses(|ty| matches!(ty, KnownWireType::Ranged { .. }));
    let marks = [
        ("@range@", ranged),
        ("@no-range@", !ranged),
        ("@int@", int),
        ("@no-int@", !int),
        ("@option@", option),
        ("@no-option@", !option),
    ];
    let mut out = String::with_capacity(template.len());
    for line in template.split_inclusive('\n') {
        let mut line = line;
        let mut keep = true;
        while let Some((mark, holds)) = marks.iter().find(|(mark, _)| line.starts_with(mark)) {
            keep &= holds;
            line = &line[mark.len()..];
        }
        if keep {
            out.push_str(line);
        }
    }
    out
}

fn render(root: &Path, feature: &FeatureSpec, language: InitLanguage) -> String {
    if let Some(machine) = feature.machine.as_ref()
        && language != InitLanguage::Go
    {
        return stateful::render(root, feature, machine, language);
    }
    let language = match language {
        InitLanguage::Rust => Embedded::Rust,
        InitLanguage::TypeScript => Embedded::TypeScript,
        InitLanguage::Python => Embedded::Python,
        InitLanguage::Go => return go::render(feature),
    };
    render_embedded(root, feature, language)
}

/// The languages whose generated test chooses its inputs and asks the oracle itself.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Embedded {
    Rust,
    TypeScript,
    Python,
}

fn render_embedded(root: &Path, feature: &FeatureSpec, language: Embedded) -> String {
    let template = match language {
        Embedded::Rust => RUST,
        Embedded::TypeScript => TYPESCRIPT,
        Embedded::Python => PYTHON,
    };
    let parts = render_parts(root, feature, language);
    let invalid = rendered_invalid(feature, language);
    let typed = |template: &str| typed_lines(feature, template);
    let template = typed(template);
    let [random_test, sampler, runner, generator] = [
        parts.random_test,
        parts.sampler,
        parts.runner,
        parts.generator,
    ]
    .map(typed);
    // Vitest stops a test after 5 seconds. The test and its shrinking can take longer, and the
    // oracle client has its own time limits.
    let timeout = if parts.imports.contains("from 'vitest'") {
        ", 600_000"
    } else {
        ""
    };
    let replacements = [
        ("@slug@", feature.slug.as_str()),
        ("@schema@", parts.schema.as_str()),
        ("@scenarios@", parts.scenarios.as_str()),
        ("@invalid@", invalid.as_str()),
        ("@imports@", parts.imports),
        ("@random_test@", random_test.as_str()),
        ("@cells@", parts.cells.as_str()),
        ("@guide@", parts.guide.as_str()),
        ("@sampler@", sampler.as_str()),
        ("@runner@", runner.as_str()),
        ("@random_import@", parts.random_import),
        ("@fs_imports@", parts.fs_imports),
        ("@crypto_import@", parts.crypto_import),
        ("@guide_type@", parts.guide_type),
        ("@generator@", generator.as_str()),
        ("@max_safe@", parts.max_safe),
        ("@timeout@", timeout),
    ];
    // Replace placeholders in the template only, since fixtures can contain the same text.
    substitute(&template, &replacements)
}

struct RenderParts {
    schema: String,
    scenarios: String,
    imports: &'static str,
    random_test: &'static str,
    cells: String,
    /// The constants of the feature, which the sampler uses outside `bluffproof verify`.
    guide: String,
    sampler: &'static str,
    runner: &'static str,
    random_import: &'static str,
    fs_imports: &'static str,
    crypto_import: &'static str,
    guide_type: &'static str,
    generator: &'static str,
    max_safe: &'static str,
}

fn render_parts(root: &Path, feature: &FeatureSpec, language: Embedded) -> RenderParts {
    let scenarios: Vec<_> = feature
        .scenarios
        .iter()
        .map(|case| json!([case.input, case.output]))
        .collect();
    let generated = exhaustive_inputs(feature);
    let exhaustive = generated.is_some();
    let cell_json: Vec<String> = generated
        .unwrap_or_default()
        .iter()
        .map(|cell| serde_json::to_string(cell).expect("finite parity cell"))
        .collect();
    let framework = !exhaustive && uses_framework(root, language);
    let (schema, scenarios, imports, random_test) =
        language_fixtures(root, feature, language, &scenarios, framework, exhaustive);
    let (cells, mut sampler, random_import) = cell_placeholders(language, exhaustive, &cell_json);
    if framework && language == Embedded::Python {
        sampler = PYTHON_HYPOTHESIS_SAMPLER;
    }
    let typescript = TypeScriptParts::new(framework, exhaustive);
    RenderParts {
        schema,
        scenarios,
        imports,
        random_test,
        cells,
        guide: if exhaustive {
            String::new()
        } else {
            guide_fixture(feature, language)
        },
        sampler,
        runner: runner_fixture(language, framework, exhaustive),
        random_import,
        fs_imports: typescript.fs_imports,
        crypto_import: typescript.crypto_import,
        guide_type: typescript.guide_type,
        generator: typescript.generator,
        max_safe: typescript.max_safe,
    }
}

fn runner_fixture(language: Embedded, framework: bool, exhaustive: bool) -> &'static str {
    match language {
        _ if exhaustive => "",
        Embedded::Rust if framework => RUST_PROPTEST_RUNNER,
        Embedded::Rust => RUST_RUNNER,
        Embedded::Python => PYTHON_RUNNER,
        Embedded::TypeScript => TS_RUNNER,
    }
}

/// The parts that only the TypeScript template takes, and only for inputs it has to sample.
struct TypeScriptParts {
    fs_imports: &'static str,
    crypto_import: &'static str,
    guide_type: &'static str,
    generator: &'static str,
    max_safe: &'static str,
}

impl TypeScriptParts {
    fn new(framework: bool, exhaustive: bool) -> Self {
        if exhaustive {
            return Self {
                fs_imports: "appendFileSync",
                crypto_import: "",
                guide_type: "",
                generator: "",
                max_safe: "",
            };
        }
        Self {
            fs_imports: "appendFileSync, readFileSync",
            crypto_import: "import { randomInt } from 'node:crypto';\n",
            guide_type: "type InputGuide = { inputs: Json[]; nats: number[]; strings: string[] };\n",
            generator: if framework { TS_ARBITRARY } else { TS_SAMPLE },
            max_safe: "const MAX_SAFE_INT = Number.MAX_SAFE_INTEGER;\n",
        }
    }
}

fn guide_fixture(feature: &FeatureSpec, language: Embedded) -> String {
    let guide = Constants::of_feature(feature)
        .guide(&end_inputs(feature))
        .to_string();
    match language {
        Embedded::Rust => format!("#[rustfmt::skip]\nconst GUIDE: &str = {guide:?};\n"),
        Embedded::TypeScript => format!("const GUIDE: InputGuide = {guide};\n"),
        Embedded::Python => format!("GUIDE = json.loads({})\n", json!(guide)),
    }
}

fn uses_framework(root: &Path, language: Embedded) -> bool {
    match language {
        Embedded::Rust => toml_has_dependency(root, "Cargo.toml", "proptest"),
        Embedded::TypeScript => npm_has_dependency(root, "fast-check"),
        Embedded::Python => python_has_hypothesis(root),
    }
}

fn language_fixtures(
    root: &Path,
    feature: &FeatureSpec,
    language: Embedded,
    scenarios: &[Value],
    framework: bool,
    exhaustive: bool,
) -> (String, String, &'static str, &'static str) {
    match language {
        Embedded::Rust => (
            rust_object(&feature.input),
            rust_scenarios(scenarios),
            if framework {
                "#[rustfmt::skip]\nuse proptest::prelude::any;\n#[rustfmt::skip]\nuse proptest::strategy::{NewTree, Strategy, ValueTree};\n#[rustfmt::skip]\nuse proptest::test_runner::{\n    Config, RngAlgorithm, TestCaseError, TestError, TestRng, TestRunner,\n};\n"
            } else {
                ""
            },
            random_fixture(
                (RUST_EXHAUSTIVE, RUST_PROPTEST, RUST_PRNG),
                framework,
                exhaustive,
            ),
        ),
        Embedded::TypeScript => (
            shape_object(&feature.input).to_string(),
            Value::Array(scenarios.to_vec()).to_string(),
            typescript_imports(root, framework),
            random_fixture(
                (TS_EXHAUSTIVE, TS_FAST_CHECK, TS_PRNG),
                framework,
                exhaustive,
            ),
        ),
        Embedded::Python => (
            json!(shape_object(&feature.input).to_string()).to_string(),
            json!(Value::Array(scenarios.to_vec()).to_string()).to_string(),
            if framework {
                "from hypothesis import HealthCheck, Phase, Verbosity, given, settings\nfrom hypothesis import seed as hypothesis_seed\nfrom hypothesis import strategies as st"
            } else {
                ""
            },
            random_fixture(
                (PY_EXHAUSTIVE, PY_HYPOTHESIS, PY_PRNG),
                framework,
                exhaustive,
            ),
        ),
    }
}

/// The test that goes through every input, or samples them with the framework or without one.
fn random_fixture(
    (every, framework_test, own): (&'static str, &'static str, &'static str),
    framework: bool,
    exhaustive: bool,
) -> &'static str {
    if exhaustive {
        every
    } else if framework {
        framework_test
    } else {
        own
    }
}

pub(super) fn typescript_imports(root: &Path, framework: bool) -> &'static str {
    match (npm_has_dependency(root, "vitest"), framework) {
        (true, true) => "import { test } from 'vitest';\nimport * as fc from 'fast-check';",
        (true, false) => "import { test } from 'vitest';",
        (false, true) => "import { test } from 'node:test';\nimport * as fc from 'fast-check';",
        (false, false) => "import { test } from 'node:test';",
    }
}

fn cell_placeholders(
    language: Embedded,
    exhaustive: bool,
    cell_json: &[String],
) -> (String, &'static str, &'static str) {
    if !exhaustive {
        return (
            String::new(),
            match language {
                Embedded::Rust => RUST_SAMPLER,
                Embedded::Python => PYTHON_SAMPLER,
                Embedded::TypeScript => "",
            },
            "import random\n",
        );
    }
    let cells = match language {
        Embedded::Rust => rust_cells(cell_json),
        Embedded::TypeScript => format!(
            "const CELLS: string[] = {};\nvoid SCHEMA;\n",
            serde_json::to_string(cell_json).expect("finite parity cells")
        ),
        Embedded::Python => format!(
            "CELLS = {}\n",
            serde_json::to_string(cell_json).expect("finite parity cells")
        ),
    };
    let sampler = if language == Embedded::Rust { "\n" } else { "" };
    (cells, sampler, "")
}

fn rendered_invalid(feature: &FeatureSpec, language: Embedded) -> String {
    let invalid = invalid_inputs(feature);
    match language {
        Embedded::Rust => {
            let mut lines = String::new();
            for raw in invalid {
                let _ = writeln!(lines, "    {raw:?},");
            }
            lines
        }
        Embedded::TypeScript => json!(invalid).to_string(),
        Embedded::Python => json!(json!(invalid).to_string()).to_string(),
    }
}

pub(super) fn substitute(template: &str, replacements: &[(&str, &str)]) -> String {
    let mut rest = template;
    let mut output = String::new();
    while let Some((offset, key, value)) = replacements
        .iter()
        .filter_map(|(key, value)| rest.find(key).map(|offset| (offset, key, value)))
        .min_by_key(|(offset, _, _)| *offset)
    {
        output.push_str(&rest[..offset]);
        output.push_str(value);
        rest = &rest[offset + key.len()..];
    }
    output.push_str(rest);
    output
}

/// Names the fields and types of `feature`, so that an adapter made for others is noticed.
pub(crate) fn schema_hash(feature: &FeatureSpec) -> String {
    let schema = if let Some(machine) = &feature.machine {
        let groups = machine.groups();
        let groups = groups
            .iter()
            .map(|(name, fields)| (name.clone(), shape_object(fields)));
        json!({"slug": feature.slug, "machine": groups.collect::<serde_json::Map<_, _>>()})
    } else {
        json!({
            "slug": feature.slug,
            "input": shape_object(&feature.input),
            "output": shape_object(&feature.output),
        })
    };
    let mut digest = Digest::new(Algorithm::Sha256);
    digest.update(schema.to_string().as_bytes());
    format!("sha256:{}", digest.hex())
}

fn shape_object(fields: &Fields) -> Value {
    Value::Object(
        fields
            .iter()
            .map(|(key, ty)| (key.clone(), shape(ty)))
            .collect(),
    )
}

fn shape(ty: &KnownWireType) -> Value {
    match ty {
        KnownWireType::Nat => json!("Nat"),
        KnownWireType::Int => json!("Int"),
        KnownWireType::Ranged { signed, range } => {
            let number = if *signed { "Int" } else { "Nat" };
            json!({"$range": [range.min, range.max], "$of": number})
        }
        KnownWireType::Option(inner) => json!({"$option": shape(inner)}),
        KnownWireType::Bool => json!("Bool"),
        KnownWireType::String => json!("String"),
        KnownWireType::Enum { variants, .. } => json!({"$enum": variants}),
        KnownWireType::Array(element) => json!([shape(element)]),
        KnownWireType::Object { fields, .. } => shape_object(fields),
    }
}

fn rust_cells(cells: &[String]) -> String {
    let mut out = String::from("#[rustfmt::skip]\nconst CELLS: &[&str] = &[\n");
    for cell in cells {
        let _ = writeln!(out, "    {cell:?},");
    }
    out.push_str("];\n");
    out
}

fn rust_object(fields: &Fields) -> String {
    let mut out = String::from("Shape::Object(&[");
    for (key, ty) in fields {
        let _ = write!(out, "({key:?}, {}),", rust_shape(ty));
    }
    out.push_str("])");
    out
}

fn rust_shape(ty: &KnownWireType) -> String {
    match ty {
        KnownWireType::Nat => "Shape::Nat".into(),
        KnownWireType::Int => "Shape::Int".into(),
        KnownWireType::Ranged { signed, range } => {
            let number = if *signed { "Int" } else { "Nat" };
            format!(
                "Shape::Range({}, {}, &Shape::{number})",
                range.min, range.max
            )
        }
        KnownWireType::Option(inner) => format!("Shape::Option(&{})", rust_shape(inner)),
        KnownWireType::Bool => "Shape::Bool".into(),
        KnownWireType::String => "Shape::String".into(),
        KnownWireType::Enum { variants, .. } => format!("Shape::Enum(&{variants:?})"),
        KnownWireType::Array(element) => format!("Shape::Array(&{})", rust_shape(element)),
        KnownWireType::Object { fields, .. } => rust_object(fields),
    }
}

fn rust_scenarios(scenarios: &[Value]) -> String {
    let mut lines = String::new();
    for case in scenarios {
        let input = case[0].to_string();
        let output = case[1].to_string();
        let _ = writeln!(lines, "    ({input:?}, {output:?}),");
    }
    lines
}

pub(crate) fn invalid_inputs(feature: &FeatureSpec) -> Vec<String> {
    if let Some(machine) = &feature.machine {
        return machine::sequences::invalid(feature, machine);
    }
    let input = &feature.scenarios[0].input;
    let mut invalid = vec![String::from("[]")];
    let mut extra = input.clone();
    extra.insert("__unexpected".into(), Value::Null);
    invalid.push(Value::Object(extra).to_string());
    for (field, ty) in &feature.input {
        let mut missing = input.clone();
        missing.remove(field);
        invalid.push(Value::Object(missing).to_string());
        for value in wrong_values(ty) {
            let mut wrong = input.clone();
            wrong.insert(field.clone(), value);
            invalid.push(Value::Object(wrong).to_string());
        }
    }
    invalid
}

pub(super) fn wrong_values(ty: &KnownWireType) -> Vec<Value> {
    match ty {
        KnownWireType::Nat => vec![
            json!(true),
            json!(-1),
            json!(1.5),
            json!(9_007_199_254_740_992_u64),
        ],
        KnownWireType::Int => vec![
            json!(true),
            json!(null),
            json!(1.5),
            json!(-0.0),
            json!(9_007_199_254_740_992_u64),
            json!(-9_007_199_254_740_992_i64),
        ],
        KnownWireType::Ranged { signed, range } => wrong_ranged(*signed, *range),
        // `null` is what an optional value adds to the values of its type.
        KnownWireType::Option(inner) => wrong_values(inner)
            .into_iter()
            .filter(|value| !value.is_null())
            .collect(),
        KnownWireType::Bool => vec![json!(1)],
        KnownWireType::String => vec![json!(false)],
        KnownWireType::Enum { variants, .. } => {
            let mut candidate = "__invalid_enum__".to_owned();
            while variants.contains(&candidate) {
                candidate.push('_');
            }
            vec![json!({"tag": null}), json!(candidate)]
        }
        KnownWireType::Object { fields, .. } => wrong_objects(fields),
        KnownWireType::Array(element) => std::iter::once(json!({}))
            .chain(
                wrong_values(element)
                    .into_iter()
                    .map(|value| json!([value])),
            )
            .collect(),
    }
}

fn wrong_ranged(signed: bool, range: super::ranges::NumberRange) -> Vec<Value> {
    let mut wrong = wrong_values(if signed {
        &KnownWireType::Int
    } else {
        &KnownWireType::Nat
    });
    wrong.extend(range.just_outside(signed));
    wrong
}

fn wrong_objects(fields: &Fields) -> Vec<Value> {
    let mut wrong = vec![json!([])];
    if let Some((key, ty)) = fields.iter().next() {
        let mut object: serde_json::Map<String, Value> = fields
            .iter()
            .map(|(name, ty)| (name.clone(), sample_value(ty)))
            .collect();
        for value in wrong_values(ty) {
            object.insert(key.clone(), value);
            wrong.push(Value::Object(object.clone()));
        }
    }
    // A missing optional value is not the same as `null`.
    for (key, _) in (fields.iter()).filter(|(_, ty)| matches!(ty, KnownWireType::Option(_))) {
        let mut object: serde_json::Map<String, Value> = (fields.iter())
            .map(|(name, ty)| (name.clone(), sample_value(ty)))
            .collect();
        object.remove(key);
        wrong.push(Value::Object(object));
    }
    wrong
}

pub(super) fn sample_value(ty: &KnownWireType) -> Value {
    match ty {
        KnownWireType::Nat | KnownWireType::Int => json!(0),
        KnownWireType::Ranged { range, .. } => json!(range.plainest()),
        KnownWireType::Option(_) => Value::Null,
        KnownWireType::Bool => json!(false),
        KnownWireType::String => json!(""),
        KnownWireType::Enum { variants, .. } => json!(variants[0]),
        KnownWireType::Array(_) => json!([]),
        KnownWireType::Object { fields, .. } => Value::Object(
            fields
                .iter()
                .map(|(field, ty)| (field.clone(), sample_value(ty)))
                .collect(),
        ),
    }
}

fn toml_has_dependency(root: &Path, manifest: &str, dependency: &str) -> bool {
    let Some(value) = fs::read_to_string(root.join(manifest))
        .ok()
        .and_then(|source| source.parse::<toml::Value>().ok())
    else {
        return false;
    };
    ["dev-dependencies", "dependencies"].iter().any(|key| {
        value
            .get(key)
            .and_then(|deps| deps.get(dependency))
            .is_some()
    })
}

pub(crate) fn npm_has_dependency(root: &Path, dependency: &str) -> bool {
    let Some(value) = fs::read(root.join("package.json"))
        .ok()
        .and_then(|source| serde_json::from_slice::<Value>(&source).ok())
    else {
        return false;
    };
    ["devDependencies", "dependencies"]
        .iter()
        .any(|key| value[*key].get(dependency).is_some())
}

fn python_has_hypothesis(root: &Path) -> bool {
    let Some(value) = fs::read_to_string(root.join("pyproject.toml"))
        .ok()
        .and_then(|source| source.parse::<toml::Value>().ok())
    else {
        return false;
    };
    let requirements = |value: &toml::Value| {
        value.as_array().is_some_and(|requirements| {
            requirements
                .iter()
                .filter_map(toml::Value::as_str)
                .any(|requirement| {
                    requirement
                        .trim()
                        .split(|c: char| !c.is_ascii_alphanumeric() && !"-_".contains(c))
                        .next()
                        .is_some_and(|name| name.eq_ignore_ascii_case("hypothesis"))
                })
        })
    };
    let groups = |value: &toml::Value| {
        value
            .as_table()
            .is_some_and(|groups| groups.values().any(requirements))
    };
    let project = value.get("project");
    project
        .and_then(|project| project.get("dependencies"))
        .is_some_and(requirements)
        || project
            .and_then(|project| project.get("optional-dependencies"))
            .is_some_and(groups)
        || value.get("dependency-groups").is_some_and(groups)
}

const RUST_PRNG: &str = r"    let guide = InputGuide::load();
    let fresh = fresh_parity_seed();
    for input in &guide.inputs {
        if compare(&mut oracle, input, report.as_mut()).is_err() {
            fail_parity(&mut oracle, input, fresh);
        }
    }
    for start in [0, fresh] {
        for offset in 0..500 {
            let input = InputSampler::draw(&guide, start << 32 | offset);
            if compare(&mut oracle, &input, report.as_mut()).is_err() {
                fail_parity(&mut oracle, &input, fresh);
            }
        }
    }";
const RUST_PROPTEST: &str = r#"    let guide = InputGuide::load();
    let fresh = fresh_parity_seed();
    for input in &guide.inputs {
        if compare(&mut oracle, input, report.as_mut()).is_err() {
            fail_parity(&mut oracle, input, fresh);
        }
    }
    for start in [0, fresh] {
        let config = Config {
            cases: 500,
            failure_persistence: None,
            max_shrink_iters: 10_000,
            ..Config::default()
        };
        let mut bytes = [0; 32];
        bytes[..8].copy_from_slice(&start.to_le_bytes());
        let rng = TestRng::from_seed(RngAlgorithm::ChaCha, &bytes);
        let mut runner = TestRunner::new_with_rng(config, rng);
        let state = std::cell::RefCell::new((&mut oracle, &mut report, false));
        let result = without_panic_output(|| runner.run(&ParityInputs(&guide), |input| {
            let (oracle, report, broken) = &mut *state.borrow_mut();
            // Once the oracle itself has failed, end the run without more queries.
            if std::mem::replace(broken, true) {
                return Ok(());
            }
            let result = compare(oracle, &input, report.as_mut()).map_err(TestCaseError::fail);
            *broken = false;
            result
        }));
        let broken = state.borrow().2;
        match result {
            Ok(()) => {}
            Err(TestError::Fail(_, input)) if !broken => fail_parity(&mut oracle, &input, fresh),
            Err(error) => panic!("{error}"),
        }
    }"#;
const TS_SAMPLE: &str = concat!(
    include_str!("templates/parity-guide.ts.txt"),
    include_str!("templates/parity-sample.ts.txt")
);
const TS_ARBITRARY: &str = concat!(
    include_str!("templates/parity-guide.ts.txt"),
    include_str!("templates/parity-arbitrary.ts.txt")
);
const TS_PRNG: &str = r"    const guide = loadInputGuide();
    const seed = freshParitySeed();
    for (const input of guide.inputs) {
      if (await mismatch(input, true)) await failParity(input, seed);
    }
    for (const start of [0, seed]) {
      for (let offset = 0; offset < 500; offset++) {
        const input = sampleInput(SCHEMA, randomBelow(start, offset), guide);
        if (await mismatch(input, true)) await failParity(input, seed);
      }
    }";
const TS_FAST_CHECK: &str = r"    const guide = loadInputGuide();
    const seed = freshParitySeed();
    for (const input of guide.inputs) {
      if (await mismatch(input, true)) await failParity(input, seed);
    }
    for (const start of [0, seed]) {
      let broken: unknown;
      const failing: Json[] = [];
      const agrees = fc.asyncProperty(relatedInputs(guide), async (input) => {
        // Once the oracle itself has failed, end the run without more queries.
        if (broken) return true;
        try {
          if (!(await mismatch(input, true))) return true;
          failing.push(input);
          return false;
        } catch (error) {
          broken = error;
          return true;
        }
      });
      try {
        await fc.assert(agrees, { numRuns: 500, seed: start });
      } catch (error) {
        // fast-check goes on only from an input that fails, so the last one is the smallest.
        const smallest = failing.at(-1);
        if (smallest === undefined) throw error;
        await failParity(smallest, seed);
      }
      if (broken) throw broken;
    }";
const PY_PRNG: &str = r#"        guide = load_input_guide()
        fresh = fresh_parity_seed()
        for value in guide["inputs"]:
            if self.mismatch(value, record=True):
                self.fail_with(value, fresh)
        for start in (0, fresh):
            for offset in range(500):
                below = random.Random(start << 32 | offset).randrange
                value = sample_input(SCHEMA, below, guide, [], [])
                if self.mismatch(value, record=True):
                    self.fail_with(value, fresh)"#;
const PY_HYPOTHESIS: &str = r#"        guide = load_input_guide()
        fresh = fresh_parity_seed()
        for value in guide["inputs"]:
            if self.mismatch(value, record=True):
                self.fail_with(value, fresh)
        state = {"compared": 0}

        @settings(max_examples=500, deadline=None, database=None, verbosity=Verbosity.quiet,
                  phases=(Phase.generate, Phase.shrink), report_multiple_bugs=False,
                  suppress_health_check=list(HealthCheck))
        @given(parity_inputs(guide))
        def check(value):
            # Once the oracle itself has failed, end the run without more queries.
            if "broken" in state:
                return
            state["compared"] += 1
            try:
                message = self.mismatch(value, record=True)
            except Exception as error:
                state["broken"] = error
                return
            if message:
                state["failing"] = value
                raise AssertionError(message)

        for start in (0, fresh):
            try:
                hypothesis_seed(start)(check)()
            except Exception:
                if not state.keys() & {"broken", "failing"}:
                    raise
            if "broken" in state:
                raise state["broken"]
            if "failing" in state:
                self.fail_with(state["failing"], fresh)
        # Hypothesis stops early when a small domain runs out of new inputs.
        for offset in range(state["compared"], 1000):
            value = sample_input(SCHEMA, random.Random(offset).randrange, guide, [], [])
            if self.mismatch(value, record=True):
                self.fail_with(value, fresh)"#;
const RUST_EXHAUSTIVE: &str = r#"    let _ = SCHEMA;
    for raw in CELLS {
        let input = Json::parse(raw).expect("generated parity cell");
        compare(&mut oracle, &input, report.as_mut()).unwrap_or_else(|message| panic!("{message}"));
    }"#;
const TS_EXHAUSTIVE: &str = r"    for (const raw of CELLS) {
      const message = await mismatch(JSON.parse(raw) as Json, true);
      if (message) throw new Error(message);
    }";
const PY_EXHAUSTIVE: &str = r"        for raw in CELLS:
            message = self.mismatch(json.loads(raw), record=True)
            if message:
                self.fail(message)";

#[cfg(test)]
mod tests {
    use std::process::Command;

    use super::super::Scenario;
    use super::*;

    #[test]
    fn a_leading_byte_order_mark_does_not_hide_harness_markers() {
        let source = format!(
            "{UTF8_BOM}// BEGIN GENERATED PARITY HARNESS\nconst SLUG: &str = \"01-x\";\n// END GENERATED PARITY HARNESS\nfn user() {{}}\n// BEGIN GENERATED PARITY TESTS\n// END GENERATED PARITY TESTS\n"
        );
        assert!(has_raw_harness_marker(
            source.as_bytes(),
            InitLanguage::Rust
        ));
        let [header, footer] = regions(&source, InitLanguage::Rust).expect("regions after BOM");
        assert!(source[header].contains("const SLUG"));
        assert!(source[..footer.start].contains("fn user()"));
        assert!(source.starts_with(UTF8_BOM));
    }

    #[test]
    fn the_scaffold_and_the_oracle_are_found_anywhere_outside_the_generated_blocks() {
        for (language, comment) in [
            (InitLanguage::Rust, "//"),
            (InitLanguage::TypeScript, "//"),
            (InitLanguage::Python, "#"),
        ] {
            let problem = |before: &str, between: &str, after: &str| {
                let source = format!(
                    "{before}\n{comment} BEGIN GENERATED PARITY HARNESS\nSCENARIOS Oracle\n{comment} END GENERATED PARITY HARNESS\n{between}\n{comment} BEGIN GENERATED PARITY TESTS\nSCENARIOS Oracle\n{comment} END GENERATED PARITY TESTS\n{after}\n"
                );
                let [header, footer] = regions(&source, language).expect("generated blocks");
                scaffold_use(&source, &header, &footer, language, None)
            };
            let connected =
                format!("evaluate(input) {comment} not SCENARIOS, Oracle or BLUFFPROOF_ORACLE_BIN");
            assert_eq!(problem("", &connected, "ORACLES"), None);
            for (code, expected) in [
                ("evaluate = SCENARIOS", "scaffolded SCENARIOS lookup"),
                ("Oracle(x)", "uses the oracle outside"),
                ("env(\"BLUFFPROOF_ORACLE_BIN\")", "uses the oracle outside"),
                ("env(\"LEAN_ORACLE_BIN\")", "uses the oracle outside"),
            ] {
                for found in [
                    problem(code, &connected, ""),
                    problem("", code, ""),
                    problem("", &connected, code),
                ] {
                    assert!(
                        found.is_some_and(|found| found.contains(expected)),
                        "{code}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_catch_all_counts_only_outside_the_generated_blocks() {
        let line = |generated: &str, between: &str| {
            let source = format!(
                "# except:\n# BEGIN GENERATED PARITY HARNESS\n{generated}\n# END GENERATED PARITY HARNESS\n{between}\n# BEGIN GENERATED PARITY TESTS\n{generated}\n# END GENERATED PARITY TESTS\n"
            );
            let [header, footer] = regions(&source, InitLanguage::Python).expect("blocks");
            catch_all_line(&source, &header, &footer, InitLanguage::Python)
        };
        let hides = "try:\n    x\nexcept Exception:\n    pass";
        assert_eq!(line(hides, "y = 'except Exception:'"), None);
        assert_eq!(line("", hides), Some(7));
    }

    #[test]
    fn wide_encoded_harnesses_are_refused_with_their_encoding() {
        let body = "// BEGIN GENERATED PARITY HARNESS\nconst SLUG = '01-x';\n";
        let utf16 =
            |unit: fn(u16) -> [u8; 2]| -> Vec<u8> { body.encode_utf16().flat_map(unit).collect() };
        let utf32 = |unit: fn(u32) -> [u8; 4]| -> Vec<u8> {
            body.chars().flat_map(|c| unit(u32::from(c))).collect()
        };
        let cases: [(&[u8], Vec<u8>, &str); 4] = [
            (&[0xFF, 0xFE, 0, 0], utf32(u32::to_le_bytes), "UTF-32LE"),
            (&[0, 0, 0xFE, 0xFF], utf32(u32::to_be_bytes), "UTF-32BE"),
            (&[0xFF, 0xFE], utf16(u16::to_le_bytes), "UTF-16LE"),
            (&[0xFE, 0xFF], utf16(u16::to_be_bytes), "UTF-16BE"),
        ];
        for (bom, encoded, name) in cases {
            let dir = tempfile::tempdir().expect("bom dir");
            fs::create_dir(dir.path().join("tests")).expect("tests dir");
            fs::write(
                dir.path().join("tests/01_x.oracle.test.ts"),
                [bom, encoded.as_slice()].concat(),
            )
            .expect("harness");
            let Err(err) = scan_retired_harnesses(dir.path(), &BTreeSet::new()) else {
                panic!("{name} harness was not refused");
            };
            assert!(err.contains(name), "{name}: {err}");
            assert!(err.contains("01_x.oracle.test.ts"), "{err}");
        }
    }

    #[test]
    fn wide_encoded_files_without_markers_are_not_owned() {
        let body = "import { test } from 'vitest';\n// BEGIN GENERATED PARITY HARNESSES\ntest('x', () => {});\n";
        let utf16 =
            |unit: fn(u16) -> [u8; 2]| -> Vec<u8> { body.encode_utf16().flat_map(unit).collect() };
        let utf32 = |unit: fn(u32) -> [u8; 4]| -> Vec<u8> {
            body.chars().flat_map(|c| unit(u32::from(c))).collect()
        };
        let cases: [(&[u8], Vec<u8>); 4] = [
            (&[0xFF, 0xFE, 0, 0], utf32(u32::to_le_bytes)),
            (&[0, 0, 0xFE, 0xFF], utf32(u32::to_be_bytes)),
            (&[0xFF, 0xFE], utf16(u16::to_le_bytes)),
            (&[0xFE, 0xFF], utf16(u16::to_be_bytes)),
        ];
        for (bom, encoded) in cases {
            let dir = tempfile::tempdir().expect("bom dir");
            fs::create_dir(dir.path().join("tests")).expect("tests dir");
            fs::write(
                dir.path().join("tests/hand_written.oracle.test.ts"),
                [bom, encoded.as_slice()].concat(),
            )
            .expect("hand-written test");
            let retired = scan_retired_harnesses(dir.path(), &BTreeSet::new()).expect("not owned");
            assert!(retired.is_empty(), "{bom:?}");
        }
    }

    #[test]
    fn harness_marker_with_non_utf8_annotation_is_recognized() {
        let mut latin1 = b"import json\n# BEGIN GENERATED PARITY HARNESS (caf".to_vec();
        latin1.extend_from_slice(&[0xE9, b')', b'\n']);
        assert!(has_raw_harness_marker(&latin1, InitLanguage::Python));
        assert!(has_raw_harness_marker(
            "// BEGIN GENERATED PARITY HARNESS (café)\n".as_bytes(),
            InitLanguage::Rust
        ));
        assert!(!has_raw_harness_marker(
            b"# BEGIN GENERATED PARITY HARNESSES\n",
            InitLanguage::Python
        ));
    }

    fn bools(names: &[&str]) -> Fields {
        names
            .iter()
            .map(|name| ((*name).to_owned(), KnownWireType::Bool))
            .collect()
    }

    fn spec(input: Fields) -> FeatureSpec {
        let mut scenario_input = serde_json::Map::new();
        for (key, ty) in &input {
            scenario_input.insert(key.clone(), sample_value(ty));
        }
        let mut output = serde_json::Map::new();
        output.insert("ok".into(), Value::Bool(true));
        FeatureSpec {
            slug: "01-flags".into(),
            module: "Flags".into(),
            rules: Vec::new(),
            scenarios: vec![Scenario {
                line: 1,
                lines: super::super::StepLines::default(),
                title: "Sample".into(),
                input: scenario_input,
                output,
                commands: Vec::new(),
            }],
            input,
            output: Fields::new(),
            machine: None,
            lines: super::super::SourceLines::default(),
            declared: std::collections::BTreeMap::new(),
            ranges: std::collections::BTreeMap::new(),
        }
    }

    fn enumeration(names: &[&str]) -> KnownWireType {
        KnownWireType::Enum {
            name: "Word".into(),
            variants: names.iter().map(|name| (*name).to_owned()).collect(),
        }
    }

    fn optional(ty: KnownWireType) -> KnownWireType {
        KnownWireType::Option(Box::new(ty))
    }

    /// An `Int` and an optional value in every kind of place.
    fn signed_and_optional() -> Fields {
        let owner = Fields::from([
            ("age".to_owned(), optional(KnownWireType::Nat)),
            ("debt".to_owned(), KnownWireType::Int),
        ]);
        Fields::from([
            ("delta".to_owned(), KnownWireType::Int),
            ("mood".to_owned(), optional(enumeration(&["good", "bad"]))),
            (
                "notes".to_owned(),
                KnownWireType::Array(Box::new(optional(KnownWireType::String))),
            ),
            (
                "owner".to_owned(),
                optional(KnownWireType::Object {
                    type_name: "Owner".into(),
                    fields: owner,
                }),
            ),
        ])
    }

    fn cell_text(cells: &[Value]) -> Vec<String> {
        cells
            .iter()
            .map(|cell| serde_json::to_string(cell).expect("cell"))
            .collect()
    }

    #[test]
    fn exhaustive_domains_list_every_boolean_and_enum_cell_until_1000() {
        let two = exhaustive_inputs(&spec(bools(&["a", "b"]))).expect("four cells");
        assert_eq!(
            cell_text(&two),
            [
                r#"{"a":false,"b":false}"#,
                r#"{"a":false,"b":true}"#,
                r#"{"a":true,"b":false}"#,
                r#"{"a":true,"b":true}"#,
            ]
        );
        assert_eq!(min_distinct_bdd_inputs(&spec(bools(&["a", "b"]))), 4);
        assert_eq!(generated_case_count(&spec(bools(&["a", "b"]))), 4);

        let mut nested = Fields::new();
        nested.insert("p".into(), KnownWireType::Bool);
        let mut outer = bools(&["flag"]);
        outer.insert(
            "box".into(),
            KnownWireType::Object {
                type_name: "Box".into(),
                fields: nested,
            },
        );
        assert_eq!(exhaustive_inputs(&spec(outer)).expect("nested").len(), 4);

        assert_eq!(
            exhaustive_inputs(&spec(Fields::new()))
                .expect("empty object")
                .len(),
            1
        );
        let seven = cell_text(
            &exhaustive_inputs(&spec(bools(&["a", "b", "c", "d", "e", "f", "g"]))).expect("128"),
        );
        assert_eq!(seven.len(), 128);
        assert_eq!(seven.iter().collect::<BTreeSet<_>>().len(), 128);
        assert_eq!(
            generated_case_count(&spec(bools(&["a", "b", "c", "d", "e", "f", "g"]))),
            128
        );
        assert_eq!(generated_case_count(&spec(bools(&["ready"]))), 2);

        let mut thousand = Fields::new();
        for name in ["a", "b", "c"] {
            let variants: Vec<_> = (0..10).map(|index| format!("{name}{index}")).collect();
            thousand.insert(
                name.into(),
                KnownWireType::Enum {
                    name: name.into(),
                    variants,
                },
            );
        }
        let cells = exhaustive_inputs(&spec(thousand.clone())).expect("1000");
        assert_eq!(cells.len(), 1_000);
        assert_eq!(
            cell_text(&cells).into_iter().collect::<BTreeSet<_>>().len(),
            1_000
        );
        thousand.insert("d".into(), KnownWireType::Bool);
        assert!(exhaustive_inputs(&spec(thousand)).is_none());
        assert_eq!(
            min_distinct_bdd_inputs(&spec({
                let mut wide = Fields::new();
                wide.insert("d".into(), KnownWireType::Bool);
                wide.insert("n".into(), KnownWireType::Nat);
                wide
            })),
            200
        );
        let mut unbounded = Fields::new();
        unbounded.insert("n".into(), KnownWireType::Nat);
        unbounded.insert("s".into(), KnownWireType::String);
        unbounded.insert(
            "xs".into(),
            KnownWireType::Array(Box::new(KnownWireType::Bool)),
        );
        assert!(exhaustive_inputs(&spec(unbounded.clone())).is_none());
        assert_eq!(min_distinct_bdd_inputs(&spec(unbounded)), 200);
        assert_eq!(
            generated_case_count(&spec(bools(&[
                "a", "b", "c", "d", "e", "f", "g", "h", "i", "j"
            ]))),
            1_000
        );
        assert_eq!(
            min_distinct_bdd_inputs(&spec(bools(&[
                "a", "b", "c", "d", "e", "f", "g", "h", "i", "j"
            ]))),
            200
        );
        let mut quoted = Fields::new();
        quoted.insert("word".into(), enumeration(&[r#"a"b"#, r"c\d"]));
        let quoted_cells = exhaustive_inputs(&spec(quoted)).expect("quoted enum");
        assert_eq!(
            cell_text(&quoted_cells),
            [r#"{"word":"a\"b"}"#, r#"{"word":"c\\d"}"#]
        );
    }

    #[test]
    fn an_optional_value_of_a_finite_type_stays_finite() {
        let mut fields = bools(&["active"]);
        fields.insert("mood".into(), optional(enumeration(&["good", "bad"])));
        assert_eq!(
            cell_text(&exhaustive_inputs(&spec(fields.clone())).expect("6 inputs")),
            [
                r#"{"active":false,"mood":null}"#,
                r#"{"active":false,"mood":"good"}"#,
                r#"{"active":false,"mood":"bad"}"#,
                r#"{"active":true,"mood":null}"#,
                r#"{"active":true,"mood":"good"}"#,
                r#"{"active":true,"mood":"bad"}"#,
            ]
        );
        assert_eq!(min_distinct_bdd_inputs(&spec(fields.clone())), 6);
        fields.insert("note".into(), optional(KnownWireType::String));
        assert!(exhaustive_inputs(&spec(fields)).is_none());
        for ty in [KnownWireType::Int, optional(KnownWireType::Int)] {
            let fields = Fields::from([("delta".to_owned(), ty)]);
            assert!(exhaustive_inputs(&spec(fields.clone())).is_none());
            assert_eq!(min_distinct_bdd_inputs(&spec(fields)), 200);
        }
    }

    #[test]
    fn invalid_inputs_cover_the_edges_of_signed_and_optional_values() {
        let invalid = invalid_inputs(&spec(signed_and_optional()));
        let base = r#""mood":null,"notes":[],"owner":null}"#;
        for delta in [
            "null",
            "true",
            "1.5",
            "-0.0",
            "9007199254740992",
            "-9007199254740992",
        ] {
            let expected = format!("{{\"delta\":{delta},{base}");
            assert!(invalid.contains(&expected), "{expected}: {invalid:#?}");
        }
        for expected in [
            // A missing optional field, at the top and inside an object.
            r#"{"delta":0,"notes":[],"owner":null}"#,
            r#"{"delta":0,"mood":null,"notes":[],"owner":{"debt":0}}"#,
            r#"{"delta":0,"mood":"__invalid_enum__","notes":[],"owner":null}"#,
            r#"{"delta":0,"mood":null,"notes":[false],"owner":null}"#,
            r#"{"delta":0,"mood":null,"notes":[],"owner":[]}"#,
        ] {
            assert!(invalid.contains(&expected.to_owned()), "{invalid:#?}");
        }
        assert!(
            !invalid.contains(&format!("{{\"delta\":0,{base}")),
            "null is a value of an optional field"
        );
    }

    #[test]
    fn generated_tests_hold_code_only_for_the_types_they_use() {
        let bare = tempfile::tempdir().expect("render directory");
        let nat = || Fields::from([("n".to_owned(), KnownWireType::Nat)]);
        for language in LANGUAGES {
            let plain = render(bare.path(), &spec(nat()), language);
            for absent in [
                "Int'", "\"Int\"", "Int(i64)", "Null", "$option", "@int@", "@no-",
            ] {
                assert!(!plain.contains(absent), "{absent}: {plain}");
            }
            let typed = render(bare.path(), &spec(signed_and_optional()), language);
            for mark in ["@int@", "@no-int@", "@option@", "@no-option@"] {
                assert!(!typed.contains(mark), "{mark}: {typed}");
            }
        }
    }

    #[test]
    fn rendered_harnesses_enumerate_small_domains_and_keep_sampling_the_rest() {
        let flags = spec(bools(&["a", "b", "c", "d", "e", "f", "g"]));
        let expected = cell_text(&exhaustive_inputs(&flags).expect("128"));
        assert_eq!(expected.len(), 128);
        let root = tempfile::tempdir().expect("render dir");
        fs::write(
            root.path().join("Cargo.toml"),
            "[dev-dependencies]\nproptest = \"1\"\n",
        )
        .expect("proptest manifest");
        fs::write(
            root.path().join("package.json"),
            "{\"devDependencies\":{\"fast-check\":\"*\",\"vitest\":\"*\"}}\n",
        )
        .expect("fast-check manifest");
        fs::write(
            root.path().join("pyproject.toml"),
            "[project]\ndependencies = [\"hypothesis>=6\"]\n",
        )
        .expect("hypothesis manifest");

        let mut embedded = None;
        for language in [
            InitLanguage::Rust,
            InitLanguage::TypeScript,
            InitLanguage::Python,
        ] {
            let source = render(root.path(), &flags, language);
            assert_eq!(
                source.contains("}, 600_000);"),
                language == InitLanguage::TypeScript,
                "Vitest must not stop the test after its default 5 seconds"
            );
            assert!(
                !source.contains("numRuns")
                    && !source.contains("cases: 500")
                    && !source.contains("max_examples")
                    && !source.contains("GUIDE")
                    && !source.contains("fn sample")
                    && !source.contains("def sample")
                    && !source.contains("function sample")
                    && !source.contains("function arbitrary"),
                "{language:?}"
            );
            assert!(
                source.contains("for raw in CELLS") || source.contains("for (const raw of CELLS)"),
                "{language:?}"
            );
            if language == InitLanguage::TypeScript {
                assert!(!source.contains("MAX_SAFE_INT"), "{source}");
            }
            let literal = match language {
                InitLanguage::Rust => {
                    for cell in &expected {
                        assert!(source.contains(&format!("    {cell:?},")), "{cell}");
                    }
                    continue;
                }
                InitLanguage::TypeScript => {
                    let rest = source
                        .split_once("const CELLS: string[] = ")
                        .expect("ts cells")
                        .1;
                    rest.split_once(";\n").expect("ts cells end").0.to_owned()
                }
                InitLanguage::Python => {
                    let rest = source.split_once("CELLS = ").expect("py cells").1;
                    rest.split_once('\n').expect("py cells end").0.to_owned()
                }
                InitLanguage::Go => unreachable!("a Go test holds no inputs"),
            };
            match &embedded {
                None => embedded = Some(literal),
                Some(previous) => assert_eq!(previous, &literal),
            }
        }
        let literal = embedded.expect("cell literal");
        let parsed = Command::new("python3")
            .arg("-c")
            .arg(format!(
                "import json; cells = {literal}; assert len(cells) == len(set(cells)) == 128; print(json.dumps(cells))"
            ))
            .output()
            .expect("python3");
        assert!(parsed.status.success(), "{parsed:?}");
        let round_trip: Vec<String> = serde_json::from_slice(&parsed.stdout).expect("python cells");
        assert_eq!(round_trip, expected);

        let mut numeric = Fields::new();
        numeric.insert("value".into(), KnownWireType::Nat);
        let numeric = spec(numeric);
        let rust = render(root.path(), &numeric, InitLanguage::Rust);
        assert!(rust.contains("cases: 500"));
        assert!(!rust.contains("const CELLS"));
        let typescript = render(root.path(), &numeric, InitLanguage::TypeScript);
        assert!(typescript.contains("numRuns: 500, seed: start"));
        assert!(typescript.contains("function arbitrary"));
        assert!(typescript.contains("const MAX_SAFE_INT = Number.MAX_SAFE_INTEGER;"));
        let python = render(root.path(), &numeric, InitLanguage::Python);
        assert!(python.contains("max_examples=500"));
        assert!(python.contains("import random\n"));
        assert!(python.contains("def sample"));
    }

    #[test]
    fn generated_names_leave_room_for_the_adapter_import() {
        let root = tempfile::tempdir().expect("render dir");
        let mut fields = Fields::new();
        fields.insert("value".into(), KnownWireType::Nat);
        let feature = spec(fields);
        for with_libraries in [false, true] {
            if with_libraries {
                for (name, manifest) in [
                    ("Cargo.toml", "[dev-dependencies]\nproptest = \"1\"\n"),
                    ("package.json", r#"{"devDependencies":{"fast-check":"4"}}"#),
                    (
                        "pyproject.toml",
                        "[project]\ndependencies = [\"hypothesis\"]\n",
                    ),
                ] {
                    fs::write(root.path().join(name), manifest).expect("write manifest");
                }
            }
            // An adapter imports the production function next to these definitions, so none of them
            // may take a name that function is likely to have.
            let names = [
                "clamp", "fail", "inputs", "limit", "random", "related", "sample", "seed",
                "shorter",
            ];
            for language in [
                InitLanguage::Rust,
                InitLanguage::TypeScript,
                InitLanguage::Python,
            ] {
                let source = render(root.path(), &feature, language);
                for name in names {
                    for keyword in ["fn", "def", "function", "async function", "const"] {
                        for end in ["(", "<", " ", ":"] {
                            let definition = format!("\n{keyword} {name}{end}");
                            assert!(!source.contains(&definition), "{definition}");
                        }
                    }
                }
            }
        }
    }

    fn generated_rust(source: &str) -> String {
        let [header, footer] = regions(source, InitLanguage::Rust).expect("rust markers");
        format!("{}{}", &source[header], &source[footer])
    }

    fn assert_rustfmt_keeps_generated_rust(source: &str) {
        let dir = tempfile::tempdir().expect("rustfmt directory");
        let path = dir.path().join("adapter.rs");
        fs::write(&path, source).expect("write adapter");
        let check = Command::new("rustfmt")
            .args(["--edition", "2024", "--check"])
            .arg(&path)
            .output()
            .expect("rustfmt --check");
        assert!(
            check.status.success(),
            "rustfmt --check\n{}{}",
            String::from_utf8_lossy(&check.stdout),
            String::from_utf8_lossy(&check.stderr)
        );
        let narrow = dir.path().join("narrow.rs");
        fs::write(&narrow, source).expect("write narrow copy");
        let formatted = Command::new("rustfmt")
            .args([
                "--edition",
                "2024",
                "--config",
                "max_width=40,imports_granularity=Crate",
            ])
            .arg(&narrow)
            .output()
            .expect("narrow rustfmt");
        assert!(
            formatted.status.success(),
            "narrow rustfmt\n{}",
            String::from_utf8_lossy(&formatted.stderr)
        );
        let after = fs::read_to_string(&narrow).expect("read formatted adapter");
        assert_eq!(generated_rust(source), generated_rust(&after));
    }

    #[test]
    fn generated_rust_adapters_pass_strict_clippy_and_keep_rustfmt_output() {
        let bare = tempfile::tempdir().expect("render directory");
        let exhaustive = render(bare.path(), &spec(bools(&["a", "b"])), InitLanguage::Rust);
        let mut numeric = Fields::new();
        numeric.insert("value".into(), KnownWireType::Nat);
        let sampled = render(bare.path(), &spec(numeric), InitLanguage::Rust);
        assert!(sampled.contains("fn sample"));
        assert!(!exhaustive.contains("fn sample"));
        let proptest_root = tempfile::tempdir().expect("proptest render directory");
        fs::write(
            proptest_root.path().join("Cargo.toml"),
            "[dev-dependencies]\nproptest = \"1\"\n",
        )
        .expect("proptest manifest");
        let mut numeric = Fields::new();
        numeric.insert("value".into(), KnownWireType::Nat);
        let with_proptest = render(proptest_root.path(), &spec(numeric), InitLanguage::Rust);
        assert!(with_proptest.contains("TestRunner"));
        let typed = spec(signed_and_optional());
        let typed_with_proptest = render(proptest_root.path(), &typed, InitLanguage::Rust);
        let typed = render(bare.path(), &typed, InitLanguage::Rust);
        for source in [
            &exhaustive,
            &sampled,
            &with_proptest,
            &typed,
            &typed_with_proptest,
        ] {
            assert!(source.contains("clippy::expect_used"), "{source}");
            assert!(source.contains("clippy::panic"), "{source}");
            assert_rustfmt_keeps_generated_rust(source);
        }

        let project = tempfile::tempdir().expect("clippy project");
        fs::write(
            project.path().join("Cargo.toml"),
            "[package]\nname = \"generated-adapter\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n",
        )
        .expect("manifest");
        fs::create_dir(project.path().join("src")).expect("src");
        fs::write(project.path().join("src/lib.rs"), "").expect("lib");
        fs::create_dir(project.path().join("tests")).expect("tests");
        fs::write(
            project.path().join("tests/exhaustive_oracle.rs"),
            &exhaustive,
        )
        .expect("exhaustive adapter");
        fs::write(project.path().join("tests/sampled_oracle.rs"), &sampled)
            .expect("sampled adapter");
        fs::write(project.path().join("tests/typed_oracle.rs"), &typed).expect("typed adapter");
        let clippy = Command::new("cargo")
            .current_dir(project.path())
            .args([
                "clippy",
                "--offline",
                "--all-targets",
                "--",
                "-D",
                "clippy::expect_used",
                "-D",
                "clippy::panic",
                "-D",
                "warnings",
            ])
            .output()
            .expect("cargo clippy");
        assert!(
            clippy.status.success(),
            "cargo clippy\n{}{}",
            String::from_utf8_lossy(&clippy.stdout),
            String::from_utf8_lossy(&clippy.stderr)
        );

        let feature = spec(bools(&["ready"]));
        let preserved = tempfile::tempdir().expect("preserve directory");
        let generated = render(preserved.path(), &feature, InitLanguage::Rust);
        let path = path(preserved.path(), &feature, InitLanguage::Rust);
        fs::create_dir_all(path.parent().expect("tests parent")).expect("tests");
        fs::write(&path, format!("#![allow(dead_code)]\n{generated}")).expect("prefixed adapter");
        let (_, updated) =
            plan_with_fallback(preserved.path(), &feature, InitLanguage::Rust, false, None)
                .expect("preserve the prefix");
        assert!(updated.starts_with("#![allow(dead_code)]\n// BEGIN GENERATED PARITY HARNESS\n"));
        assert_eq!(generated_rust(&generated), generated_rust(&updated));
    }
}
