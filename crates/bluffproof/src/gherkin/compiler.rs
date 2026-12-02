use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::io::ErrorKind;
use std::ops::Range;
use std::path::{Path, PathBuf};

use serde_json::Value;

use super::{FeatureSpec, Fields, KnownWireType, parse_feature};
use crate::agents;
use crate::lean_audit::{
    bdd_rules, bdd_theorem_rules, check_bdd_theorems, extract_theorems_and_examples, line_offsets,
    require_bdd_rule_coverage, strip_lean_comments, strip_lean_comments_and_literals,
};
use crate::verify::{
    DEFAULT_LEAN_TOOLCHAIN, EMPTY_LAKE_MANIFEST, InitLanguage, LAKEFILE_TEMPLATE,
    ORACLE_WIRE_TEMPLATE, canonical_target, create_dir_all_for, is_valid_slug, render_dispatch_arm,
    render_main_lean_template, strip_numeric_prefix, write_new_file,
};

const TYPES_BEGIN: &str =
    "-- BEGIN GENERATED TYPES (do not edit; regenerate with: bluffproof compile)";
const TYPES_END: &str = "-- END GENERATED TYPES";
const WIRE_BEGIN: &str =
    "-- BEGIN GENERATED WIRE (do not edit; regenerate with: bluffproof compile)";
const WIRE_END: &str = "-- END GENERATED WIRE";
const EXAMPLES_BEGIN: &str =
    "-- BEGIN GENERATED EXAMPLES (do not edit; regenerate with: bluffproof compile)";
const EXAMPLES_END: &str = "-- END GENERATED EXAMPLES";

#[derive(Default)]
pub(crate) struct CompileOptions {
    pub(crate) features: Vec<PathBuf>,
    pub(crate) language: Option<InitLanguage>,
    pub(crate) check: bool,
    pub(crate) no_agents: bool,
    pub(crate) force_tests: bool,
}

pub(crate) fn run_compile(root: &Path, opts: &CompileOptions) -> i32 {
    if let Err(message) = compile(root, opts) {
        eprintln!("error: {message}");
        return 1;
    }
    0
}

fn compile(root: &Path, opts: &CompileOptions) -> Result<(), String> {
    let paths = if opts.features.is_empty() {
        discover_features(root)?
    } else {
        opts.features.clone()
    };
    let features = paths
        .iter()
        .map(|path| read_feature(path))
        .collect::<Result<Vec<_>, _>>()?;
    let languages = super::harness::compile_languages(root, opts.language)?;
    let mut outputs = BTreeSet::new();
    let mut routes = BTreeMap::new();
    for feature in &features {
        let module = &feature.module;
        if module.to_ascii_lowercase().ends_with("check")
            || module.eq_ignore_ascii_case("OracleWire")
        {
            return Err(format!("reserved Lean module name {module}"));
        }
        let tests = languages
            .iter()
            .map(|language| super::harness::path(root, feature, *language));
        for path in [spec_path(root, feature), check_path(root, feature)]
            .into_iter()
            .chain(tests)
        {
            let target = canonical_target(&path).unwrap_or_else(|| path.clone());
            if !outputs.insert(target.to_string_lossy().to_ascii_lowercase()) {
                return Err(format!(
                    "multiple feature files share output path {}",
                    path.display()
                ));
            }
        }
        for route in [feature.slug.as_str(), strip_numeric_prefix(&feature.slug)] {
            if let Some(other) = routes.insert(route, &feature.module)
                && other != &feature.module
            {
                return Err(format!("multiple features share oracle route {route:?}"));
            }
        }
    }

    if opts.check {
        for feature in &features {
            let source = check_generated(root, feature, None)?;
            let matched = bdd_theorem_rules(&source, &feature.module, &feature.rules)?;
            require_bdd_rule_coverage(&feature.rules, &matched)
                .map_err(|error| format!("{}: {error}", spec_path(root, feature).display()))?;
        }
        return Ok(());
    }

    if features.is_empty() {
        return if opts.no_agents {
            Ok(())
        } else {
            agents::install(root, false)
        };
    }
    let mut files = plan_wire_project(root, &features)?;
    for feature in &features {
        files.extend(plan_spec(root, feature)?);
        for language in &languages {
            files.push(super::harness::plan(
                root,
                feature,
                *language,
                opts.force_tests,
            )?);
        }
    }
    let installation = (!opts.no_agents)
        .then(|| agents::plan_install(root))
        .transpose()?;
    for (path, content) in files {
        write_if_changed(&path, &content)?;
    }
    if let Some(installation) = installation {
        installation.apply()?;
    }
    Ok(())
}

pub(crate) fn init_bdd(
    root: &Path,
    slug: Option<&str>,
    from: Option<&Path>,
    opts: &CompileOptions,
) -> Result<(), String> {
    let (feature, source) = if let Some(path) = from {
        let source = read(path)?;
        let feature = parse_feature(
            slug.or_else(|| path.file_stem().and_then(|s| s.to_str())),
            &source,
        )
        .map_err(|err| format!("{}: {err}", path.display()))?;
        if slug.is_some_and(|slug| slug != feature.slug) {
            return Err(format!(
                "the requested slug differs from @slug({})",
                feature.slug
            ));
        }
        (feature, source)
    } else {
        let slug = slug.ok_or("--bdd requires a slug or --name <slug>")?;
        let source = format!(
            "@slug({slug})\nFeature: {}\n\n  Rule: The result equals the input value\n\n    Scenario: Identity round trip\n      Given value is 3\n      When the input is evaluated\n      Then result is 3\n",
            super::module_name(slug)?
        );
        (parse_feature(Some(slug), &source)?, source)
    };
    let path = root.join(format!("specs/{}.feature", feature.slug));
    create_dir_all_for(&path)?;
    if !write_new_file(&path, &source)? && from.is_some() && read(&path)? != source {
        return Err(format!(
            "refusing to overwrite existing feature {}.",
            path.display()
        ));
    }
    if !["Cargo.toml", "package.json", "pyproject.toml"]
        .iter()
        .any(|name| root.join(name).is_file())
    {
        init_test_project(
            root,
            &feature.slug,
            opts.language.unwrap_or(InitLanguage::Rust),
        )?;
    }
    let opts = CompileOptions {
        features: vec![path],
        ..*opts
    };
    compile(root, &opts)
}

fn init_test_project(root: &Path, slug: &str, language: InitLanguage) -> Result<(), String> {
    let name = format!("bdd-{slug}");
    match language {
        InitLanguage::Rust => {
            write_new_file(
                &root.join("Cargo.toml"),
                &format!(
                    "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\nrust-version = \"1.88\"\npublish = false\n"
                ),
            )?;
            write_new_file(
                &root.join("Cargo.lock"),
                &format!("version = 4\n\n[[package]]\nname = \"{name}\"\nversion = \"0.1.0\"\n"),
            )?;
            let lib = root.join("src/lib.rs");
            create_dir_all_for(&lib)?;
            write_new_file(&lib, "")?;
        }
        InitLanguage::TypeScript => {
            write_new_file(
                &root.join("package.json"),
                &format!("{{\"name\":\"{name}\",\"private\":true,\"type\":\"module\"}}\n"),
            )?;
        }
        InitLanguage::Python => {
            write_new_file(
                &root.join("pyproject.toml"),
                &format!("[project]\nname = \"{name}\"\nversion = \"0.1.0\"\n"),
            )?;
        }
    }
    Ok(())
}

pub(crate) fn has_features(root: &Path) -> bool {
    discover_features(root).is_ok_and(|files| !files.is_empty())
}

fn discover_features(root: &Path) -> Result<Vec<PathBuf>, String> {
    let directory = root.join("specs");
    let entries = match fs::read_dir(&directory) {
        Ok(entries) => entries,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(Vec::new()),
        Err(err) => return Err(format!("reading {}: {err}", directory.display())),
    };
    let mut files = Vec::new();
    for entry in entries {
        let path = entry.map_err(|err| err.to_string())?.path();
        if path.extension().is_some_and(|ext| ext == "feature") && path.is_file() {
            files.push(path);
        }
    }
    files.sort();
    Ok(files)
}

fn read_feature(path: &Path) -> Result<FeatureSpec, String> {
    let slug_hint = path.file_stem().and_then(|s| s.to_str());
    parse_feature(slug_hint, &read(path)?).map_err(|err| format!("{}: {err}", path.display()))
}

pub(crate) struct CheckedFeatures {
    pub(crate) features: Vec<FeatureSpec>,
    pub(crate) type_ranges: BTreeMap<String, (usize, usize)>,
}

pub(crate) fn verify_features(
    root: &Path,
    filter: Option<&str>,
    config_path: Option<&Path>,
) -> Result<CheckedFeatures, String> {
    let mut features = Vec::new();
    let mut type_ranges = BTreeMap::new();
    let filter = filter.map(str::to_ascii_lowercase);
    for path in discover_features(root)? {
        let feature = match read_feature(&path) {
            Ok(feature) => feature,
            Err(_)
                if filter.as_ref().is_some_and(|needle| {
                    path.file_stem()
                        .and_then(|s| s.to_str())
                        .and_then(|s| super::module_name(s).ok())
                        .is_some_and(|module| {
                            !format!("Specs.{module}")
                                .to_ascii_lowercase()
                                .contains(needle)
                        })
                }) =>
            {
                continue;
            }
            Err(err) => return Err(err),
        };
        if filter.as_ref().is_some_and(|needle| {
            !format!("Specs.{}", feature.module)
                .to_ascii_lowercase()
                .contains(needle)
        }) {
            continue;
        }
        let source = check_generated(root, &feature, config_path)?;
        check_bdd_theorems(&source, &feature.module, &feature.rules)
            .map_err(|err| format!("formal/Specs/{}.lean: {err}", feature.module))?;
        let types = generated_type_line_range(&source)
            .ok_or_else(|| out_of_sync(&spec_path(root, &feature)))?;
        type_ranges.insert(format!("Specs.{}", feature.module), types);
        features.push(feature);
    }
    Ok(CheckedFeatures {
        features,
        type_ranges,
    })
}

fn spec_path(root: &Path, feature: &FeatureSpec) -> PathBuf {
    root.join(format!("formal/Specs/{}.lean", feature.module))
}

fn check_path(root: &Path, feature: &FeatureSpec) -> PathBuf {
    root.join(format!("formal/Specs/{}Check.lean", feature.module))
}

fn read(path: &Path) -> Result<String, String> {
    fs::read_to_string(path).map_err(|err| format!("reading {}: {err}", path.display()))
}

fn check_generated(
    root: &Path,
    feature: &FeatureSpec,
    config_path: Option<&Path>,
) -> Result<String, String> {
    let path = spec_path(root, feature);
    let source = read(&path).map_err(|err| format!("{err}. Run `bluffproof compile`."))?;
    let types = render_types(feature);
    let wire = render_wire(feature);
    let examples = render_examples(feature)?;
    let blocks = [types.as_str(), wire.as_str(), examples.as_str()];
    let stripped = strip_lean_comments_and_literals(&source)?;
    let (_, examples_found) = extract_theorems_and_examples(&stripped);
    if !regions(&source).is_some_and(|ranges| {
        ranges
            .iter()
            .zip(blocks)
            .all(|(range, expected)| source[range.clone()] == *expected)
            && blocks_are_live(&source, &stripped, &ranges).unwrap_or(false)
            && blocks_in_namespace(&source, &stripped, &feature.module)
    }) || examples_found < feature.scenarios.len()
    {
        return Err(out_of_sync(&path));
    }
    if shadows_evaluate(&source, &stripped)? {
        return Err(format!(
            "{} shadows the generated evaluate reference with a notation",
            path.display()
        ));
    }
    let wire = root.join("formal/Specs/OracleWire.lean");
    if read_optional(&wire)?.as_deref() != Some(ORACLE_WIRE_TEMPLATE) {
        return Err(out_of_sync(&wire));
    }
    check_entrypoints(root, feature)?;
    super::harness::check(root, feature, config_path)?;
    Ok(source)
}

fn shadows_evaluate(source: &str, stripped: &str) -> Result<bool, String> {
    let notation_commands = line_offsets(stripped)
        .filter_map(|(offset, line)| {
            let start = line.trim_start();
            if start.is_empty() {
                return None;
            }
            let mut body = &stripped[offset + line.len() - start.len()..];
            while let Some(block) = body.strip_prefix('@') {
                let end = crate::lean_audit::square_bracket_end(block)?;
                body = block[end..].trim_start();
            }
            let body = body.trim_start();
            let body = ["local", "scoped"]
                .iter()
                .find_map(|prefix| {
                    body.strip_prefix(prefix)
                        .filter(|tail| tail.starts_with(char::is_whitespace))
                })
                .unwrap_or(body)
                .trim_start();
            let keyword = body
                .split(|ch: char| ch.is_whitespace() || ch == ':')
                .next();
            matches!(
                keyword,
                Some("notation" | "infix" | "infixl" | "infixr" | "prefix" | "postfix")
            )
            .then_some(stripped.len() - body.len())
        })
        .collect::<Vec<_>>();
    if notation_commands.is_empty() {
        return Ok(false);
    }
    let source = strip_lean_comments(source)?;
    Ok(notation_commands.into_iter().any(|offset| {
        stripped[offset..].find("=>").is_some_and(|end| {
            source[offset..offset + end]
                .split('"')
                .skip(1)
                .step_by(2)
                .any(|literal| literal.trim() == "evaluate")
        })
    }))
}

fn check_entrypoints(root: &Path, feature: &FeatureSpec) -> Result<(), String> {
    let lakefile = root.join("formal/lakefile.toml");
    if read_optional(&lakefile)?
        .is_none_or(|source| source.trim_end() != LAKEFILE_TEMPLATE.trim_end())
    {
        return Err(out_of_sync(&lakefile));
    }

    let specs = root.join("formal/Specs.lean");
    let source = strip_lean_comments(&read(&specs)?)?;
    let modules: Vec<_> = significant_lines(&source).map(str::trim).collect();
    if !modules.iter().all(|line| spec_import(line).is_some())
        || !modules.contains(&"import Specs.OracleWire")
        || !modules.contains(&format!("import Specs.{}", feature.module).as_str())
        || !modules.contains(&format!("import Specs.{}Check", feature.module).as_str())
    {
        return Err(out_of_sync(&specs));
    }

    let main = root.join("formal/Main.lean");
    let source = strip_lean_comments(&read(&main)?)?;
    let lines: Vec<_> = significant_lines(&source).collect();
    let Some(dispatch) = main_dispatch(&lines) else {
        return Err(out_of_sync(&main));
    };
    let expected = dispatch.render();
    if !dispatch.modules.contains(&feature.module.as_str())
        || !dispatch.arms.contains(&dispatch_arm(feature).as_str())
        || !lines.into_iter().eq(significant_lines(&expected))
    {
        return Err(out_of_sync(&main));
    }
    Ok(())
}

fn significant_lines(source: &str) -> impl Iterator<Item = &str> {
    source
        .lines()
        .map(str::trim_end)
        .filter(|line| !line.trim().is_empty())
}

fn spec_import(line: &str) -> Option<&str> {
    line.strip_prefix("import Specs.")
        .filter(|module| is_module_ident(module))
}

fn is_module_ident(name: &str) -> bool {
    let mut chars = name.chars();
    chars
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == '_')
        && chars.all(|ch| ch.is_ascii_alphanumeric() || matches!(ch, '_' | '\''))
}

struct MainDispatch<'a> {
    modules: Vec<&'a str>,
    arms: Vec<&'a str>,
}

impl MainDispatch<'_> {
    fn render(&self) -> String {
        render_main_lean_template(
            &self.arms.join("\n  "),
            &self.modules.join("\nimport Specs."),
        )
    }
}

fn main_dispatch<'a>(lines: &[&'a str]) -> Option<MainDispatch<'a>> {
    let modules: Vec<_> = lines
        .iter()
        .take_while(|line| line.starts_with("import "))
        .filter_map(|line| spec_import(line))
        .filter(|module| *module != "OracleWire")
        .collect();
    if modules.is_empty() {
        return None;
    }
    let start = lines.iter().position(|line| *line == "  match slug with")? + 1;
    let mut routes = BTreeSet::new();
    let mut arms = Vec::new();
    for &line in lines.get(start..)? {
        let Some(arm) = line.strip_prefix("  | \"") else {
            break;
        };
        let (patterns, module) = arm.split_once(" => Specs.")?;
        let module = module.strip_suffix(".evalWireJson inputJson")?;
        if !modules.contains(&module) {
            return None;
        }
        for (index, route) in patterns.split(" | ").enumerate() {
            let route = if index == 0 {
                route
            } else {
                route.strip_prefix('"')?
            };
            let route = route.strip_suffix('"')?;
            if !is_valid_slug(route) || !routes.insert(route) {
                return None;
            }
        }
        arms.push(line.strip_prefix("  ")?);
    }
    Some(MainDispatch { modules, arms })
}

pub(super) fn out_of_sync(path: &Path) -> String {
    format!(
        "{} is out of sync. Run `bluffproof compile`.",
        path.display()
    )
}

fn regions(source: &str) -> Option<[Range<usize>; 3]> {
    let markers = generated_markers(source, "--");
    let [types, wire, examples] = block_offsets(&markers)?.try_into().ok()?;
    for (range, begin, end) in [
        (&types, TYPES_BEGIN, TYPES_END),
        (&wire, WIRE_BEGIN, WIRE_END),
        (&examples, EXAMPLES_BEGIN, EXAMPLES_END),
    ] {
        let mut lines = source[range.clone()].lines();
        if lines.next()?.trim_start() != begin || lines.next_back()?.trim_start() != end {
            return None;
        }
    }
    Some([types, wire, examples])
}

pub(crate) fn generated_type_line_range(source: &str) -> Option<(usize, usize)> {
    let [types, _, _] = regions(source)?;
    let start = source[..types.start].lines().count() + 1;
    let end = start + source[types].lines().count() - 1;
    Some((start, end))
}

fn blocks_in_namespace(source: &str, stripped: &str, module: &str) -> bool {
    let namespace = format!("Specs.{module}");
    let mut scopes = Vec::new();
    for (raw, live) in source.lines().zip(stripped.lines()) {
        if [
            TYPES_BEGIN,
            TYPES_END,
            WIRE_BEGIN,
            WIRE_END,
            EXAMPLES_BEGIN,
            EXAMPLES_END,
        ]
        .contains(&raw.trim())
            && scopes != [("namespace", Some(namespace.as_str()))]
        {
            return false;
        }
        let mut words = live.split_whitespace();
        let command = words.next();
        let name = words.next();
        match (command, name) {
            (Some(kind @ ("namespace" | "section" | "mutual")), name) => {
                if words.next().is_some() || (kind == "mutual" && name.is_some()) {
                    return false;
                }
                scopes.push((kind, name));
            }
            (Some("public" | "noncomputable"), Some("section")) => {
                scopes.push(("section", words.next()));
                if words.next().is_some() {
                    return false;
                }
            }
            (Some("end"), name)
                if words.next().is_some()
                    || scopes
                        .pop()
                        .is_none_or(|(_, open)| name.is_some() && name != open) =>
            {
                return false;
            }
            _ => {}
        }
    }
    scopes.is_empty()
}

#[derive(Clone, Copy)]
pub(super) enum Marker<'a> {
    Begin(&'a str),
    End(&'a str),
}

pub(super) fn generated_markers<'a>(
    source: &'a str,
    comment: &str,
) -> Vec<(Marker<'a>, Range<usize>)> {
    line_offsets(source)
        .filter_map(|(offset, line)| {
            let marker = line.trim().strip_prefix(comment)?.strip_prefix(' ')?;
            let marker = if let Some(name) = marker.strip_prefix("BEGIN GENERATED ") {
                Marker::Begin(name.split_once(" (").map_or(name, |(name, _)| name))
            } else {
                Marker::End(marker.strip_prefix("END GENERATED ")?)
            };
            Some((marker, offset..offset + line.len()))
        })
        .collect()
}

pub(super) fn block_offsets(markers: &[(Marker<'_>, Range<usize>)]) -> Option<Vec<Range<usize>>> {
    let (pairs, remainder) = markers.as_chunks::<2>();
    if !remainder.is_empty() {
        return None;
    }
    pairs
        .iter()
        .map(|[(first, start), (last, finish)]| {
            let (Marker::Begin(begin), Marker::End(end)) = (first, last) else {
                return None;
            };
            (begin == end).then_some(start.start..finish.end)
        })
        .collect()
}

pub(crate) fn protected_blocks(source: &str) -> Result<Option<Vec<&str>>, String> {
    let Some(ranges) = block_offsets(&generated_markers(source, "--")) else {
        return Ok(None);
    };
    let stripped = strip_lean_comments_and_literals(source)?;
    if !blocks_are_live(source, &stripped, &ranges)? {
        return Ok(None);
    }
    Ok(Some(
        ranges.into_iter().map(|range| &source[range]).collect(),
    ))
}

fn blocks_are_live(source: &str, stripped: &str, ranges: &[Range<usize>]) -> Result<bool, String> {
    for range in ranges {
        if stripped.get(range.clone())
            != Some(&strip_lean_comments_and_literals(&source[range.clone()])?)
        {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(crate) fn has_generated_markers(source: &str) -> bool {
    !generated_markers(source, "--").is_empty()
}

fn legacy_regions(source: &str) -> Result<Option<(&str, &str, &str, &str)>, String> {
    let markers = generated_markers(source, "--");
    if !matches!(
        markers.as_slice(),
        [
            (Marker::Begin("TYPES AND WIRE"), _),
            (Marker::End("TYPES AND WIRE"), _),
            (Marker::Begin("EXAMPLES"), _),
            (Marker::End("EXAMPLES"), _)
        ]
    ) {
        return Ok(None);
    }
    let Some(ranges) = block_offsets(&markers) else {
        return Ok(None);
    };
    let [types, examples] = ranges.as_slice() else {
        return Ok(None);
    };
    let stripped = strip_lean_comments_and_literals(source)?;
    if !blocks_are_live(source, &stripped, &ranges)? {
        return Ok(None);
    }
    let gap = types.end..examples.start;
    let Some((end, _)) = line_offsets(&stripped[gap.clone()])
        .filter(|(_, line)| !line.trim().is_empty())
        .last()
        .filter(|(_, line)| line.trim() == "end")
    else {
        return Ok(None);
    };
    let end = gap.start + end;
    let line = stripped[end..gap.end].lines().next().unwrap_or_default();
    let closing = line
        .find("end")
        .ok_or("cannot locate the legacy mutual end")?
        + end;
    Ok(Some((
        &source[..types.start],
        &source[types.end..closing],
        &source[closing + "end".len()..examples.start],
        &source[examples.end..],
    )))
}

fn plan_spec(root: &Path, feature: &FeatureSpec) -> Result<[(PathBuf, String); 2], String> {
    let path = spec_path(root, feature);
    let source = match fs::read_to_string(&path) {
        Ok(existing) => {
            let (prefix, model, between, tail) =
                if let Some([types, wire, examples]) = regions(&existing) {
                    (
                        &existing[..types.start],
                        &existing[types.end..wire.start],
                        &existing[wire.end..examples.start],
                        &existing[examples.end..],
                    )
                } else {
                    legacy_regions(&existing)?.ok_or_else(|| out_of_sync(&path))?
                };
            let tail = append_rules(feature, tail, &existing)?;
            format!(
                "{prefix}{}{model}{}{between}{}{tail}",
                render_types(feature),
                render_wire(feature),
                render_examples(feature)?,
            )
        }
        Err(err) if err.kind() == ErrorKind::NotFound => {
            let module = &feature.module;
            let prelude = format!(
                "import Lean.Data.Json\nimport Specs.OracleWire\n\nnamespace Specs.{module}\n\nopen Lean (FromJson Json ToJson)\n\n"
            );
            let tail = append_rules(feature, &format!("\nend Specs.{module}\n"), "")?;
            format!(
                "{prelude}{}{}{}{}{tail}",
                render_types(feature),
                render_stub(feature)?,
                render_wire(feature),
                render_examples(feature)?
            )
        }
        Err(err) => return Err(format!("reading {}: {err}", path.display())),
    };

    let stripped = strip_lean_comments_and_literals(&source)?;
    let positions = regions(&source).ok_or_else(|| out_of_sync(&path))?;
    if !blocks_are_live(&source, &stripped, &positions)?
        || !blocks_in_namespace(&source, &stripped, &feature.module)
    {
        return Err(format!(
            "{} has generated regions inside a Lean comment, literal, or unexpected scope",
            path.display()
        ));
    }
    let (theorems, _) = extract_theorems_and_examples(&stripped);
    let mut check = format!("import Specs.{}\n\n", feature.module);
    for theorem in theorems {
        let _ = writeln!(check, "#print axioms {theorem}");
    }
    let check_path = check_path(root, feature);
    read_optional(&check_path)?;
    Ok([(path, source), (check_path, check)])
}

fn append_rules(feature: &FeatureSpec, tail: &str, existing: &str) -> Result<String, String> {
    let covered = bdd_theorem_rules(existing, &feature.module, &feature.rules)?;
    let mut stubs = String::new();
    for (index, title, name) in bdd_rules(&feature.rules) {
        if covered.contains(&index) {
            continue;
        }
        let _ = write!(
            stubs,
            "\n-- Rule {index}: {title}\ntheorem {name} (input : SpecInput) :\n    evaluate input = evaluate input := by\n  sorry\n"
        );
    }
    if stubs.is_empty() {
        return Ok(tail.to_owned());
    }
    let end = format!("end Specs.{}", feature.module);
    let pos = tail
        .match_indices(&end)
        .filter(|(index, _)| {
            (*index == 0 || tail.as_bytes()[index - 1] == b'\n')
                && tail[*index..]
                    .lines()
                    .next()
                    .is_some_and(|line| line.trim_end() == end)
        })
        .last()
        .map(|(index, _)| index)
        .ok_or_else(|| format!("missing closing namespace for Specs.{}", feature.module))?;
    Ok(format!("{}{stubs}\n{}", &tail[..pos], &tail[pos..]))
}

fn plan_wire_project(
    root: &Path,
    features: &[FeatureSpec],
) -> Result<Vec<(PathBuf, String)>, String> {
    let mut files = Vec::new();
    for (name, value) in [
        ("lean-toolchain", DEFAULT_LEAN_TOOLCHAIN),
        ("lakefile.toml", LAKEFILE_TEMPLATE),
        ("Specs/OracleWire.lean", ORACLE_WIRE_TEMPLATE),
    ] {
        let path = root.join("formal").join(name);
        match read_optional(&path)? {
            None => files.push((path, value.into())),
            Some(existing) if name != "lean-toolchain" && existing != value => {
                files.push((path, value.into()));
            }
            Some(_) => {}
        }
    }
    let manifest = root.join("formal/lake-manifest.json");
    match read_optional(&manifest)? {
        None => files.push((manifest, EMPTY_LAKE_MANIFEST.into())),
        Some(source) if !source.ends_with('\n') => files.push((manifest, format!("{source}\n"))),
        Some(_) => {}
    }
    let entry = root.join("formal/Specs.lean");
    let existing = strip_lean_comments(&read_optional(&entry)?.unwrap_or_default())?;
    let mut specs = String::from("import Specs.OracleWire\n");
    for module in significant_lines(&existing).filter_map(|line| spec_import(line.trim())) {
        specs = add_import(&specs, &format!("import Specs.{module}"))?;
    }
    let main = root.join("formal/Main.lean");
    let mut source = read_optional(&main)?;
    for feature in features {
        let module = &feature.module;
        specs = add_import(&specs, &format!("import Specs.{module}"))?;
        specs = add_import(&specs, &format!("import Specs.{module}Check"))?;
        let arm = dispatch_arm(feature);
        source = Some(match source {
            Some(existing) => insert_dispatch(&existing, &arm, feature)?,
            None => render_main_lean_template(&arm, module),
        });
    }
    files.push((entry, specs));
    if let Some(source) = source {
        let stripped = strip_lean_comments(&source)?;
        let lines: Vec<_> = significant_lines(&stripped).collect();
        let dispatch = main_dispatch(&lines)
            .filter(|dispatch| {
                features
                    .iter()
                    .all(|feature| dispatch.arms.contains(&dispatch_arm(feature).as_str()))
            })
            .ok_or_else(|| out_of_sync(&main))?;
        files.push((main, dispatch.render()));
    }
    Ok(files)
}

fn dispatch_arm(feature: &FeatureSpec) -> String {
    render_dispatch_arm(
        &feature.slug,
        strip_numeric_prefix(&feature.slug),
        &feature.module,
    )
}

fn insert_dispatch(existing: &str, arm: &str, feature: &FeatureSpec) -> Result<String, String> {
    let module = &feature.module;
    let mut source = add_import(existing, &format!("import Specs.{module}"))?;
    let stripped = strip_lean_comments_and_literals(&source)?;
    let target = format!("Specs.{module}.evalWireJson");
    for (offset, line) in line_offsets(&stripped) {
        if line.trim().is_empty() {
            continue;
        }
        let trimmed = source[offset..offset + line.len()].trim();
        if trimmed == arm {
            return Ok(source);
        }
        if let Some((pattern, action)) = trimmed.split_once(" =>")
            && pattern.starts_with('|')
        {
            if action.split_whitespace().next() == Some(target.as_str()) {
                return Err(format!(
                    "formal/Main.lean already dispatches to {target} with different routes"
                ));
            }
            if [feature.slug.as_str(), strip_numeric_prefix(&feature.slug)]
                .iter()
                .any(|route| {
                    pattern
                        .split('|')
                        .any(|part| part.trim() == lean_string(route))
                })
            {
                return Err(format!(
                    "formal/Main.lean already uses a route for {:?}",
                    feature.slug
                ));
            }
        }
        if trimmed.starts_with("| other =>") {
            source.insert_str(offset, &format!("  {arm}\n"));
            return Ok(source);
        }
    }
    Err("formal/Main.lean has no `| other =>` dispatch fallback".into())
}

fn add_import(source: &str, import: &str) -> Result<String, String> {
    let stripped = strip_lean_comments_and_literals(source)?;
    if stripped.lines().any(|line| line.trim() == import) {
        return Ok(source.to_owned());
    }
    let after_imports = line_offsets(&stripped)
        .filter(|(_, line)| line.trim_start().starts_with("import "))
        .last()
        .map_or(0, |(start, line)| start + line.len());
    let separator = if after_imports != 0 && !source[..after_imports].ends_with('\n') {
        "\n"
    } else {
        ""
    };
    Ok(format!(
        "{}{separator}{import}\n{}",
        &source[..after_imports],
        &source[after_imports..]
    ))
}

pub(crate) fn read_optional(path: &Path) -> Result<Option<String>, String> {
    match fs::read_to_string(path) {
        Ok(content) => Ok(Some(content)),
        Err(err) if err.kind() == ErrorKind::NotFound => Ok(None),
        Err(err) => Err(format!("reading {}: {err}", path.display())),
    }
}

pub(crate) fn write_if_changed(path: &Path, source: &str) -> Result<(), String> {
    if read_optional(path)?.as_deref() == Some(source) {
        return Ok(());
    }
    create_dir_all_for(path)?;
    fs::write(path, source).map_err(|err| format!("writing {}: {err}", path.display()))
}

fn lean_string(value: &str) -> String {
    let mut text = String::from("\"");
    for ch in value.chars() {
        match ch {
            '"' | '\\' => {
                text.push('\\');
                text.push(ch);
            }
            '\n' => text.push_str("\\n"),
            '\r' => text.push_str("\\r"),
            '\t' => text.push_str("\\t"),
            c if u32::from(c) < 32 || c == '\u{7f}' => {
                let _ = write!(text, "\\x{:02x}", u32::from(c));
            }
            c => text.push(c),
        }
    }
    text.push('"');
    text
}

fn type_name(ty: &KnownWireType) -> String {
    match ty {
        KnownWireType::Nat => "Nat".into(),
        KnownWireType::Bool => "Bool".into(),
        KnownWireType::String => "String".into(),
        KnownWireType::Enum { name, .. }
        | KnownWireType::Object {
            type_name: name, ..
        } => name.clone(),
        KnownWireType::Array(element) => format!("(List {})", type_name(element)),
    }
}

fn render_declarations(out: &mut String, ty: &KnownWireType) {
    match ty {
        KnownWireType::Enum { name, variants } => {
            let _ = writeln!(out, "inductive {name} where");
            for variant in variants {
                let _ = writeln!(out, "  | «{variant}»");
            }
        }
        KnownWireType::Object {
            type_name: name,
            fields,
        } => {
            for field in fields.values() {
                render_declarations(out, field);
            }
            let _ = writeln!(out, "structure {name} where");
            for (field, ty) in fields {
                let _ = writeln!(out, "  {field} : {}", type_name(ty));
            }
        }
        KnownWireType::Array(element) => {
            render_declarations(out, element);
            return;
        }
        _ => return,
    }
    out.push_str("  deriving Repr, DecidableEq, FromJson, ToJson\n\n");
}

fn render_types(feature: &FeatureSpec) -> String {
    let mut out = format!("{TYPES_BEGIN}\n");
    for (name, fields) in [
        ("SpecInput", &feature.input),
        ("SpecOutput", &feature.output),
    ] {
        render_declarations(
            &mut out,
            &KnownWireType::Object {
                type_name: name.into(),
                fields: fields.clone(),
            },
        );
    }

    let _ = writeln!(out, "{TYPES_END}");
    out
}

fn render_wire(feature: &FeatureSpec) -> String {
    let mut out =
        format!("{WIRE_BEGIN}\n\ndef evalWireJson (j : Json) : Except String Json := do\n");
    validate_object(&mut out, &feature.input, "j", "payload", 4);
    let _ = writeln!(
        out,
        "    let input ← Lean.fromJson? (α := SpecInput) j\n    let encoded := Lean.toJson (_root_.Specs.{}.evaluate input)",
        feature.module
    );
    validate_object(&mut out, &feature.output, "encoded", "result", 4);
    let _ = write!(out, "    pure encoded\n\n{WIRE_END}\n");
    out
}

fn validate_object(out: &mut String, fields: &Fields, expr: &str, context: &str, spaces: usize) {
    let keys = fields
        .keys()
        .map(|key| lean_string(key))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = writeln!(
        out,
        "{:spaces$}OracleWire.checkExactKeys \"{context}\" [{keys}] {expr}",
        ""
    );
    for (field, ty) in fields {
        if matches!(ty, KnownWireType::Enum { .. } | KnownWireType::String) {
            let _ = writeln!(
                out,
                "{:spaces$}OracleWire.requireStrField \"{context}\" \"{field}\" {expr}",
                ""
            );
        } else if !matches!(ty, KnownWireType::Bool) {
            let var = format!(
                "{}_{}",
                context.replace("[]", "_item").replace('.', "_"),
                field
            );
            let _ = writeln!(
                out,
                "{:spaces$}let {var} ← OracleWire.getObjField \"{context}\" \"{field}\" {expr}",
                ""
            );
            validate_node(out, ty, &var, &format!("{context}.{field}"), spaces);
        }
    }
}

fn validate_node(out: &mut String, ty: &KnownWireType, expr: &str, context: &str, spaces: usize) {
    match ty {
        KnownWireType::Object { fields, .. } => validate_object(out, fields, expr, context, spaces),
        KnownWireType::Array(element) => {
            let name = format!("item{spaces}");
            let _ = writeln!(
                out,
                "{:spaces$}for {name} in (← OracleWire.getArrElems \"{context}\" {expr}) do",
                ""
            );
            validate_node(out, element, &name, &format!("{context}[]"), spaces + 2);
        }
        KnownWireType::Nat => {
            let _ = writeln!(
                out,
                "{:spaces$}OracleWire.checkSafeNat \"{context}\" (← Lean.fromJson? (α := Nat) {expr})",
                ""
            );
        }
        KnownWireType::Enum { .. } | KnownWireType::String => {
            let _ = writeln!(out, "{:spaces$}let _ ← {expr}.getStr?", "");
        }
        KnownWireType::Bool => {
            let _ = writeln!(out, "{:spaces$}let _ ← {expr}.getBool?", "");
        }
    }
}

fn render_object(fields: &Fields, value: &super::Bindings, name: &str) -> Result<String, String> {
    if fields.is_empty() {
        return Ok(format!("{name}.mk"));
    }
    let assignments = fields
        .iter()
        .map(|(key, ty)| {
            let value = value
                .get(key)
                .ok_or_else(|| format!("missing field {key:?} in {name}"))?;
            Ok(format!("{key} := {}", render_value(ty, value)?))
        })
        .collect::<Result<Vec<_>, String>>()?
        .join(", ");
    Ok(format!("{{ {assignments} : {name} }}"))
}

fn render_value(ty: &KnownWireType, value: &Value) -> Result<String, String> {
    Ok(match (ty, value) {
        (KnownWireType::Nat | KnownWireType::Bool, _) => value.to_string(),
        (KnownWireType::String, Value::String(s)) => lean_string(s),
        (KnownWireType::Enum { name, .. }, Value::String(s)) => format!("{name}.«{s}»"),
        (KnownWireType::Object { type_name, fields }, Value::Object(object)) => {
            render_object(fields, object, type_name)?
        }
        (KnownWireType::Array(element), Value::Array(values)) => {
            let values = values
                .iter()
                .map(|value| render_value(element, value))
                .collect::<Result<Vec<_>, _>>()?
                .join(", ");
            format!("[{values}]")
        }
        _ => return Err(format!("cannot render {value} as {}", type_name(ty))),
    })
}

fn render_stub(feature: &FeatureSpec) -> Result<String, String> {
    let mut out = String::from("\n  def evaluate (input : SpecInput) : SpecOutput :=\n");
    let (fallback, cases) = feature
        .scenarios
        .split_last()
        .ok_or("feature has no scenarios")?;
    for scenario in cases {
        let input = render_object(&feature.input, &scenario.input, "SpecInput")?;
        let output = render_object(&feature.output, &scenario.output, "SpecOutput")?;
        let _ = writeln!(out, "    if input = ({input}) then {output} else");
    }
    let output = render_object(&feature.output, &fallback.output, "SpecOutput")?;
    if cases.is_empty() {
        out = out.replace("(input :", "(_input :");
    }
    let _ = writeln!(out, "    {output}\n\n");
    Ok(out)
}

fn render_examples(feature: &FeatureSpec) -> Result<String, String> {
    let mut out = format!("{EXAMPLES_BEGIN}\n");
    for scenario in &feature.scenarios {
        let input = render_object(&feature.input, &scenario.input, "SpecInput")?;
        let output = render_object(&feature.output, &scenario.output, "SpecOutput")?;
        let _ = write!(
            out,
            "-- Scenario: {}\nexample : evaluate ({input}) = {output} := by\n  first | decide | (simp [evaluate]; done) | rfl\n\n",
            scenario.title
        );
    }
    let _ = writeln!(out, "{EXAMPLES_END}");
    Ok(out)
}
