use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use crate::verify::{is_valid_slug, strip_numeric_prefix, to_pascal_case};

use super::infer::infer_feature;
use super::machine;
use super::markdown::{self, MdItem};
use super::markdown_blocks::{
    INVISIBLE_KEYWORD, check_section_spelling, hides_keyword, is_tag_list, markdown_tag_line,
    parse_markdown_items, parse_markdown_tags, remove_data_table_separators,
    remove_examples_separators, unexpected_text,
};
use super::ranges;
use super::scenarios::expand_case;
use super::types::{
    Attachment, Block, Case, Clause, Dialect, Feature, FeatureSpec, Line, Row, SourceLines, Step,
    TableBoundary, UNSUPPORTED_TAG, error, heading_title, key_valid, title,
};

pub(crate) fn feature_stem(path: &Path) -> Option<(&str, Dialect)> {
    let name = path.file_name()?.to_str()?;
    let (stem, dialect) = if let Some(stem) = name.strip_suffix(".feature.md") {
        (stem, Dialect::Markdown)
    } else {
        (name.strip_suffix(".feature")?, Dialect::Classic)
    };
    (!stem.is_empty()).then_some((stem, dialect))
}

pub(crate) fn dialect_and_stem(path: &Path) -> (Option<&str>, Dialect) {
    if let Some((stem, dialect)) = feature_stem(path) {
        return (Some(stem), dialect);
    }
    if let Some(stem) = path
        .file_name()
        .and_then(|name| name.to_str())
        .and_then(|name| name.strip_suffix(".feature.markdown"))
        .filter(|stem| !stem.is_empty())
    {
        return (Some(stem), Dialect::Markdown);
    }
    let dialect = match path.extension().and_then(|ext| ext.to_str()) {
        Some("md" | "markdown") => Dialect::Markdown,
        _ => Dialect::Classic,
    };
    (path.file_stem().and_then(|stem| stem.to_str()), dialect)
}

/// The text after a `@stateful` tag at the start of `text`.
fn after_stateful(text: &str) -> Option<&str> {
    text.strip_prefix("@stateful")
        .filter(|rest| rest.is_empty() || rest.starts_with(|ch: char| ch.is_whitespace()))
        .map(str::trim_start)
}

pub(in crate::gherkin) fn tag<'a>(
    feature: &mut Feature<'a>,
    (line, mut text): Line<'a>,
) -> Result<(), String> {
    while !text.is_empty() {
        if let Some(rest) = after_stateful(text) {
            stateful_tag(feature, line)?;
            text = rest;
            continue;
        }
        let (kind, body, remaining) = split_tag((line, text))?;
        text = remaining;
        let read = match kind {
            "@slug" if feature.slug.is_none() => {
                feature.slug = Some(body.trim());
                Ok(())
            }
            _ => type_tag(feature, line, kind, body),
        };
        read?;
    }
    Ok(())
}

/// The first tag of `text` with what its parentheses hold, and the text after it.
fn split_tag((line, text): Line<'_>) -> Result<(&str, &str, &str), String> {
    let (kind, body) = text.split_once('(').ok_or_else(|| {
        error(
            line,
            "expected @slug(...), @stateful, @enum(...), @int(...), @optional(...) or @range(...)",
        )
    })?;
    let (body, remaining) = body
        .split_once(')')
        .ok_or_else(|| error(line, "unterminated tag"))?;
    Ok((kind, body, remaining.trim()))
}

fn stateful_tag(feature: &mut Feature<'_>, line: usize) -> Result<(), String> {
    if feature.stateful {
        return Err(error(line, "unexpected or duplicate tag @stateful"));
    }
    feature.stateful = true;
    Ok(())
}

/// A tag that says which values a field can have.
fn type_tag<'a>(
    feature: &mut Feature<'a>,
    line: usize,
    kind: &str,
    body: &'a str,
) -> Result<(), String> {
    match kind {
        "@enum" => enum_tag(feature, line, body),
        "@int" => int_tag(feature, line, body),
        "@optional" => optional_tag(feature, line, body),
        "@range" => range_tag(feature, line, body),
        _ => Err(error(line, format!("unexpected or duplicate tag {kind}"))),
    }
}

fn is_variant_name(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || b"-_".contains(&c))
}

fn enum_tag<'a>(feature: &mut Feature<'a>, line: usize, body: &'a str) -> Result<(), String> {
    let (field, variants) = body
        .split_once(':')
        .ok_or_else(|| error(line, "expected @enum(field: first, second)"))?;
    let field = field.trim();
    let variants: Vec<_> = variants.split(',').map(str::trim).collect();
    if !key_valid(field)
        || !variants.iter().all(|name| is_variant_name(name))
        || variants.iter().copied().collect::<BTreeSet<_>>().len() != variants.len()
        || feature.enums.contains_key(field)
    {
        return Err(error(line, "invalid or duplicate enum field or variant"));
    }
    if let Some(name) = (variants.iter()).find(|name| crate::lean_audit::is_reserved_member(name)) {
        return Err(error(
            line,
            format!(
                "the enum variant {name:?} is a name that Lean declares itself for every type. Choose another name."
            ),
        ));
    }
    feature
        .enums
        .insert(field, variants.into_iter().map(str::to_owned).collect());
    Ok(())
}

fn int_tag<'a>(feature: &mut Feature<'a>, line: usize, body: &'a str) -> Result<(), String> {
    for field in body.split(',').map(str::trim) {
        let name = field_name(field);
        if name != field && key_valid(name) {
            return Err(error(
                line,
                format!(
                    "write `@int({name})`, not `@int({field})`: it already covers the elements of an array"
                ),
            ));
        }
        if !key_valid(field) || !feature.ints.insert(field) {
            return Err(error(
                line,
                format!(
                    "invalid or duplicate @int field {field:?}, expected @int(field) or @int(first, second)"
                ),
            ));
        }
    }
    Ok(())
}

fn optional_tag<'a>(feature: &mut Feature<'a>, line: usize, body: &'a str) -> Result<(), String> {
    for field in body.split(',').map(str::trim) {
        if !key_valid(field_name(field)) || !feature.optionals.insert(field) {
            return Err(error(
                line,
                format!(
                    "invalid or duplicate @optional field {field:?}, expected @optional(field), or @optional(field[]) for the elements of an array"
                ),
            ));
        }
    }
    Ok(())
}

fn range_tag<'a>(feature: &mut Feature<'a>, line: usize, body: &'a str) -> Result<(), String> {
    let (field, range) = ranges::parse_tag(line, body)?;
    if feature.ranges.insert(field, range).is_some() {
        return Err(error(
            line,
            format!("{field:?} has two ranges; keep one @range tag for each field name"),
        ));
    }
    Ok(())
}

/// The name in `field`, `field[]` or `field[][]`.
pub(in crate::gherkin) fn field_name(path: &str) -> &str {
    let mut name = path;
    while let Some(rest) = name.strip_suffix("[]") {
        name = rest;
    }
    name
}

pub(crate) fn draft_slug(
    slug_hint: Option<&str>,
    source: &str,
    dialect: Dialect,
) -> Option<String> {
    let source = source.strip_prefix('\u{feff}').unwrap_or(source);
    if dialect == Dialect::Markdown {
        return draft_markdown_slug(slug_hint, source);
    }
    let mut feature = Feature::default();
    for raw in source.lines() {
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        if trimmed.starts_with("Feature:") {
            return feature
                .slug
                .map(str::to_owned)
                .or_else(|| slug_hint.map(str::to_owned));
        }
        if !trimmed.starts_with('@') || tag(&mut feature, (1, trimmed)).is_err() {
            return slug_hint.map(str::to_owned);
        }
    }
    feature
        .slug
        .map(str::to_owned)
        .or_else(|| slug_hint.map(str::to_owned))
}

fn draft_markdown_slug(slug_hint: Option<&str>, source: &str) -> Option<String> {
    let mut slug: Option<String> = None;
    let mut seen_fields: BTreeSet<(&str, String)> = BTreeSet::new();
    for item in markdown::Scanner::new(source) {
        match item {
            Ok(MdItem::Blank) => {}
            Ok(MdItem::Line {
                top_block: true,
                text,
                ..
            }) => {
                if text.is_empty() {
                    continue;
                }
                if super::markdown_blocks::atx_heading(&text)
                    .is_some_and(|heading| heading.starts_with("Feature:"))
                {
                    return slug.or_else(|| slug_hint.map(str::to_owned));
                }
                if !record_markdown_tag_line(&text, &mut seen_fields, &mut slug) {
                    return slug_hint.map(str::to_owned);
                }
            }
            _ => return slug_hint.map(str::to_owned),
        }
    }
    slug.or_else(|| slug_hint.map(str::to_owned))
}

fn record_markdown_tag_line(
    text: &str,
    seen_fields: &mut BTreeSet<(&str, String)>,
    slug: &mut Option<String>,
) -> bool {
    let mut line_feature = Feature::default();
    if !markdown_tag_line(text) || parse_markdown_tags(&mut line_feature, (1, text)).is_err() {
        return false;
    }
    let enums = line_feature.enums.keys().map(|field| ("enum", field));
    let ints = line_feature.ints.iter().map(|field| ("int", field));
    let optionals = line_feature.optionals.iter().map(|f| ("optional", f));
    let ranges = line_feature.ranges.keys().map(|field| ("range", field));
    let stateful = line_feature.stateful.then_some(("stateful", &""));
    let tags = enums.chain(ints).chain(optionals).chain(ranges);
    for (kind, field) in tags.chain(stateful) {
        if !seen_fields.insert((kind, (*field).to_owned())) {
            return false;
        }
    }
    if let Some(found) = line_feature.slug {
        if slug.is_some() {
            return false;
        }
        *slug = Some(found.to_owned());
    }
    true
}

#[cfg(test)]
pub(crate) fn parse_feature(slug_hint: Option<&str>, source: &str) -> Result<FeatureSpec, String> {
    parse_feature_with_dialect(slug_hint, source, Dialect::Classic)
}

pub(crate) fn parse_feature_with_dialect(
    slug_hint: Option<&str>,
    source: &str,
    dialect: Dialect,
) -> Result<FeatureSpec, String> {
    let source = source.strip_prefix('\u{feff}').unwrap_or(source);
    check_line_breaks(source)?;
    match dialect {
        Dialect::Classic => parse_classic_lines(slug_hint, source),
        Dialect::Markdown => {
            let (items, scanner_err) = markdown::scan_markdown_prefix(source);
            parse_markdown_items(slug_hint, &items, scanner_err)
        }
    }
}

/// Refuses characters that an editor shows as a new line and the readers here do not, because a
/// step after one would sink into the line before it.
fn check_line_breaks(source: &str) -> Result<(), String> {
    for (index, line) in source.split('\n').enumerate() {
        let line = line.strip_suffix('\r').unwrap_or(line);
        if let Some(ch) = line.chars().find(|ch| {
            matches!(
                ch,
                '\r' | '\u{b}' | '\u{c}' | '\u{85}' | '\u{2028}' | '\u{2029}'
            )
        }) {
            return Err(error(
                index + 1,
                format!(
                    "the line break character U+{:04X} does not end a line here; use a normal line end",
                    u32::from(ch)
                ),
            ));
        }
    }
    Ok(())
}

pub(in crate::gherkin) fn finish_feature(
    feature: Feature<'_>,
    slug_hint: Option<&str>,
    expected_feature: &str,
) -> Result<FeatureSpec, String> {
    let (line, name) = feature.title.ok_or_else(|| error(1, expected_feature))?;
    let slug = feature.slug.map_or_else(
        || slug_hint.map_or_else(|| slugify(name, '-'), str::to_owned),
        str::to_owned,
    );
    let module = module_name(&slug).map_err(|message| error(line, message))?;
    let (input, output, machine) = infer_feature(&feature)?;
    check_contradictory_outputs(&feature.scenarios)?;
    let declared = collect_declared_tags(&feature);
    let (inputs, outputs) = match &machine {
        Some(machine) => machine.sides(),
        None => (vec![&input], vec![&output]),
    };
    let ranges = ranges::declared(&feature.ranges, &inputs, &outputs);
    Ok(FeatureSpec {
        slug,
        module,
        rules: feature.rules,
        scenarios: feature.scenarios,
        input,
        output,
        machine,
        lines: SourceLines {
            files: Vec::new(),
            title: line,
            rules: feature.rule_lines,
        },
        declared,
        ranges,
    })
}

fn check_contradictory_outputs(scenarios: &[super::types::Scenario]) -> Result<(), String> {
    let mut expectations = BTreeMap::new();
    for scenario in scenarios {
        let input =
            serde_json::to_string(&scenario.input).map_err(|err| error(scenario.line, err))?;
        if let Some(previous) = expectations.insert(input, scenario)
            && previous.output != scenario.output
        {
            return Err(error(
                scenario.line,
                format!(
                    "the same input has contradictory scenario outputs, here and on line {}",
                    previous.line
                ),
            ));
        }
    }
    Ok(())
}

fn collect_declared_tags(feature: &Feature<'_>) -> BTreeMap<String, String> {
    let mut declared: BTreeMap<String, String> = BTreeMap::new();
    let ints = feature.ints.iter().map(|field| (field, "@int"));
    let optionals = feature.optionals.iter().map(|field| (field, "@optional"));
    for (field, tag) in ints.chain(optionals) {
        let tags = declared.entry((*field).to_owned()).or_default();
        if !tags.is_empty() {
            tags.push(' ');
        }
        tags.push_str(tag);
    }
    declared
}

fn parse_classic_lines(slug_hint: Option<&str>, source: &str) -> Result<FeatureSpec, String> {
    let mut feature = Feature::default();
    let mut block = Block::Description;
    let mut attachment_closed = None;
    let mut lines = source.lines().enumerate().map(|(i, s)| (i + 1, s));
    while let Some((line, raw)) = lines.next() {
        process_classic_line(
            &mut feature,
            &mut block,
            &mut attachment_closed,
            (line, raw.trim()),
            &mut lines,
        )?;
    }
    finish_block(&mut feature, block, Dialect::Classic)?;
    check_unused_rule_background(&feature)?;
    finish_feature(feature, slug_hint, "expected Feature:")
}

fn process_classic_line<'a>(
    feature: &mut Feature<'a>,
    block: &mut Block<'a>,
    attachment_closed: &mut Option<TableBoundary>,
    (line, text): Line<'a>,
    lines: &mut impl Iterator<Item = Line<'a>>,
) -> Result<(), String> {
    if text.is_empty() || text.starts_with('#') {
        return check_language(line, text);
    }
    if hides_keyword(text) {
        return Err(error(line, INVISIBLE_KEYWORD));
    }
    if feature.title.is_none() {
        return parse_classic_header(feature, (line, text));
    }
    if let Some(next) = start_block(feature, block, (line, text), Dialect::Classic)? {
        *block = next;
        *attachment_closed = None;
        return Ok(());
    }
    parse_block_line(block, (line, text), attachment_closed, lines)
}

/// A line before the `Feature:` line: a tag or the title.
fn parse_classic_header<'a>(
    feature: &mut Feature<'a>,
    (line, text): Line<'a>,
) -> Result<(), String> {
    if let Some(name) = text.strip_prefix("Feature:") {
        feature.title = Some((line, title(line, name)?));
    } else if text.starts_with('@') {
        tag(feature, (line, text))?;
    } else {
        return Err(error(line, "expected Feature:"));
    }
    Ok(())
}

/// Refuses `# language: de`, which asks for keywords this reader would take for prose.
fn check_language(line: usize, comment: &str) -> Result<(), String> {
    let language = comment
        .trim_start_matches(['#', ' ', '\t'])
        .strip_prefix("language")
        .and_then(|rest| rest.trim_start().strip_prefix(':'))
        .map(str::trim);
    match language {
        Some(language) if !matches!(language, "en" | "") => Err(error(
            line,
            format!(
                "language {language:?} is not supported; write the keywords in English, such as `Feature:`, `Rule:`, `Scenario:` and `Given`"
            ),
        )),
        _ => Ok(()),
    }
}

pub(crate) fn module_name(slug: &str) -> Result<String, String> {
    let module = to_pascal_case(strip_numeric_prefix(slug));
    if !is_valid_slug(slug)
        || !module.starts_with(|c: char| c.is_ascii_uppercase())
        || module == "OracleWire"
    {
        return Err(format!("invalid feature slug {slug:?}"));
    }
    Ok(module)
}

pub(crate) fn slugify(text: &str, separator: char) -> String {
    text.split(|c: char| !c.is_ascii_alphanumeric())
        .filter(|part| !part.is_empty())
        .map(str::to_ascii_lowercase)
        .collect::<Vec<_>>()
        .join(&separator.to_string())
}

pub(in crate::gherkin) fn start_block<'a>(
    feature: &mut Feature<'a>,
    block: &mut Block<'a>,
    (line, text): Line<'a>,
    dialect: Dialect,
) -> Result<Option<Block<'a>>, String> {
    if let Some(name) = text.strip_prefix("Rule:") {
        return start_rule(feature, block, (line, name), dialect).map(Some);
    }
    if text.starts_with("Background:") {
        return start_background(feature, block, line, dialect).map(Some);
    }
    for (prefix, outline) in [
        ("Scenario:", false),
        ("Scenario Outline:", true),
        ("Scenario Template:", true),
    ] {
        if let Some(name) = text.strip_prefix(prefix) {
            return start_scenario(feature, block, (line, name), outline, dialect).map(Some);
        }
    }
    Ok(None)
}

/// Finishes the open block, which leaves the reader in a description.
fn close_block<'a>(
    feature: &mut Feature<'a>,
    block: &mut Block<'a>,
    dialect: Dialect,
) -> Result<(), String> {
    finish_block(
        feature,
        std::mem::replace(block, Block::Description),
        dialect,
    )
}

fn start_rule<'a>(
    feature: &mut Feature<'a>,
    block: &mut Block<'a>,
    (line, name): Line<'a>,
    dialect: Dialect,
) -> Result<Block<'a>, String> {
    close_block(feature, block, dialect)?;
    check_unused_rule_background(feature)?;
    feature
        .rules
        .push(heading_title(line, name, dialect)?.to_owned());
    feature.rule_lines.push(line);
    feature.rule_background.clear();
    feature.rule_background_line = None;
    feature.rule_has_case = false;
    Ok(Block::Description)
}

fn start_background<'a>(
    feature: &mut Feature<'a>,
    block: &mut Block<'a>,
    line: usize,
    dialect: Dialect,
) -> Result<Block<'a>, String> {
    close_block(feature, block, dialect)?;
    let has_background = if feature.rules.is_empty() {
        !feature.background.is_empty()
    } else {
        !feature.rule_background.is_empty()
    };
    if feature.rule_has_case || has_background {
        return Err(error(
            line,
            "Background must precede scenarios and occur once per scope",
        ));
    }
    Ok(Block::Background(line, Vec::new()))
}

fn start_scenario<'a>(
    feature: &mut Feature<'a>,
    block: &mut Block<'a>,
    (line, name): Line<'a>,
    outline: bool,
    dialect: Dialect,
) -> Result<Block<'a>, String> {
    close_block(feature, block, dialect)?;
    feature.rule_has_case = true;
    Ok(Block::Scenario(Case {
        title: heading_title(line, name, dialect)?,
        line,
        outline,
        steps: Vec::new(),
        examples: Vec::new(),
        examples_closed: None,
    }))
}

fn parse_json_docstring<'a>(
    step: &mut Step<'a>,
    line: usize,
    lines: &mut impl Iterator<Item = Line<'a>>,
) -> Result<(), String> {
    if !matches!(step.attachment, Attachment::None) {
        return Err(error(line, "step already has an attachment"));
    }
    let mut body = Vec::new();
    loop {
        let item = lines
            .next()
            .ok_or_else(|| error(line, "unterminated JSON DocString"))?;
        let item = (item.0, item.1.trim());
        if item.1 == "\"\"\"" {
            break;
        }
        body.push(item);
    }
    if body.is_empty() {
        return Err(error(line, "empty JSON DocString"));
    }
    step.attachment = Attachment::Json(body);
    Ok(())
}

pub(in crate::gherkin) fn parse_block_line<'a>(
    block: &mut Block<'a>,
    (line, text): Line<'a>,
    attachment_closed: &mut Option<TableBoundary>,
    lines: &mut impl Iterator<Item = Line<'a>>,
) -> Result<(), String> {
    let steps = match block {
        Block::Scenario(case) => {
            if text.starts_with("Examples:") || text.starts_with("Scenarios:") {
                return start_examples(case, line, attachment_closed);
            }
            if !case.examples.is_empty() {
                return examples_row(case, (line, text));
            }
            &mut case.steps
        }
        Block::Background(_, steps) => steps,
        Block::Description => return description_line((line, text)),
    };
    parse_step_or_attachment(steps, (line, text), attachment_closed, lines)
}

fn parse_step_or_attachment<'a>(
    steps: &mut Vec<Step<'a>>,
    (line, text): Line<'a>,
    attachment_closed: &mut Option<TableBoundary>,
    lines: &mut impl Iterator<Item = Line<'a>>,
) -> Result<(), String> {
    if let Some(keyword) = step_keyword(text) {
        push_step(steps, line, keyword)?;
        *attachment_closed = None;
    } else if text.starts_with('|') {
        step_table_row(steps, (line, text), *attachment_closed)?;
    } else if matches!(text, "\"\"\"" | "\"\"\"json") {
        let step = steps
            .last_mut()
            .ok_or_else(|| error(line, "DocString has no step"))?;
        parse_json_docstring(step, line, lines)?;
    } else {
        return Err(unexpected_text(line, text));
    }
    Ok(())
}

fn start_examples(
    case: &mut Case<'_>,
    line: usize,
    attachment_closed: &mut Option<TableBoundary>,
) -> Result<(), String> {
    if !case.outline {
        return Err(error(line, "Examples require a Scenario Outline"));
    }
    case.examples.push(Vec::new());
    case.examples_closed = None;
    *attachment_closed = None;
    Ok(())
}

/// A line under `Examples:`, which only its table may hold.
fn examples_row<'a>(case: &mut Case<'a>, (line, text): Line<'a>) -> Result<(), String> {
    if let Some(boundary) = case.examples_closed {
        return Err(error(
            line,
            format!("{}, start another Examples: section", boundary.detail()),
        ));
    }
    if let Some(rows) = case.examples.last_mut() {
        rows.push(parse_row((line, text))?);
    }
    Ok(())
}

/// A line that no block has claimed: prose, unless it reads as Gherkin.
fn description_line((line, text): Line<'_>) -> Result<(), String> {
    if text.starts_with("Feature:")
        || text.starts_with('@')
        || step_keyword(text).is_some()
        || text.starts_with('|')
        || text.starts_with("Examples:")
        || text.starts_with("Scenarios:")
    {
        let message = if is_tag_list(text) {
            UNSUPPORTED_TAG
        } else {
            "unexpected Gherkin clause; steps and tables belong under `Scenario:`, `Scenario Outline:` or `Background:`"
        };
        return Err(error(line, message));
    }
    // Every other keyword without its colon is caught by the steps that follow it.
    if text.split_whitespace().next() == Some("Rule") && !text.contains(':') {
        return Err(error(
            line,
            "write a rule as `Rule: <title>`, or reword the line if it is prose",
        ));
    }
    check_section_spelling(line, text)
}

fn push_step<'a>(
    steps: &mut Vec<Step<'a>>,
    line: usize,
    (keyword, body): (&str, &'a str),
) -> Result<(), String> {
    let clause = match keyword {
        "Given" => Clause::Given,
        "When" => Clause::When,
        "Then" => Clause::Then,
        _ => steps
            .last()
            .map(|step| step.clause)
            .ok_or_else(|| error(line, "step has no preceding Given, When, or Then"))?,
    };
    steps.push(Step {
        clause,
        text: (line, body),
        attachment: Attachment::None,
    });
    Ok(())
}

fn step_table_row<'a>(
    steps: &mut [Step<'a>],
    (line, text): Line<'a>,
    attachment_closed: Option<TableBoundary>,
) -> Result<(), String> {
    if let Some(boundary) = attachment_closed {
        return Err(error(line, boundary.detail()));
    }
    let step = steps
        .last_mut()
        .ok_or_else(|| error(line, "DataTable has no step"))?;
    if matches!(step.attachment, Attachment::None) {
        step.attachment = Attachment::Table(Vec::new());
    }
    let Attachment::Table(rows) = &mut step.attachment else {
        return Err(error(line, "step already has a JSON DocString"));
    };
    rows.push(parse_row((line, text))?);
    Ok(())
}

pub(in crate::gherkin) fn step_keyword(text: &str) -> Option<(&str, &str)> {
    let split = text.find(char::is_whitespace).unwrap_or(text.len());
    let keyword = &text[..split];
    matches!(keyword, "Given" | "When" | "Then" | "And" | "But" | "*")
        .then(|| (keyword, text[split..].trim()))
}

pub(in crate::gherkin) fn parse_row((line, text): Line<'_>) -> Result<Row<'_>, String> {
    let body = text
        .strip_prefix('|')
        .and_then(|row| row.strip_suffix('|'))
        .ok_or_else(|| error(line, "expected a pipe-delimited table row"))?;
    let mut cells = Vec::new();
    let mut start = 0;
    let mut escaped = false;
    for (i, ch) in body.char_indices() {
        let separator = ch == '|' && !escaped;
        if separator {
            cells.push(body[start..i].trim());
            start = i + 1;
        }
        escaped = ch == '\\' && !escaped;
    }
    cells.push(body[start..].trim());
    Ok((line, cells))
}

pub(in crate::gherkin) fn cell(text: &str) -> String {
    let mut chars = text.chars().peekable();
    let mut result = String::new();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.peek() {
                Some('n') => {
                    chars.next();
                    result.push('\n');
                    continue;
                }
                Some('|' | '\\') => {
                    result.extend(chars.next());
                    continue;
                }
                _ => {}
            }
        }
        result.push(ch);
    }
    result
}

/// The text of a table cell. In a quoted cell only `\|` belongs to the table; the other escapes
/// are those of the quoted text, so each backslash is read once.
pub(in crate::gherkin) fn cell_value(text: &str) -> String {
    if text.starts_with('"') {
        text.replace("\\|", "|")
    } else {
        cell(text)
    }
}

pub(in crate::gherkin) fn check_unused_rule_background(
    feature: &Feature<'_>,
) -> Result<(), String> {
    if !feature.rule_background.is_empty() && !feature.rule_has_case {
        return Err(error(
            feature.rule_background_line.unwrap_or(1),
            "Rule Background requires at least one scenario in the Rule",
        ));
    }
    Ok(())
}

/// A scenario is one input and one output, so steps that act again after a result have no place
/// in it.
fn check_step_order(steps: &[Step<'_>]) -> Result<(), String> {
    let Some(first) = steps.iter().position(|step| step.clause == Clause::Then) else {
        return Ok(());
    };
    steps[first..]
        .iter()
        .find(|step| step.clause != Clause::Then)
        .map_or(Ok(()), |step| {
            Err(error(
                step.text.0,
                "a Given or When after a Then starts a second action, but a scenario checks one input against one output; move the step above the first Then, or write another scenario. If the feature is about a sequence of commands, tag it `@stateful`",
            ))
        })
}

pub(in crate::gherkin) fn finish_block<'a>(
    feature: &mut Feature<'a>,
    block: Block<'a>,
    dialect: Dialect,
) -> Result<(), String> {
    match block {
        Block::Description => Ok(()),
        Block::Background(line, steps) => finish_background(feature, line, steps, dialect),
        Block::Scenario(case) => finish_scenario(feature, case, dialect),
    }
}

fn finish_background<'a>(
    feature: &mut Feature<'a>,
    line: usize,
    mut steps: Vec<Step<'a>>,
    dialect: Dialect,
) -> Result<(), String> {
    if steps.is_empty() {
        return Err(error(line, "Background requires a step"));
    }
    if dialect == Dialect::Markdown {
        remove_data_table_separators(&mut steps)?;
    }
    if feature.stateful {
        machine::check_order(&steps, true)?;
    } else {
        check_step_order(&steps)?;
    }
    check_when_attachments(&steps)?;
    if feature.rules.is_empty() {
        feature.background = steps;
    } else {
        feature.rule_background = steps;
        feature.rule_background_line = Some(line);
    }
    Ok(())
}

fn check_when_attachments(steps: &[Step<'_>]) -> Result<(), String> {
    for step in steps {
        if step.clause == Clause::When && !matches!(step.attachment, Attachment::None) {
            return Err(error(
                step.text.0,
                "When steps do not take DataTable or JSON attachments",
            ));
        }
    }
    Ok(())
}

fn finish_scenario(
    feature: &mut Feature<'_>,
    mut case: Case<'_>,
    dialect: Dialect,
) -> Result<(), String> {
    if dialect == Dialect::Markdown {
        remove_data_table_separators(&mut case.steps)?;
        remove_examples_separators(&mut case.examples)?;
    }
    if feature.stateful {
        machine::check_order(&case.steps, false)?;
    } else {
        check_step_order(&case.steps)?;
    }
    expand_case(feature, &case, dialect)
}
