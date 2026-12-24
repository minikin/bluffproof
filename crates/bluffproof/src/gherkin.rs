mod catch_all;
pub(crate) mod compiler;
mod go;
pub(crate) mod harness;
pub(crate) mod inputs;
pub(crate) mod machine;
mod markdown;
pub(crate) mod openspec;
mod outcome;
mod placeholder;
pub(crate) mod ranges;
mod rename;
pub(crate) mod sampler;
mod values;

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use serde_json::{Map, Value};

use crate::verify::{is_valid_slug, strip_numeric_prefix, to_pascal_case};
use markdown::{FenceOrigin, MdItem, is_struck};
use ranges::{DeclaredRange, NumberRange};
use values::{dropped_value, scalar, split_bindings, visible};

const MAX_SAFE_INT: u64 = 9_007_199_254_740_991;
type Fields = BTreeMap<String, KnownWireType>;
type InferredFields = BTreeMap<String, WireType>;
type Bindings = Map<String, Value>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Dialect {
    Classic,
    Markdown,
}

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

#[derive(Debug, Clone, PartialEq, Eq)]
enum WireType {
    Unknown,
    Nat,
    Int,
    Ranged {
        signed: bool,
        range: NumberRange,
    },
    Bool,
    String,
    Enum {
        name: String,
        variants: Vec<String>,
    },
    Object {
        type_name: String,
        fields: InferredFields,
    },
    Array(Box<Self>),
    Option(Box<Self>),
}

#[derive(Debug, Clone)]
enum KnownWireType {
    Nat,
    Int,
    /// A `Nat`, or an `Int` when `signed`, that an `@range` tag limits.
    Ranged {
        signed: bool,
        range: NumberRange,
    },
    Bool,
    String,
    Enum {
        name: String,
        variants: Vec<String>,
    },
    Object {
        type_name: String,
        fields: Fields,
    },
    Array(Box<Self>),
    /// `null` or a value. Its element is never another `Option`.
    Option(Box<Self>),
}

impl KnownWireType {
    /// Whether `matches` holds for this type or for one inside it.
    fn contains(&self, matches: fn(&Self) -> bool) -> bool {
        matches(self)
            || match self {
                Self::Object { fields, .. } => fields.values().any(|ty| ty.contains(matches)),
                Self::Array(element) | Self::Option(element) => element.contains(matches),
                Self::Nat
                | Self::Int
                | Self::Ranged { .. }
                | Self::Bool
                | Self::String
                | Self::Enum { .. } => false,
            }
    }
}

/// Where each binding was written. Two texts that mean the same differ only here, so `Debug`,
/// which compares their scenarios, leaves it out.
#[derive(Default)]
struct StepLines([BTreeMap<String, usize>; 2]);

impl StepLines {
    /// Gives `line` to the keys of `bound` that have none yet.
    fn note(&mut self, side: usize, bound: &Bindings, line: Option<usize>) {
        let Some(line) = line else { return };
        for key in bound.keys() {
            self.0[side].entry(key.clone()).or_insert(line);
        }
    }
}

impl std::fmt::Debug for StepLines {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("..")
    }
}

#[derive(Debug)]
pub(crate) struct Scenario {
    line: usize,
    /// The line of the step behind each input and output key, except in an outline.
    lines: StepLines,
    pub(crate) title: String,
    pub(crate) input: Bindings,
    pub(crate) output: Bindings,
    /// The line of each command of a stateful scenario.
    commands: Vec<usize>,
}

#[derive(Debug)]
pub(crate) struct FeatureSpec {
    pub(crate) slug: String,
    pub(crate) module: String,
    pub(crate) rules: Vec<String>,
    pub(crate) scenarios: Vec<Scenario>,
    input: Fields,
    output: Fields,
    /// Set for a `@stateful` feature, whose `input` and `output` have no fields here.
    pub(crate) machine: Option<machine::Machine>,
    lines: SourceLines,
    /// Each field with an `@int` or `@optional` tag, and those tags.
    pub(crate) declared: BTreeMap<String, String>,
    /// Each field with an `@range` tag.
    pub(crate) ranges: BTreeMap<String, DeclaredRange>,
}

/// Each source file gets its own block of line numbers, so a line number alone can still name the
/// file it came from.
const FILE_LINES: usize = 10_000_000;

/// Where a feature was read from, for messages.
#[derive(Debug, Default)]
struct SourceLines {
    files: Vec<PathBuf>,
    title: usize,
    rules: Vec<usize>,
}

impl FeatureSpec {
    fn uses(&self, matches: fn(&KnownWireType) -> bool) -> bool {
        (self.input.values().chain(self.output.values())).any(|ty| ty.contains(matches))
            || (self.machine.iter())
                .flat_map(machine::Machine::types)
                .any(|ty| ty.contains(matches))
    }

    fn uses_int(&self) -> bool {
        self.uses(|ty| {
            matches!(
                ty,
                KnownWireType::Int | KnownWireType::Ranged { signed: true, .. }
            )
        })
    }

    /// The definitions behind `evaluate` that `compile` writes and nobody edits.
    pub(crate) fn generated_definitions(&self) -> &'static [&'static str] {
        if self.machine.is_some() {
            &["evaluate", "runFrom", "step"]
        } else {
            &[]
        }
    }

    /// The groups of fields that an input holds: one, or the setup and the arguments of each command.
    fn input_groups(&self) -> Vec<&Fields> {
        (self.machine.as_ref()).map_or_else(|| vec![&self.input], |machine| machine.sides().0)
    }

    fn uses_option(&self) -> bool {
        self.uses(|ty| matches!(ty, KnownWireType::Option(_)))
    }

    /// The file and line of the feature title.
    pub(crate) fn title_place(&self) -> Option<(&Path, usize)> {
        self.place(self.lines.title)
    }

    /// The file and line of rule `index`, counted from zero.
    pub(crate) fn rule_place(&self, index: usize) -> Option<(&Path, usize)> {
        self.place(*self.lines.rules.get(index)?)
    }

    pub(crate) fn scenario_place(&self, scenario: &Scenario) -> Option<(&Path, usize)> {
        self.place(scenario.line)
    }

    fn place(&self, line: usize) -> Option<(&Path, usize)> {
        let file = self.lines.files.get(line / FILE_LINES)?;
        Some((file, line % FILE_LINES))
    }
}

type Line<'a> = (usize, &'a str);
type Row<'a> = (usize, Vec<&'a str>);

#[derive(Clone, Copy, PartialEq, Eq)]
enum Clause {
    Given,
    When,
    Then,
}

struct Step<'a> {
    clause: Clause,
    text: Line<'a>,
    attachment: Attachment<'a>,
}

#[derive(Default)]
enum Attachment<'a> {
    #[default]
    None,
    Table(Vec<Row<'a>>),
    Json(Vec<Line<'a>>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TableBoundary {
    BlankLine,
    ThematicBreak,
}

impl TableBoundary {
    fn detail(self) -> &'static str {
        match self {
            Self::BlankLine => "unexpected table row after blank line",
            Self::ThematicBreak => "unexpected table row after thematic break",
        }
    }
}

struct Case<'a> {
    title: &'a str,
    line: usize,
    outline: bool,
    steps: Vec<Step<'a>>,
    examples: Vec<Vec<Row<'a>>>,
    examples_closed: Option<TableBoundary>,
}

#[derive(Default)]
struct Feature<'a> {
    slug: Option<&'a str>,
    /// Whether a scenario is a sequence of commands.
    stateful: bool,
    enums: BTreeMap<&'a str, Vec<String>>,
    ints: BTreeSet<&'a str>,
    /// Field names, with one `[]` for each array level the tag looks into.
    optionals: BTreeSet<&'a str>,
    ranges: BTreeMap<&'a str, NumberRange>,
    title: Option<Line<'a>>,
    rules: Vec<String>,
    rule_lines: Vec<usize>,
    background: Vec<Step<'a>>,
    rule_background: Vec<Step<'a>>,
    rule_background_line: Option<usize>,
    scenarios: Vec<Scenario>,
    rule_has_case: bool,
}

enum Block<'a> {
    Description,
    Background(usize, Vec<Step<'a>>),
    Scenario(Case<'a>),
}

pub(super) fn error(line: usize, message: impl std::fmt::Display) -> String {
    format!("line {line}: {message}")
}

fn key_shape_valid(key: &str) -> bool {
    key.starts_with(|c: char| c.is_ascii_lowercase())
        && key.bytes().all(|c| c.is_ascii_alphanumeric())
}

/// Why `key` cannot be a field, and what to write instead.
fn invalid_key(key: &str) -> String {
    let fix = if key_shape_valid(key) {
        format!("Lean uses this word itself. Rename the field, for example to `{key}Value`")
    } else {
        "Rename the field: start with a lowercase letter and use only letters and digits, as in `itemCount`".into()
    };
    format!("invalid or reserved Lean field name {key:?}. {fix}")
}

fn key_valid(key: &str) -> bool {
    key_shape_valid(key)
        && !crate::lean_audit::is_reserved_member(key)
        && !matches!(
            key,
            "abbrev"
                | "attribute"
                | "axiom"
                | "by"
                | "calc"
                | "class"
                | "def"
                | "deriving"
                | "do"
                | "else"
                | "end"
                | "example"
                | "export"
                | "false"
                | "for"
                | "from"
                | "fun"
                | "have"
                | "if"
                | "import"
                | "in"
                | "include"
                | "inductive"
                | "infix"
                | "instance"
                | "let"
                | "macro"
                | "match"
                | "mutual"
                | "namespace"
                | "notation"
                | "opaque"
                | "open"
                | "partial"
                | "private"
                | "protected"
                | "return"
                | "section"
                | "show"
                | "syntax"
                | "then"
                | "theorem"
                | "true"
                | "universe"
                | "unsafe"
                | "variable"
                | "where"
                | "while"
                | "with"
                | "forall"
                | "structure"
                | "at"
                | "elab"
                | "extends"
                | "termination"
                | "noncomputable"
                | "public"
                | "scoped"
                | "local"
                | "as"
                | "prefix"
                | "postfix"
                | "builtin_initialize"
                | "initialize"
        )
}

fn title(line: usize, text: &str) -> Result<&str, String> {
    let text = text.trim();
    if text.is_empty() {
        return Err(error(line, "missing title"));
    }
    Ok(text)
}

/// The title of a heading. In Markdown, struck-through text is refused: it looks deleted, and it
/// would still be compiled.
fn heading_title(line: usize, text: &str, dialect: Dialect) -> Result<&str, String> {
    if dialect == Dialect::Markdown && is_struck(text) {
        return Err(error(line, STRUCK_HEADING));
    }
    title(line, text)
}

const STRUCK_HEADING: &str = "this heading is struck through, but it would still be checked; delete it with everything under it, or restore it by removing the `~` marks";

/// The text after a `@stateful` tag at the start of `text`.
fn after_stateful(text: &str) -> Option<&str> {
    text.strip_prefix("@stateful")
        .filter(|rest| rest.is_empty() || rest.starts_with(|ch: char| ch.is_whitespace()))
        .map(str::trim_start)
}

fn tag<'a>(feature: &mut Feature<'a>, (line, mut text): Line<'a>) -> Result<(), String> {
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
fn field_name(path: &str) -> &str {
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
                if atx_heading(&text).is_some_and(|heading| heading.starts_with("Feature:")) {
                    return slug.or_else(|| slug_hint.map(str::to_owned));
                }
                let mut line_feature = Feature::default();
                if !markdown_tag_line(&text)
                    || parse_markdown_tags(&mut line_feature, (1, &text)).is_err()
                {
                    return slug_hint.map(str::to_owned);
                }
                let enums = line_feature.enums.keys().map(|field| ("enum", field));
                let ints = line_feature.ints.iter().map(|field| ("int", field));
                let optionals = line_feature.optionals.iter();
                let optionals = optionals.map(|field| ("optional", field));
                let ranges = line_feature.ranges.keys().map(|field| ("range", field));
                let stateful = line_feature.stateful.then_some(("stateful", &""));
                let tags = enums.chain(ints).chain(optionals).chain(ranges);
                for (kind, field) in tags.chain(stateful) {
                    if !seen_fields.insert((kind, (*field).to_owned())) {
                        return slug_hint.map(str::to_owned);
                    }
                }
                if let Some(found) = line_feature.slug {
                    if slug.is_some() {
                        return slug_hint.map(str::to_owned);
                    }
                    slug = Some(found.to_owned());
                }
            }
            _ => return slug_hint.map(str::to_owned),
        }
    }
    slug.or_else(|| slug_hint.map(str::to_owned))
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

fn finish_feature(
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
    let mut expectations = BTreeMap::new();
    for scenario in &feature.scenarios {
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

fn close_tables_on_blank_line(
    block: &mut Block<'_>,
    attachment_closed: &mut Option<TableBoundary>,
) {
    let steps = match block {
        Block::Description => return,
        Block::Background(_, steps) => steps.as_slice(),
        Block::Scenario(case) => {
            if case.examples.last().is_some_and(|rows| rows.len() >= 2)
                && case.examples_closed.is_none()
            {
                case.examples_closed = Some(TableBoundary::BlankLine);
            }
            if !case.examples.is_empty() {
                return;
            }
            case.steps.as_slice()
        }
    };
    if steps
        .last()
        .is_some_and(|step| matches!(&step.attachment, Attachment::Table(rows) if !rows.is_empty()))
        && attachment_closed.is_none()
    {
        *attachment_closed = Some(TableBoundary::BlankLine);
    }
}

fn parse_classic_lines(slug_hint: Option<&str>, source: &str) -> Result<FeatureSpec, String> {
    let mut feature = Feature::default();
    let mut block = Block::Description;
    let mut attachment_closed = None;
    let mut lines = source.lines().enumerate().map(|(i, s)| (i + 1, s));
    while let Some((line, raw)) = lines.next() {
        let text = raw.trim();
        if text.is_empty() || text.starts_with('#') {
            check_language(line, text)?;
            continue;
        }
        if hides_keyword(text) {
            return Err(error(line, INVISIBLE_KEYWORD));
        }
        if feature.title.is_none() {
            parse_classic_header(&mut feature, (line, text))?;
            continue;
        }
        if let Some(next) = start_block(&mut feature, &mut block, (line, text), Dialect::Classic)? {
            block = next;
            attachment_closed = None;
            continue;
        }
        parse_block_line(&mut block, (line, text), &mut attachment_closed, &mut lines)?;
    }
    finish_block(&mut feature, block, Dialect::Classic)?;
    check_unused_rule_background(&feature)?;
    finish_feature(feature, slug_hint, "expected Feature:")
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

fn parse_markdown_items(
    slug_hint: Option<&str>,
    items: &[MdItem],
    scanner_err: Option<String>,
) -> Result<FeatureSpec, String> {
    let mut feature = Feature::default();
    let mut block = Block::Description;
    let mut attachment_closed = None;
    for item in items {
        match item {
            MdItem::Blank => close_tables_on_blank_line(&mut block, &mut attachment_closed),
            MdItem::Indented { line, text } => {
                parse_markdown_indented(&feature, &block, (*line, text))?;
            }
            MdItem::Fence {
                line,
                info,
                body,
                origin,
            } => {
                parse_markdown_fence(
                    &feature,
                    &mut block,
                    attachment_closed,
                    MdFence {
                        line: *line,
                        info: info.as_str(),
                        origin: *origin,
                        body,
                    },
                )?;
            }
            MdItem::Line {
                line,
                top_block,
                bullet,
                text,
            } => {
                if let Some(clause) = parse_markdown_line(
                    &mut feature,
                    &mut block,
                    &mut attachment_closed,
                    MdLine {
                        line: *line,
                        top_block: *top_block,
                        bullet: bullet.as_deref(),
                        text: text.as_str(),
                    },
                )? {
                    let clause = (*line, clause);
                    parse_markdown_clause(
                        &mut feature,
                        &mut block,
                        &mut attachment_closed,
                        clause,
                    )?;
                }
            }
        }
    }
    if let Some(err) = scanner_err {
        return Err(err);
    }
    finish_block(&mut feature, block, Dialect::Markdown)?;
    check_unused_rule_background(&feature)?;
    finish_feature(feature, slug_hint, "expected # Feature:")
}

/// A heading, step or table row that the Markdown around it was taken off.
fn parse_markdown_clause<'a>(
    feature: &mut Feature<'a>,
    block: &mut Block<'a>,
    attachment_closed: &mut Option<TableBoundary>,
    (line, clause): Line<'a>,
) -> Result<(), String> {
    if feature.title.is_none() {
        let Some(name) = clause.strip_prefix("Feature:") else {
            return Err(error(line, "expected # Feature:"));
        };
        feature.title = Some((line, heading_title(line, name, Dialect::Markdown)?));
    } else if let Some(next) = start_block(feature, block, (line, clause), Dialect::Markdown)? {
        *block = next;
        *attachment_closed = None;
    } else {
        parse_block_line(
            block,
            (line, clause),
            attachment_closed,
            &mut std::iter::empty(),
        )?;
    }
    Ok(())
}

fn parse_markdown_indented(
    feature: &Feature<'_>,
    block: &Block<'_>,
    (line, text): Line<'_>,
) -> Result<(), String> {
    if feature.title.is_some() && matches!(block, Block::Description) {
        return Ok(());
    }
    if section_heading(text) || step_keyword(text).is_some_and(|(keyword, _)| keyword != "*") {
        return Err(error(line, MARKDOWN_SYNTAX));
    }
    if feature.title.is_none() {
        return Err(error(line, "expected # Feature:"));
    }
    match block {
        Block::Scenario(case) if !case.examples.is_empty() => {
            Err(error(line, "expected a pipe-delimited table row"))
        }
        _ => Err(error(line, EXPECTED_MARKDOWN_CLAUSE)),
    }
}

#[derive(Clone, Copy)]
struct MdFence<'a> {
    line: usize,
    info: &'a str,
    origin: FenceOrigin,
    body: &'a [(usize, String)],
}

#[derive(Clone, Copy)]
struct MdLine<'a> {
    line: usize,
    top_block: bool,
    bullet: Option<&'a str>,
    text: &'a str,
}

fn parse_markdown_fence<'a>(
    feature: &Feature<'a>,
    block: &mut Block<'a>,
    attachment_closed: Option<TableBoundary>,
    fence: MdFence<'a>,
) -> Result<(), String> {
    let MdFence {
        line,
        info,
        origin,
        body,
    } = fence;
    if feature.title.is_none() {
        return Err(error(line, "expected # Feature:"));
    }
    if matches!(block, Block::Description) {
        return Ok(());
    }
    if origin == FenceOrigin::Standalone && attachment_closed == Some(TableBoundary::ThematicBreak)
    {
        return Err(error(line, "unexpected attachment after thematic break"));
    }
    if matches!(block, Block::Scenario(case) if !case.examples.is_empty()) {
        return Err(error(line, "expected a pipe-delimited table row"));
    }
    match origin {
        FenceOrigin::Standalone => {}
        FenceOrigin::Bullet => {
            return Err(error(
                line,
                "expected Given, When, Then, And, or But after list marker",
            ));
        }
        FenceOrigin::ListItem => return Err(error(line, EXPECTED_MARKDOWN_CLAUSE)),
    }
    let steps = match block {
        Block::Description => return Ok(()),
        Block::Background(_, steps) => steps,
        Block::Scenario(case) if case.examples.is_empty() => &mut case.steps,
        Block::Scenario(_) => return Err(error(line, "expected a pipe-delimited table row")),
    };
    let step = steps
        .last_mut()
        .ok_or_else(|| error(line, "code fence has no step"))?;
    if !matches!(info, "" | "json") {
        return Err(error(line, "expected a json code fence"));
    }
    if !matches!(step.attachment, Attachment::None) {
        return Err(error(line, "step already has an attachment"));
    }
    if body.iter().all(|(_, text)| text.is_empty()) {
        return Err(error(line, "empty JSON code fence"));
    }
    let lines = body.iter().map(|(n, s)| (*n, s.as_str())).collect();
    step.attachment = Attachment::Json(lines);
    Ok(())
}

/// Whether the line is a thematic break, not the separator a table is waiting for.
fn ends_at_thematic_break(block: &Block<'_>, top_block: bool, text: &str) -> bool {
    top_block && is_thematic_break(text) && !awaits_table_separator(block)
}

/// Tags belong above the Feature heading.
fn read_markdown_tag_line<'a>(
    feature: &mut Feature<'a>,
    (line, text): Line<'a>,
) -> Result<(), String> {
    if feature.title.is_some() {
        return Err(error(line, "tags must appear before the Feature heading"));
    }
    parse_markdown_tags(feature, (line, text))
}

fn parse_markdown_line<'a>(
    feature: &mut Feature<'a>,
    block: &mut Block<'a>,
    attachment_closed: &mut Option<TableBoundary>,
    line_item: MdLine<'a>,
) -> Result<Option<&'a str>, String> {
    if matches!(block, Block::Description) && feature.title.is_some() {
        return markdown_description_line(block, line_item);
    }
    let MdLine {
        line,
        top_block,
        bullet,
        text,
    } = line_item;
    if top_block && is_markdown_tag_position(feature, text) {
        read_markdown_tag_line(feature, (line, text))?;
        return Ok(None);
    }
    if top_block && let Some(heading) = atx_heading(text) {
        return markdown_heading_clause(block, feature.title.is_some(), (line, heading));
    }
    check_markdown_body_line(feature.title.is_some(), (line, text))?;
    if ends_at_thematic_break(block, top_block, text) {
        close_at_thematic_break(block, attachment_closed);
        return Ok(None);
    }
    if let Some(item) = bullet {
        *attachment_closed = None;
        return markdown_list_clause(block, (line, item));
    }
    markdown_plain_line(block, (line, text))
}

/// Whether `text` reads as a tag line, which after the heading takes a stricter reading.
fn is_markdown_tag_position(feature: &Feature<'_>, text: &str) -> bool {
    if feature.title.is_some() {
        is_misplaced_markdown_tag(text)
    } else {
        markdown_tag_line(text)
    }
}

/// A line of a block that is no heading and no list item: a table row, or a mistake.
fn markdown_plain_line<'a>(
    block: &Block<'a>,
    (line, text): Line<'a>,
) -> Result<Option<&'a str>, String> {
    if text.starts_with('|') {
        return Ok(Some(text));
    }
    match block {
        Block::Scenario(case) if !case.examples.is_empty() => {
            Err(error(line, "expected a pipe-delimited table row"))
        }
        _ => Err(error(line, EXPECTED_MARKDOWN_CLAUSE)),
    }
}

/// A line under the feature heading and before the first block, where prose is allowed.
fn markdown_description_line<'a>(
    block: &Block<'a>,
    MdLine {
        line,
        top_block,
        bullet,
        text,
    }: MdLine<'a>,
) -> Result<Option<&'a str>, String> {
    if top_block && is_misplaced_markdown_tag(text) {
        return Err(error(line, "tags must appear before the Feature heading"));
    }
    if top_block && is_tag_list(text) {
        return Err(error(line, UNSUPPORTED_TAG));
    }
    if top_block && let Some(heading) = atx_heading(text) {
        return markdown_heading_clause(block, true, (line, heading));
    }
    if hidden_section_heading(text) {
        return Err(error(line, HIDDEN_SECTION_HEADING));
    }
    let emphasized = text.trim_start_matches(['*', '_']);
    if bare_gherkin_line(text) || (emphasized != text && section_heading(emphasized)) {
        return Err(error(line, MARKDOWN_SYNTAX));
    }
    if let Some(item) = bullet {
        return markdown_list_clause(block, (line, item));
    }
    Ok(None)
}

/// Refuses the text that is neither a tag nor a heading and may never stand in a feature.
fn check_markdown_body_line(has_feature: bool, (line, text): Line<'_>) -> Result<(), String> {
    if bare_gherkin_line(text) {
        return Err(error(line, MARKDOWN_SYNTAX));
    }
    if !has_feature {
        return Err(error(line, "expected # Feature:"));
    }
    if hidden_section_heading(text) {
        return Err(error(line, HIDDEN_SECTION_HEADING));
    }
    if markdown::has_backtick_info(text) {
        return Err(error(
            line,
            "backticks are not allowed in a backtick fence info string",
        ));
    }
    Ok(())
}

/// Whether the last `Examples:` table is still short of its second row, so that `---` is read as
/// part of it.
fn awaits_table_separator(block: &Block<'_>) -> bool {
    matches!(block, Block::Scenario(case) if case.examples.last().is_some_and(|rows| rows.len() < 2))
}

fn close_at_thematic_break(block: &mut Block<'_>, attachment_closed: &mut Option<TableBoundary>) {
    *attachment_closed = Some(TableBoundary::ThematicBreak);
    if let Block::Scenario(case) = block
        && !case.examples.is_empty()
    {
        case.examples_closed = Some(TableBoundary::ThematicBreak);
    }
}

pub(super) fn is_thematic_break(text: &str) -> bool {
    let mut chars = text.bytes().filter(|byte| !matches!(byte, b' ' | b'\t'));
    let Some(marker) = chars.next() else {
        return false;
    };
    matches!(marker, b'-' | b'*' | b'_')
        && chars.clone().all(|byte| byte == marker)
        && chars.count() >= 2
}

fn is_tag_name(name: &str) -> bool {
    matches!(
        name,
        "@slug" | "@enum" | "@int" | "@optional" | "@range" | "@stateful"
    )
}

fn starts_with_tag_call(text: &str) -> bool {
    let name = text.split_once('(').map(|(name, _)| name.trim_end());
    name.is_some_and(is_tag_name) || is_tag_name(text.trim())
}

fn is_named_tag_prefix(text: &str) -> bool {
    let name = text.split(['(', '`']).next().unwrap_or(text).trim_end();
    is_tag_name(name)
}

fn markdown_tag_line(text: &str) -> bool {
    if let Some(span) = text.strip_prefix('`') {
        return span.trim_start().starts_with('@');
    }
    is_named_tag_prefix(text)
}

fn is_misplaced_markdown_tag(text: &str) -> bool {
    if let Some(span) = text.strip_prefix('`') {
        let Some((body, rest)) = span.split_once('`') else {
            return false;
        };
        let body = body.trim();
        return starts_with_tag_call(body) && (body.contains('(') || rest.trim().is_empty());
    }
    starts_with_tag_call(text)
}

fn parse_markdown_tags<'a>(
    feature: &mut Feature<'a>,
    (line, mut text): Line<'a>,
) -> Result<(), String> {
    if !text.starts_with('`') {
        return tag(feature, (line, text));
    }
    while !text.is_empty() {
        let (body, rest) = text
            .strip_prefix('`')
            .and_then(|text| text.split_once('`'))
            .ok_or_else(|| error(line, "expected a backtick-wrapped tag"))?;
        let body = body.trim();
        if !body.starts_with('@') {
            return Err(error(line, "expected a backtick-wrapped tag"));
        }
        tag(feature, (line, body))?;
        text = rest.trim_start();
    }
    Ok(())
}

/// `CommonMark` 4.2: only a space, a tab or the end of the line may follow the opening hashes.
pub(super) fn atx_heading(text: &str) -> Option<&str> {
    let length = text.bytes().take_while(|&byte| byte == b'#').count();
    let body = &text[length..];
    if !(1..=6).contains(&length) || !(body.is_empty() || body.starts_with([' ', '\t'])) {
        return None;
    }
    let title = markdown::trim_md(body);
    let before_hashes = title.trim_end_matches('#');
    if before_hashes.is_empty() || before_hashes.ends_with([' ', '\t']) {
        Some(markdown::trim_md(before_hashes))
    } else {
        Some(title)
    }
}

/// Whether a line that is not a top-level heading still reads as a Gherkin section heading once
/// Unicode whitespace, blockquote markers and list markers are ignored. Such a line would
/// otherwise compile to nothing, so it is rejected instead of dropped.
fn hidden_section_heading(text: &str) -> bool {
    let visible = without_invisible(text);
    let mut text = visible.trim_start_matches(is_unicode_blank);
    while let Some(rest) = text.strip_prefix('>').or_else(|| strip_list_marker(text)) {
        text = rest.trim_start_matches(is_unicode_blank);
    }
    let hashes = text.bytes().take_while(|&byte| byte == b'#').count();
    (1..=6).contains(&hashes) && section_heading(text[hashes..].trim_matches(is_unicode_blank))
}

/// A Gherkin keyword line written as Markdown paragraph text. Unicode blanks around a section
/// keyword do not exempt it: a setext underline makes the line a heading that keeps them.
fn bare_gherkin_line(text: &str) -> bool {
    let text = without_invisible(text);
    section_heading(text.trim_matches(is_unicode_blank))
        || step_keyword(&text).is_some_and(|(keyword, _)| keyword != "*")
}

/// Unicode whitespace and the characters that render as nothing. `CommonMark` reads all of them
/// as content, so a heading padded with one is not a keyword heading. The ranges are the Unicode
/// `Default_Ignorable_Code_Point` set, which covers bidi marks, the soft hyphen and the old
/// Mongolian vowel separator as well as the zero-width spaces.
fn is_unicode_blank(ch: char) -> bool {
    ch.is_whitespace()
        || matches!(
            ch,
            '\u{ad}'
                | '\u{34f}'
                | '\u{61c}'
                | '\u{115f}'..='\u{1160}'
                | '\u{17b4}'..='\u{17b5}'
                | '\u{180b}'..='\u{180f}'
                | '\u{200b}'..='\u{200f}'
                | '\u{202a}'..='\u{202e}'
                | '\u{2060}'..='\u{206f}'
                | '\u{3164}'
                | '\u{fe00}'..='\u{fe0f}'
                | '\u{feff}'
                | '\u{ffa0}'
                | '\u{fff0}'..='\u{fff8}'
                | '\u{1bca0}'..='\u{1bca3}'
                | '\u{1d173}'..='\u{1d17a}'
                | '\u{e0000}'..='\u{e0fff}'
        )
}

/// A `Default_Ignorable_Code_Point` or format (Cf) character that is not whitespace. The match
/// arm lists the Cf characters of Unicode 17 that `is_unicode_blank` does not already cover.
pub(crate) fn is_invisible(ch: char) -> bool {
    (is_unicode_blank(ch) && !ch.is_whitespace())
        || matches!(
            ch,
            '\u{600}'..='\u{605}'
                | '\u{6dd}'
                | '\u{70f}'
                | '\u{890}'..='\u{891}'
                | '\u{8e2}'
                | '\u{fff9}'..='\u{fffb}'
                | '\u{110bd}'
                | '\u{110cd}'
                | '\u{13430}'..='\u{1343f}'
        )
}

fn without_invisible(text: &str) -> Cow<'_, str> {
    if text.contains(is_invisible) {
        Cow::Owned(text.chars().filter(|&ch| !is_invisible(ch)).collect())
    } else {
        Cow::Borrowed(text)
    }
}

const SECTION_KEYWORDS: [&str; 8] = [
    "Feature",
    "Rule",
    "Background",
    "Scenario",
    "Scenario Outline",
    "Scenario Template",
    "Examples",
    "Scenarios",
];
const STEP_KEYWORDS: [&str; 5] = ["Given", "When", "Then", "And", "But"];

/// Whether `text` opens with one of `keywords` once invisible characters between two of its
/// letters are skipped, and at least one was skipped. An invisible character at the keyword's
/// edge or beside the space of `Scenario Outline` is left to `UNICODE_SPACE_HEADING`.
fn split_keyword(text: &str, keywords: &[&str]) -> bool {
    let text = text.trim_start_matches(is_unicode_blank);
    keywords.iter().any(|keyword| {
        let mut rest = text;
        let mut split = false;
        let mut previous = ' ';
        for expected in keyword.chars() {
            if previous != ' ' && expected != ' ' {
                let joined = rest.trim_start_matches(is_invisible);
                split |= joined.len() < rest.len();
                rest = joined;
            }
            let Some(next) = rest.strip_prefix(expected) else {
                return false;
            };
            rest = next;
            previous = expected;
        }
        split
            && rest
                .chars()
                .next()
                .is_none_or(|ch| ch == ':' || is_unicode_blank(ch) || is_invisible(ch))
    })
}

/// A `.feature` line that reads as a keyword line only once invisible characters are removed.
/// The classic reader would otherwise take it for description text and drop it.
fn hides_keyword(text: &str) -> bool {
    let Cow::Owned(visible) = without_invisible(text) else {
        return false;
    };
    let visible = visible.trim();
    !section_heading(text)
        && step_keyword(text).is_none()
        && (section_heading(visible)
            || step_keyword(visible).is_some_and(|(keyword, _)| keyword != "*"))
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

/// The section keyword `text` spells in another case, with a space before its colon or with a
/// full-width colon. Read as prose it would drop a rule or a scenario.
fn misspelt_section(text: &str) -> Option<&'static str> {
    let (name, _) = text.split_once([':', '\u{ff1a}'])?;
    let words: Vec<_> = name.split_whitespace().collect();
    let name = words.join(" ");
    SECTION_KEYWORDS
        .into_iter()
        .find(|keyword| keyword.eq_ignore_ascii_case(&name))
        .filter(|_| !section_heading(text))
}

fn check_section_spelling(line: usize, text: &str) -> Result<(), String> {
    misspelt_section(text).map_or(Ok(()), |keyword| {
        Err(error(
            line,
            format!("write the keyword as `{keyword}:`, or reword the line if it is prose"),
        ))
    })
}

/// The step keyword that `text` spells in another case or with a colon.
fn misspelt_step(text: &str) -> Option<&'static str> {
    let word = text.split_whitespace().next()?.trim_end_matches(':');
    STEP_KEYWORDS
        .into_iter()
        .find(|keyword| keyword.eq_ignore_ascii_case(word))
}

/// Why a line inside a scenario is neither a step nor its values.
fn unexpected_text(line: usize, text: &str) -> String {
    let text = strip_list_marker(text).map_or(text, str::trim);
    if let Some(keyword) = misspelt_section(text) {
        return error(line, format!("write the keyword as `{keyword}:`"));
    }
    if let Some(keyword) = misspelt_step(text) {
        return error(line, format!("write the step keyword as `{keyword} `"));
    }
    if text.starts_with('@') {
        return error(line, UNSUPPORTED_TAG);
    }
    error(
        line,
        "expected a step, attachment, or scenario header; put a note on a line that starts with `#`",
    )
}

/// Whether a line after the feature heading holds nothing but tags, such as `@wip @slow`.
fn is_tag_list(text: &str) -> bool {
    text.split_whitespace().all(|word| {
        word.trim_matches('`')
            .strip_prefix('@')
            .is_some_and(|name| {
                !name.is_empty()
                    && name
                        .chars()
                        .all(|ch| ch.is_alphanumeric() || "-_".contains(ch))
            })
    }) && !text.is_empty()
}

/// The section keyword a heading opens with once Unicode blanks are ignored. The keyword must end
/// at a colon, a blank or the end of the text, so `Rule-of-thumb` stays prose.
fn heading_keyword(heading: &str) -> Option<&'static str> {
    let text = heading.trim_start_matches(is_unicode_blank);
    [
        "Feature",
        "Rule",
        "Background",
        "Scenario",
        "Examples",
        "Scenarios",
    ]
    .into_iter()
    .find(|keyword| {
        text.strip_prefix(keyword).is_some_and(|rest| {
            rest.chars()
                .next()
                .is_none_or(|ch| ch == ':' || is_unicode_blank(ch))
        })
    })
}

fn strip_list_marker(text: &str) -> Option<&str> {
    let digits = text.bytes().take_while(u8::is_ascii_digit).count();
    let rest = if digits > 0 {
        text[digits..].strip_prefix(['.', ')'])?
    } else {
        text.strip_prefix(['-', '*', '+'])?
    };
    (rest.is_empty() || rest.starts_with(char::is_whitespace)).then_some(rest)
}

pub(crate) fn section_heading(text: &str) -> bool {
    matches!(
        text.split_once(':').map(|(key, _)| key),
        Some(
            "Feature"
                | "Rule"
                | "Background"
                | "Scenario"
                | "Scenario Outline"
                | "Scenario Template"
                | "Examples"
                | "Scenarios"
        )
    )
}

const UNSUPPORTED_TAG: &str = "tags on a rule, scenario or table have no effect, so they are refused; delete the tag, or move `@slug`, `@stateful`, `@enum`, `@int`, `@optional` and `@range` above the feature";
const MARKDOWN_SYNTAX: &str = "in .feature.md, prefix headings with '#' and steps with '-' or '*'";
const EXPECTED_MARKDOWN_CLAUSE: &str = "expected a step, attachment, or section heading";
const UNICODE_SPACE_HEADING: &str =
    "a Gherkin section heading must use ASCII spaces around its keyword";
const INVISIBLE_KEYWORD: &str = "a Gherkin keyword must not contain invisible characters";
const HIDDEN_SECTION_HEADING: &str = "a Gherkin section heading must be a top-level Markdown heading with ASCII spaces, not inside a paragraph, list item, or blockquote";

fn markdown_heading_clause<'a>(
    block: &Block<'a>,
    has_feature: bool,
    (line, heading): Line<'a>,
) -> Result<Option<&'a str>, String> {
    if section_heading(heading) {
        return section_heading_clause(block, has_feature, (line, heading));
    }
    check_heading_keyword(line, heading)?;
    if !has_feature {
        return Err(error(line, "expected # Feature:"));
    }
    check_section_spelling(line, heading)?;
    match block {
        Block::Description => Ok(None),
        _ => Err(error(line, EXPECTED_MARKDOWN_CLAUSE)),
    }
}

fn section_heading_clause<'a>(
    block: &Block<'a>,
    has_feature: bool,
    (line, heading): Line<'a>,
) -> Result<Option<&'a str>, String> {
    if has_feature && heading.starts_with("Feature:") {
        return Err(error(line, "duplicate Feature heading"));
    }
    if has_feature
        && !matches!(block, Block::Scenario(_))
        && (heading.starts_with("Examples:") || heading.starts_with("Scenarios:"))
    {
        return Err(error(line, "Examples require a Scenario Outline"));
    }
    Ok(Some(heading))
}

/// Refuses a heading that reads as a section heading but is not spelled as one.
fn check_heading_keyword(line: usize, heading: &str) -> Result<(), String> {
    if split_keyword(heading, &SECTION_KEYWORDS) {
        return Err(error(line, INVISIBLE_KEYWORD));
    }
    if heading_keyword(heading).is_some() {
        let keyword_part = heading.split(':').next().unwrap_or(heading);
        let message = if keyword_part
            .chars()
            .any(|ch| !matches!(ch, ' ' | '\t') && is_unicode_blank(ch))
        {
            UNICODE_SPACE_HEADING
        } else {
            "Gherkin section headings require a colon"
        };
        return Err(error(line, message));
    }
    // A format character outside `is_unicode_blank` at the keyword's edge.
    if heading_keyword(&without_invisible(heading)).is_some() {
        return Err(error(line, INVISIBLE_KEYWORD));
    }
    Ok(())
}

fn markdown_list_clause<'a>(
    block: &Block<'a>,
    (line, item): Line<'a>,
) -> Result<Option<&'a str>, String> {
    let item = item.trim_start();
    if split_keyword(item, &STEP_KEYWORDS) {
        return Err(error(line, INVISIBLE_KEYWORD));
    }
    let step = step_keyword(item).filter(|(_, body)| !body.is_empty());
    let visible = without_invisible(item);
    let visible_step =
        step_keyword(&visible).is_some_and(|(keyword, body)| keyword != "*" && !body.is_empty());
    match block {
        Block::Description if visible_step => Err(error(
            line,
            "unexpected Gherkin step outside Scenario or Background",
        )),
        Block::Description => Ok(None),
        Block::Scenario(case) if !case.examples.is_empty() => {
            Err(error(line, "expected a pipe-delimited table row"))
        }
        _ if step.is_some() => Ok(Some(item)),
        _ => Err(error(
            line,
            "expected Given, When, Then, And, or But after list marker",
        )),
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

fn start_block<'a>(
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

fn parse_block_line<'a>(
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

fn step_keyword(text: &str) -> Option<(&str, &str)> {
    let split = text.find(char::is_whitespace).unwrap_or(text.len());
    let keyword = &text[..split];
    matches!(keyword, "Given" | "When" | "Then" | "And" | "But" | "*")
        .then(|| (keyword, text[split..].trim()))
}

fn parse_row((line, text): Line<'_>) -> Result<Row<'_>, String> {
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

fn cell(text: &str) -> String {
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
fn cell_value(text: &str) -> String {
    if text.starts_with('"') {
        text.replace("\\|", "|")
    } else {
        cell(text)
    }
}

fn is_gfm_delimiter_row(cells: &[&str], expected_cols: usize) -> bool {
    cells.len() == expected_cols
        && expected_cols > 0
        && cells.iter().all(|cell| {
            let body = cell.strip_prefix(':').unwrap_or(cell);
            let body = body.strip_suffix(':').unwrap_or(body);
            !body.is_empty() && body.bytes().all(|byte| byte == b'-')
        })
}

fn markdown_table_separator(rows: &[Row<'_>]) -> Option<usize> {
    let [(header_line, header), (line, separator), ..] = rows else {
        return None;
    };
    (*line == header_line + 1 && is_gfm_delimiter_row(separator, header.len())).then_some(*line)
}

fn check_unused_rule_background(feature: &Feature<'_>) -> Result<(), String> {
    if !feature.rule_background.is_empty() && !feature.rule_has_case {
        return Err(error(
            feature.rule_background_line.unwrap_or(1),
            "Rule Background requires at least one scenario in the Rule",
        ));
    }
    Ok(())
}

fn remove_data_table_separators(steps: &mut [Step<'_>]) -> Result<(), String> {
    for step in steps {
        if let Attachment::Table(rows) = &mut step.attachment
            && let Some(line) = markdown_table_separator(rows)
        {
            if !matches!(rows[0].1.as_slice(), [key, value]
                if key.eq_ignore_ascii_case("field") && value.eq_ignore_ascii_case("value"))
            {
                return Err(error(
                    line,
                    "Markdown DataTable header before separator row must be '| field | value |'",
                ));
            }
            rows.remove(1);
        }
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

fn finish_block<'a>(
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
    for step in &steps {
        if step.clause == Clause::When && !matches!(step.attachment, Attachment::None) {
            return Err(error(
                step.text.0,
                "When steps do not take DataTable or JSON attachments",
            ));
        }
    }
    if feature.rules.is_empty() {
        feature.background = steps;
    } else {
        feature.rule_background = steps;
        feature.rule_background_line = Some(line);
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

fn remove_examples_separators(examples: &mut [Vec<Row<'_>>]) -> Result<(), String> {
    for rows in examples {
        if let Some(line) = rows.first().map(|(line, _)| *line) {
            if markdown_table_separator(rows).is_none() {
                return Err(error(
                    line,
                    "Markdown Examples table requires a '| --- |' separator row",
                ));
            }
            rows.remove(1);
        }
    }
    Ok(())
}

/// One row of an `Examples:` table by column name.
type Columns = BTreeMap<String, String>;

/// Reads the steps of a scenario as one call, or as a sequence of commands.
fn read_scenario<'a>(
    feature: &Feature<'_>,
    title: Line<'_>,
    steps: &mut dyn Iterator<Item = &'a Step<'a>>,
    values: Option<&Columns>,
    dialect: Dialect,
) -> Result<Scenario, String> {
    if feature.stateful {
        return machine::scenario(title, steps, values, &feature.enums, dialect);
    }
    scenario(title, steps, values, &feature.enums, dialect)
}

fn expand_case(feature: &mut Feature<'_>, case: &Case<'_>, dialect: Dialect) -> Result<(), String> {
    let steps = || {
        feature
            .background
            .iter()
            .chain(&feature.rule_background)
            .chain(&case.steps)
    };
    let read = |line: usize, values: Option<&Columns>| {
        read_scenario(feature, (line, case.title), &mut steps(), values, dialect)
    };
    if !case.outline {
        let scenario = read(case.line, None)?;
        feature.scenarios.push(scenario);
        return Ok(());
    }
    if case.examples.is_empty() {
        return Err(error(case.line, "Scenario Outline requires Examples"));
    }
    let mut expanded = Vec::new();
    for rows in &case.examples {
        let Some(((line, header), data)) = rows.split_first() else {
            return Err(error(
                case.line,
                "Examples requires a header and at least one row",
            ));
        };
        if data.is_empty()
            || header.iter().any(|col| col.is_empty())
            || header.iter().collect::<BTreeSet<_>>().len() != header.len()
        {
            return Err(error(
                *line,
                "Examples requires distinct columns and at least one row",
            ));
        }
        let names: Vec<_> = header.iter().map(|name| cell(name)).collect();
        for name in &names {
            check_column_use(name, *line, case.title, feature.stateful, steps())?;
        }
        for (line, row) in data {
            if row.len() != header.len() {
                return Err(error(
                    *line,
                    "Examples row has a different number of columns",
                ));
            }
            if row == header {
                return Err(error(
                    *line,
                    "this row repeats the header; start another table with its own Examples: line",
                ));
            }
            let values = names
                .iter()
                .cloned()
                .zip(row.iter().map(|value| cell_value(value)))
                .collect();
            expanded.push(read(*line, Some(&values))?);
        }
    }
    feature.scenarios.extend(expanded);
    Ok(())
}

/// Refuses a column whose values nothing checks. One in the title is a label. A `When` holds values
/// in a stateful feature only.
fn check_column_use<'a>(
    name: &str,
    line: usize,
    title: &str,
    stateful: bool,
    steps: impl Iterator<Item = &'a Step<'a>>,
) -> Result<(), String> {
    let placeholder = format!("<{name}>");
    let mut in_prose = false;
    if title.contains(&placeholder) {
        return Ok(());
    }
    for step in steps {
        let in_text = step.text.1.contains(&placeholder);
        let checked = match &step.attachment {
            Attachment::None => (stateful || step.clause != Clause::When) && in_text,
            Attachment::Table(rows) => rows
                .iter()
                .any(|(_, cells)| cells.iter().any(|text| cell(text).contains(&placeholder))),
            Attachment::Json(body) => body.iter().any(|(_, text)| text.contains(&placeholder)),
        };
        if checked {
            return Ok(());
        }
        in_prose |= in_text;
    }
    let problem = if in_prose {
        format!("Examples column {name:?} appears only in text that is not checked")
    } else {
        format!("no step uses the Examples column {name:?}, so its values would not be checked")
    };
    Err(error(
        line,
        format!(
            "{problem}; use `{placeholder}` in a Given or Then value, put it in the scenario title if it is a label, or delete the column"
        ),
    ))
}

/// Where a placeholder stands.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Site {
    Title,
    Text,
    Json,
}

/// Whether `<name>` was meant as a placeholder, although no column has that name. Comparisons,
/// arrows and closing HTML tags are not.
fn is_placeholder(name: &str) -> bool {
    name.contains(char::is_alphanumeric)
        && !name.contains('<')
        && !name.starts_with(|ch: char| ch.is_whitespace() || "=/-".contains(ch))
        && !name.ends_with(char::is_whitespace)
}

fn substitute<'a>(
    text: &'a str,
    values: Option<&Columns>,
    line: usize,
    site: Site,
    dialect: Dialect,
) -> Result<Cow<'a, str>, String> {
    let Some(values) = values else {
        return Ok(Cow::Borrowed(text));
    };
    let mut rest = text;
    let mut out = String::new();
    let mut quotes = Quotes::default();
    while let Some((prefix, after)) = rest.split_once('<') {
        out.push_str(prefix);
        if site != Site::Title {
            quotes.scan(prefix);
        }
        quotes.escaped = false;
        let placeholder = after
            .split_once('>')
            .and_then(|(name, suffix)| values.get(name).map(|value| (name, value, suffix)));
        let Some((name, value, suffix)) = placeholder else {
            if let Some((name, _)) = after.split_once('>') {
                check_unknown_placeholder(name, values, line)?;
            }
            out.push('<');
            rest = after;
            continue;
        };
        rest = suffix;
        if site != Site::Json
            && dialect == Dialect::Markdown
            && prefix.ends_with('`')
            && suffix.starts_with('`')
        {
            out.pop();
            rest = &suffix[1..];
        }
        push_cell(&mut out, (name, value), quotes.in_string, site, line)?;
    }
    out.push_str(rest);
    Ok(Cow::Owned(out))
}

/// Where a scan of a step stands among its quoted texts.
#[derive(Default)]
struct Quotes {
    in_string: bool,
    escaped: bool,
}

impl Quotes {
    fn scan(&mut self, text: &str) {
        for ch in text.chars() {
            if self.escaped {
                self.escaped = false;
            } else if self.in_string && ch == '\\' {
                self.escaped = true;
            } else if ch == '"' {
                self.in_string = !self.in_string;
            }
        }
    }
}

/// `<name>` names no column: refused if it was meant as a placeholder, and kept as text if not.
fn check_unknown_placeholder(name: &str, values: &Columns, line: usize) -> Result<(), String> {
    if is_placeholder(name) {
        return Err(error(line, format!("unknown Examples column <{name}>")));
    }
    if values.contains_key(name.trim()) {
        return Err(error(
            line,
            format!(
                "write `<{}>` without spaces inside the brackets",
                name.trim()
            ),
        ));
    }
    Ok(())
}

/// Writes the cell of column `name` where its placeholder stood.
fn push_cell(
    out: &mut String,
    (name, value): (&str, &String),
    in_string: bool,
    site: Site,
    line: usize,
) -> Result<(), String> {
    if in_string {
        if value.starts_with('"') {
            return Err(error(
                line,
                format!(
                    "`<{name}>` is inside quotes and its cell `{value}` is quoted too; remove one pair"
                ),
            ));
        }
        let quoted = Value::String(value.clone()).to_string();
        out.push_str(&quoted[1..quoted.len() - 1]);
        return Ok(());
    }
    if site == Site::Json && serde_json::from_str::<UniqueJson>(value).is_err() {
        return Err(error(
            line,
            format!(
                "the cell `{value}` for `<{name}>` is not a JSON value; write `\"<{name}>\"` in the JSON if it is text"
            ),
        ));
    }
    out.push_str(value);
    Ok(())
}

/// A When step is prose: it takes no attachment and no value.
fn check_when_step(
    step: &Step<'_>,
    values: Option<&Columns>,
    dialect: Dialect,
) -> Result<(), String> {
    if !matches!(step.attachment, Attachment::None) {
        return Err(error(
            step.text.0,
            "When steps do not take DataTable or JSON attachments",
        ));
    }
    let text = substitute(step.text.1, values, step.text.0, Site::Text, dialect)?;
    if let Some(lost) = dropped_value(&text, false) {
        return Err(error(
            step.text.0,
            format!(
                "`{lost}` reads as a value, but When text is not checked; move it to a Given step. If it is not a value, reword it, as in `When the {lost}`"
            ),
        ));
    }
    Ok(())
}

/// Fails for a bare word used as a value that is also the name of a field.
fn check_field_words(
    words: Vec<(usize, String, String)>,
    input: &Bindings,
    output: &Bindings,
) -> Result<(), String> {
    for (line, key, word) in words {
        if input.contains_key(&word) || output.contains_key(&word) {
            return Err(error(
                line,
                format!(
                    "`{key} is {word}` reads as the value of the field {word:?}, but a scenario needs the value itself; write it out, or quote the text: `\"{word}\"`"
                ),
            ));
        }
    }
    Ok(())
}

fn scenario<'a>(
    (line, name): Line<'_>,
    steps: &mut dyn Iterator<Item = &'a Step<'a>>,
    values: Option<&Columns>,
    enums: &BTreeMap<&str, Vec<String>>,
    dialect: Dialect,
) -> Result<Scenario, String> {
    let title = substitute(name, values, line, Site::Title, dialect)?.into_owned();
    if title.contains(['\n', '\r']) {
        return Err(error(line, "scenario title must fit on one line"));
    }
    let mut input = Bindings::new();
    let mut output = Bindings::new();
    let mut words = Vec::new();
    let mut lines = StepLines::default();
    for step in steps {
        let (dest, side) = match step.clause {
            Clause::Given => (&mut input, 0),
            Clause::Then => (&mut output, 1),
            Clause::When => {
                check_when_step(step, values, dialect)?;
                continue;
            }
        };
        let source = (step.text, &step.attachment);
        read_bindings(source, values, dest, enums, &mut words, dialect)?;
        // In an outline the values are in the row, which the scenario's own line names.
        lines.note(side, dest, values.map_or(Some(step.text.0), |_| None));
    }
    if output.is_empty() {
        return Err(error(line, "scenario requires at least one Then binding"));
    }
    check_field_words(words, &input, &output)?;
    Ok(Scenario {
        line,
        lines,
        title,
        input,
        output,
        commands: Vec::new(),
    })
}

/// Reads one value written outside JSON. A bare word is added to `words` with its line and key.
fn read_value(
    key: &str,
    text: &str,
    line: usize,
    enums: &BTreeMap<&str, Vec<String>>,
    words: &mut Vec<(usize, String, String)>,
) -> Result<Value, String> {
    let variants = enums.get(key).map_or(&[][..], Vec::as_slice);
    let value = scalar(key, text, variants).map_err(|message| error(line, message))?;
    if let Value::String(word) = &value
        && word == text
        && !variants.contains(word)
    {
        words.push((line, key.to_owned(), word.clone()));
    }
    Ok(value)
}

fn read_bindings(
    ((line, source), attachment): (Line<'_>, &Attachment<'_>),
    values: Option<&Columns>,
    dest: &mut Bindings,
    enums: &BTreeMap<&str, Vec<String>>,
    words: &mut Vec<(usize, String, String)>,
    dialect: Dialect,
) -> Result<(), String> {
    let text = substitute(source, values, line, Site::Text, dialect)?;
    if !matches!(attachment, Attachment::None)
        && let Some(lost) = dropped_value(&text, true)
    {
        return Err(error(
            line,
            format!(
                "`{lost}` reads as a value, but this step takes its values from the table or JSON under it; move it there, or reword the text"
            ),
        ));
    }
    let mut reader = StepReader {
        line,
        values,
        dest,
        enums,
        words,
        dialect,
    };
    match attachment {
        Attachment::None => reader.read_text(source, &text),
        Attachment::Table(rows) => reader.read_table(rows),
        Attachment::Json(body) => reader.read_json(body),
    }
}

/// A list or an object is refused in a step, but the message must show all of it, not only the
/// part before its first comma.
fn whole_list<'t>(text: &'t str, value: &'t str) -> &'t str {
    let close = match value.chars().next() {
        Some('[') => ']',
        Some('{') => '}',
        _ => return value,
    };
    let rest = text.find(value).map_or(value, |start| &text[start..]);
    rest.rfind(close).map_or(value, |end| &rest[..=end])
}

/// Where the values of one step are read from, and where they go.
struct StepReader<'r, 'e> {
    line: usize,
    values: Option<&'r Columns>,
    dest: &'r mut Bindings,
    enums: &'r BTreeMap<&'e str, Vec<String>>,
    words: &'r mut Vec<(usize, String, String)>,
    dialect: Dialect,
}

impl StepReader<'_, '_> {
    /// The `key is value` bindings written in the step itself.
    fn read_text(&mut self, source: &str, text: &str) -> Result<(), String> {
        let line = self.line;
        let bindings = split_bindings(text);
        self.check_split(source, text, bindings.len())?;
        for binding in bindings {
            let not_a_binding = || {
                error(
                    line,
                    format!("expected a key is value binding, got {binding:?}"),
                )
            };
            let end = binding
                .find(|c: char| c.is_whitespace() || c == '=')
                .ok_or_else(not_a_binding)?;
            let key = &binding[..end];
            let operation = binding[end..].trim_start();
            let value = operation
                .strip_prefix('=')
                .or_else(|| operation.strip_prefix("is "))
                .ok_or_else(not_a_binding)?;
            let value = whole_list(text, value.trim());
            let value = read_value(key, value, line, self.enums, self.words)?;
            insert(self.dest, key, value, line)?;
        }
        Ok(())
    }

    /// A cell must not change how many bindings its step holds.
    fn check_split(&self, source: &str, text: &str, count: usize) -> Result<(), String> {
        let Some(values) = self.values else {
            return Ok(());
        };
        let one_word = values.keys().map(|key| (key.clone(), "x".into())).collect();
        let plain = substitute(source, Some(&one_word), self.line, Site::Text, self.dialect)?;
        if split_bindings(&plain).len() != count {
            return Err(error(
                self.line,
                format!(
                    "a cell with `,` or ` and ` splits this step into other values, as `{text}`; quote the text in the cell"
                ),
            ));
        }
        Ok(())
    }

    fn read_table(&mut self, rows: &[Row<'_>]) -> Result<(), String> {
        check_table_header(rows)?;
        for (line, cells) in &rows[1..] {
            let [key, value] = cells.as_slice() else {
                return Err(error(*line, "DataTable requires exactly two columns"));
            };
            let read = |text: String| {
                substitute(&text, self.values, *line, Site::Text, self.dialect).map(Cow::into_owned)
            };
            let key = read(cell(key))?;
            let value = read(cell_value(value))?;
            let value = read_value(&key, &value, *line, self.enums, self.words)?;
            insert(self.dest, &key, value, *line)?;
        }
        Ok(())
    }

    fn read_json(&mut self, body: &[Line<'_>]) -> Result<(), String> {
        let line = self.line;
        let source = body
            .iter()
            .map(|(line, s)| {
                visible(s).map_err(|message| error(*line, message))?;
                substitute(s, self.values, *line, Site::Json, self.dialect)
            })
            .collect::<Result<Vec<_>, _>>()?
            .join("\n");
        let UniqueJson(Value::Object(object)) =
            serde_json::from_str(&source).map_err(|err: serde_json::Error| {
                error(
                    body.first().map_or(line, |first| first.0) + err.line().saturating_sub(1),
                    err,
                )
            })?
        else {
            return Err(error(line, "JSON DocString must be an object of bindings"));
        };
        for (key, value) in object {
            insert(self.dest, &key, value, line)?;
        }
        Ok(())
    }
}

fn is_table_header(cells: &[&str]) -> bool {
    matches!(cells, [key, value]
        if key.eq_ignore_ascii_case("field") && value.eq_ignore_ascii_case("value"))
}

/// Without a fixed header, a table that lists things would be read as fields and values.
fn check_table_header(rows: &[Row<'_>]) -> Result<(), String> {
    let Some((line, first)) = rows.first() else {
        return Ok(());
    };
    if is_table_header(first) {
        if rows.len() < 2 {
            return Err(error(*line, "this table needs at least one value"));
        }
        return rows[1..]
            .iter()
            .find(|(_, cells)| is_table_header(cells))
            .map_or(Ok(()), |(line, _)| {
                Err(error(*line, "this row repeats the table header"))
            });
    }
    let item: Vec<_> = rows
        .get(1)
        .map_or(&[][..], |(_, cells)| cells)
        .iter()
        .zip(first)
        .map(|(value, name)| {
            let value = cell_value(value);
            let json = serde_json::from_str::<Value>(&value).unwrap_or(Value::String(value));
            format!("{}: {json}", Value::from(cell(name)))
        })
        .collect();
    let list = if item.is_empty() {
        "{\"sku\": \"a1\", \"count\": 3}".to_owned()
    } else {
        format!("{{{}}}", item.join(", "))
    };
    Err(error(
        *line,
        format!(
            "a table under a step has two columns and starts with `| field | value |`, and each row below it is one field; write a list as JSON under the step, as in `{{\"items\": [{list}]}}`"
        ),
    ))
}

fn insert(dest: &mut Bindings, key: &str, value: Value, line: usize) -> Result<(), String> {
    if !key_valid(key) {
        return Err(error(line, invalid_key(key)));
    }
    if dest.contains_key(key) {
        return Err(error(line, format!("duplicate binding for {key:?}")));
    }
    dest.insert(key.to_owned(), value);
    Ok(())
}

/// The tags that some value has used.
#[derive(Default)]
struct SeenTags {
    enums: BTreeSet<String>,
    ints: BTreeSet<String>,
    optionals: BTreeSet<String>,
    ranges: BTreeSet<String>,
}

type Inferred = (Fields, Fields, Option<machine::Machine>);

/// Whether an output of these fields looks like the oracle's answer to a rejected input.
fn is_wire_error(output: &InferredFields) -> bool {
    let is_text = |ty: &WireType| {
        let value = match ty {
            WireType::Option(inner) => inner,
            other => other,
        };
        matches!(value, WireType::String | WireType::Enum { .. })
    };
    output.len() == 1 && output.get("error").is_some_and(is_text)
}

/// Refuses tags that cannot hold for one field at the same time.
fn check_tags_fit(feature: &Feature<'_>) -> Result<(), String> {
    let line = feature.title.map_or(1, |(line, _)| line);
    if let Some(key) = (feature.ints.iter()).find(|key| feature.enums.contains_key(**key)) {
        return Err(error(
            line,
            format!("{key:?} is declared both @int and @enum; keep one of them"),
        ));
    }
    if let Some(key) = (feature.ranges.keys()).find(|key| feature.enums.contains_key(**key)) {
        return Err(error(
            line,
            format!("{key:?} is declared both @range and @enum; keep one of them"),
        ));
    }
    let signed =
        |(key, range): &(&&str, &NumberRange)| range.min < 0 && !feature.ints.contains(*key);
    if let Some((key, range)) = feature.ranges.iter().find(signed) {
        return Err(error(
            line,
            format!(
                "the range {range} of {key:?} has negative numbers; declare the field with `@int({key})` too"
            ),
        ));
    }
    Ok(())
}

fn infer_feature(feature: &Feature<'_>) -> Result<Inferred, String> {
    check_tags_fit(feature)?;
    if !feature.stateful {
        return infer_sides(feature);
    }
    let (machine, seen) = machine::infer(feature)?;
    let line = feature.scenarios.first().map_or(1, |first| first.line);
    check_tags_used(feature, &seen, line)?;
    Ok((Fields::new(), Fields::new(), Some(machine)))
}

/// The input and the output of a feature without commands.
fn infer_sides(feature: &Feature<'_>) -> Result<Inferred, String> {
    let line = feature.scenarios.first().map_or(1, |first| first.line);
    let mut input = WireType::Unknown;
    let mut output = WireType::Unknown;
    let mut seen = SeenTags::default();
    for scenario in &feature.scenarios {
        let sides: [(&mut WireType, Side, &str, &str); 2] = [
            (&mut input, |s| &s.input, "SpecInput", "input"),
            (&mut output, |s| &s.output, "SpecOutput", "output"),
        ];
        for (known, side, name, context) in sides {
            let next = infer_object(side(scenario), name, feature, &mut seen)
                .map_err(|message| error(untyped_line(feature, scenario, side, name), message))?;
            merge(known, next, context).map_err(|_| {
                let message = conflict(feature, scenario, side, context);
                error(scenario.line, message)
            })?;
        }
    }
    let (WireType::Object { fields: input, .. }, WireType::Object { fields: output, .. }) =
        (input, output)
    else {
        return Err(error(
            feature.title.map_or(1, |(line, _)| line),
            "Feature requires at least one scenario",
        ));
    };
    if is_wire_error(&output) {
        return Err(error(
            line,
            "single string field \"error\" is reserved for wire rejections",
        ));
    }
    let input = known_fields(input, "").map_err(|message| error(line, message))?;
    let output = known_fields(output, "").map_err(|message| error(line, message))?;
    check_tags_used(feature, &seen, line)?;
    Ok((input, output, None))
}

/// Refuses a tag for a field that no scenario has.
fn check_tags_used(feature: &Feature<'_>, seen: &SeenTags, line: usize) -> Result<(), String> {
    let unused = |tag: &str, key: &str| error(line, format!("{tag} field {key:?} has no binding"));
    if let Some(key) = (feature.enums.keys()).find(|key| !seen.enums.contains(**key)) {
        return Err(unused("@enum", key));
    }
    if let Some(key) = (feature.ints.iter()).find(|key| !seen.ints.contains(**key)) {
        return Err(unused("@int", key));
    }
    if let Some(key) = (feature.optionals.iter()).find(|key| !seen.optionals.contains(**key)) {
        return Err(unused("@optional", key));
    }
    if let Some(key) = (feature.ranges.keys()).find(|key| !seen.ranges.contains(**key)) {
        return Err(unused("@range", key));
    }
    Ok(())
}

type Side = fn(&Scenario) -> &Bindings;

/// The line of the step that binds the first value without a type, else the scenario's.
fn untyped_line(feature: &Feature<'_>, scenario: &Scenario, side: Side, name: &str) -> usize {
    let lines = &scenario.lines.0[usize::from(name == "SpecOutput")];
    let untyped = side(scenario).iter().find(|(key, value)| {
        infer_value(value, key, name, feature, &mut SeenTags::default()).is_err()
    });
    untyped
        .and_then(|(key, _)| lines.get(key))
        .copied()
        .unwrap_or(scenario.line)
}

/// Explains why `scenario` does not fit the types of the scenarios before it, with the first one
/// that differs, its line and both values.
fn conflict(feature: &Feature<'_>, scenario: &Scenario, side: Side, context: &str) -> String {
    let infer = |scenario: &Scenario| {
        infer_object(side(scenario), context, feature, &mut SeenTags::default())
    };
    for earlier in &feature.scenarios {
        let (Ok(mut known), Ok(next)) = (infer(earlier), infer(scenario)) else {
            continue;
        };
        if let Err(message) = merge(&mut known, next, context) {
            let path = message.split(": ").next().unwrap_or(context);
            let values = value_at(side(scenario), path)
                .zip(value_at(side(earlier), path))
                .map_or_else(String::new, |(here, there)| format!(" {here}, but {there}"));
            return format!("{message},{values} on line {}", earlier.line);
        }
    }
    format!("{context}: inconsistent value types")
}

/// The value at a path such as `input.parcel.grams`. `None` is the whole input or output.
fn value_at<'a>(bindings: &'a Bindings, path: &str) -> Option<&'a Value> {
    let mut keys = path.split('.').skip(1);
    let mut value = bindings.get(keys.next()?)?;
    for key in keys {
        let Some(inner) = value.get(key) else { break };
        value = inner;
    }
    Some(value)
}

fn infer_object(
    object: &Bindings,
    name: &str,
    feature: &Feature<'_>,
    seen: &mut SeenTags,
) -> Result<WireType, String> {
    let mut fields = InferredFields::new();
    for (key, value) in object {
        if !key_valid(key) {
            return Err(invalid_key(key));
        }
        let child = format!("{name}_{}", to_pascal_case(key));
        let ty = infer_value(value, key, &child, feature, seen)?;
        fields.insert(key.clone(), ty);
    }
    Ok(WireType::Object {
        type_name: name.to_owned(),
        fields,
    })
}

/// `path` is the field name, with one `[]` for each array level around `value`.
fn infer_value(
    value: &Value,
    path: &str,
    name: &str,
    feature: &Feature<'_>,
    seen: &mut SeenTags,
) -> Result<WireType, String> {
    if !feature.optionals.contains(path) {
        return infer_present(value, path, name, feature, seen);
    }
    seen.optionals.insert(path.to_owned());
    let inner = if value.is_null() {
        WireType::Unknown
    } else {
        infer_present(value, path, name, feature, seen)?
    };
    Ok(WireType::Option(Box::new(inner)))
}

/// The type of a value that is not an optional one, or that is present.
fn infer_present(
    value: &Value,
    path: &str,
    name: &str,
    feature: &Feature<'_>,
    seen: &mut SeenTags,
) -> Result<WireType, String> {
    let key = field_name(path);
    if !value.is_array()
        && !value.is_null()
        && let Some(found) = infer_tagged(value, key, name, feature, seen)
    {
        return found;
    }

    match value {
        Value::Bool(_) => Ok(WireType::Bool),
        Value::String(_) => Ok(WireType::String),
        Value::Number(n) if n.as_u64().is_some_and(|n| n <= MAX_SAFE_INT) => Ok(WireType::Nat),
        Value::Number(number) => Err(number_error(key, number)),
        Value::Null => Err(format!(
            "{key:?} is null, which only an optional value can be; declare it with `@optional({path})`, or give it a value"
        )),
        Value::Object(object) => infer_object(object, name, feature, seen),
        Value::Array(values) => infer_array(values, path, name, feature, seen),
    }
}

/// The type of a value of a field with a tag, or `None` when it has none.
fn infer_tagged(
    value: &Value,
    key: &str,
    name: &str,
    feature: &Feature<'_>,
    seen: &mut SeenTags,
) -> Option<Result<WireType, String>> {
    let signed = feature.ints.contains(key);
    if let Some(variants) = feature.enums.get(key) {
        // The commands and the state of a machine share the type of a field.
        let shared = feature.stateful.then(|| to_pascal_case(key));
        let name = shared.as_deref().unwrap_or(name);
        Some(infer_enum(value, key, name, variants, seen))
    } else if let Some(range) = feature.ranges.get(key) {
        Some(infer_ranged(value, key, signed, *range, seen))
    } else {
        signed.then(|| infer_int(value, key, seen))
    }
}

/// The type of a value of an `@enum` field.
fn infer_enum(
    value: &Value,
    key: &str,
    name: &str,
    variants: &[String],
    seen: &mut SeenTags,
) -> Result<WireType, String> {
    if !value
        .as_str()
        .is_some_and(|s| variants.iter().any(|v| v == s))
    {
        return Err(format!("{key:?} must be one of {variants:?}, not {value}"));
    }
    seen.enums.insert(key.to_owned());
    Ok(WireType::Enum {
        name: format!("{name}_Enum"),
        variants: variants.to_vec(),
    })
}

/// The type of a value of an `@int` field.
fn infer_int(value: &Value, key: &str, seen: &mut SeenTags) -> Result<WireType, String> {
    let Value::Number(number) = value else {
        return Err(format!(
            "{key:?} is declared @int, so {value} must be an integer"
        ));
    };
    seen.ints.insert(key.to_owned());
    if is_safe_int(number) {
        Ok(WireType::Int)
    } else {
        Err(number_error(key, number))
    }
}

/// The type of a value of an `@range` field, which must be inside the range.
fn infer_ranged(
    value: &Value,
    key: &str,
    signed: bool,
    range: NumberRange,
    seen: &mut SeenTags,
) -> Result<WireType, String> {
    let Value::Number(number) = value else {
        return Err(format!(
            "{key:?} is declared @range, so {value} must be a whole number"
        ));
    };
    if signed {
        seen.ints.insert(key.to_owned());
    }
    seen.ranges.insert(key.to_owned());
    if !is_safe_int(number) || !signed && number.as_u64().is_none() {
        return Err(number_error(key, number));
    }
    if !(number.as_i64()).is_some_and(|number| range.contains(number.into())) {
        return Err(format!(
            "{key:?} is {number}, which is outside its range {range}. Correct the value, or ask whoever owns the rules whether the range is right"
        ));
    }
    Ok(WireType::Ranged { signed, range })
}

fn infer_array(
    values: &[Value],
    path: &str,
    name: &str,
    feature: &Feature<'_>,
    seen: &mut SeenTags,
) -> Result<WireType, String> {
    let mut element = WireType::Unknown;
    for (index, value) in values.iter().enumerate() {
        let inferred = infer_value(
            value,
            &format!("{path}[]"),
            &format!("{name}_Item"),
            feature,
            seen,
        )?;
        merge(&mut element, inferred, field_name(path)).map_err(|message| {
            format!("{message}, {value} after {}", Value::from(&values[..index]))
        })?;
    }
    Ok(WireType::Array(Box::new(element)))
}

/// Whether JavaScript represents `number` exactly. Excludes `-0`, which no integer type has.
fn is_safe_int(number: &serde_json::Number) -> bool {
    !is_negative_zero(number)
        && (number.as_i64()).is_some_and(|number| number.unsigned_abs() <= MAX_SAFE_INT)
}

/// `-0` parses as the integer 0 when numbers keep their digits, so the sign is checked apart.
fn is_negative_zero(number: &serde_json::Number) -> bool {
    number
        .as_f64()
        .is_some_and(|float| float == 0.0 && float.is_sign_negative())
}

/// Why `number` is not a value of the feature, and what to write instead.
fn number_error(key: &str, number: &serde_json::Number) -> String {
    if number.is_i64() && is_safe_int(number) {
        return format!(
            "{key:?}: {number} is negative; declare the field with `@int({key})` to make it a signed integer"
        );
    }
    let float = number.as_f64().unwrap_or(f64::INFINITY);
    let advice = if is_negative_zero(number) {
        "write 0, because an integer has no negative zero".to_owned()
    } else if float.fract() != 0.0 {
        "decimals are not supported because they are not exact; use whole minor units, such as cents instead of dollars".to_owned()
    } else if number.is_f64() && float.abs() < 9_007_199_254_740_992.0 {
        "write a whole number without a decimal point or an exponent".to_owned()
    } else {
        format!("the largest supported magnitude is {MAX_SAFE_INT}")
    };
    format!("{key:?}: {number} is not a supported number; {advice}")
}

fn merge(current: &mut WireType, next: WireType, context: &str) -> Result<(), String> {
    match (current, next) {
        (_, WireType::Unknown) => Ok(()),
        (current @ WireType::Unknown, next) => {
            *current = next;
            Ok(())
        }
        (WireType::Array(current), WireType::Array(next))
        | (WireType::Option(current), WireType::Option(next)) => merge(current, *next, context),
        (
            WireType::Object {
                fields: current, ..
            },
            WireType::Object { fields: next, .. },
        ) => {
            if current.keys().ne(next.keys()) {
                return Err(format!(
                    "{context}: mismatched field keys, expected {:?}, got {:?}",
                    current.keys().collect::<Vec<_>>(),
                    next.keys().collect::<Vec<_>>()
                ));
            }
            for (key, ty) in next {
                if let Some(existing) = current.get_mut(&key) {
                    merge(existing, ty, &format!("{context}.{key}"))?;
                }
            }
            Ok(())
        }
        (current, next) if *current == next => Ok(()),
        _ => Err(format!("{context}: inconsistent value types")),
    }
}

fn known_fields(fields: InferredFields, prefix: &str) -> Result<Fields, String> {
    fields
        .into_iter()
        .map(|(key, ty)| {
            let known = check_known(ty, &format!("{prefix}{key}"))?;
            Ok((key, known))
        })
        .collect()
}

fn check_known(ty: WireType, context: &str) -> Result<KnownWireType, String> {
    Ok(match ty {
        WireType::Unknown => {
            return Err(format!(
                "{context}: cannot infer the element type of an always-empty array"
            ));
        }
        WireType::Nat => KnownWireType::Nat,
        WireType::Int => KnownWireType::Int,
        WireType::Ranged { signed, range } => KnownWireType::Ranged { signed, range },
        WireType::Bool => KnownWireType::Bool,
        WireType::String => KnownWireType::String,
        WireType::Enum { name, variants } => KnownWireType::Enum { name, variants },
        WireType::Array(element) => KnownWireType::Array(Box::new(check_known(*element, context)?)),
        WireType::Option(inner) => check_known_option(*inner, context)?,
        WireType::Object { type_name, fields } => KnownWireType::Object {
            type_name,
            fields: known_fields(fields, &format!("{context}."))?,
        },
    })
}

fn check_known_option(inner: WireType, context: &str) -> Result<KnownWireType, String> {
    if inner == WireType::Unknown {
        return Err(format!(
            "{context}: cannot infer the type of an optional value that is null in every scenario; add a scenario where it has a value"
        ));
    }
    Ok(KnownWireType::Option(Box::new(check_known(
        inner, context,
    )?)))
}

/// Reads JSON whose objects name each key once.
pub(crate) fn parse_unique_json(text: &str) -> Result<Value, String> {
    serde_json::from_str(text)
        .map(|UniqueJson(value)| value)
        .map_err(|err| err.to_string())
}

struct UniqueJson(Value);

impl<'de> serde::Deserialize<'de> for UniqueJson {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserializer.deserialize_any(JsonVisitor).map(Self)
    }
}

struct JsonVisitor;

/// The only key of the map that stands for a number.
const NUMBER_TOKEN: &str = "$serde_json::private::Number";

impl<'de> serde::de::Visitor<'de> for JsonVisitor {
    type Value = Value;

    fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("a JSON value with unique object keys")
    }

    fn visit_map<A: serde::de::MapAccess<'de>>(self, mut map: A) -> Result<Value, A::Error> {
        let mut object = Bindings::new();
        while let Some((key, UniqueJson(value))) = map.next_entry::<String, UniqueJson>()? {
            // serde_json hands over a number that keeps its digits, such as `1.5`, as a map.
            if key == NUMBER_TOKEN {
                return value
                    .as_str()
                    .and_then(|digits| digits.parse().ok())
                    .map(Value::Number)
                    .ok_or_else(|| serde::de::Error::custom("invalid number"));
            }
            if object.contains_key(&key) {
                return Err(serde::de::Error::custom(format!(
                    "duplicate JSON key {key:?}"
                )));
            }
            object.insert(key, value);
        }
        Ok(Value::Object(object))
    }

    fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<Value, A::Error> {
        let mut array = Vec::new();
        while let Some(UniqueJson(value)) = seq.next_element()? {
            array.push(value);
        }
        Ok(Value::Array(array))
    }

    fn visit_str<E: serde::de::Error>(self, value: &str) -> Result<Value, E> {
        Ok(Value::from(value))
    }
    fn visit_u64<E: serde::de::Error>(self, value: u64) -> Result<Value, E> {
        Ok(Value::from(value))
    }
    fn visit_i64<E: serde::de::Error>(self, value: i64) -> Result<Value, E> {
        Ok(Value::from(value))
    }
    fn visit_f64<E: serde::de::Error>(self, value: f64) -> Result<Value, E> {
        Ok(Value::from(value))
    }
    fn visit_bool<E: serde::de::Error>(self, value: bool) -> Result<Value, E> {
        Ok(Value::Bool(value))
    }
    fn visit_unit<E: serde::de::Error>(self) -> Result<Value, E> {
        Ok(Value::Null)
    }
}

#[cfg(test)]
mod misreadings;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn feature_stems_distinguish_discovery_from_explicit_inputs() {
        for (path, stem, dialect) in [
            ("specs/01-clamp.feature", "01-clamp", Dialect::Classic),
            ("specs/01-clamp.feature.md", "01-clamp", Dialect::Markdown),
        ] {
            let path = Path::new(path);
            assert_eq!(feature_stem(path), Some((stem, dialect)));
            assert_eq!(dialect_and_stem(path), (Some(stem), dialect));
        }
        for path in [
            "specs/01-token-bucket.md",
            "specs/README.md",
            "specs/.feature",
            "specs/.feature.md",
        ] {
            assert_eq!(feature_stem(Path::new(path)), None, "{path}");
        }
        assert_eq!(
            dialect_and_stem(Path::new("source.markdown")),
            (Some("source"), Dialect::Markdown)
        );
        assert_eq!(
            dialect_and_stem(Path::new("x.feature.markdown")),
            (Some("x"), Dialect::Markdown)
        );
        assert_eq!(
            dialect_and_stem(Path::new("source.txt")),
            (Some("source"), Dialect::Classic)
        );
    }

    #[test]
    fn markdown_accepts_bare_tags_bom_and_section_aliases() {
        let source = "\u{feff}<!--\n---\n-->@slug(01-feature) @enum(mode: safe, fast)\n\
            ###### Feature: Input ####\n\
            <!-- inline -->## Rule: Preserve the input\n\
            ### Scenario Template: use <mode>\n\
            + Given mode is <mode>\n\
            - Then result is <mode>\n\
            # Scenarios:\n\
            | mode |\n\
            | :--: |\n\
            | fast |";
        let feature = parse_feature_with_dialect(None, source, Dialect::Markdown)
            .expect("parse Markdown aliases");
        assert_eq!(feature.slug, "01-feature");
        assert_eq!(feature.scenarios[0].title, "use fast");
        assert_eq!(feature.scenarios[0].input["mode"], "fast");
        assert_eq!(feature.scenarios[0].output["result"], "fast");
        assert!(
            parse_feature(
                None,
                "\u{feff}Feature: Input\nScenario: test\nThen result is 0"
            )
            .is_ok()
        );
    }

    #[test]
    fn markdown_reports_bare_gherkin_and_malformed_headings() {
        for clause in [
            "Feature: Duplicate",
            "Rule: Name",
            "Background:",
            "Scenario: Name",
            "Scenario Outline: Name",
            "Scenario Template: Name",
            "Examples:",
            "Scenarios:",
            "Given value is 1",
            "When evaluated",
            "Then result is 1",
            "And value is 1",
            "But result is 1",
        ] {
            let source = format!("# Feature: Input\n{clause}");
            assert_eq!(
                parse_feature_with_dialect(None, &source, Dialect::Markdown).expect_err(clause),
                error(2, MARKDOWN_SYNTAX)
            );
        }
        for clause in [
            "Feature Input",
            "Rule Missing colon",
            "Background value",
            "Scenario Outline Name",
            "Scenario Template Name",
            "Examples missing punctuation",
            "Scenarios name",
        ] {
            let source = format!("# Feature: Input\n## {clause}");
            assert_eq!(
                parse_feature_with_dialect(None, &source, Dialect::Markdown).expect_err(clause),
                error(2, "Gherkin section headings require a colon")
            );
        }
    }

    #[test]
    fn markdown_reports_invalid_tags_steps_and_attachments_at_source_lines() {
        for (suffix, line, detail) in [
            ("## Feature: Second", 2, "duplicate Feature heading"),
            (
                "`@slug(another)`",
                2,
                "tags must appear before the Feature heading",
            ),
            (
                "@enum(mode: safe)",
                2,
                "tags must appear before the Feature heading",
            ),
            (
                "text <!-- open\n## Rule: hidden",
                2,
                "unterminated HTML comment",
            ),
            (
                "- Given value is 1",
                2,
                "unexpected Gherkin step outside Scenario or Background",
            ),
            (
                "### Background:\n- prose",
                3,
                "expected Given, When, Then, And, or But after list marker",
            ),
            (
                "### Scenario: test\n- \n- Then result is 0",
                3,
                "expected Given, When, Then, And, or But after list marker",
            ),
            (
                "### Scenario: test\n- Then result is 0\n## Notes",
                4,
                EXPECTED_MARKDOWN_CLAUSE,
            ),
            (
                "### Scenario Outline: test\n#### Examples:\n## Notes",
                4,
                EXPECTED_MARKDOWN_CLAUSE,
            ),
            (
                "~~~rust\n### Scenario: hidden\n```\n~~~ trailing",
                2,
                "unterminated code fence",
            ),
            (
                "## Scenario: test\n- Then JSON\n```json\n{}\n~~~",
                4,
                "unterminated code fence",
            ),
            (
                "## Scenario: test\n```json\n{}\n```",
                3,
                "code fence has no step",
            ),
            (
                "## Scenario: test\n- Then JSON\n~~~yaml\n{}\n~~~",
                4,
                "expected a json code fence",
            ),
            (
                "## Scenario: test\n- Then JSON\n```j`son\n{}\n```",
                4,
                "backticks are not allowed in a backtick fence info string",
            ),
            (
                "## Scenario: test\n- Then JSON\n```\n  \n```",
                4,
                "empty JSON code fence",
            ),
            (
                "## Scenario: test\n- Then results\n| result | 0 |\n| --- | --- |",
                5,
                "Markdown DataTable header before separator row must be '| field | value |'",
            ),
        ] {
            let source = format!("# Feature: Input\n{suffix}");
            assert_eq!(
                parse_feature_with_dialect(None, &source, Dialect::Markdown).expect_err(suffix),
                error(line, detail),
                "{suffix}"
            );
        }
    }

    #[test]
    fn markdown_skips_only_the_first_delimiter_row() {
        let source = "# Feature: Input\n## Scenario Outline: <value>\n\
            - Then result is <value>\n\
            ### Examples:\n\
            | value |\n\
            | --- |\n\
            | \"---\" |";
        let feature = parse_feature_with_dialect(None, source, Dialect::Markdown)
            .expect("keep the last row as data");
        assert_eq!(feature.scenarios.len(), 1);
        assert_eq!(feature.scenarios[0].output["result"], "---");
    }

    #[test]
    fn expands_rule_backgrounds_outlines_tables_and_json() {
        let source = r#"
@slug(01-nested) @enum(mode: safe, dry-run)
Feature: Nested request
  A description of the feature

  Background:
    Given flag is true

  Scenario: Top-level scenario
    Given a request
      """json
      {"request":{"items":[],"mode":"safe"}}
      """
    Then count is 0 and note = "safe is good, and useful"

  Rule: Count items
    A rule description

    Scenario Template: Count <amount>
      Given a request
        """
        {"request":{"items":[{"amount":<amount>,"tag":"<tag>"}],"mode":"<mode>"}}
        """
      When counting <amount>
      And checking the tags
      Then results
        | field | value |
        | count | <amount> |
      But note is "<tag>"

      Scenarios:
        | amount | mode    | tag |
        | 7      | dry-run | a\|b |
      Examples:
        | amount | mode | tag |
        | 1 | safe | value |
"#;
        let feature = parse_feature(Some("unused"), source).expect("parse outlines");
        assert_eq!(feature.slug, "01-nested");
        assert_eq!(feature.module, "Nested");
        assert_eq!(feature.rules, ["Count items"]);
        assert_eq!(feature.scenarios.len(), 3);
        assert_eq!(feature.scenarios[1].title, "Count 7");
        assert_eq!(
            feature.scenarios[1].input["request"]["items"][0]["tag"],
            "a|b"
        );
        assert_eq!(feature.scenarios[1].output["count"], 7);
        let KnownWireType::Object { fields, .. } = &feature.input["request"] else {
            panic!("expected an object");
        };
        assert!(matches!(fields["items"], KnownWireType::Array(_)));
        assert!(matches!(fields["mode"], KnownWireType::Enum { .. }));
    }

    #[test]
    fn rejects_invalid_schema_with_source_lines() {
        for (invalid, detail) in [
            ("Given match is 1\n Then ready is true", "reserved"),
            (
                "Given value is 9007199254740992\n Then ready is true",
                "the largest supported magnitude is 9007199254740991",
            ),
            (
                "Given value is -1\n Then ready is true",
                "declare the field with `@int(value)`",
            ),
            (
                "Given value is 1.5\n Then ready is true",
                "use whole minor units, such as cents",
            ),
            (
                "Given value is 2.0\n Then ready is true",
                "without a decimal point or an exponent",
            ),
            (
                "Given value is -0\n Then ready is true",
                "an integer has no negative zero",
            ),
            (
                "Given value is null\n Then ready is true",
                "declare it with `@optional(value)`",
            ),
            (
                "Given data\n \"\"\"\n {\"value\":[[1],[null]]}\n \"\"\"\n Then ready is true",
                "declare it with `@optional(value[][])`",
            ),
            (
                "Given value is 1 and value is 2\n Then ready is true",
                "duplicate binding",
            ),
            ("And value is 1\n Then ready is true", "no preceding"),
            (
                "Given data\n \"\"\"\n {\"value\":42}",
                "unterminated JSON DocString",
            ),
            ("Given data\n | value |\n Then ready is true", "two columns"),
            (
                "Given value is 1\n Then ready is true\n Scenario: next\n Given other is 1\n Then ready is false",
                "mismatched field keys",
            ),
            (
                "Given value is 1\n Then ready is true\n Scenario: next\n Given value is false\n Then ready is false",
                "inconsistent value types",
            ),
        ] {
            let source = format!("Feature: schema\n Scenario: test\n {invalid}");
            let err = parse_feature(None, &source).expect_err(invalid);
            assert!(err.starts_with("line "), "{err}");
            assert!(err.contains(detail), "expected {detail:?} in {err}");
        }
    }

    fn field_types(fields: &Fields) -> Vec<String> {
        fields
            .iter()
            .map(|(key, ty)| format!("{key}: {}", compiler::type_name(ty)))
            .collect()
    }

    #[test]
    fn tags_make_fields_signed_and_optional_wherever_they_are() {
        let feature = parse_feature(
            None,
            r#"@slug(types) @int(delta, path) @enum(mood: good, bad)
@optional(note, mood, tags[], owner, grid[][])
Feature: Types
  Scenario: Values
    Given delta is 5, note is "null", mood is good
    And the rest is
      """
      {"tags":["a",null],"owner":{"delta":-1,"note":"x"},"grid":[[null,1],[]],"path":[0,-2]}
      """
    Then note is null and delta is -9007199254740991
  Scenario: Absent
    Given delta is -5, note is null, mood is null
    And the rest is
      """
      {"tags":[],"owner":null,"grid":[],"path":[]}
      """
    Then note is "none" and delta is 0
"#,
        )
        .expect("valid feature");
        assert_eq!(
            field_types(&feature.input),
            [
                "delta: Int",
                "grid: (List (List (Option Nat)))",
                "mood: (Option SpecInput_Mood_Enum)",
                "note: (Option String)",
                "owner: (Option SpecInput_Owner)",
                "path: (List Int)",
                "tags: (List (Option String))",
            ]
        );
        assert_eq!(
            field_types(&feature.output),
            ["delta: Int", "note: (Option String)"]
        );
        // Only `null` is the absent value. Quoted text is a string.
        assert_eq!(feature.scenarios[0].input["note"], "null");
        assert_eq!(feature.scenarios[1].output["note"], "none");
        assert_eq!(feature.declared["delta"], "@int");
        assert_eq!(feature.declared["tags[]"], "@optional");
        assert!(!feature.declared.contains_key("tags"));
    }

    #[test]
    fn type_tags_that_cannot_hold_are_refused() {
        for (tags, given, detail) in [
            (
                "@int(value)",
                "value is many",
                "is declared @int, so \"many\" must be an integer",
            ),
            ("@int(value)", "value is 1.5", "use whole minor units"),
            ("@int(value)", "value is -0", "no negative zero"),
            (
                "@int(value)",
                "value is -9007199254740992",
                "the largest supported magnitude",
            ),
            ("@int(value)", "value is null", "`@optional(value)`"),
            (
                "@int(other)",
                "value is 1",
                "@int field \"other\" has no binding",
            ),
            (
                "@int(value, value)",
                "value is 1",
                "duplicate @int field \"value\"",
            ),
            (
                "@int(value) @int(value)",
                "value is 1",
                "duplicate @int field",
            ),
            ("@int()", "value is 1", "expected @int(field)"),
            (
                "@int(value[])",
                "value is 1",
                "write `@int(value)`, not `@int(value[])`",
            ),
            (
                "@int(value) @enum(value: a, b)",
                "value is a",
                "declared both @int and @enum",
            ),
            (
                "@optional(value)",
                "value is null",
                "value: cannot infer the type of an optional value that is null in every scenario",
            ),
            (
                "@optional(other)",
                "value is 1",
                "@optional field \"other\" has no binding",
            ),
            (
                "@optional(value[])",
                "value is 1",
                "@optional field \"value[]\" has no binding",
            ),
            (
                "@optional(value) @optional(value)",
                "value is 1",
                "duplicate @optional field",
            ),
            (
                "@optional(value) @int(value)",
                "value is many",
                "must be an integer",
            ),
        ] {
            let source =
                format!("{tags}\nFeature: Types\n Scenario: One\n Given {given}\n Then ok is true");
            let err = parse_feature(None, &source).expect_err(&source);
            assert!(err.starts_with("line "), "{err}");
            assert!(err.contains(detail), "{tags}: {given}: {err}");
        }
        // A wire rejection has this shape, so an output of this type could pass for one.
        let source =
            "@optional(error)\nFeature: Types\n Scenario: One\n Given a is 1\n Then error is bad";
        let err = parse_feature(None, source).expect_err("reserved output");
        assert!(err.contains("reserved for wire rejections"), "{err}");
    }

    #[test]
    fn markdown_reads_type_tags_only_above_the_feature() {
        let body =
            "\n# Feature: Types\n\n## Scenario: One\n\n- Given delta is -1\n- Then note is x\n";
        for tags in [
            "`@int(delta)` `@optional(note)`",
            "@int(delta) @optional(note)",
        ] {
            let feature = parse_md(&format!("{tags}\n{body}")).expect(tags);
            assert_eq!(field_types(&feature.input), ["delta: Int"]);
            assert_eq!(field_types(&feature.output), ["note: (Option String)"]);
        }
        for tag in ["`@int(delta)`", "@optional(note)"] {
            let err = parse_md(&body.replace("## Scenario", &format!("{tag}\n\n## Scenario")))
                .expect_err(tag);
            assert!(
                err.contains("tags must appear before the Feature heading"),
                "{err}"
            );
        }
    }

    #[test]
    fn markdown_preserves_comments_in_quotes_and_code() {
        let source = "# Feature: Literals\n\
            <!--\n\
            multi-line block comment\n\
            -->\n\
            ## Rule: Preserve comment markers inside strings and code spans\n\
            Text with `<!-- inline -->`, ``unmatched `<!--` ``, ```foo``` and \"a <!-- quoted --> b\" <!-- stripped -->\n\
            `@scope/pkg` is normalized before lookup.\n\
            ### Scenario: Keep literal comments\n\
            - Given label is \"x <!-- y --> z\" <!-- tail comment -->\n\
            - Then out is \"a\\\"<!--\\\"b\" <!-- stripped -->";
        let feature = parse_feature_with_dialect(Some("01-literals"), source, Dialect::Markdown)
            .expect("preserve literals");
        assert_eq!(feature.scenarios[0].input["label"], "x <!-- y --> z");
        assert_eq!(feature.scenarios[0].output["out"], "a\"<!--\"b");

        let unclosed_inline = "# Feature: Inline\n\
            ### Scenario: First\n\
            - Then out is 1 <!-- unclosed\n\
            ### Scenario: Dropped\n\
            - Then out is 2\n\
            <!-- later comment -->";
        assert_eq!(
            parse_feature_with_dialect(Some("01-inline"), unclosed_inline, Dialect::Markdown)
                .expect_err("reject unclosed inline comment"),
            error(3, "unterminated HTML comment")
        );

        let fence_with_unclosed_comment = "# Feature: FenceComment\n\
            ### Scenario: First\n\
            - Then out\n\
              ```json <!-- open\n\
              {}\n\
              ```\n\
            <!-- end -->";
        assert_eq!(
            parse_feature_with_dialect(
                Some("01-fence-comment"),
                fence_with_unclosed_comment,
                Dialect::Markdown
            )
            .expect_err("reject unclosed inline comment on fence"),
            error(4, "unterminated HTML comment")
        );
    }

    #[test]
    fn markdown_handles_thematic_breaks_and_backtick_placeholders() {
        let valid = "\
# Feature: Outline
```ignore
# Feature: Indented prose ignored
```
    # Feature: Four spaces indented code ignored
    - Given wrong is 1
    <!-- ignored -->
### Scenario Outline: Value `<val>`
- Given count is `<val>`
- When computed
- Then results
  | field | value |
  | --- | --- |
  | doubled | `<out>` |
#### Examples:
  | val | out |
  | --- | --- |
  | 2 | 4 |
---
***
___
## Rule: After separator
### Scenario: Next
- Given count is 3
- When computed
- Then doubled is 6";
        let feature = parse_feature_with_dialect(Some("01-outline"), valid, Dialect::Markdown)
            .expect("parse backtick placeholders and thematic breaks");
        assert_eq!(feature.scenarios.len(), 2);
        assert_eq!(feature.scenarios[0].title, "Value 2");
        assert_eq!(feature.scenarios[0].input["count"], 2);
        assert_eq!(feature.scenarios[0].output["doubled"], 4);

        let classic_backticks = "Feature: Classic\n\
            Scenario Outline: Keep `<val>`\n\
              Given label is \"`<val>`\"\n\
              Then out is \"`<val>`\"\n\
              Examples:\n\
                | val |\n\
                | 2   |";
        let classic = parse_feature(Some("01-classic"), classic_backticks)
            .expect("preserve literal backticks in classic outlines");
        assert_eq!(classic.scenarios[0].input["label"], "`2`");
        assert_eq!(classic.scenarios[0].output["out"], "`2`");
    }

    #[test]
    fn markdown_rejects_invalid_when_clauses_and_tables() {
        let classic_when = "Feature: ClassicWhen\n\
            Scenario: Bad\n\
              When action\n\
                | field | value |\n\
                | x | 1 |\n\
              Then out is 1";
        assert_eq!(
            parse_feature(Some("01-classic-when"), classic_when)
                .expect_err("reject classic When attachment"),
            error(3, "When steps do not take DataTable or JSON attachments")
        );

        for (source, line, detail) in [
            (
                "# Feature: Invalid\n### Scenario: Bad prose\nGivn value is 1\n- Then out is 1",
                3,
                EXPECTED_MARKDOWN_CLAUSE,
            ),
            (
                "# Feature: Invalid\n### Background:\nprose line\n- Given x is 1",
                3,
                EXPECTED_MARKDOWN_CLAUSE,
            ),
            (
                "# Feature: Invalid\n### Scenario Outline: <x>\n- Then out is <x>\n#### Examples:\n| x |\n| 1 |",
                5,
                "Markdown Examples table requires a '| --- |' separator row",
            ),
            (
                "# Feature: Invalid\n### Scenario Outline: <x>\n- Then out is <x>\n#### Examples:\n| x |\n\n| --- |\n| 1 |",
                5,
                "Markdown Examples table requires a '| --- |' separator row",
            ),
            (
                "# Feature: Invalid\n### Scenario Outline: <x>\n- Then out is <x>\n#### Examples:\n| x |\n| --- |\n| 1 |\n---\n| 2 |",
                9,
                "unexpected table row after thematic break, start another Examples: section",
            ),
            (
                "# Feature: Invalid\n## Rule: Unused\n### Background:\n- Given broken\n## Rule: Active\n### Scenario: Ok\n- Then out is 1",
                3,
                "Rule Background requires at least one scenario in the Rule",
            ),
            (
                "# Feature: Invalid\n### Scenario: Bad When\n- When action\n```json\n{}\n```\n- Then out is 1",
                3,
                "When steps do not take DataTable or JSON attachments",
            ),
        ] {
            assert_eq!(
                parse_feature_with_dialect(Some("01-bad"), source, Dialect::Markdown)
                    .expect_err(source),
                error(line, detail),
                "{source}"
            );
        }
    }

    #[test]
    fn markdown_preserves_fence_context_and_thematic_break_precedence() {
        let nested_fence = "\
`@slug(01-fence)`
# Feature: Fences
`@slug` sets the route for callers.
`@enum` defines output variants.

- A prose note

```markdown
Nested example:
    ```
    code
    ```
~~~
tilde
~~~
```

~~~markdown
    ~~~
    code
    ~~~
~~~

## Rule: After fences
`@slug` can appear in rule prose too.
* * *

    <!-- ignored after spaced thematic break -->
    Given ignored is 1

- Outer prose bullet

      <!-- ignored 6-space code block inside bullet -->
      Given ignored_bullet is 1

### Scenario: Real
-   Given payload

    ```json
    {\"x\": 1}
    ```
- Then x is 1
";
        let feature = parse_feature_with_dialect(Some("01-fence"), nested_fence, Dialect::Markdown)
            .expect("parse nested fences, spaced breaks, and Prettier 4-space steps");
        assert_eq!(feature.rules, ["After fences"]);
        assert_eq!(feature.scenarios.len(), 1);
        assert_eq!(feature.scenarios[0].input["x"], 1);

        let dedented_list_fence = "\
# Feature: Dedent
- Note
  ```text
  unclosed

### Scenario: Next
- Then out is 1
";
        assert_eq!(
            parse_feature_with_dialect(Some("01-dedent"), dedented_list_fence, Dialect::Markdown)
                .expect_err("reject dedented list-item fence"),
            error(3, "unterminated code fence")
        );

        let misplaced_tag =
            "# Feature: Tagged\n`@slug(01-other)`\n### Scenario: S\n- Then x is 1\n";
        assert_eq!(
            parse_feature_with_dialect(Some("01-tagged"), misplaced_tag, Dialect::Markdown)
                .expect_err("reject tag call after Feature heading"),
            error(2, "tags must appear before the Feature heading")
        );

        assert_eq!(
            draft_slug(
                Some("01-draft"),
                "<!-- note --> `@slug(01-real)`\n# Feature: Draft\n",
                Dialect::Markdown
            ),
            Some("01-real".into())
        );
        assert_eq!(
            draft_slug(
                Some("01-draft"),
                "```markdown\n`@slug(01-fake)`\n```\n",
                Dialect::Markdown
            ),
            Some("01-draft".into())
        );
    }

    #[test]
    fn markdown_closes_tables_on_blank_lines_and_keeps_adjacent_backticks() {
        let joined_examples = "\
# Feature: SplitExamples
### Scenario Outline: <x>
- Then result is \"<x>\"
#### Examples:
| x |
| --- |
| one |

| x |
| --- |
| two |
";
        assert_eq!(
            parse_feature_with_dialect(Some("01-join"), joined_examples, Dialect::Markdown)
                .expect_err("reject second table separated by blank line"),
            error(
                9,
                "unexpected table row after blank line, start another Examples: section"
            )
        );

        let blank_before_row = "\
# Feature: GapExamples
### Scenario Outline: <x>
- Then result is <x>
#### Examples:
| x |
| --- |

| 1 |
";
        assert_eq!(
            parse_feature_with_dialect(Some("01-gap"), blank_before_row, Dialect::Markdown)
                .expect_err("reject blank line after Examples separator"),
            error(
                8,
                "unexpected table row after blank line, start another Examples: section"
            )
        );

        let blank_in_datatable = "\
# Feature: GapTable
### Scenario: Table
- Then results
  | field | value |

  | out | 1 |
";
        assert_eq!(
            parse_feature_with_dialect(Some("01-gap-dt"), blank_in_datatable, Dialect::Markdown)
                .expect_err("reject blank line inside DataTable"),
            error(6, "unexpected table row after blank line")
        );

        let fence_after_break = "\
# Feature: FenceAfterBreak
### Scenario: Broken
- Given payload
---
```json
{\"a\": 1}
```
- Then a is 1
";
        assert_eq!(
            parse_feature_with_dialect(
                Some("01-break-fence"),
                fence_after_break,
                Dialect::Markdown
            )
            .expect_err("reject JSON fence after thematic break"),
            error(5, "unexpected attachment after thematic break")
        );

        let adjacent = "\
# Feature: AdjacentBackticks
### Scenario Outline: <a><b>
- Given label is \"`<a><b>`\"
- Then out is \"<a><b>\"
#### Examples:
| a | b |
| --- | --- |
| x` | y |
";
        let feature = parse_feature_with_dialect(Some("01-adj"), adjacent, Dialect::Markdown)
            .expect("preserve literal backticks inside adjacent placeholder values");
        assert_eq!(feature.scenarios[0].input["label"], "`x`y`");

        for classic in [
            "Feature: Doc\nScenario: S\n  When act\n    \"\"\"json\n    {\"a\":1}\n    \"\"\"\n  Then out is 1\n",
            "Feature: Bg\nBackground:\n  When act\n    | field | value |\n    | a | 1 |\nScenario: S\n  Then out is 1\n",
        ] {
            assert_eq!(
                parse_feature(Some("01-when"), classic).expect_err(classic),
                error(3, "When steps do not take DataTable or JSON attachments")
            );
        }
    }

    #[test]
    fn markdown_list_stack_tabs_ordered_lists_comments_tags_and_examples_break_hold() {
        let two_space_unclosed = "\
# Feature: ListContinueUnclosed
- Prose bullet
  Continuation paragraph in bullet.
  ```text
  unclosed
### Scenario: Next
- Then out is 1
";
        assert_eq!(
            parse_feature_with_dialect(Some("01-unclosed"), two_space_unclosed, Dialect::Markdown)
                .expect_err("reject unclosed fence after 2-space list continuation"),
            error(4, "unterminated code fence")
        );

        let nested_after_closed = "\
# Feature: ListNestedFences
- Bullet
  Continuation paragraph keeps list indent.
  ```text
  first
  ```

    ```markdown
  ## Rule: Injected
    ```

  ```text
  second fence closed at 4 spaces
    ```

  ```text
  third fence closed at 5 spaces
     ```

1. First ordered item
   Continuation keeps indent 3.
    ```markdown
   ## Rule: OrderedInjected
    ```

- ```text
  bullet line fence in description
  ```

-   A note
    <!--
    comment inside 4-space list item
    -->
    Still in list note.

### Scenario: Real
-   Given payload
\t```json
\t{\"x\": 1}
\t```
-\tWhen run
-\tThen x is 1
";
        let feature =
            parse_feature_with_dialect(Some("01-lists"), nested_after_closed, Dialect::Markdown)
                .expect("parse list continuations, multi-fences, tabs, ordered list, and comments");
        assert_eq!(feature.rules, Vec::<String>::new());
        assert_eq!(feature.scenarios.len(), 1);
        assert_eq!(feature.scenarios[0].input["x"], 1);
    }

    #[test]
    fn markdown_bullet_fence_tags_and_examples_break_errors_hold() {
        let bullet_fence_in_scenario = "\
# Feature: BulletFenceStep
### Scenario: Bad
- ```json
  {\"a\": 1}
  ```
- Then a is 1
";
        assert_eq!(
            parse_feature_with_dialect(
                Some("01-bullet-fence"),
                bullet_fence_in_scenario,
                Dialect::Markdown
            )
            .expect_err("reject fence on bullet line inside Scenario"),
            error(
                3,
                "expected Given, When, Then, And, or But after list marker"
            )
        );

        assert_eq!(
            draft_slug(
                Some("01-draft"),
                "`@enum(speed: fast, slow) @slug(01-rate-limit)`\n# Feature: Later\n",
                Dialect::Markdown,
            ),
            Some("01-rate-limit".into())
        );

        let spaced_tag = "\
` @slug(01-spaced) `
# Feature: Spaced
### Scenario: Ok
- Then x is 1
";
        let spaced = parse_feature_with_dialect(Some("01-other"), spaced_tag, Dialect::Markdown)
            .expect("parse spaced inline-code tag");
        assert_eq!(spaced.slug, "01-spaced");

        let fence_after_examples_break = "\
# Feature: ExamplesBreakFence
### Scenario Outline: <x>
- Given val is 1
- Then result is <x>
#### Examples:
| x |
| --- |
| 1 |
---
```json
{}
```
";
        assert_eq!(
            parse_feature_with_dialect(
                Some("01-ex-break"),
                fence_after_examples_break,
                Dialect::Markdown
            )
            .expect_err("report thematic break on JSON fence after Examples"),
            error(10, "unexpected attachment after thematic break")
        );
    }

    #[test]
    fn markdown_ordered_fences_examples_nested_lists_and_comment_pop_hold() {
        for bad in [
            "# Feature: OrdStep\n### Scenario: Bad\n- Given a is 1\n1. ```json\n   {}\n   ```\n- Then a is 1\n",
            "# Feature: OrdParen\n### Scenario: Bad\n- Given a is 1\n1) ```json\n   {}\n   ```\n- Then a is 1\n",
            "# Feature: OrdNoStep\n### Scenario: Bad\n1. ```json\n   {}\n   ```\n- Then a is 1\n",
            "# Feature: OrdBg\n### Background:\n- Given a is 1\n1. ```json\n   {}\n   ```\n### Scenario: Ok\n- Then a is 1\n",
            "# Feature: NestedListStep\n### Scenario: Bad\n- Given a is 1\n- - ```json\n    {}\n    ```\n- Then a is 1\n",
        ] {
            let err = parse_feature_with_dialect(Some("01-bad-list"), bad, Dialect::Markdown)
                .expect_err("reject non-bullet list-item fence in step section");
            assert!(err.contains(EXPECTED_MARKDOWN_CLAUSE), "{bad}\n{err}");
        }

        for bad in [
            "# Feature: ExBulletFence\n### Scenario Outline: <x>\n- Given x is 1\n- Then x is <x>\n#### Examples:\n| x |\n| --- |\n| 1 |\n- ```json\n  {}\n  ```\n",
            "# Feature: ExOrdFence\n### Scenario Outline: <x>\n- Given x is 1\n- Then x is <x>\n#### Examples:\n| x |\n| --- |\n| 1 |\n1. ```json\n   {}\n   ```\n",
        ] {
            let err = parse_feature_with_dialect(Some("01-ex-fence"), bad, Dialect::Markdown)
                .expect_err("reject list-item fence inside Examples");
            assert_eq!(
                err,
                error(9, "expected a pipe-delimited table row"),
                "{bad}"
            );
        }

        for good in [
            "# Feature: SameLineNested\n- - ```markdown\n    ## Rule: Injected\n    ```\n### Scenario: Ok\n- Then a is 1\n",
            "# Feature: SameLinePrettier\n-   - ```markdown\n      ## Rule: Injected\n      ```\n### Scenario: Ok\n- Then a is 1\n",
            "# Feature: CommentPop\n-   Note\n    <!--\n    hidden\n-->\n    ```markdown\n    ## Rule: Injected\n    ```\n### Scenario: Ok\n- Then a is 1\n",
        ] {
            let parsed = parse_feature_with_dialect(Some("01-good"), good, Dialect::Markdown)
                .expect("parse nested same-line list fence and comment-popped indented block");
            assert_eq!(parsed.rules, Vec::<String>::new(), "{good}");
        }
    }

    #[test]
    fn markdown_list_containment_comments_wildcard_escape_and_tags_hold() {
        // CommonMark 4.6: the line that closes a comment stays HTML, so it opens no fence.
        let comment_fence = "# Feature: CommentFence4\n-   Note\n    <!--\n    comment\n    --> ```markdown\n    ## Rule: Injected\n    ```\n### Scenario: Real\n- Then a is 1\n";
        assert_eq!(
            parse_feature_with_dialect(Some("01-nested"), comment_fence, Dialect::Markdown)
                .expect_err("a heading after a comment-led line is nested in the item"),
            error(6, HIDDEN_SECTION_HEADING)
        );
        for nested_heading in [
            "# Feature: HeadingInList\n- Prose\n\n  ## Rule: Nested\n\n### Scenario: Real\n- Then a is 1\n",
            "# Feature: OrdHeadingInList\n1. First\n\n   ## Rule: Nested\n\n### Scenario: Real\n- Then a is 1\n",
        ] {
            assert_eq!(
                parse_feature_with_dialect(Some("01-nested"), nested_heading, Dialect::Markdown)
                    .expect_err("a heading nested in a list item is not compiled"),
                error(4, HIDDEN_SECTION_HEADING),
                "{nested_heading}"
            );
        }
        for nested_prose in [
            "# Feature: NestedProseBullet\n- Outer\n  - Given x is 1 is prose\n- \\* second note\n### Scenario: Real\n- Then a is 1\n",
            "# Feature: CommentTrail\n- Note\n  <!--\n  comment\n  --> text\n     ```markdown\n  ## Rule: Injected\n     ```\n### Scenario: Real\n- Then a is 1\n",
            "# Feature: CommentReopen\n-   Note\n    <!--\n    one\n--> <!--\ntwo\n-->\n### Scenario: Real\n- Then a is 1\n",
        ] {
            let parsed =
                parse_feature_with_dialect(Some("01-nested"), nested_prose, Dialect::Markdown)
                    .expect("ignore headings and prose nested inside lists");
            assert_eq!(parsed.rules, Vec::<String>::new(), "{nested_prose}");
        }

        let nested_step = "# Feature: NestedStep\n### Scenario: S\n- Given a is 1\n  - And b is 2\n- Then a is 1\n";
        assert_eq!(
            parse_feature_with_dialect(Some("01-ns"), nested_step, Dialect::Markdown)
                .expect_err("reject nested step inside Scenario"),
            error(4, EXPECTED_MARKDOWN_CLAUSE)
        );

        let comment_ex = "\
# Feature: CommentTableClose
### Scenario Outline: <x>
- Given a is 1
- Then x is <x>
#### Examples:
| x |
| --- |
| 1 |
<!--
closed
--> | 2 |
";
        assert_eq!(
            parse_feature_with_dialect(Some("01-cex"), comment_ex, Dialect::Markdown)
                .expect_err("close Examples table on multi-line comment"),
            error(
                11,
                "unexpected table row after blank line, start another Examples: section"
            )
        );

        let empty_item = "\
# Feature: EmptyItem
-

    ```markdown
## Rule: Real
    ```
### Scenario: Ok
- Then a is 1
";
        let empty_parsed =
            parse_feature_with_dialect(Some("01-empty"), empty_item, Dialect::Markdown)
                .expect("end empty list item after blank line");
        assert_eq!(empty_parsed.rules, ["Real"]);

        let escaped_star = "\
# Feature: EscapedStar
### Scenario: Wildcard
- Given a is 1
- \\* b is 2
- Then b is 2
";
        let star = parse_feature_with_dialect(Some("01-star"), escaped_star, Dialect::Markdown)
            .expect("accept escaped wildcard bullet step");
        assert_eq!(star.scenarios[0].input["b"], 2);

        assert_eq!(
            draft_slug(
                Some("01-file"),
                "`@slug (01-rate-limit)`\n# Feature: SpaceBeforeParen\n",
                Dialect::Markdown,
            ),
            Some("01-file".into())
        );
    }

    #[test]
    fn wave8_comment_blank_lines_and_draft_slug_header_rules_hold() {
        let blank_in_list_comment = "\
# Feature: BlankCommentInList
- Note
  <!--

  -->
  ## Rule: Injected
### Scenario: Real
- Then a is 1
";
        assert_eq!(
            parse_feature_with_dialect(Some("01-blc"), blank_in_list_comment, Dialect::Markdown)
                .expect_err("blank lines inside a list HTML comment keep the list open"),
            error(6, HIDDEN_SECTION_HEADING)
        );

        let step_comment_fence = "\
# Feature: StepCommentFence
### Scenario: Json
- Given payload
  <!--

  -->
  ```json
  {\"a\": 1}
  ```
- Then a is 1
";
        let step_parsed =
            parse_feature_with_dialect(Some("01-scf"), step_comment_fence, Dialect::Markdown)
                .expect("preserve step fence across blank comment line");
        assert_eq!(step_parsed.scenarios[0].input["a"], 1);

        let indented_reopen = "\
# Feature: IndentedReopen
-   Note
    <!--
    one
    --> <!--
    two
    -->
### Scenario: Real
- Then a is 1
";
        parse_feature_with_dialect(Some("01-ir"), indented_reopen, Dialect::Markdown)
            .expect("accept indented comment close followed by reopen");

        for bad in [
            "@slug(01-real) is prose\nFeature: F\n",
            "@bad\n@slug(01-real)\nFeature: F\n",
            "@slug(01-a)\n@slug(01-b)\nFeature: F\n",
        ] {
            assert_eq!(
                draft_slug(Some("01-file"), bad, Dialect::Classic),
                Some("01-file".into()),
                "{bad}"
            );
        }
        assert_eq!(
            draft_slug(
                Some("01-file"),
                "@enum(s: a, b) @slug(01-real)\nFeature: F\n",
                Dialect::Classic,
            ),
            Some("01-real".into())
        );
        for bad in [
            "`@foo` `@slug(01-real)`\n# Feature: F\n",
            "`@slug(01-real)` is prose\n# Feature: F\n",
            "`@bad`\n`@slug(01-real)`\n# Feature: F\n",
            "`@slug(01-a)`\n`@slug(01-b)`\n# Feature: F\n",
        ] {
            assert_eq!(
                draft_slug(Some("01-file"), bad, Dialect::Markdown),
                Some("01-file".into()),
                "{bad}"
            );
        }
        for good in [
            "`@enum(s: a, b)` `@slug(01-real)`\n# Feature: F\n",
            "@enum(s: a, b) @slug(01-real)\n# Feature: F\n",
        ] {
            assert_eq!(
                draft_slug(Some("01-file"), good, Dialect::Markdown),
                Some("01-real".into()),
                "{good}"
            );
        }
    }

    #[test]
    fn wave9_duplicate_enum_draft_slug_and_comment_list_items_hold() {
        for dup in [
            "`@enum(mode: a)`\n`@enum(mode: b)`\n`@slug(01-real)`\n# Feature: F\n",
            "@enum(mode: a)\n@enum(mode: b)\n@slug(01-real)\n# Feature: F\n",
        ] {
            assert_eq!(
                draft_slug(Some("09-hint"), dup, Dialect::Markdown),
                Some("09-hint".into()),
                "{dup}"
            );
        }

        let inline_comment_item = "\
# Feature: ListComments
- <!-- inline comment -->

  ```json
  {}
  ```

  ## Rule: NestedRule

### Scenario: Real
- Then a is 1
";
        let multiline_comment_item = "\
# Feature: ListComments
- <!--
  multiline comment
  -->

  ### Scenario: NestedScenario

### Scenario: Real
- Then a is 1
";
        for (source, line) in [(inline_comment_item, 8), (multiline_comment_item, 6)] {
            assert_eq!(
                parse_feature_with_dialect(Some("01-lc"), source, Dialect::Markdown)
                    .expect_err("keep indented blocks inside comment-only list items"),
                error(line, HIDDEN_SECTION_HEADING),
                "{source}"
            );
        }

        let bad_step_comment = "\
# Feature: BadStep
### Scenario: Reject comment bullet
- <!--
  multiline comment
  -->
";
        assert!(
            parse_feature_with_dialect(Some("01-bs"), bad_step_comment, Dialect::Markdown).is_err()
        );
    }

    #[test]
    fn markdown_list_padding_tab_and_five_space_code_hold() {
        let four_space = "\
# Feature: FourSpacePadding
-   <!-- inline -->

  ## Rule: Exits to top level

### Scenario: Real
- Then a is 1
";
        let f1 = parse_feature_with_dialect(Some("01-four"), four_space, Dialect::Markdown)
            .expect("4-space comment bullet sets content_col=4 so 2-space heading exits list");
        assert!(f1.rules.iter().any(|r| r == "Exits to top level"));

        let tab_bullet = "\
# Feature: TabBullet
-\t<!-- inline -->

  ## Rule: Exits after tab bullet

### Scenario: Real
- Then a is 1
";
        let f2 = parse_feature_with_dialect(Some("01-tab"), tab_bullet, Dialect::Markdown)
            .expect("tab expands to tab stop 4 so 2-space heading exits list");
        assert!(f2.rules.iter().any(|r| r == "Exits after tab bullet"));

        let two_space_text = "\
# Feature: CommentThenText
- <!-- inline -->   text

  ## Rule: Stays inside 2-space list item

### Scenario: Real
- Then a is 2
";
        assert_eq!(
            parse_feature_with_dialect(Some("01-txt"), two_space_text, Dialect::Markdown)
                .expect_err("2-space bullet keeps 2-space heading inside list item"),
            error(4, HIDDEN_SECTION_HEADING)
        );

        let five_space_code = "\
# Feature: FiveSpaceCode
-     <!-- open comment inside indented code block in list item

### Scenario: Real
- Then a is 1
";
        let f4 = parse_feature_with_dialect(Some("01-code"), five_space_code, Dialect::Markdown)
            .expect("5-space bullet starts indented code without opening HTML comment");
        assert_eq!(f4.scenarios.len(), 1);
    }

    #[test]
    fn markdown_nested_five_space_bullet_is_indented_code_not_step() {
        let in_desc = "\
# Feature: NestedFiveSpaceCode
- *     <!-- open comment inside nested indented code block

### Scenario: Real
- Given a is 1
- Then x is 1
";
        let feature = parse_feature_with_dialect(Some("01-nested"), in_desc, Dialect::Markdown)
            .expect("nested 5-space bullet opens indented code without HTML comment");
        assert_eq!(feature.scenarios.len(), 1);
        assert_eq!(feature.scenarios[0].input["a"], 1);
        assert_eq!(feature.scenarios[0].output["x"], 1);

        let in_scenario = "\
# Feature: NestedStepCode
### Scenario: Reject code bullet
- *     Given b is 2
";
        let err = parse_feature_with_dialect(Some("01-stepcode"), in_scenario, Dialect::Markdown)
            .expect_err("nested 5-space bullet must emit bullet: None rather than step");
        assert!(err.contains("expected a step"), "{err}");

        let lines: Vec<_> = markdown::Scanner::new("- *     b is 2\n")
            .filter_map(Result::ok)
            .collect();
        assert!(lines.iter().any(|item| matches!(
            item,
            MdItem::Line {
                bullet: None,
                text,
                ..
            } if text == "- *     b is 2"
        )));
    }

    #[test]
    fn markdown_empty_html_comments_close_on_their_own_line() {
        let source = "\
# Feature: EmptyComments
<!-->
### Scenario: First
- Given a is 1
- Then x is 1
<!--->
### Scenario: Second
- Given a is 2
- Then x is 2
<!-- later -->
";
        let feature = parse_feature_with_dialect(Some("01-empty"), source, Dialect::Markdown)
            .expect("`<!-->` and `<!--->` are closed comments");
        assert_eq!(feature.scenarios.len(), 2);
        assert_eq!(feature.scenarios[0].input["a"], 1);
        assert_eq!(feature.scenarios[1].input["a"], 2);
    }

    #[test]
    fn markdown_list_markers_that_cannot_interrupt_a_paragraph_stay_text() {
        let year_wrap = "\
# Feature: YearWrap
Updated in
2024. See below:

      Given x is 1

### Scenario: Real
- Then a is 1
";
        let feature = parse_feature_with_dialect(Some("01-year"), year_wrap, Dialect::Markdown)
            .expect("`2024.` continues the paragraph, so the indented block stays code");
        assert_eq!(feature.scenarios.len(), 1);

        for underline in ["-", "*"] {
            let source = format!(
                "# Feature: Underline\nOverview\n{underline}\n  ## Rule: AfterParagraph\n### Scenario: Real\n- Then a is 1\n"
            );
            let feature = parse_feature_with_dialect(Some("01-under"), &source, Dialect::Markdown)
                .expect("an empty list item cannot interrupt a paragraph");
            assert_eq!(feature.rules, ["AfterParagraph"], "underline {underline}");
        }
    }

    #[test]
    fn markdown_lazy_continuation_keeps_the_list_item_open() {
        let source = "\
# Feature: Lazy
- First line
second line lazily continues
  ## Rule: InsideTheItem
### Scenario: Real
- Then a is 1
";
        assert_eq!(
            parse_feature_with_dialect(Some("01-lazy"), source, Dialect::Markdown)
                .expect_err("lazy continuation keeps the heading inside the item"),
            error(4, HIDDEN_SECTION_HEADING)
        );

        let siblings = "\
# Feature: Siblings
1. first
2. second
## Rule: Top
### Scenario: Real
- Then a is 1
";
        let feature = parse_feature_with_dialect(Some("01-sib"), siblings, Dialect::Markdown)
            .expect("an ordered sibling is a new item, not a continuation");
        assert_eq!(feature.rules, ["Top"]);
    }

    const REAL_SCENARIO: &str = "### Scenario: Real\n- Given a is 2\n- Then x is 2\n";

    fn parse_md(source: &str) -> Result<FeatureSpec, String> {
        parse_feature_with_dialect(Some("01-cm"), source, Dialect::Markdown)
    }

    fn scenario_titles(feature: &FeatureSpec) -> Vec<&str> {
        feature
            .scenarios
            .iter()
            .map(|scenario| scenario.title.as_str())
            .collect()
    }

    fn assert_hidden_heading(source: &str, line: usize) {
        assert_eq!(
            parse_md(source).expect_err("a hidden section heading must not pass"),
            error(line, HIDDEN_SECTION_HEADING),
            "{source:?}"
        );
    }

    #[test]
    fn markdown_indented_line_continues_an_open_paragraph() {
        // CommonMark 4.4: indented code cannot interrupt a paragraph.
        assert_hidden_heading(
            &format!("# Feature: Cont\nIntro\n    ### Scenario: Hidden\n{REAL_SCENARIO}"),
            3,
        );
        // The continued paragraph keeps the item open for a later lazy line.
        assert_hidden_heading(
            &format!(
                "# Feature: Cont\n- item\n      continued\nlazy\n  ### Scenario: Hidden\n{REAL_SCENARIO}"
            ),
            5,
        );
        // An ATX heading ends the paragraph, so an inline comment cannot span past it.
        let open_comment = format!(
            "# Feature: Cont\nIntro\n    <!-- multi\n### Scenario: Hidden\n- Given a is 1\n- Then x is 1\n-->\n{REAL_SCENARIO}"
        );
        assert_eq!(
            parse_md(&open_comment).expect_err("a continuation line cannot open a block comment"),
            error(3, "unterminated HTML comment")
        );
        let pipe_row = "# Feature: Pipe\n### Scenario: S\n- Then results\n      | a | b |\n";
        assert_eq!(
            parse_md(pipe_row).expect_err("an over-indented table row stays code"),
            error(4, EXPECTED_MARKDOWN_CLAUSE)
        );
    }

    #[test]
    fn markdown_html_comment_block_closes_an_open_paragraph() {
        // CommonMark 4.6: HTML block type 2 interrupts a paragraph.
        let code =
            format!("# Feature: Html\nIntro\n<!-- c -->\n    ### Scenario: Code\n{REAL_SCENARIO}");
        let feature = parse_md(&code).expect("indented code after an HTML block");
        assert_eq!(scenario_titles(&feature), ["Real"]);
        assert_hidden_heading(
            &format!(
                "# Feature: Html\nIntro\n<!-- c -->\n2. item\n   ### Scenario: Hidden\n   - Given a is 1\n   - Then x is 1\n{REAL_SCENARIO}"
            ),
            5,
        );
    }

    #[test]
    fn markdown_blockquote_after_a_list_item_closes_the_list() {
        let source = format!(
            "# Feature: Quote\n- First item\n> quote\n  ### Scenario: Dropped\n  - Given a is 1\n  - Then x is 1\n{REAL_SCENARIO}"
        );
        let feature = parse_md(&source).expect("a blockquote is not a lazy continuation");
        assert_eq!(scenario_titles(&feature), ["Dropped", "Real"]);
        assert_eq!(feature.scenarios[0].input["a"], 1);
    }

    #[test]
    fn markdown_empty_atx_heading_closes_the_list() {
        for empty in ["##", "## ", "## ##", "#"] {
            let source = format!(
                "# Feature: Empty\n- First item\n{empty}\n  ### Scenario: Dropped\n  - Given a is 1\n  - Then x is 1\n{REAL_SCENARIO}"
            );
            let feature = parse_md(&source).expect("an empty heading is a heading");
            assert_eq!(scenario_titles(&feature), ["Dropped", "Real"], "{empty:?}");
        }
    }

    #[test]
    fn markdown_backtick_info_with_backtick_is_not_a_fence() {
        assert_hidden_heading(
            &format!(
                "# Feature: Info\n- First item\n```a`b\n  ### Scenario: Hidden\n  - Given a is 1\n  - Then x is 1\n{REAL_SCENARIO}"
            ),
            4,
        );
    }

    #[test]
    fn markdown_escaped_comment_opener_is_text() {
        let source = format!("# Feature: Escape\nUse \\<!-- literally\n{REAL_SCENARIO}");
        let feature = parse_md(&source).expect("an escaped `<` does not open a comment");
        assert_eq!(scenario_titles(&feature), ["Real"]);

        let escaped_backslash =
            format!("# Feature: Escape\nText \\\\<!--\n### Scenario: Hidden\n-->\n{REAL_SCENARIO}");
        assert_eq!(
            parse_md(&escaped_backslash).expect_err("an escaped backslash leaves `<!--` live"),
            error(2, "unterminated HTML comment")
        );
    }

    #[test]
    fn markdown_unicode_whitespace_is_not_markdown_whitespace() {
        for fake in [
            "###\u{a0}Scenario: Fake",
            "\u{a0}### Scenario: Fake",
            "###\u{2003}Scenario: Fake",
        ] {
            assert_hidden_heading(
                &format!("# Feature: Nbsp\n{fake}\n- Given a is 1\n- Then x is 1\n{REAL_SCENARIO}"),
                2,
            );
        }
        // A line holding only U+00A0 is not blank, so it lazily continues the item.
        assert_hidden_heading(
            &format!(
                "# Feature: Nbsp\n- First item\n\u{a0}\n  ### Scenario: Hidden\n{REAL_SCENARIO}"
            ),
            4,
        );
    }

    #[test]
    fn markdown_section_headings_hidden_in_containers_are_rejected() {
        for (source, line) in [
            ("# Feature: Q\n> ### Scenario: Hidden\n", 2),
            ("# Feature: Q\n- ### Scenario: Hidden\n", 2),
            ("# Feature: Q\n1. ## Rule: Hidden\n", 2),
            ("# Feature: Q\n- item\n  ## Rule: Hidden\n", 3),
            ("# Feature: Q\n## Rule: R\n- > #### Scenario: Hidden\n", 3),
        ] {
            assert_hidden_heading(&format!("{source}{REAL_SCENARIO}"), line);
        }
    }

    fn textual_scenario_headings(source: &str) -> usize {
        source
            .lines()
            .filter(|line| {
                let mut text = line.trim_start();
                loop {
                    let next = text
                        .strip_prefix('>')
                        .or_else(|| text.strip_prefix(['-', '*', '+']))
                        .or_else(|| {
                            let digits = text.bytes().take_while(u8::is_ascii_digit).count();
                            (digits > 0)
                                .then(|| text[digits..].strip_prefix(['.', ')']))
                                .flatten()
                        });
                    match next {
                        Some(rest) => text = rest.trim_start(),
                        None => break,
                    }
                }
                let hashes = text.bytes().take_while(|&byte| byte == b'#').count();
                (1..=6).contains(&hashes) && text[hashes..].trim_start().starts_with("Scenario:")
            })
            .count()
    }

    #[test]
    fn markdown_never_compiles_fewer_scenarios_than_headings_silently() {
        let hidden = [
            "Intro\n    ### Scenario: Hidden\n",
            "- item\n      continued\nlazy\n  ### Scenario: Hidden\n",
            "Intro\n<!-- c -->\n2. item\n   ### Scenario: Hidden\n",
            "- First item\n> quote\n  ### Scenario: Dropped\n  - Given a is 1\n  - Then x is 1\n",
            "- First item\n##\n  ### Scenario: Dropped\n  - Given a is 1\n  - Then x is 1\n",
            "- First item\n```a`b\n  ### Scenario: Hidden\n",
            "###\u{a0}Scenario: Fake\n- Given a is 1\n- Then x is 1\n",
            "- First item\n\u{a0}\n  ### Scenario: Hidden\n",
            "> ### Scenario: Hidden\n",
            "- item\n  ### Scenario: Hidden\n",
            "1. > ### Scenario: Hidden\n",
            "Intro\n    <!-- multi\n### Scenario: Hidden\n- Given a is 1\n- Then x is 1\n-->\n",
            "### \u{a0}Scenario: Lost\n",
            "```<!-- ` -->\n### Scenario: Lost\n- Given a is 1\n- Then x is 1\n```\n",
            "<!-- c --> ```\n### Scenario: Lost\n- Given a is 1\n- Then x is 1\n```\n",
        ];
        for prefix in hidden {
            let source = format!("# Feature: Guard\n{prefix}{REAL_SCENARIO}");
            if let Ok(feature) = parse_md(&source) {
                assert_eq!(
                    feature.scenarios.len(),
                    textual_scenario_headings(&source),
                    "{source:?}"
                );
            }
        }
    }

    #[test]
    fn markdown_fence_is_classified_from_the_raw_line() {
        let steps = "- Given a is 1\n- Then x is 1\n";
        // Each opener is paragraph or HTML block text in CommonMark, so the scenario below it is
        // visible and the later fence runs to the end of the file.
        for opener in [
            "```<!-- ` -->",
            "``<!-- x -->`",
            "<!-- c --> ```",
            "<!-- c -->```",
        ] {
            let source =
                format!("# Feature: Fence\n{opener}\n### Scenario: A\n{steps}```\n{REAL_SCENARIO}");
            assert_eq!(
                parse_md(&source).expect_err("a fence built by removing a comment must not pass"),
                error(6, "unterminated code fence"),
                "{source:?}"
            );
        }

        // CommonMark closes the length-3 tilde fence on line 3, so Scenario A is visible.
        let longer = format!(
            "# Feature: Fence\n~~~<!-- x -->~\n~~~\n### Scenario: A\n{steps}~~~~\n{REAL_SCENARIO}"
        );
        assert_eq!(
            parse_md(&longer).expect_err("a comment must not lengthen a fence"),
            error(7, "unterminated code fence")
        );

        assert_hidden_heading(
            &format!(
                "# Feature: Fence\n- ```<!-- ` -->\n  ### Scenario: Hidden\n  ```\n{REAL_SCENARIO}"
            ),
            3,
        );

        let commented_info = "# Feature: Fence\n### Scenario: S\n- Given the note\n```json <!-- c -->\n{\"note\": 1}\n```\n- Then x is 1\n";
        parse_md(commented_info).expect("a comment in a valid fence's info string is stripped");
    }

    #[test]
    fn markdown_keyword_heading_with_unicode_space_is_rejected() {
        for heading in [
            "##  \u{a0}Rule: Named",
            "## \u{a0}Rule: Named",
            "## \u{2003}Rule: Named",
            "## \u{200b}Rule: Named",
            "## \u{feff}Rule: Named",
            "## Rule\u{a0}: Named",
            "## \u{200e}Rule: Named",
            "## \u{200f}Rule: Named",
            "## \u{ad}Rule: Named",
            "## \u{2060}Rule: Named",
            "## \u{180e}Rule: Named",
            "## \u{202e}Rule: Named",
            "## \u{fe0f}Rule: Named",
            "## Rule\u{ad}: Named",
            "## Rule\u{200e}: Named",
            "### Scenario\u{200f} Outline: Lost",
            // A keyword glued to prose by an invisible character fails closed, as U+00A0 does.
            "## Rule\u{ad}of\u{ad}thumb",
            "## Feature\u{200e}d items",
            "## \u{a0}Background:",
            "## \u{a0}Feature: Again",
            "### \u{a0}Scenario: Lost",
            "### \u{a0}Scenario Outline: Lost",
            "### Scenario\u{a0}Outline: Lost",
            "### \u{3000}Scenario Template: Lost",
            "#### \u{a0}Examples:",
            "#### \u{a0}Scenarios:",
        ] {
            let source = format!("# Feature: Space\n{heading}\n{REAL_SCENARIO}");
            assert_eq!(
                parse_md(&source).expect_err("a disguised keyword heading must not pass"),
                error(2, UNICODE_SPACE_HEADING),
                "{heading:?}"
            );
        }

        for hidden in [
            "> ### \u{200b}Scenario: Hidden",
            "###\u{200b}Scenario: Hidden",
            "###\u{200e}Scenario: Hidden",
            "###\u{ad}Scenario: Hidden",
            "> ### \u{180e}Scenario: Hidden",
            "- ### \u{200f}Scenario: Hidden",
            "\u{2060}### Scenario: Hidden",
        ] {
            assert_hidden_heading(&format!("# Feature: Space\n{hidden}\n{REAL_SCENARIO}"), 2);
        }

        let in_outline = "# Feature: Space\n### Scenario Outline: O\n- Given a is <a>\n- Then x is <a>\n#### \u{a0}Examples:\n| a |\n| 1 |\n";
        assert_eq!(
            parse_md(in_outline).expect_err("a disguised Examples heading must not pass"),
            error(5, UNICODE_SPACE_HEADING)
        );

        for prose in [
            "## Rule-of-thumb notes",
            "## Featured\u{a0}items",
            "## \u{a0}Overview",
            "## Backgrounder",
            "## \u{200e}Overview",
            "## Over\u{ad}view",
        ] {
            let source = format!("# Feature: Space\n{prose}\n{REAL_SCENARIO}");
            let feature = parse_md(&source).expect("a prose heading stays prose");
            assert_eq!(scenario_titles(&feature), ["Real"], "{prose:?}");
        }
    }

    #[test]
    fn markdown_setext_keyword_heading_with_unicode_space_is_rejected() {
        for (heading, underline) in [
            ("\u{a0}Rule: Named", "---"),
            ("\u{a0}Scenario: Lost", "==="),
            ("\u{200b}Background:", "---"),
            ("\u{200e}Rule: Named", "---"),
            ("\u{ad}Scenario: Lost", "==="),
        ] {
            let source = format!("# Feature: Setext\n{heading}\n{underline}\n{REAL_SCENARIO}");
            assert_eq!(
                parse_md(&source).expect_err("a setext keyword heading must not pass"),
                error(2, MARKDOWN_SYNTAX),
                "{heading:?}"
            );
        }
    }

    #[test]
    fn markdown_step_items_with_unicode_space_are_steps_or_rejected() {
        for item in [
            "- \u{a0}Given a is 1",
            "- Given\u{a0}a is 1",
            "* \u{3000}Given a is 1",
        ] {
            let source = format!("# Feature: Steps\n### Scenario: S\n{item}\n- Then x is 1\n");
            let feature = parse_md(&source).expect("a list item holding a step is a step");
            assert_eq!(feature.scenarios[0].input["a"], 1, "{item:?}");
        }
        for (body, line, message) in [
            (
                "- \u{200b}Given a is 1\n- Then x is 1\n",
                3,
                "expected Given, When, Then, And, or But after list marker",
            ),
            (
                "-\u{a0}Given a is 1\n- Then x is 1\n",
                3,
                EXPECTED_MARKDOWN_CLAUSE,
            ),
            (
                "- Given a is 1\n\u{a0}- Then x is 1\n",
                4,
                EXPECTED_MARKDOWN_CLAUSE,
            ),
        ] {
            let source = format!("# Feature: Steps\n### Scenario: S\n{body}");
            assert_eq!(
                parse_md(&source).expect_err("a disguised step must not pass"),
                error(line, message),
                "{body:?}"
            );
        }
    }

    /// The soft hyphen, zero width space, word joiner, a BOM past byte 0, a variation selector
    /// and a format character outside `Default_Ignorable_Code_Point`.
    const INVISIBLE: [char; 6] = [
        '\u{ad}', '\u{200b}', '\u{2060}', '\u{feff}', '\u{fe0f}', '\u{fff9}',
    ];
    const BODY_SECTIONS: [&str; 5] = [
        "Rule",
        "Background",
        "Scenario",
        "Scenario Outline",
        "Scenario Template",
    ];

    /// Every spelling of `keyword` with `invisible` between two of its letters.
    fn split_spellings(keyword: &str, invisible: char) -> Vec<String> {
        let chars: Vec<char> = keyword.chars().collect();
        (1..chars.len())
            .filter(|&at| chars[at - 1] != ' ' && chars[at] != ' ')
            .map(|at| {
                let (head, tail) = chars.split_at(at);
                head.iter().chain(&[invisible]).chain(tail).collect()
            })
            .collect()
    }

    fn assert_parse_error(result: Result<FeatureSpec, String>, line: usize, message: &str) {
        assert_eq!(
            result.expect_err("a keyword split by an invisible character must not pass"),
            error(line, message)
        );
    }

    #[test]
    fn markdown_keyword_split_by_invisible_character_is_rejected() {
        let outline = "### Scenario Outline: O\n- Given a is <a>\n- Then x is <a>\n";
        for invisible in INVISIBLE {
            for split in split_spellings("Feature", invisible) {
                let source = format!("# {split}: Split\n{REAL_SCENARIO}");
                assert_parse_error(parse_md(&source), 1, INVISIBLE_KEYWORD);
            }
            for keyword in BODY_SECTIONS {
                for split in split_spellings(keyword, invisible) {
                    let heading = format!("## {split}: Named");
                    let before = format!("# Feature: Split\n{heading}\n{REAL_SCENARIO}");
                    assert_parse_error(parse_md(&before), 2, INVISIBLE_KEYWORD);
                    let after = format!("# Feature: Split\n{REAL_SCENARIO}{heading}\n");
                    assert_parse_error(parse_md(&after), 5, INVISIBLE_KEYWORD);
                    let quoted =
                        format!("# Feature: Split\n> ### {split}: Hidden\n{REAL_SCENARIO}");
                    assert_hidden_heading(&quoted, 2);
                    let listed =
                        format!("# Feature: Split\n- ### {split}: Hidden\n{REAL_SCENARIO}");
                    assert_hidden_heading(&listed, 2);
                    let setext = format!("# Feature: Split\n{split}: Lost\n===\n{REAL_SCENARIO}");
                    assert_parse_error(parse_md(&setext), 2, MARKDOWN_SYNTAX);
                }
            }
            for keyword in ["Examples", "Scenarios"] {
                for split in split_spellings(keyword, invisible) {
                    let source =
                        format!("# Feature: Split\n{outline}#### {split}:\n| a |\n| 1 |\n");
                    assert_parse_error(parse_md(&source), 5, INVISIBLE_KEYWORD);
                }
            }
            for keyword in STEP_KEYWORDS {
                for split in split_spellings(keyword, invisible) {
                    let in_scenario = format!(
                        "# Feature: Split\n### Scenario: S\n- Given a is 1\n- {split} b is 1\n- Then x is 1\n"
                    );
                    assert_parse_error(parse_md(&in_scenario), 4, INVISIBLE_KEYWORD);
                    let in_description =
                        format!("# Feature: Split\n- {split} a is 1\n{REAL_SCENARIO}");
                    assert_parse_error(parse_md(&in_description), 2, INVISIBLE_KEYWORD);
                    let paragraph = format!("# Feature: Split\n{split} a is 1\n{REAL_SCENARIO}");
                    assert_parse_error(parse_md(&paragraph), 2, MARKDOWN_SYNTAX);
                }
            }
            for heading in [
                format!("## Rule{invisible}: Named"),
                format!("## {invisible}Rule: Named"),
                format!("### Scenario{invisible} Outline: Lost"),
            ] {
                let source = format!("# Feature: Split\n{heading}\n{REAL_SCENARIO}");
                let message = parse_md(&source)
                    .expect_err("a keyword beside an invisible character must not pass");
                assert!(
                    [error(2, INVISIBLE_KEYWORD), error(2, UNICODE_SPACE_HEADING)]
                        .contains(&message),
                    "{heading:?}: {message}"
                );
            }
            assert_hidden_heading(
                &format!("# Feature: Split\n{invisible}### Scenario: Hidden\n{REAL_SCENARIO}"),
                2,
            );
            let touching =
                format!("# Feature: Split\n> ### Rule{invisible}: Hidden\n{REAL_SCENARIO}");
            assert_hidden_heading(&touching, 2);
            for item in [
                format!("{invisible}Given a is 1"),
                format!("Given{invisible} a is 1"),
            ] {
                let source = format!("# Feature: Split\n- {item}\n{REAL_SCENARIO}");
                assert_parse_error(
                    parse_md(&source),
                    2,
                    "unexpected Gherkin step outside Scenario or Background",
                );
            }
        }
    }

    #[test]
    fn markdown_prose_with_an_invisible_character_still_parses() {
        for invisible in INVISIBLE {
            for prose in [
                format!("## Over{invisible}view"),
                format!("## Fea{invisible}tured items"),
                format!("## Ru{invisible}les of thumb"),
                format!("#### Exam{invisible}ple: singular is not a keyword"),
                format!("Prose about a Sce{invisible}nario: inside"),
                format!("- Gi{invisible}vens are listed"),
                format!("> ### Over{invisible}view"),
            ] {
                let source = format!("# Feature: Prose\n{prose}\n{REAL_SCENARIO}");
                let feature = parse_md(&source).expect("prose stays prose");
                assert_eq!(scenario_titles(&feature), ["Real"], "{prose:?}");
            }
            let titled = format!(
                "# Feature: Prose\n## Rule: Na{invisible}med\n### Scenario: Lo{invisible}st\n- Given a is 1\n- Then x is 1\n"
            );
            let feature = parse_md(&titled).expect("an invisible character in a title is kept");
            assert_eq!(feature.rules, [format!("Na{invisible}med")]);
            assert_eq!(scenario_titles(&feature), [format!("Lo{invisible}st")]);
        }
    }

    #[test]
    fn classic_keyword_split_by_invisible_character_is_rejected() {
        let real = "  Scenario: Real\n    Given a is 2\n    Then x is 2\n";
        let outline = "  Scenario Outline: O\n    Given a is <a>\n    Then x is <a>\n";
        let parse = |source: &str| parse_feature(Some("01-cl"), source);
        for invisible in INVISIBLE {
            for split in split_spellings("Feature", invisible) {
                assert_parse_error(
                    parse(&format!("{split}: Split\n{real}")),
                    1,
                    INVISIBLE_KEYWORD,
                );
            }
            for keyword in BODY_SECTIONS {
                for split in split_spellings(keyword, invisible) {
                    let source = format!("Feature: Split\n  {split}: Named\n{real}");
                    assert_parse_error(parse(&source), 2, INVISIBLE_KEYWORD);
                }
            }
            for keyword in ["Examples", "Scenarios"] {
                for split in split_spellings(keyword, invisible) {
                    let source = format!(
                        "Feature: Split\n{outline}    {split}:\n      | a |\n      | 1 |\n"
                    );
                    assert_parse_error(parse(&source), 5, INVISIBLE_KEYWORD);
                }
            }
            for keyword in STEP_KEYWORDS {
                for split in split_spellings(keyword, invisible) {
                    let source = format!(
                        "Feature: Split\n  Scenario: S\n    {split} a is 1\n    Then x is 1\n"
                    );
                    assert_parse_error(parse(&source), 3, INVISIBLE_KEYWORD);
                }
            }
            for line in [
                format!("{invisible}Scenario: Lost"),
                format!("Rule{invisible}: Lost"),
                format!("Given{invisible} a is 1"),
            ] {
                let source = format!("Feature: Split\n  {line}\n{real}");
                assert_parse_error(parse(&source), 2, INVISIBLE_KEYWORD);
            }

            let prose = format!(
                "Feature: Prose\n  Some de{invisible}scription\n  Over{invisible}view: notes\n  Rule: Na{invisible}med\n{real}"
            );
            let feature = parse(&prose).expect("prose with an invisible character stays prose");
            assert_eq!(feature.rules, [format!("Na{invisible}med")]);
            assert_eq!(scenario_titles(&feature), ["Real"]);
        }
    }

    #[test]
    fn outlines_and_types_that_cannot_hold_name_the_reason() {
        let outline = "Feature: F\n Scenario Outline: <c>\n Given a is <a>\n Then ok is true\n";
        let plain = "Feature: F\n Scenario: S\n";
        for (source, reason) in [
            (outline.to_owned(), "requires Examples"),
            (
                format!("{outline} Examples:\n"),
                "a header and at least one row",
            ),
            (format!("{outline} Examples:\n | a |\n"), "distinct columns"),
            (
                format!("{outline} Examples:\n | a | a |\n | 1 | 2 |\n"),
                "distinct columns",
            ),
            (
                format!("{outline} Examples:\n | c | a |\n | x |\n"),
                "different number of columns",
            ),
            (
                format!("{outline} Examples:\n | c | a |\n | c | a |\n"),
                "repeats the header",
            ),
            (
                format!("{outline} Examples:\n | c | a |\n | x\\ny | 1 |\n"),
                "title must fit on one line",
            ),
            (
                format!("{plain} Given a is 1\n Then error is bad\n"),
                "reserved for wire rejections",
            ),
            (
                format!("@enum(e: x)\n{plain} Given a is 1\n Then r is 1\n"),
                "@enum field \"e\" has no binding",
            ),
            (
                format!("@optional(o)\n{plain} Given a is 1\n Then r is 1\n"),
                "@optional field \"o\" has no binding",
            ),
            (
                format!("@enum(a: x) @int(a)\n{plain} Given a is x\n Then r is 1\n"),
                "declared both @int and @enum",
            ),
            (
                format!("{plain} Given x\n \"\"\"\n {{\"a\": []}}\n \"\"\"\n Then r is 1\n"),
                "always-empty array",
            ),
            (
                format!(
                    "@optional(a)\n{plain} Given x\n \"\"\"\n {{\"a\": null}}\n \"\"\"\n Then r is 1\n"
                ),
                "null in every scenario",
            ),
        ] {
            let message = parse_feature(Some("01-f"), &source).expect_err(&source);
            assert!(message.contains(reason), "{source}: {message}");
        }
    }
}
