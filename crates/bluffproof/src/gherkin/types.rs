use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use serde_json::{Map, Value};

use super::machine;
use super::markdown::is_struck;
use super::ranges::{DeclaredRange, NumberRange};

pub(in crate::gherkin) const MAX_SAFE_INT: u64 = 9_007_199_254_740_991;
pub(in crate::gherkin) type Fields = BTreeMap<String, KnownWireType>;
pub(in crate::gherkin) type InferredFields = BTreeMap<String, WireType>;
pub(in crate::gherkin) type Bindings = Map<String, Value>;

/// One row of an `Examples:` table by column name.
pub(in crate::gherkin) type Columns = BTreeMap<String, String>;

/// Each source file gets its own block of line numbers, so a line number alone can still name the
/// file it came from.
pub(in crate::gherkin) const FILE_LINES: usize = 10_000_000;

pub(in crate::gherkin) const STRUCK_HEADING: &str = "this heading is struck through, but it would still be checked; delete it with everything under it, or restore it by removing the `~` marks";
pub(in crate::gherkin) const UNSUPPORTED_TAG: &str = "tags on a rule, scenario or table have no effect, so they are refused; delete the tag, or move `@slug`, `@stateful`, `@enum`, `@int`, `@optional` and `@range` above the feature";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Dialect {
    Classic,
    Markdown,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::gherkin) enum WireType {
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
pub(in crate::gherkin) enum KnownWireType {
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
    pub(in crate::gherkin) fn contains(&self, matches: fn(&Self) -> bool) -> bool {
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
pub(in crate::gherkin) struct StepLines(pub(in crate::gherkin) [BTreeMap<String, usize>; 2]);

impl StepLines {
    /// Gives `line` to the keys of `bound` that have none yet.
    pub(in crate::gherkin) fn note(&mut self, side: usize, bound: &Bindings, line: Option<usize>) {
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
    pub(in crate::gherkin) line: usize,
    /// The line of the step behind each input and output key, except in an outline.
    pub(in crate::gherkin) lines: StepLines,
    pub(crate) title: String,
    pub(crate) input: Bindings,
    pub(crate) output: Bindings,
    /// The line of each command of a stateful scenario.
    pub(in crate::gherkin) commands: Vec<usize>,
}

/// Where a feature was read from, for messages.
#[derive(Debug, Default)]
pub(in crate::gherkin) struct SourceLines {
    pub(in crate::gherkin) files: Vec<PathBuf>,
    pub(in crate::gherkin) title: usize,
    pub(in crate::gherkin) rules: Vec<usize>,
}

#[derive(Debug)]
pub(crate) struct FeatureSpec {
    pub(crate) slug: String,
    pub(crate) module: String,
    pub(crate) rules: Vec<String>,
    pub(crate) scenarios: Vec<Scenario>,
    pub(in crate::gherkin) input: Fields,
    pub(in crate::gherkin) output: Fields,
    /// Set for a `@stateful` feature, whose `input` and `output` have no fields here.
    pub(crate) machine: Option<machine::Machine>,
    pub(in crate::gherkin) lines: SourceLines,
    /// Each field with an `@int` or `@optional` tag, and those tags.
    pub(crate) declared: BTreeMap<String, String>,
    /// Each field with an `@range` tag.
    pub(crate) ranges: BTreeMap<String, DeclaredRange>,
}

impl FeatureSpec {
    pub(in crate::gherkin) fn uses(&self, matches: fn(&KnownWireType) -> bool) -> bool {
        (self.input.values().chain(self.output.values())).any(|ty| ty.contains(matches))
            || (self.machine.iter())
                .flat_map(machine::Machine::types)
                .any(|ty| ty.contains(matches))
    }

    pub(in crate::gherkin) fn uses_int(&self) -> bool {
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
    pub(in crate::gherkin) fn input_groups(&self) -> Vec<&Fields> {
        (self.machine.as_ref()).map_or_else(|| vec![&self.input], |machine| machine.sides().0)
    }

    pub(in crate::gherkin) fn uses_option(&self) -> bool {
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

pub(in crate::gherkin) type Line<'a> = (usize, &'a str);
pub(in crate::gherkin) type Row<'a> = (usize, Vec<&'a str>);

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::gherkin) enum Clause {
    Given,
    When,
    Then,
}

pub(in crate::gherkin) struct Step<'a> {
    pub(in crate::gherkin) clause: Clause,
    pub(in crate::gherkin) text: Line<'a>,
    pub(in crate::gherkin) attachment: Attachment<'a>,
}

#[derive(Default)]
pub(in crate::gherkin) enum Attachment<'a> {
    #[default]
    None,
    Table(Vec<Row<'a>>),
    Json(Vec<Line<'a>>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::gherkin) enum TableBoundary {
    BlankLine,
    ThematicBreak,
}

impl TableBoundary {
    pub(in crate::gherkin) fn detail(self) -> &'static str {
        match self {
            Self::BlankLine => "unexpected table row after blank line",
            Self::ThematicBreak => "unexpected table row after thematic break",
        }
    }
}

pub(in crate::gherkin) struct Case<'a> {
    pub(in crate::gherkin) title: &'a str,
    pub(in crate::gherkin) line: usize,
    pub(in crate::gherkin) outline: bool,
    pub(in crate::gherkin) steps: Vec<Step<'a>>,
    pub(in crate::gherkin) examples: Vec<Vec<Row<'a>>>,
    pub(in crate::gherkin) examples_closed: Option<TableBoundary>,
}

#[derive(Default)]
pub(in crate::gherkin) struct Feature<'a> {
    pub(in crate::gherkin) slug: Option<&'a str>,
    /// Whether a scenario is a sequence of commands.
    pub(in crate::gherkin) stateful: bool,
    pub(in crate::gherkin) enums: BTreeMap<&'a str, Vec<String>>,
    pub(in crate::gherkin) ints: BTreeSet<&'a str>,
    /// Field names, with one `[]` for each array level the tag looks into.
    pub(in crate::gherkin) optionals: BTreeSet<&'a str>,
    pub(in crate::gherkin) ranges: BTreeMap<&'a str, NumberRange>,
    pub(in crate::gherkin) title: Option<Line<'a>>,
    pub(in crate::gherkin) rules: Vec<String>,
    pub(in crate::gherkin) rule_lines: Vec<usize>,
    pub(in crate::gherkin) background: Vec<Step<'a>>,
    pub(in crate::gherkin) rule_background: Vec<Step<'a>>,
    pub(in crate::gherkin) rule_background_line: Option<usize>,
    pub(in crate::gherkin) scenarios: Vec<Scenario>,
    pub(in crate::gherkin) rule_has_case: bool,
}

pub(in crate::gherkin) enum Block<'a> {
    Description,
    Background(usize, Vec<Step<'a>>),
    Scenario(Case<'a>),
}

/// Where a placeholder stands.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::gherkin) enum Site {
    Title,
    Text,
    Json,
}

pub(in crate::gherkin) fn error(line: usize, message: impl std::fmt::Display) -> String {
    format!("line {line}: {message}")
}

pub(in crate::gherkin) fn key_shape_valid(key: &str) -> bool {
    key.starts_with(|c: char| c.is_ascii_lowercase())
        && key.bytes().all(|c| c.is_ascii_alphanumeric())
}

/// Why `key` cannot be a field, and what to write instead.
pub(in crate::gherkin) fn invalid_key(key: &str) -> String {
    let fix = if key_shape_valid(key) {
        format!("Lean uses this word itself. Rename the field, for example to `{key}Value`")
    } else {
        "Rename the field: start with a lowercase letter and use only letters and digits, as in `itemCount`".into()
    };
    format!("invalid or reserved Lean field name {key:?}. {fix}")
}

const LEAN_KEYWORDS: &[&str] = &[
    "abbrev",
    "attribute",
    "axiom",
    "by",
    "calc",
    "class",
    "def",
    "deriving",
    "do",
    "else",
    "end",
    "example",
    "export",
    "false",
    "for",
    "from",
    "fun",
    "have",
    "if",
    "import",
    "in",
    "include",
    "inductive",
    "infix",
    "instance",
    "let",
    "macro",
    "match",
    "mutual",
    "namespace",
    "notation",
    "opaque",
    "open",
    "partial",
    "private",
    "protected",
    "return",
    "section",
    "show",
    "syntax",
    "then",
    "theorem",
    "true",
    "universe",
    "unsafe",
    "variable",
    "where",
    "while",
    "with",
    "forall",
    "structure",
    "at",
    "elab",
    "extends",
    "termination",
    "noncomputable",
    "public",
    "scoped",
    "local",
    "as",
    "prefix",
    "postfix",
    "builtin_initialize",
    "initialize",
];

pub(in crate::gherkin) fn key_valid(key: &str) -> bool {
    key_shape_valid(key)
        && !crate::lean_audit::is_reserved_member(key)
        && !LEAN_KEYWORDS.contains(&key)
}

pub(in crate::gherkin) fn title(line: usize, text: &str) -> Result<&str, String> {
    let text = text.trim();
    if text.is_empty() {
        return Err(error(line, "missing title"));
    }
    Ok(text)
}

/// The title of a heading. In Markdown, struck-through text is refused: it looks deleted, and it
/// would still be compiled.
pub(in crate::gherkin) fn heading_title(
    line: usize,
    text: &str,
    dialect: Dialect,
) -> Result<&str, String> {
    if dialect == Dialect::Markdown && is_struck(text) {
        return Err(error(line, STRUCK_HEADING));
    }
    title(line, text)
}
