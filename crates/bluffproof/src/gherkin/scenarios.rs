use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use serde_json::Value;

use super::infer::UniqueJson;
use super::machine;
use super::parse::{cell, cell_value};
use super::types::{
    Attachment, Bindings, Case, Clause, Columns, Dialect, Feature, Line, Row, Scenario, Site, Step,
    StepLines, error, invalid_key, key_valid,
};
use super::values::{dropped_value, scalar, split_bindings, visible};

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

pub(in crate::gherkin) fn expand_case(
    feature: &mut Feature<'_>,
    case: &Case<'_>,
    dialect: Dialect,
) -> Result<(), String> {
    if !case.outline {
        let scenario = {
            let mut steps = case_steps(feature, case);
            read_scenario(feature, (case.line, case.title), &mut steps, None, dialect)?
        };
        feature.scenarios.push(scenario);
        return Ok(());
    }
    if case.examples.is_empty() {
        return Err(error(case.line, "Scenario Outline requires Examples"));
    }
    let mut expanded = Vec::new();
    for rows in &case.examples {
        expand_examples_table(feature, case, rows, dialect, &mut expanded)?;
    }
    feature.scenarios.extend(expanded);
    Ok(())
}

fn case_steps<'a>(
    feature: &'a Feature<'a>,
    case: &'a Case<'a>,
) -> impl Iterator<Item = &'a Step<'a>> {
    feature
        .background
        .iter()
        .chain(&feature.rule_background)
        .chain(&case.steps)
}

fn expand_examples_table(
    feature: &Feature<'_>,
    case: &Case<'_>,
    rows: &[Row<'_>],
    dialect: Dialect,
    expanded: &mut Vec<Scenario>,
) -> Result<(), String> {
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
        check_column_use(
            name,
            *line,
            case.title,
            feature.stateful,
            case_steps(feature, case),
        )?;
    }
    for (row_line, row) in data {
        expanded.push(expand_examples_row(
            feature, case, header, &names, *row_line, row, dialect,
        )?);
    }
    Ok(())
}

fn expand_examples_row(
    feature: &Feature<'_>,
    case: &Case<'_>,
    header: &[&str],
    names: &[String],
    line: usize,
    row: &[&str],
    dialect: Dialect,
) -> Result<Scenario, String> {
    if row.len() != header.len() {
        return Err(error(
            line,
            "Examples row has a different number of columns",
        ));
    }
    if row == header {
        return Err(error(
            line,
            "this row repeats the header; start another table with its own Examples: line",
        ));
    }
    let values: Columns = names
        .iter()
        .cloned()
        .zip(row.iter().map(|value| cell_value(value)))
        .collect();
    let mut steps = case_steps(feature, case);
    read_scenario(
        feature,
        (line, case.title),
        &mut steps,
        Some(&values),
        dialect,
    )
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
    if title.contains(&placeholder) {
        return Ok(());
    }
    let mut in_prose = false;
    for step in steps {
        let in_text = step.text.1.contains(&placeholder);
        if step_uses_placeholder(step, &placeholder, stateful, in_text) {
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

fn step_uses_placeholder(
    step: &Step<'_>,
    placeholder: &str,
    stateful: bool,
    in_text: bool,
) -> bool {
    match &step.attachment {
        Attachment::None => (stateful || step.clause != Clause::When) && in_text,
        Attachment::Table(rows) => rows
            .iter()
            .any(|(_, cells)| cells.iter().any(|text| cell(text).contains(placeholder))),
        Attachment::Json(body) => body.iter().any(|(_, text)| text.contains(placeholder)),
    }
}

/// Whether `<name>` was meant as a placeholder, although no column has that name. Comparisons,
/// arrows and closing HTML tags are not.
fn is_placeholder(name: &str) -> bool {
    name.contains(char::is_alphanumeric)
        && !name.contains('<')
        && !name.starts_with(|ch: char| ch.is_whitespace() || "=/-".contains(ch))
        && !name.ends_with(char::is_whitespace)
}

pub(in crate::gherkin) fn substitute<'a>(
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
        rest = trim_markdown_backticks(&mut out, prefix, suffix, site, dialect);
        push_cell(&mut out, (name, value), quotes.in_string, site, line)?;
    }
    out.push_str(rest);
    Ok(Cow::Owned(out))
}

fn trim_markdown_backticks<'a>(
    out: &mut String,
    prefix: &str,
    suffix: &'a str,
    site: Site,
    dialect: Dialect,
) -> &'a str {
    if site != Site::Json
        && dialect == Dialect::Markdown
        && prefix.ends_with('`')
        && suffix.starts_with('`')
    {
        out.pop();
        return &suffix[1..];
    }
    suffix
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
pub(in crate::gherkin) fn check_field_words(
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

pub(in crate::gherkin) fn read_bindings(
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

pub(in crate::gherkin) fn is_table_header(cells: &[&str]) -> bool {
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
