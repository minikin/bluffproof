//! Tells the placeholders `compile` wrote apart from code somebody edited.
//!
//! A placeholder is recognized by its text, with no stored state: the model `compile` writes is a
//! lookup of the scenarios in the generated examples block beside it, and a theorem stub is fixed
//! text around the rule. Anything that differs by a single byte belongs to its author.

use std::collections::BTreeSet;
use std::path::Path;

use super::FeatureSpec;
use super::compiler::{model_and_blocks, read_optional, render_examples, render_types, spec_path};
use super::machine::lean;
use crate::lean_audit::{bdd_rules, line_offsets, strip_lean_comments_and_literals};

const HEADER: &str = "\n  def evaluate (input : SpecInput) : SpecOutput :=\n";
const CONSTANT_HEADER: &str = "\n  def evaluate (_input : SpecInput) : SpecOutput :=\n";
const STUB_BODY: &str =
    " (input : SpecInput) :\n    evaluate input = evaluate input := by\n  sorry\n";
/// How many changed scenarios a note names.
const LISTED: usize = 5;

pub(super) fn rule_stub(feature: &FeatureSpec, index: usize, title: &str, name: &str) -> String {
    stub_with(&stub_body(feature), index, title, name)
}

fn stub_with(body: &str, index: usize, title: &str, name: &str) -> String {
    format!("-- Rule {index}: {title}\ntheorem {name}{body}")
}

fn stub_body(feature: &FeatureSpec) -> String {
    (feature.machine.as_ref()).map_or_else(
        || STUB_BODY.to_owned(),
        |machine| lean::stub_statement(machine.has_setup()),
    )
}

/// The stub of every kind of feature, because a tag can change the kind.
fn stub_bodies() -> [String; 3] {
    [
        STUB_BODY.to_owned(),
        lean::stub_statement(true),
        lean::stub_statement(false),
    ]
}

/// A generated example as `(title, input and output)`, the second as `<input>) = <output>`.
fn example_rows(examples: &str) -> Vec<(&str, &str)> {
    let mut title = "";
    let mut rows = Vec::new();
    for line in examples.lines() {
        if let Some(name) = line.strip_prefix("-- Scenario: ") {
            title = name;
        } else if let Some(row) = line
            .strip_prefix("example : evaluate (")
            .and_then(|rest| rest.strip_suffix(" := by"))
        {
            rows.push((title, row));
        }
    }
    rows
}

/// The ways to read a row as an input and an output. A string value can hold the separator, so
/// there can be more than one.
fn splits(row: &str) -> impl Iterator<Item = (&str, &str)> {
    row.match_indices(") = ")
        .map(|(at, separator)| (&row[..at], &row[at + separator.len()..]))
}

fn lookup_line(input: &str, output: &str) -> String {
    format!("    if input = ({input}) then {output} else")
}

/// How deep a literal may nest, so that a file cannot exhaust the stack.
const LITERAL_DEPTH: usize = 200;

/// What follows the literal that `compile` writes at the start of `text`: a number, a boolean, a
/// string, an enum value, an optional value, a list or a record. `None` for any other term.
fn after_literal(text: &str, depth: usize) -> Option<&str> {
    let depth = depth.checked_sub(1)?;
    if let Some(rest) = text.strip_prefix('"') {
        after_string(rest)
    } else if let Some(rest) = text.strip_prefix('[') {
        after_list(rest, depth)
    } else if let Some(rest) = text.strip_prefix("{ ") {
        after_fields(rest, depth)
    } else if let Some(rest) = text.strip_prefix("(some ") {
        let inner = match rest.strip_prefix("(-") {
            Some(digits) => after_digits(digits)?.strip_prefix(')'),
            None => after_literal(rest, depth),
        };
        inner?.strip_prefix(')')
    } else {
        after_word(text)
    }
}

fn after_word(text: &str) -> Option<&str> {
    if let Some(rest) = ["none", "true", "false"]
        .iter()
        .find_map(|word| text.strip_prefix(word))
    {
        return Some(rest);
    }
    if let Some(rest) = after_digits(text.strip_prefix('-').unwrap_or(text)) {
        return Some(rest);
    }
    // A constant of a generated type: an empty record or an enum value.
    let member = after_name(text)?.strip_prefix('.')?;
    member.strip_prefix("mk").or_else(|| {
        let (_, rest) = member.strip_prefix('«')?.split_once('»')?;
        Some(rest)
    })
}

fn after_digits(text: &str) -> Option<&str> {
    let rest = text.trim_start_matches(|ch: char| ch.is_ascii_digit());
    (rest.len() < text.len()).then_some(rest)
}

fn after_name(text: &str) -> Option<&str> {
    let rest = text.trim_start_matches(|ch: char| ch.is_ascii_alphanumeric() || ch == '_');
    (rest.len() < text.len()).then_some(rest)
}

/// `text` after the closing quote of a string.
fn after_string(text: &str) -> Option<&str> {
    let mut chars = text.char_indices();
    while let Some((at, ch)) = chars.next() {
        match ch {
            '\\' => {
                chars.next();
            }
            '"' => return Some(&text[at + 1..]),
            _ => {}
        }
    }
    None
}

/// `text` after the closing bracket of a list.
fn after_list(mut text: &str, depth: usize) -> Option<&str> {
    if let Some(rest) = text.strip_prefix(']') {
        return Some(rest);
    }
    loop {
        text = after_literal(text, depth)?;
        match text.strip_prefix(", ") {
            Some(next) => text = next,
            None => return text.strip_prefix(']'),
        }
    }
}

fn after_field_name(text: &str) -> Option<&str> {
    match text.strip_prefix('«') {
        Some(quoted) => after_name(quoted)?.strip_prefix('»'),
        None => after_name(text),
    }
}

/// `text` after the fields and the type of a record.
fn after_fields(mut text: &str, depth: usize) -> Option<&str> {
    loop {
        text = after_literal(after_field_name(text)?.strip_prefix(" := ")?, depth)?;
        match text.strip_prefix(", ") {
            Some(next) => text = next,
            None => return after_name(text.strip_prefix(" : ")?)?.strip_prefix(" }"),
        }
    }
}

/// What follows the record of type `name` that `compile` writes at the start of `text`.
fn after_record<'t>(text: &'t str, name: &str) -> Option<&'t str> {
    if let Some(rest) = text
        .strip_prefix(name)
        .and_then(|rest| rest.strip_prefix(".mk"))
    {
        return Some(rest);
    }
    let rest = after_literal(text, LITERAL_DEPTH)?;
    let record = &text[..text.len() - rest.len()];
    record.ends_with(&format!(" : {name} }}")).then_some(rest)
}

fn is_output(text: &str) -> bool {
    after_record(text, "SpecOutput") == Some("")
}

/// Whether `line` is a case of the lookup: `if input = (<input>) then <output> else`.
fn is_case(line: &str) -> bool {
    line.strip_prefix("    if input = (")
        .and_then(|rest| after_record(rest, "SpecInput"))
        .and_then(|rest| rest.strip_prefix(") then "))
        .and_then(|rest| after_record(rest, "SpecOutput"))
        == Some(" else")
}

/// The lines of a model with the layout of the placeholder. Its values are literals, so a model
/// that computes anything is somebody's code.
fn lookup_lines(model: &str) -> Option<Vec<&str>> {
    let (body, constant) = match model.strip_prefix(CONSTANT_HEADER) {
        Some(body) => (body, true),
        None => (model.strip_prefix(HEADER)?, false),
    };
    let lines: Vec<_> = body.trim_end().split('\n').collect();
    let (last, cases) = lines.split_last()?;
    (constant == cases.is_empty()
        && is_output(last.strip_prefix("    ")?)
        && cases.iter().all(|line| is_case(line)))
    .then_some(lines)
}

/// Whether `model` is the placeholder `compile` wrote for the examples in the same file. A
/// deleted definition counts too, so deleting one asks for a new placeholder.
pub(super) fn is_untouched_model(examples: &str, model: &str) -> bool {
    if lean::is_untouched(model) {
        return true;
    }
    let rows = example_rows(examples);
    let header = if rows.len() == 1 {
        CONSTANT_HEADER
    } else {
        HEADER
    };
    let Some(body) = model
        .strip_prefix(header)
        .and_then(|body| body.strip_suffix("\n\n\n"))
    else {
        return false;
    };
    let lines: Vec<_> = body.split('\n').collect();
    lines.len() == rows.len()
        && lines
            .iter()
            .zip(&rows)
            .enumerate()
            .all(|(at, (line, (_, row)))| {
                splits(row).any(|(input, output)| {
                    if at + 1 == rows.len() {
                        line.strip_prefix("    ") == Some(output)
                    } else {
                        *line == lookup_line(input, output)
                    }
                })
            })
}

/// The first scenario a placeholder from an earlier version of the feature gets wrong.
fn contradicted<'e>(lines: &[&str], rows: &[(&'e str, &str)]) -> Option<&'e str> {
    let (last, cases) = lines.split_last()?;
    rows.iter()
        .find(|(_, row)| {
            !splits(row).any(|(input, output)| {
                let case = format!("    if input = ({input}) then ");
                cases
                    .iter()
                    .find_map(|line| line.strip_prefix(&case)?.strip_suffix(" else"))
                    .unwrap_or_else(|| last.trim_start())
                    == output
            })
        })
        .map(|(title, _)| *title)
}

/// A `-- Rule <n>: <title>` comment with the theorem `compile` names after it.
struct RuleTheorem<'s> {
    offset: usize,
    index: usize,
    title: &'s str,
    name: String,
    /// The stub's text, when nobody has edited it.
    stub: Option<String>,
}

fn rule_theorems<'s>(source: &'s str, code: &str) -> Vec<RuleTheorem<'s>> {
    line_offsets(source)
        .filter_map(|(offset, line)| {
            let line = line.strip_suffix('\n')?;
            let (index, title) = line.strip_prefix("-- Rule ")?.split_once(": ")?;
            let index: usize = index.parse().ok()?;
            let titles = vec![title.to_owned(); index.min(1)];
            let (_, _, first) = bdd_rules(&titles).next()?;
            let name = format!("rule_{index}{}", first.strip_prefix("rule_1")?);
            let at = offset + line.len() + 1;
            let rest = source[at..].strip_prefix("theorem ")?.strip_prefix(&name)?;
            // The stripped text is blank where the theorem is commented out.
            if !code.get(at..)?.starts_with("theorem ")
                || !rest.starts_with(|ch: char| ch.is_whitespace() || "({[:".contains(ch))
            {
                return None;
            }
            let untouched = |stub: &String| {
                source[offset..]
                    .strip_prefix(stub.as_str())
                    .is_some_and(|after| after.is_empty() || after.starts_with('\n'))
            };
            let stub = stub_bodies()
                .map(|body| stub_with(&body, index, title, &name))
                .into_iter()
                .find(untouched);
            Some(RuleTheorem {
                offset,
                index,
                title,
                name,
                stub,
            })
        })
        .collect()
}

fn is_current(feature: &FeatureSpec, theorem: &RuleTheorem<'_>) -> bool {
    bdd_rules(&feature.rules).any(|(index, title, name)| {
        name == theorem.name || (index == theorem.index && title == theorem.title)
    })
}

/// Removes the stubs of rules the feature no longer has, and those for another kind of model.
/// `live` is `tail` without comments and literals.
pub(super) fn drop_stale_stubs(feature: &FeatureSpec, tail: &str, live: &str) -> String {
    let mut out = String::with_capacity(tail.len());
    let mut kept = 0;
    for theorem in rule_theorems(tail, live) {
        let Some(stub) = &theorem.stub else { continue };
        if is_current(feature, &theorem) && stub.ends_with(&stub_body(feature)) {
            continue;
        }
        // The blank line `compile` writes before each stub goes with it.
        let start = theorem.offset - usize::from(tail[..theorem.offset].ends_with("\n\n"));
        out.push_str(&tail[kept..start]);
        kept = theorem.offset + stub.len();
    }
    out.push_str(&tail[kept..]);
    out
}

/// Names the code outside the generated blocks that no longer fits the feature, one message per
/// place. Only what the text proves is reported. Whether a model still computes the right result
/// is for `verify`.
pub(super) fn stale_edits(root: &Path, features: &[FeatureSpec]) -> Result<Vec<String>, String> {
    let mut stale = Vec::new();
    for feature in features {
        let path = spec_path(root, feature);
        let Some(source) = read_optional(&path)? else {
            continue;
        };
        let live = strip_lean_comments_and_literals(&source)?;
        let place = |offset: usize| {
            format!(
                "{}:{}",
                path.strip_prefix(root).unwrap_or(&path).display(),
                source[..offset].matches('\n').count() + 1
            )
        };
        if let Some((model, [_, examples])) = model_and_blocks(&source) {
            let text = &source[model.clone()];
            let start = model.start + text.len() - text.trim_start().len();
            if let Some(lines) = lookup_lines(text)
                && let Some(title) = contradicted(&lines, &example_rows(examples))
            {
                stale.push(format!(
                    "{}: evaluate is a placeholder for an earlier version of the feature and contradicts the scenario {title:?}. Write the model, or delete the definition and run `bluffproof compile` for a new placeholder.",
                    place(start)
                ));
            }
            if let Some(machine) = &feature.machine {
                let missing = lean::missing(machine, &live, model);
                stale.extend(missing.iter().map(|signature| {
                    format!(
                        "{}: the model lacks a function that the feature needs. Add `{signature}` above the generated block.",
                        place(start)
                    )
                }));
            } else {
                for (offset, field) in unknown_input_fields(feature, &live, model) {
                    let fields: Vec<_> = feature.input.keys().map(String::as_str).collect();
                    stale.push(format!(
                    "{}: the model reads input.{field}, but the feature has no input field {field:?}. Its input fields are: {}.",
                    place(offset),
                    fields.join(", ")
                ));
                }
            }
        }
        for theorem in rule_theorems(&source, &live) {
            if is_current(feature, &theorem) {
                continue;
            }
            let RuleTheorem {
                index, title, name, ..
            } = &theorem;
            let advice = theorem_advice(feature, &theorem);
            stale.push(format!(
                "{}: theorem {name} is for \"Rule {index}: {title}\", which the feature no longer has. {advice}",
                place(theorem.offset)
            ));
        }
    }
    Ok(stale)
}

/// What to do with a theorem for a rule that the feature no longer has. A rule with the same title,
/// or else the same number, is probably the one that it proves now.
fn theorem_advice(feature: &FeatureSpec, theorem: &RuleTheorem<'_>) -> String {
    let moved = bdd_rules(&feature.rules)
        .find(|(_, title, _)| *title == theorem.title)
        .or_else(|| bdd_rules(&feature.rules).find(|(index, _, _)| *index == theorem.index));
    match moved {
        Some((index, title, stub)) => format!(
            "If it proves Rule {index}, change its comment to `-- Rule {index}: {title}` and delete the stub {stub}. Otherwise delete the theorem."
        ),
        None => "Delete the theorem.".into(),
    }
}

/// The first use of each `input.<field>` in the model that names no field. A model that binds
/// `input` again, or a file that defines `SpecInput.<name>`, can mean something else by it.
fn unknown_input_fields<'s>(
    feature: &FeatureSpec,
    live: &'s str,
    model: std::ops::Range<usize>,
) -> Vec<(usize, &'s str)> {
    let start = model.start;
    let code = &live[model];
    let word = |ch: char| ch.is_alphanumeric() || matches!(ch, '_' | '.' | '\'' | '!' | '?');
    let mut seen = BTreeSet::new();
    let mut unknown = Vec::new();
    for (at, name) in code.match_indices("input") {
        let after = &code[at + name.len()..];
        if code[..at].ends_with(word) || after.starts_with(|ch| word(ch) && ch != '.') {
            continue;
        }
        let before = code[..at].trim_end();
        let next = after.trim_start();
        let binds = ["let", "fun", "mut", "have", "for", "λ", "∀", "∃", "|", ","]
            .iter()
            .any(|keyword| before.ends_with(keyword))
            || [":=", "←", "=>"]
                .iter()
                .any(|token| next.starts_with(token))
            || (next.starts_with(':') && !next[1..].trim_start().starts_with("SpecInput"));
        if binds {
            return Vec::new();
        }
        let Some(rest) = after.strip_prefix('.') else {
            continue;
        };
        let end = rest
            .find(|ch: char| !(ch.is_alphanumeric() || ch == '_'))
            .unwrap_or(rest.len());
        let field = &rest[..end];
        if field.starts_with(|ch: char| ch.is_ascii_alphabetic())
            && !feature.input.contains_key(field)
            && !["rec", "recOn", "casesOn", "noConfusion"].contains(&field)
            && !live.contains(&format!("SpecInput.{field}"))
            && seen.insert(field)
        {
            unknown.push((start + at, field));
        }
    }
    unknown
}

/// Notes for models somebody wrote whose feature is about to change under them. Reads the files
/// as they are before `compile` writes.
pub(super) fn kept_models(root: &Path, features: &[FeatureSpec]) -> Result<Vec<String>, String> {
    let mut notes = Vec::new();
    for feature in features {
        let path = spec_path(root, feature);
        let Some(source) = read_optional(&path)? else {
            continue;
        };
        let Some((model, [types, examples])) = model_and_blocks(&source) else {
            continue;
        };
        if is_untouched_model(examples, &source[model]) {
            continue;
        }
        let next_types = render_types(feature);
        let next_examples = render_examples(feature)?;
        let fields = |block: &str| -> BTreeSet<String> {
            block
                .lines()
                .filter(|line| line.starts_with("  ") && line.contains(" : "))
                .map(|line| line.trim().to_owned())
                .collect()
        };
        let (old_fields, new_fields) = (fields(types), fields(&next_types));
        let old_rows = example_rows(examples);
        let scenarios: Vec<_> = example_rows(&next_examples)
            .into_iter()
            .filter(|(_, row)| !old_rows.iter().any(|(_, old)| old == row))
            .map(|(title, _)| title)
            .collect();
        let mut changes = Vec::new();
        for (label, mut names) in [
            (
                "new fields",
                new_fields
                    .difference(&old_fields)
                    .cloned()
                    .collect::<Vec<_>>(),
            ),
            (
                "removed fields",
                old_fields.difference(&new_fields).cloned().collect(),
            ),
            (
                "new or changed scenarios",
                scenarios.iter().map(|title| format!("{title:?}")).collect(),
            ),
        ] {
            let more = names.len().saturating_sub(LISTED);
            names.truncate(LISTED);
            if more > 0 {
                names.push(format!("{more} more"));
            }
            if !names.is_empty() {
                changes.push(format!("{label}: {}", names.join(", ")));
            }
        }
        if !changes.is_empty() {
            notes.push(format!(
                "{} keeps the evaluate you wrote. Check it against the feature ({}).",
                path.strip_prefix(root).unwrap_or(&path).display(),
                changes.join("; ")
            ));
        }
    }
    Ok(notes)
}

/// Whether a module still has a placeholder model or an unproved theorem.
pub(super) fn is_unfinished(source: &str) -> Result<bool, String> {
    if model_and_blocks(source)
        .is_some_and(|(model, [_, examples])| is_untouched_model(examples, &source[model]))
    {
        return Ok(true);
    }
    Ok(strip_lean_comments_and_literals(source)?
        .split(|ch: char| !(ch.is_alphanumeric() || ch == '_'))
        .any(|word| word == "sorry"))
}

#[cfg(test)]
mod tests {
    use std::fmt::Write as _;

    use super::*;
    use crate::gherkin::compiler::render_stub;
    use crate::gherkin::{Dialect, parse_feature_with_dialect};

    /// The stub `compile` writes for scenarios with these steps.
    fn stub(tags: &str, scenarios: &[&str]) -> String {
        let mut source = format!("{tags}\nFeature: Twice\n");
        for (at, steps) in scenarios.iter().enumerate() {
            let _ = write!(source, "  Scenario: {at}\n{steps}");
        }
        let feature = parse_feature_with_dialect(Some("01-twice"), &source, Dialect::Classic)
            .expect("feature");
        render_stub(&feature).expect("stub")
    }

    #[test]
    fn every_literal_the_stub_writes_is_known_as_one() {
        let json = |input: &str, output: &str| {
            format!(
                "    Given x\n      \"\"\"\n      {input}\n      \"\"\"\n    Then y\n      \"\"\"\n      {output}\n      \"\"\"\n"
            )
        };
        let text = r#"{"name": "a \") then b : SpecOutput } else [{\\\t\n\u0001é", "flag": true}"#;
        let nested = r#"{"tags": ["x, y", "]"], "box": {"deep": [[1], []]}, "none": null, "kind": "b", "low": -4, "maybe": -5}"#;
        let other = r#"{"tags": [], "box": {"deep": []}, "none": 3, "kind": "a-1", "low": 2, "maybe": null}"#;
        let tags = "@enum(kind: a-1, b) @int(low, maybe) @optional(none, maybe)";
        let empty = json("{}", r#"{"all": {}}"#);
        for model in [
            stub("", &[&json(text, text)]),
            stub("", &[&json(text, text), &json(text, text)]),
            stub(tags, &[&json(nested, nested), &json(other, other)]),
            stub("", &[&empty, &empty]),
        ] {
            assert!(lookup_lines(&model).is_some(), "{model}");
        }
    }

    #[test]
    fn a_model_that_computes_something_is_no_placeholder() {
        let constant =
            |value: &str| format!("{CONSTANT_HEADER}    {{ result := {value} : SpecOutput }}");
        assert!(lookup_lines(&constant("2")).is_some());
        for value in [
            "2 * _input.value",
            "_input.value",
            "1 + 1",
            "(some x)",
            "[1, x]",
            "\"a\" ++ \"b\"",
            "Nat.succ 1",
        ] {
            assert_eq!(lookup_lines(&constant(value)), None, "{value}");
        }
        let computed = format!(
            "{HEADER}    if input = ({{ value := 1 : SpecInput }}) then {{ result := input.value : SpecOutput }} else\n    {{ result := 0 : SpecOutput }}"
        );
        assert_eq!(lookup_lines(&computed), None);
        // `compile` names the input `_input` exactly when there is nothing to look up.
        assert_eq!(
            lookup_lines(&format!("{HEADER}    {{ result := 2 : SpecOutput }}")),
            None
        );
    }
}
