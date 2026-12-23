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

/// The lines of a model with the layout of the placeholder.
fn lookup_lines(model: &str) -> Option<Vec<&str>> {
    let body = model
        .strip_prefix(HEADER)
        .or_else(|| model.strip_prefix(CONSTANT_HEADER))?;
    let lines: Vec<_> = body.trim_end().split('\n').collect();
    let (last, cases) = lines.split_last()?;
    let output = |text: &str| text.ends_with(" : SpecOutput }") || text == "SpecOutput.mk";
    (output(last.trim_start())
        && cases.iter().all(|line| {
            line.starts_with("    if input = (")
                && line.strip_suffix(" else").is_some_and(|line| {
                    line.rsplit_once(" then ")
                        .is_some_and(|(_, text)| output(text))
                })
        }))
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
