//! Reads the values in steps and tables.
//!
//! A value has one spelling that everybody reads the same way. Text that a person could take for
//! a number, a boolean, a condition or a list is refused with the likely intention, because it
//! would otherwise become a string without a word.

use serde_json::Value;

use super::{is_invisible, key_valid};

/// Reads the value of `key`. `variants` are those of its `@enum`, which need no quotes.
///
/// Without quotes, a value is `true`, `false`, `null`, an integer, or one word: a letter, then
/// letters, digits, `-`, `_` and `.`, with a letter or digit at the end.
pub(super) fn scalar(key: &str, text: &str, variants: &[String]) -> Result<Value, String> {
    if text.is_empty() {
        return Err(format!(
            "missing binding value for {key:?}; write `\"\"` for an empty string"
        ));
    }
    visible(text)?;
    if text.starts_with('"') {
        return quoted(key, text);
    }
    if (matches!(text, "true" | "false" | "null") || looks_numeric(text))
        && let Ok(value) = serde_json::from_str(text)
    {
        return Ok(value);
    }
    if variants.iter().any(|variant| variant == text)
        || (is_word(text) && word_meaning(key, text).is_none())
    {
        return Ok(Value::String(text.to_owned()));
    }
    Err(format!(
        "{key:?} has the value `{text}`, {}. If you mean that exact text, quote it: `{}`",
        likely_intention(key, text),
        json_string(text)
    ))
}

fn json_string(text: &str) -> String {
    Value::from(text).to_string()
}

fn quoted(key: &str, text: &str) -> Result<Value, String> {
    let mut values = serde_json::Deserializer::from_str(text).into_iter::<Value>();
    match values.next() {
        Some(Ok(value)) => {
            let end = values.byte_offset();
            let rest = text[end..].trim();
            if rest.is_empty() {
                Ok(value)
            } else {
                Err(format!(
                    "{key:?} has the text `{rest}` after its closing quote; remove it, put a comment on its own line, or write `\\\"` for a quote inside the value"
                ))
            }
        }
        Some(Err(err)) => Err(format!(
            "{key:?} has invalid quoted text `{text}`: {err}; quoted text follows JSON, so write `\\\\` for a backslash and `\\\"` for a quote"
        )),
        None => Err(format!("missing binding value for {key:?}")),
    }
}

/// Refuses characters that a reader cannot see, or cannot tell from a space.
pub(super) fn visible(text: &str) -> Result<(), String> {
    let mut previous = None;
    let mut chars = text.chars().peekable();
    while let Some(ch) = chars.next() {
        let next = chars.peek().copied();
        let outside_ascii = |ch: Option<char>| ch.is_some_and(|ch| !ch.is_ascii());
        // Emoji, and scripts that join letters, need these between two visible characters.
        let joins = match ch {
            '\u{200c}' | '\u{200d}' => outside_ascii(previous) && outside_ascii(next),
            '\u{fe0e}' | '\u{fe0f}' => outside_ascii(previous) || next == Some('\u{20e3}'),
            _ => false,
        };
        let blank = ch.is_whitespace() && !matches!(ch, ' ' | '\t' | '\n' | '\r' | '\u{3000}');
        if (is_invisible(ch) && !joins) || blank {
            return Err(format!(
                "a value contains the character U+{:04X}, which a reader cannot see or takes for a space; delete it, or write it as `\\u{:04x}` in quoted text",
                u32::from(ch),
                u32::from(ch)
            ));
        }
        previous = Some(ch);
    }
    Ok(())
}

fn looks_numeric(text: &str) -> bool {
    text.starts_with(|ch: char| ch.is_ascii_digit() || "+-.".contains(ch))
        && text.bytes().any(|c| c.is_ascii_digit())
        && text
            .bytes()
            .all(|c| c.is_ascii_digit() || b".-+eE".contains(&c))
}

fn is_word(text: &str) -> bool {
    let plain = |ch: char| ch.is_alphabetic() || ch.is_ascii_digit();
    text.starts_with(char::is_alphabetic)
        && text.ends_with(plain)
        && text.chars().all(|ch| plain(ch) || "-_.".contains(ch))
        && !text.contains("..")
}

/// What a word that usually stands for something other than text is likely to mean.
fn word_meaning(key: &str, word: &str) -> Option<String> {
    let boolean = |value: &str| {
        Some(format!(
            "which reads as a boolean but is not one; write `{value}`"
        ))
    };
    match word.to_lowercase().as_str() {
        "true" | "yes" | "on" => boolean("true"),
        "false" | "no" | "off" => boolean("false"),
        "null" | "none" | "nil" | "undefined" | "missing" | "absent" => Some(format!(
            "which reads as a missing value but is not one; write `null` and declare `@optional({key})`"
        )),
        "empty" => Some("which reads as an empty string but is not one; write `\"\"`".into()),
        "nan" | "inf" | "infinity" => {
            Some("which is not a number that can be checked; use a whole number".into())
        }
        _ => None,
    }
}

const CONDITIONS: [&str; 24] = [
    "not", "less", "more", "greater", "fewer", "larger", "smaller", "higher", "lower", "at",
    "above", "below", "over", "under", "between", "up", "exactly", "about", "around", "within",
    "equal", "any", "either", "one",
];

fn likely_intention(key: &str, text: &str) -> String {
    if let Some(value) = comment(text) {
        return format!(
            "with a note after it; write `{value}` and put the comment on its own line"
        );
    }
    markup_meaning(key, text)
        .or_else(|| expression_meaning(key, text))
        .unwrap_or_else(|| word_shape(text))
}

/// What text that starts with or holds markup is likely to mean.
fn markup_meaning(key: &str, text: &str) -> Option<String> {
    let first = text.chars().next().unwrap_or(' ');
    if first == '[' || first == '{' {
        let example = if serde_json::from_str::<Value>(text).is_ok() {
            text
        } else {
            "[1, 2]"
        };
        return Some(format!(
            "which looks like JSON; put a list or an object in a JSON block under the step, as in `{{\"{key}\": {example}}}`"
        ));
    }
    if first == '<' && text.contains('>') {
        return Some("which looks like a placeholder; only a `Scenario Outline:` fills in columns, from its `Examples:`".into());
    }
    if "*`~_".contains(first) || text.contains(['`', '\\']) || text.contains("**") || entity(text) {
        return Some(formatting(key, text));
    }
    let quotes = |ch: char| {
        "'\u{2018}\u{2019}\u{201a}\u{201c}\u{201d}\u{201e}\u{ab}\u{bb}\u{2039}\u{203a}".contains(ch)
    };
    quotes(first).then(|| {
        format!(
            "with quotes that are not read; use straight double quotes, `{}`",
            json_string(text.trim_matches(quotes).trim())
        )
    })
}

fn formatting(key: &str, text: &str) -> String {
    let plain = text.trim_matches(['*', '`', '~', '_']);
    if plain != text && scalar(key, plain, &[]).is_ok() {
        format!("with formatting that is not read; write `{plain}`")
    } else {
        "with formatting or escapes that are not read; write the plain value".into()
    }
}

/// What a condition, a known word, several values or a number is likely to mean.
fn expression_meaning(key: &str, text: &str) -> Option<String> {
    match text {
        "not true" => return Some("which is a condition; write `false`".into()),
        "not false" => return Some("which is a condition; write `true`".into()),
        _ => {}
    }
    if is_condition(text) {
        return Some(format!(
            "which is a condition; a scenario needs one exact value, as in `{key} is 5`, and the condition belongs in a rule"
        ));
    }
    if let Some(meaning) = word_meaning(key, text) {
        return Some(meaning);
    }
    if text.contains(" or ") {
        return Some(
            "which names more than one value; write one, and add a scenario for each other one"
                .into(),
        );
    }
    if text.contains(" is ") || text.contains(" = ") {
        return Some("which holds another value; separate values with `,` or ` and `".into());
    }
    number(key, text)
}

fn is_condition(text: &str) -> bool {
    let first = text.chars().next().unwrap_or(' ');
    let word = text.split_whitespace().next().unwrap_or(text);
    "<>=!\u{2264}\u{2265}\u{2260}\u{2248}\u{b1}".contains(first)
        || (word != text && CONDITIONS.contains(&word.to_lowercase().as_str()))
}

/// Why text that means nothing else is not one plain word.
fn word_shape(text: &str) -> String {
    let plain = text.trim_end_matches(['.', ';', ':', '!', '?']);
    if plain.len() < text.len() && is_word(plain) {
        return format!("with punctuation at its end; write `{plain}`");
    }
    if text.contains(char::is_whitespace) {
        return "which is more than one word; only one word can stand without quotes".into();
    }
    "which is not a plain word; without quotes, text is a letter, then letters, digits, `-`, `_` and `.`".into()
}

/// The value before a trailing comment.
fn comment(text: &str) -> Option<&str> {
    let at = [" #", "\t#", " //", " <!--"]
        .iter()
        .filter_map(|mark| text.find(mark))
        .min()?;
    Some(text[..at].trim_end())
}

fn entity(text: &str) -> bool {
    text.split('&').skip(1).any(|rest| {
        rest.split_once(';').is_some_and(|(name, _)| {
            !name.is_empty()
                && name
                    .bytes()
                    .all(|byte| byte.is_ascii_alphanumeric() || byte == b'#')
        })
    })
}

/// What text that starts like a number is likely to mean.
fn number(key: &str, text: &str) -> Option<String> {
    let minus = |ch: char| matches!(ch, '\u{2212}' | '\u{2012}'..='\u{2014}');
    let body = text.trim_start_matches(['-', '+', '.']);
    let sign = if text.starts_with('-') { "-" } else { "" };
    if let Some(rest) = text.strip_prefix(minus) {
        return rest
            .starts_with(char::is_numeric)
            .then(|| format!("with a minus sign that is not ASCII; write `-{rest}`"));
    }
    if text.starts_with(|ch: char| "$\u{20ac}\u{a3}\u{a5}\u{20b9}\u{20bd}#~\u{2248}".contains(ch)) {
        return text.contains(|ch: char| ch.is_ascii_digit()).then(|| {
            unit(
                key,
                text.trim_start_matches(|ch: char| !ch.is_ascii_digit()),
            )
        });
    }
    if text.trim_start_matches(['-', '+']).starts_with('.') && body.starts_with(char::is_numeric) {
        return Some("which is not a whole number".into());
    }
    if !body.starts_with(char::is_numeric) {
        return None;
    }
    if text
        .chars()
        .any(|ch| ch.is_numeric() && !ch.is_ascii_digit())
    {
        return Some("with digits outside ASCII; write the number with the digits 0 to 9".into());
    }
    Some(
        unsigned_digits(sign, body)
            .or_else(|| date_like(body))
            .unwrap_or_else(|| amount_with_suffix(key, sign, body)),
    )
}

fn digits(text: &str) -> bool {
    !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit())
}

/// Digits that only their grouping, sign or leading zeros keep from being an integer.
fn unsigned_digits(sign: &str, body: &str) -> Option<String> {
    let groups: Vec<_> = body.split(['_', ',', '\'', ' ']).collect();
    if groups.len() > 1
        && groups.iter().all(|group| digits(group))
        && groups[1..].iter().all(|group| group.len() == 3)
    {
        return Some(format!(
            "with separators inside a number; write `{sign}{}`",
            groups.concat()
        ));
    }
    digits(body).then(|| {
        let short = body.trim_start_matches('0');
        format!(
            "which is not a plain integer; write `{sign}{}`",
            if short.is_empty() { "0" } else { short }
        )
    })
}

fn date_like(body: &str) -> Option<String> {
    let parts: Vec<_> = body.split(['-', ':', '/', 'T', '.']).collect();
    (parts.len() > 2 && digits(parts[0]) && digits(parts[1])).then(|| {
        "which looks like a date, a time or a version; quote it, or use a whole number such as Unix seconds".into()
    })
}

/// A number with something after it: punctuation, a unit, or more that is not read.
fn amount_with_suffix(key: &str, sign: &str, body: &str) -> String {
    let amount = &body[..body
        .find(|ch: char| !ch.is_ascii_digit())
        .unwrap_or(body.len())];
    if amount.len() + 1 == body.len() && body.ends_with(['.', ';', ':', '!', '?']) {
        return format!("with punctuation at its end; write `{sign}{amount}`");
    }
    let name = body[amount.len()..].trim_start();
    if name
        .chars()
        .all(|ch| ch.is_alphabetic() || "%\u{b0}\u{b2}\u{b3}".contains(ch))
    {
        return unit(key, amount);
    }
    "which is not a whole number".into()
}

fn unit(key: &str, amount: &str) -> String {
    let amount = &amount[..amount
        .find(|ch: char| !ch.is_ascii_digit())
        .unwrap_or(amount.len())];
    format!(
        "which starts like a number but is text; write `{key} is {amount}` and put a unit in the field name, such as `weightKg` or `priceCents`"
    )
}

pub(super) fn split_bindings(text: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut start = 0;
    let mut quoted = false;
    let mut escaped = false;
    for (i, ch) in text.char_indices() {
        if quoted {
            if ch == '"' && !escaped {
                quoted = false;
            }
            escaped = ch == '\\' && !escaped;
        } else if ch == '"' {
            quoted = true;
        } else if i >= start {
            let delimiter = if ch == ',' {
                1
            } else if text[i..].starts_with(" and ") {
                5
            } else {
                0
            };
            if delimiter > 0 {
                parts.push(text[start..i].trim());
                start = i + delimiter;
            }
        }
    }
    parts.push(text[start..].trim());
    parts
}

/// Whether one part of a step reads as `key is value` or `key = value`.
pub(super) fn binding(part: &str) -> Option<(&str, &str)> {
    let end = part.find(|ch: char| ch.is_whitespace() || ch == '=')?;
    let (key, rest) = (&part[..end], part[end..].trim_start());
    let value = rest
        .strip_prefix('=')
        .or_else(|| rest.strip_prefix("is "))?;
    (key_valid(key) && !value.trim().is_empty()).then(|| (key, value.trim()))
}

/// Whether `word` reads as a number, a boolean, `null` or quoted text.
fn literal(word: &str) -> bool {
    let digits = word.trim_start_matches(['-', '+', '$']);
    word.starts_with('"')
        || digits.starts_with(|ch: char| ch.is_ascii_digit())
        || ["true", "false", "null"]
            .iter()
            .any(|value| word.eq_ignore_ascii_case(value))
}

/// The part of a prose step that reads as a value, which the step would drop. `intro` lets the
/// text end in a colon that introduces an attachment, as in `the reply is returned:`.
pub(super) fn dropped_value(text: &str, intro: bool) -> Option<String> {
    let pronoun = |key: &str| matches!(key, "it" | "this" | "that" | "everything" | "nothing");
    if let Some((key, value)) = split_bindings(text)
        .into_iter()
        .filter_map(binding)
        .find(|(key, value)| literal(value) || !pronoun(key))
        && !(intro && value.ends_with(':') && value.split_whitespace().count() == 1)
    {
        return Some(format!("{key} is {value}"));
    }
    let words: Vec<_> = text
        .split_whitespace()
        .map(|word| word.trim_matches(['`', ',', '.', ';', ':']))
        .collect();
    words
        .windows(3)
        .find(|words| matches!(words[1], "is" | "=") && literal(words[2]))
        .map(|words| words.join(" "))
        .or_else(|| {
            words
                .iter()
                .find(|word| word.split_once('=').is_some_and(|(key, _)| key_valid(key)))
                .map(|word| (*word).to_owned())
        })
}
