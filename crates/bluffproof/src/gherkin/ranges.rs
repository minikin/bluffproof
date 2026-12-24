//! `@range(field, min..max)`: the numbers a field can hold, both ends included.
//!
//! The Lean model and its theorems keep `Nat` and `Int`, so a proof still holds for every number.
//! Only the oracle and the inputs that are compared know the range.

use std::collections::BTreeMap;
use std::fmt;

use serde_json::{Value, json};

use super::harness::sample_value;
use super::{FeatureSpec, Fields, KnownWireType, MAX_SAFE_INT, error, field_name, key_valid};

const MAX: i64 = MAX_SAFE_INT.cast_signed();

/// The numbers from `min` to `max`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct NumberRange {
    pub(crate) min: i64,
    pub(crate) max: i64,
}

impl fmt::Display for NumberRange {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{}..{}", self.min, self.max)
    }
}

impl NumberRange {
    /// Every number of a field without a range.
    pub(super) fn every(signed: bool) -> Self {
        Self {
            min: if signed { -MAX } else { 0 },
            max: MAX,
        }
    }

    /// The numbers a value of type `ty` can be, or `None` when it is not a number.
    pub(super) fn of(ty: &KnownWireType) -> Option<Self> {
        match ty {
            KnownWireType::Nat => Some(Self::every(false)),
            KnownWireType::Int => Some(Self::every(true)),
            KnownWireType::Ranged { range, .. } => Some(*range),
            _ => None,
        }
    }

    pub(super) fn contains(self, number: i128) -> bool {
        (i128::from(self.min)..=i128::from(self.max)).contains(&number)
    }

    /// The number of the range closest to zero.
    pub(super) fn plainest(self) -> i64 {
        0.clamp(self.min, self.max)
    }

    /// How many numbers the range has, when a `usize` can hold that.
    pub(super) fn size(self) -> Option<usize> {
        usize::try_from((self.max - self.min).unsigned_abs() + 1).ok()
    }

    pub(super) fn values(self) -> impl Iterator<Item = Value> {
        (self.min..=self.max).map(Value::from)
    }

    /// The number `steps` after `start`, which goes on at the smallest one after the largest.
    pub(super) fn after(self, start: i64, steps: u64) -> i64 {
        let place = i128::from(start.max(self.min) - self.min) + i128::from(steps);
        let size = i128::from(self.max - self.min) + 1;
        self.min + i64::try_from(place % size).unwrap_or(0)
    }

    /// Whether every number of `other` is in this range.
    pub(crate) fn covers(self, other: Self) -> bool {
        self.min <= other.min && other.max <= self.max
    }

    /// The numbers on both sides of the range that a field of its type could hold without it.
    pub(super) fn just_outside(self, signed: bool) -> Vec<Value> {
        let every = Self::every(signed);
        [self.min - 1, self.max + 1]
            .into_iter()
            .filter(|number| every.contains(i128::from(*number)))
            .map(Value::from)
            .collect()
    }
}

/// Reads the text between the parentheses of `@range(minutes, 0..525600)`.
pub(super) fn parse_tag(line: usize, body: &str) -> Result<(&str, NumberRange), String> {
    let (field, bounds) = body.split_once(',').ok_or_else(|| {
        error(
            line,
            "expected @range(field, 0..100), with the smallest and the largest number",
        )
    })?;
    let field = field.trim();
    let name = field_name(field);
    if name != field && key_valid(name) {
        return Err(error(
            line,
            format!(
                "write `@range({name}, ...)`, not `@range({field}, ...)`: it already covers the elements of an array"
            ),
        ));
    }
    if !key_valid(field) {
        return Err(error(
            line,
            format!("invalid @range field {field:?}, expected @range(field, 0..100)"),
        ));
    }
    let range = parse_bounds(bounds.trim()).map_err(|message| error(line, message))?;
    Ok((field, range))
}

fn parse_bounds(text: &str) -> Result<NumberRange, String> {
    let wrong = || {
        format!(
            "{text:?} is not a range. Write the smallest and the largest number with two dots between them, as in `0..525600`. Both belong to the range, and neither can be left out or have separators"
        )
    };
    let (min, max) = text.split_once("..").ok_or_else(wrong)?;
    let min = bound(min.trim()).ok_or_else(wrong)?;
    let max = bound(max.trim()).ok_or_else(wrong)?;
    if let Some(large) = [min, max]
        .into_iter()
        .find(|end| !NumberRange::every(true).contains(*end))
    {
        return Err(format!(
            "{large} in the range {text} is not a supported number; the largest supported magnitude is {MAX_SAFE_INT}"
        ));
    }
    if min > max {
        return Err(format!(
            "the range {text} holds no number, because {min} is above {max}"
        ));
    }
    let end = |end: i128| i64::try_from(end).map_err(|_| wrong());
    Ok(NumberRange {
        min: end(min)?,
        max: end(max)?,
    })
}

/// A whole number in the one spelling that a scenario accepts.
fn bound(text: &str) -> Option<i128> {
    let digits = text.strip_prefix('-').unwrap_or(text);
    let plain = (1..=30).contains(&digits.len())
        && digits.bytes().all(|byte| byte.is_ascii_digit())
        && (text == "0" || !digits.starts_with('0'));
    plain.then(|| text.parse().ok()).flatten()
}

/// Where a feature has the number fields that a range covers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct DeclaredRange {
    pub(crate) range: NumberRange,
    pub(crate) input: bool,
    pub(crate) output: bool,
}

impl DeclaredRange {
    /// The side of the feature that has the field.
    pub(crate) fn place(self) -> &'static str {
        match (self.input, self.output) {
            (true, true) => "input and output",
            (false, true) => "output",
            _ => "input",
        }
    }
}

/// Each `@range` of a feature by field name.
pub(super) fn declared(
    ranges: &BTreeMap<&str, NumberRange>,
    inputs: &[&Fields],
    outputs: &[&Fields],
) -> BTreeMap<String, DeclaredRange> {
    ranges
        .iter()
        .map(|(field, range)| {
            let found = DeclaredRange {
                range: *range,
                input: inputs.iter().any(|fields| has_range(fields, field)),
                output: outputs.iter().any(|fields| has_range(fields, field)),
            };
            ((*field).to_owned(), found)
        })
        .collect()
}

fn has_range(fields: &Fields, name: &str) -> bool {
    fields
        .iter()
        .any(|(key, ty)| holds_range(ty, key == name, name))
}

/// Whether `ty`, the type of a field that is `named` as wanted or not, holds a number with the
/// range of `name`.
fn holds_range(ty: &KnownWireType, named: bool, name: &str) -> bool {
    match ty {
        KnownWireType::Ranged { .. } => named,
        KnownWireType::Object { fields, .. } => has_range(fields, name),
        KnownWireType::Array(inner) | KnownWireType::Option(inner) => {
            holds_range(inner, named, name)
        }
        _ => false,
    }
}

/// The first scenario with each number that has a range at the two ends of it.
pub(super) fn end_inputs(feature: &FeatureSpec) -> Vec<Value> {
    if feature.ranges.is_empty() {
        return Vec::new();
    }
    let first = feature.scenarios.first();
    first.map_or_else(Vec::new, |scenario| {
        ends_of_fields(&feature.input, &Value::Object(scenario.input.clone()))
    })
}

/// `base`, an object with `fields`, with each number that has a range at the two ends of it.
pub(super) fn ends_of_fields(fields: &Fields, base: &Value) -> Vec<Value> {
    let mut found = Vec::new();
    for (key, ty) in fields {
        let old = base.get(key).cloned().unwrap_or_else(|| sample_value(ty));
        for new in ends(ty, &old) {
            let mut copy = base.clone();
            copy[key] = new;
            found.push(copy);
        }
    }
    found
}

fn ends(ty: &KnownWireType, base: &Value) -> Vec<Value> {
    match ty {
        KnownWireType::Ranged { range, .. } => vec![json!(range.min), json!(range.max)],
        KnownWireType::Option(inner) if base.is_null() => ends(inner, &sample_value(inner)),
        KnownWireType::Option(inner) => ends(inner, base),
        KnownWireType::Object { fields, .. } => ends_of_fields(fields, base),
        KnownWireType::Array(element) => {
            let items = base.as_array().map_or(&[][..], Vec::as_slice);
            let first = items.first().cloned();
            let first = first.unwrap_or_else(|| sample_value(element));
            let rest = items.get(1..).unwrap_or_default();
            ends(element, &first)
                .into_iter()
                .map(|new| [&[new], rest].concat().into())
                .collect()
        }
        _ => Vec::new(),
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::super::harness::exhaustive_inputs;
    use super::super::inputs;
    use super::super::{Dialect, parse_feature, parse_feature_with_dialect};
    use super::*;

    fn with_tags(tags: &str) -> Result<FeatureSpec, String> {
        let source = format!(
            "@slug(01-timer) @int(shift) {tags}
Feature: Timer
  Rule: At least 90 minutes
    Scenario: One
      Given minutes is 60, shift is -3 and mode is fast
      Then left is 5 and minutes is 60
"
        );
        parse_feature(Some("01-timer"), &source)
    }

    #[test]
    fn a_range_gives_every_number_of_that_name_its_ends() {
        let feature =
            with_tags("@range(minutes, 0..525600) @range( shift ,-5 .. -1) @range(left, 5..5)")
                .expect("feature");
        let shown: Vec<_> = feature
            .ranges
            .iter()
            .map(|(field, found)| format!("{field} {} {}", found.range, found.place()))
            .collect();
        assert_eq!(
            shown,
            [
                "left 5..5 output",
                "minutes 0..525600 input and output",
                "shift -5..-1 input"
            ]
        );
        let markdown = "`@range(minutes, 1..9)`\n# Feature: Timer\n\n## Scenario: One\n\n- Given minutes is 6\n- Then ok is true\n";
        let feature = parse_feature_with_dialect(Some("01-timer"), markdown, Dialect::Markdown)
            .expect("Markdown feature");
        assert_eq!(feature.ranges["minutes"].range.to_string(), "1..9");
    }

    #[test]
    fn a_range_that_cannot_hold_is_refused() {
        for (tags, message) in [
            ("@range(minutes)", "expected @range(field, 0..100)"),
            ("@range(minutes, 5)", "\"5\" is not a range"),
            ("@range(minutes, ..5)", "\"..5\" is not a range"),
            ("@range(minutes, 0..)", "\"0..\" is not a range"),
            ("@range(minutes, 0..=99)", "is not a range"),
            ("@range(minutes, 0..1_000)", "is not a range"),
            ("@range(minutes, 0..1.5)", "is not a range"),
            ("@range(minutes, 00..99)", "is not a range"),
            ("@range(minutes, -0..99)", "is not a range"),
            (
                "@range(minutes, 99..0)",
                "holds no number, because 99 is above 0",
            ),
            (
                "@range(minutes, 0..9007199254740992)",
                "9007199254740992 in the range",
            ),
            ("@range(minutes[], 0..99)", "write `@range(minutes, ...)`"),
            ("@range(minutes, 0..99) @range(minutes, 0..98)", "minutes"),
            ("@range(minutes, 0..59)", "60"),
            ("@range(minutes, -1..99)", "minutes"),
            ("@range(shift, -2..5)", "-3"),
            ("@range(mode, 0..5)", "mode"),
            ("@range(other, 0..5)", "other"),
            ("@range(left, 6..9)", "left"),
            ("@enum(minutes: a) @range(minutes, 0..99)", "minutes"),
        ] {
            let err = with_tags(tags).expect_err(tags);
            assert!(err.contains(message), "{tags}: {err}");
        }
    }

    #[test]
    fn inputs_stay_in_the_range_and_hold_both_ends() {
        let source = r#"@slug(02-deep) @int(shift) @optional(level)
@range(minutes, 10..525600) @range(shift, -500..-20) @range(level, 3..80)
Feature: Deep
  Rule: From 0 to 1000000, or 90
    Scenario: One
      Given this value:
        """json
        {"minutes": 60, "shift": [-30], "owner": {"level": 4}, "free": 3}
        """
      Then ok is true
"#;
        let feature = parse_feature(Some("02-deep"), source).expect("feature");
        let found = inputs::guided_for_tests(&feature, &[0, 2, 100, 499, 1_000_000]);
        let mut seen = [BTreeSet::new(), BTreeSet::new(), BTreeSet::new()];
        for input in &found {
            inputs::check_for_tests(&feature, input).unwrap_or_else(|err| panic!("{input}: {err}"));
            seen[0].extend(input["minutes"].as_i64());
            let shifts = input["shift"].as_array().expect("list");
            seen[1].extend(shifts.iter().filter_map(Value::as_i64));
            seen[2].extend(input["owner"]["level"].as_i64());
        }
        for (seen, wanted) in seen.iter().zip([
            &[10, 11, 90, 100, 499, 525_599, 525_600][..],
            &[-500, -499, -100, -21, -20],
            &[3, 4, 79, 80],
        ]) {
            for number in wanted {
                assert!(seen.contains(number), "{number}: {seen:?}");
            }
        }
    }

    #[test]
    fn small_ranges_are_compared_in_full() {
        let source = "@int(shift) @optional(level) @range(shift, -2..2) @range(level, 1..3)
Feature: Dial
  Scenario: One
    Given shift is 1, level is 2 and on is true
    Then ok is true
";
        let feature = parse_feature(Some("01-dial"), source).expect("feature");
        // Five shifts, three levels or none, and two switches.
        assert_eq!(exhaustive_inputs(&feature).expect("all").len(), 5 * 4 * 2);
        let wide = source.replace("-2..2", "-200..200");
        let feature = parse_feature(Some("01-dial"), &wide).expect("feature");
        assert!(exhaustive_inputs(&feature).is_none());
    }
}
