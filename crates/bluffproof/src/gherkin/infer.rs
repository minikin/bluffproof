use std::collections::BTreeSet;

use serde_json::Value;

use super::machine;
use super::parse::field_name;
use super::ranges::NumberRange;
use super::types::{
    Bindings, Feature, Fields, InferredFields, KnownWireType, MAX_SAFE_INT, Scenario, WireType,
    error, invalid_key, key_valid,
};
use crate::verify::to_pascal_case;

/// The tags that some value has used.
#[derive(Default)]
pub(in crate::gherkin) struct SeenTags {
    pub(in crate::gherkin) enums: BTreeSet<String>,
    pub(in crate::gherkin) ints: BTreeSet<String>,
    pub(in crate::gherkin) optionals: BTreeSet<String>,
    pub(in crate::gherkin) ranges: BTreeSet<String>,
}

pub(in crate::gherkin) type Inferred = (Fields, Fields, Option<machine::Machine>);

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

pub(in crate::gherkin) fn infer_feature(feature: &Feature<'_>) -> Result<Inferred, String> {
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

pub(in crate::gherkin) fn infer_object(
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
    infer_untagged(value, path, key, name, feature, seen)
}

fn infer_untagged(
    value: &Value,
    path: &str,
    key: &str,
    name: &str,
    feature: &Feature<'_>,
    seen: &mut SeenTags,
) -> Result<WireType, String> {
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
pub(in crate::gherkin) fn is_safe_int(number: &serde_json::Number) -> bool {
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

pub(in crate::gherkin) fn merge(
    current: &mut WireType,
    next: WireType,
    context: &str,
) -> Result<(), String> {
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
        ) => merge_objects(current, next, context),
        (current, next) if *current == next => Ok(()),
        _ => Err(format!("{context}: inconsistent value types")),
    }
}

fn merge_objects(
    current: &mut InferredFields,
    next: InferredFields,
    context: &str,
) -> Result<(), String> {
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

pub(in crate::gherkin) fn known_fields(
    fields: InferredFields,
    prefix: &str,
) -> Result<Fields, String> {
    fields
        .into_iter()
        .map(|(key, ty)| {
            let known = check_known(ty, &format!("{prefix}{key}"))?;
            Ok((key, known))
        })
        .collect()
}

fn check_known(ty: WireType, context: &str) -> Result<KnownWireType, String> {
    if let Some(scalar) = check_known_scalar(&ty) {
        return Ok(scalar);
    }
    match ty {
        WireType::Unknown => Err(format!(
            "{context}: cannot infer the element type of an always-empty array"
        )),
        WireType::Array(element) => Ok(KnownWireType::Array(Box::new(check_known(
            *element, context,
        )?))),
        WireType::Option(inner) => check_known_option(*inner, context),
        WireType::Object { type_name, fields } => Ok(KnownWireType::Object {
            type_name,
            fields: known_fields(fields, &format!("{context}."))?,
        }),
        _ => unreachable!("scalar wire types handled above"),
    }
}

fn check_known_scalar(ty: &WireType) -> Option<KnownWireType> {
    match ty {
        WireType::Nat => Some(KnownWireType::Nat),
        WireType::Int => Some(KnownWireType::Int),
        WireType::Ranged { signed, range } => Some(KnownWireType::Ranged {
            signed: *signed,
            range: *range,
        }),
        WireType::Bool => Some(KnownWireType::Bool),
        WireType::String => Some(KnownWireType::String),
        WireType::Enum { name, variants } => Some(KnownWireType::Enum {
            name: name.clone(),
            variants: variants.clone(),
        }),
        WireType::Unknown | WireType::Array(_) | WireType::Option(_) | WireType::Object { .. } => {
            None
        }
    }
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

pub(in crate::gherkin) struct UniqueJson(pub(in crate::gherkin) Value);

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
