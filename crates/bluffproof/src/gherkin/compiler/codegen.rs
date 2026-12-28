use std::fmt::Write as _;

use serde_json::Value;

use super::super::{FeatureSpec, Fields, KnownWireType};
use super::markers::{EXAMPLES_BEGIN, EXAMPLES_END, TYPES_BEGIN, TYPES_END, WIRE_BEGIN, WIRE_END};
use crate::lean_audit::lean_field_name;

pub(in crate::gherkin) fn lean_string(value: &str) -> String {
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

/// The type of a field in the summary `compile` prints.
pub(in crate::gherkin) fn describe_type(ty: &KnownWireType) -> String {
    match ty {
        KnownWireType::Ranged { range, .. } => {
            format!("{} from {} to {}", type_name(ty), range.min, range.max)
        }
        KnownWireType::Enum { variants, .. } => variants.join("|"),
        KnownWireType::Object { fields, .. } => format!("{{{}}}", describe_fields(fields)),
        KnownWireType::Array(element) => match &**element {
            KnownWireType::Enum { .. } | KnownWireType::Ranged { .. } => {
                format!("List ({})", describe_type(element))
            }
            _ => format!("List {}", describe_type(element)),
        },
        KnownWireType::Option(inner) => match &**inner {
            KnownWireType::Enum { .. } | KnownWireType::Ranged { .. } => {
                format!("({}) or null", describe_type(inner))
            }
            _ => format!("{} or null", describe_type(inner)),
        },
        _ => type_name(ty),
    }
}

pub(in crate::gherkin) fn describe_fields(fields: &Fields) -> String {
    let fields: Vec<_> = fields
        .iter()
        .map(|(name, ty)| format!("{name}: {}", describe_type(ty)))
        .collect();
    fields.join(", ")
}

pub(in crate::gherkin) fn type_name(ty: &KnownWireType) -> String {
    match ty {
        KnownWireType::Nat | KnownWireType::Ranged { signed: false, .. } => "Nat".into(),
        KnownWireType::Int | KnownWireType::Ranged { signed: true, .. } => "Int".into(),
        KnownWireType::Bool => "Bool".into(),
        KnownWireType::String => "String".into(),
        KnownWireType::Enum { name, .. }
        | KnownWireType::Object {
            type_name: name, ..
        } => name.clone(),
        KnownWireType::Array(element) => format!("(List {})", type_name(element)),
        KnownWireType::Option(inner) => format!("(Option {})", type_name(inner)),
    }
}

pub(in crate::gherkin) fn render_declarations(out: &mut String, ty: &KnownWireType) {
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
            render_structure(out, name, fields);
            return;
        }
        KnownWireType::Array(element) | KnownWireType::Option(element) => {
            render_declarations(out, element);
            return;
        }
        _ => return,
    }
    out.push_str(DERIVING);
}

const DERIVING: &str = "  deriving Repr, DecidableEq, FromJson, ToJson\n\n";

pub(in crate::gherkin) fn render_structure(out: &mut String, name: &str, fields: &Fields) {
    let _ = writeln!(out, "structure {name} where");
    for (field, ty) in fields {
        let field = lean_field_name(field);
        let _ = writeln!(out, "  {field} : {}", type_name(ty));
    }
    out.push_str(DERIVING);
}

pub(in crate::gherkin) fn render_types(feature: &FeatureSpec) -> String {
    if let Some(machine) = &feature.machine {
        return format!(
            "{TYPES_BEGIN}\n{}{TYPES_END}\n",
            super::super::machine::lean::types(machine)
        );
    }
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

pub(super) fn render_wire(feature: &FeatureSpec) -> String {
    if let Some(machine) = &feature.machine {
        return format!(
            "{WIRE_BEGIN}\n{}\n{WIRE_END}\n",
            super::super::machine::lean::wire(feature, machine)
        );
    }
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

pub(in crate::gherkin) fn validate_object(
    out: &mut String,
    fields: &Fields,
    expr: &str,
    context: &str,
    spaces: usize,
) {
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
        KnownWireType::Int => {
            let _ = writeln!(
                out,
                "{:spaces$}OracleWire.checkSafeNat \"{context}\" (← Lean.fromJson? (α := Int) {expr}).natAbs",
                ""
            );
        }
        KnownWireType::Ranged { range, .. } => {
            let _ = writeln!(
                out,
                "{:spaces$}let number ← Lean.fromJson? (α := {}) {expr}\n{:spaces$}unless {} ≤ number ∧ number ≤ {} do\n{:spaces$}  throw s!\"field '{context}' is {{number}}, outside its range {range}\"",
                "",
                type_name(ty),
                "",
                range.min,
                range.max,
                ""
            );
        }
        KnownWireType::Option(inner) => {
            let _ = writeln!(out, "{:spaces$}unless {expr}.isNull do", "");
            validate_node(out, inner, expr, context, spaces + 2);
        }
        KnownWireType::Enum { .. } | KnownWireType::String => {
            let _ = writeln!(out, "{:spaces$}let _ ← {expr}.getStr?", "");
        }
        KnownWireType::Bool => {
            let _ = writeln!(out, "{:spaces$}let _ ← {expr}.getBool?", "");
        }
    }
}

/// Words that end the statement of an `example`, unless brackets stand around them. They are not in
/// Lean's token table.
pub(crate) const CONTRACT_WORDS: [&str; 4] = ["given", "requires", "ensures", "throws"];

/// Where a value is written.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::gherkin) enum Place {
    /// Inside brackets.
    Inner,
    /// In the statement of an `example`, without brackets around it.
    Statement,
}

pub(in crate::gherkin) fn render_object(
    fields: &Fields,
    value: &super::super::Bindings,
    name: &str,
    place: Place,
) -> Result<String, String> {
    if fields.is_empty() {
        return Ok(format!("{name}.mk"));
    }
    let assignments = fields
        .iter()
        .map(|(key, ty)| {
            let value = value
                .get(key)
                .ok_or_else(|| format!("missing field {key:?} in {name}"))?;
            let field = if place == Place::Statement && CONTRACT_WORDS.contains(&key.as_str()) {
                format!("«{key}»")
            } else {
                lean_field_name(key)
            };
            Ok(format!("{field} := {}", render_value(ty, value, place)?))
        })
        .collect::<Result<Vec<_>, String>>()?
        .join(", ");
    Ok(format!("{{ {assignments} : {name} }}"))
}

fn render_option_value(inner: &KnownWireType, value: &Value) -> Result<String, String> {
    let rendered = render_value(inner, value, Place::Inner)?;
    if rendered.starts_with('-') {
        Ok(format!("(some ({rendered}))"))
    } else {
        Ok(format!("(some {rendered})"))
    }
}

fn render_array_value(
    element: &KnownWireType,
    values: &[Value],
    place: Place,
) -> Result<String, String> {
    let rendered = values
        .iter()
        .map(|value| render_value(element, value, place))
        .collect::<Result<Vec<_>, _>>()?
        .join(", ");
    Ok(format!("[{rendered}]"))
}

fn render_value(ty: &KnownWireType, value: &Value, place: Place) -> Result<String, String> {
    match (ty, value) {
        (
            KnownWireType::Nat
            | KnownWireType::Int
            | KnownWireType::Ranged { .. }
            | KnownWireType::Bool,
            _,
        ) => Ok(value.to_string()),
        (KnownWireType::Option(_), Value::Null) => Ok("none".into()),
        (KnownWireType::Option(inner), _) => render_option_value(inner, value),
        (KnownWireType::String, Value::String(s)) => Ok(lean_string(s)),
        (KnownWireType::Enum { name, .. }, Value::String(s)) => Ok(format!("{name}.«{s}»")),
        (KnownWireType::Object { type_name, fields }, Value::Object(object)) => {
            render_object(fields, object, type_name, place)
        }
        (KnownWireType::Array(element), Value::Array(values)) => {
            render_array_value(element, values, place)
        }
        _ => Err(format!("cannot render {value} as {}", type_name(ty))),
    }
}

pub(in crate::gherkin) fn render_stub(feature: &FeatureSpec) -> Result<String, String> {
    if let Some(machine) = &feature.machine {
        return Ok(super::super::machine::lean::stub(machine));
    }
    let mut out = String::from("\n  def evaluate (input : SpecInput) : SpecOutput :=\n");
    let (fallback, cases) = feature
        .scenarios
        .split_last()
        .ok_or("feature has no scenarios")?;
    for scenario in cases {
        let input = render_object(&feature.input, &scenario.input, "SpecInput", Place::Inner)?;
        let output = render_object(
            &feature.output,
            &scenario.output,
            "SpecOutput",
            Place::Statement,
        )?;
        let _ = writeln!(out, "    if input = ({input}) then {output} else");
    }
    let output = render_object(
        &feature.output,
        &fallback.output,
        "SpecOutput",
        Place::Statement,
    )?;
    if cases.is_empty() {
        out = out.replace("(input :", "(_input :");
    }
    let _ = writeln!(out, "    {output}\n\n");
    Ok(out)
}

const EXAMPLE_PROOF: &str = "first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)";

pub(in crate::gherkin) fn render_examples(feature: &FeatureSpec) -> Result<String, String> {
    let mut out = format!("{EXAMPLES_BEGIN}\n");
    let proof = feature.machine.as_ref().map_or_else(
        || EXAMPLE_PROOF.to_owned(),
        super::super::machine::lean::example_proof,
    );
    for scenario in &feature.scenarios {
        let (input, output) = match &feature.machine {
            Some(machine) => super::super::machine::lean::example(machine, scenario)?,
            None => (
                render_object(&feature.input, &scenario.input, "SpecInput", Place::Inner)?,
                render_object(
                    &feature.output,
                    &scenario.output,
                    "SpecOutput",
                    Place::Statement,
                )?,
            ),
        };
        let _ = write!(
            out,
            "-- Scenario: {}\nexample : evaluate ({input}) = {output} := by\n  {proof}\n\n",
            scenario.title
        );
    }
    let _ = writeln!(out, "{EXAMPLES_END}");
    Ok(out)
}
