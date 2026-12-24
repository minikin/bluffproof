//! Checks a report against the published JSON Schema.

use std::fs;

use serde_json::Value;

use crate::lean_support::workspace_root;

fn schema() -> Value {
    let path = workspace_root().join("docs/reference/report.schema.json");
    serde_json::from_str(&fs::read_to_string(path).expect("schema")).expect("schema is JSON")
}

pub(crate) fn assert_matches_schema(report: &Value) {
    let schema = schema();
    // `verify` leaves `command` out. Checking one branch keeps the error readable.
    let kind = report["command"].as_str().unwrap_or("verify");
    let branch = &schema["$defs"][kind];
    if let Err(err) = check_schema(&schema, branch, report) {
        panic!("{err}\n{report:#}");
    }
    check_schema(&schema, &schema, report).expect("the whole schema");
}

/// Validates the part of JSON Schema that the report schema uses, and refuses any other keyword.
fn check_schema(root: &Value, schema: &Value, value: &Value) -> Result<(), String> {
    for (keyword, wanted) in schema.as_object().expect("schema object") {
        match keyword.as_str() {
            "$schema" | "$defs" | "title" | "description" | "additionalProperties" => {}
            "$ref" => {
                let pointer = wanted.as_str().expect("reference").trim_start_matches('#');
                check_schema(root, root.pointer(pointer).expect("definition"), value)?;
            }
            "type" => {
                let matches = match wanted.as_str().expect("type") {
                    "object" => value.is_object(),
                    "array" => value.is_array(),
                    "string" => value.is_string(),
                    "integer" => value.is_u64() || value.is_i64(),
                    "boolean" => value.is_boolean(),
                    "null" => value.is_null(),
                    other => panic!("unsupported type {other}"),
                };
                if !matches {
                    return Err(format!("{value} is not of type {wanted}"));
                }
            }
            "enum" => {
                if !wanted.as_array().expect("enum").contains(value) {
                    return Err(format!("{value} is not one of {wanted}"));
                }
            }
            "anyOf" => {
                let branches = wanted.as_array().expect("anyOf");
                if !branches
                    .iter()
                    .any(|branch| check_schema(root, branch, value).is_ok())
                {
                    return Err(format!("{value} matches no branch"));
                }
            }
            "items" => {
                for item in value.as_array().into_iter().flatten() {
                    check_schema(root, wanted, item)?;
                }
            }
            "required" => {
                for name in wanted.as_array().expect("required") {
                    if value.get(name.as_str().expect("name")).is_none() {
                        return Err(format!("{name} is missing"));
                    }
                }
            }
            "properties" => {
                for (name, field) in value.as_object().into_iter().flatten() {
                    match wanted.get(name) {
                        Some(schema) => check_schema(root, schema, field)
                            .map_err(|err| format!("{name}: {err}"))?,
                        None if schema["additionalProperties"] == false => {
                            return Err(format!("{name} is not in the schema"));
                        }
                        None => {}
                    }
                }
            }
            other => panic!("unsupported keyword {other}"),
        }
    }
    Ok(())
}
