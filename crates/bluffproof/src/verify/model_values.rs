//! What the model returns for the scenarios of a feature whose examples do not build, so that an
//! error can tell a wrong result from one that Lean cannot compute in a proof.

use std::collections::BTreeSet;
use std::ffi::OsStr;
use std::fs;
use std::path::Path;

use serde_json::{Value, json};

use super::{LeanCheck, LeanTools};
use crate::diagnostics::{ModelValue, lean_errors};
use crate::gherkin::FeatureSpec;

/// More failing features than this say nothing new.
const MAX_FEATURES: usize = 4;

/// Starts each line with a result, because Lean prints its warnings to the same output.
const RESULT: &str = "result: ";

/// The results of the features with an error in their examples, and in none of the lines above
/// them. Only explains a failure, so what cannot be read is left out.
pub(super) fn read(
    check: &LeanCheck<'_>,
    log: &str,
    path_env: &OsStr,
    elan_home: Option<&Path>,
) -> Vec<ModelValue> {
    let errors = lean_errors(log);
    let failing = |feature: &&FeatureSpec| {
        let file = format!("Specs/{}.lean", feature.module);
        let lines: BTreeSet<_> = (errors.iter())
            .filter(|(path, _)| *path == file)
            .map(|(_, line)| *line)
            .collect();
        let Some(blocks) = check.blocks.get(&format!("Specs.{}", feature.module)) else {
            return false;
        };
        let (first, last) = blocks.examples();
        lines
            .first()
            .is_some_and(|line| (first..=last).contains(line))
    };
    let features: Vec<_> = (check.features.iter())
        .filter(failing)
        .take(MAX_FEATURES)
        .collect();
    if features.is_empty() {
        return Vec::new();
    }
    let Ok(tools) = LeanTools::resolve(check.repo_root, check.packages, path_env, elan_home) else {
        return Vec::new();
    };
    features
        .into_iter()
        .filter_map(|feature| evaluate(check, &tools, feature))
        .flatten()
        .collect()
}

fn evaluate(
    check: &LeanCheck<'_>,
    tools: &LeanTools,
    feature: &FeatureSpec,
) -> Option<Vec<ModelValue>> {
    let path = check
        .repo_root
        .join(format!("formal/Specs/{}.lean", feature.module));
    let source = fs::read_to_string(path).ok()?;
    let blocks = check.blocks.get(&format!("Specs.{}", feature.module))?;
    let above: Vec<_> = source.lines().take(blocks.examples().0 - 1).collect();
    let inputs = feature
        .scenarios
        .iter()
        .map(|scenario| json!(json!(scenario.input).to_string()).to_string());
    let program = format!(
        "{}\ndef _root_.main : IO Unit := do\n  for text in [{}] do\n    match Lean.Json.parse text >>= evalWireJson with\n    | .ok value => IO.println (\"{RESULT}\" ++ value.compress)\n    | .error _ => IO.println \"{RESULT}\"\n",
        above.join("\n"),
        inputs.collect::<Vec<_>>().join(", ")
    );
    let output = tools.run_model(&program).ok()?;
    let values: Vec<_> = (output.lines())
        .filter_map(|line| line.strip_prefix(RESULT))
        .collect();
    (values.len() == feature.scenarios.len()).then(|| {
        let known = |(scenario, text): (usize, &&str)| {
            Some(ModelValue {
                module: feature.module.clone(),
                scenario,
                value: serde_json::from_str::<Value>(text).ok()?,
            })
        };
        values.iter().enumerate().filter_map(known).collect()
    })
}
