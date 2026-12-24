//! The inputs `bluffproof prove` tries to find one on which a rule is false.

use std::collections::BTreeSet;
use std::path::Path;

use serde_json::Value;

use super::super::machine::sequences;
use super::{Constants, FeatureSpec, exhaustive_inputs, guided_for, numbers_in, read_corpus};
use crate::verify::canonical_json;

/// How many inputs are mixed at random from the others.
const MIXED: usize = 2_000;
/// The most inputs, and the longest one, in bytes of JSON. A long one takes time and explains
/// nothing.
const MAX_INPUTS: usize = 8_000;
const MAX_INPUT: usize = 1_000;

/// What the search may use as values of the variables of a statement.
#[derive(Debug, Default)]
pub(crate) struct Samples {
    /// Saved failing inputs, guided inputs and random ones. The scenarios are not among them.
    pub(crate) inputs: Vec<Value>,
    pub(crate) nats: BTreeSet<u64>,
    pub(crate) strings: BTreeSet<String>,
}

/// The samples for a spec. `code` is its Lean text without comments, and `feature` is what it was
/// compiled from, if it was.
pub(crate) fn samples(
    root: &Path,
    feature: Option<&FeatureSpec>,
    code: &str,
) -> Result<Samples, String> {
    let mut constants = Constants {
        nats: numbers_in(code).into_iter().collect(),
        strings: literals(code),
    };
    let mut inputs = Vec::new();
    if let Some(feature) = feature {
        inputs = read_corpus(root, feature)?;
        if let Some(machine) = &feature.machine {
            inputs.extend(sequences::repeated_at_ends(feature, machine));
        }
        let mut every = Constants::of_feature(feature);
        every.merge(&constants);
        inputs.extend(exhaustive_inputs(feature).unwrap_or_else(|| {
            let mut found = guided_for(feature, &constants, &every);
            found.retain(|input| input.to_string().len() <= MAX_INPUT);
            found.truncate(MAX_INPUTS - MIXED);
            let bases = feature.scenarios.iter().map(|scenario| &scenario.input);
            let mut all: Vec<Value> = bases.cloned().map(Value::Object).collect();
            all.extend(found.iter().cloned());
            found.extend(mixed(&all));
            found
        }));
        constants = every;
    }
    let mut nats: BTreeSet<u64> = (0..=10).collect();
    nats.extend(constants.boundaries());
    let mut strings = constants.strings;
    strings.extend(["", "a"].map(str::to_owned));
    Ok(Samples {
        inputs,
        nats,
        strings,
    })
}

/// The string literals in Lean code that hold no escape.
fn literals(code: &str) -> BTreeSet<String> {
    code.lines()
        .flat_map(|line| line.split('"').skip(1).step_by(2))
        .filter(|text| !text.contains('\\') && text.len() <= 100)
        .map(str::to_owned)
        .collect()
}

/// Numbers in a fixed order without a pattern, so that each run tries the same inputs.
struct Random(u64);

impl Random {
    fn below(&mut self, end: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 % end.max(1) as u64).unwrap_or(0)
    }
}

/// New inputs, each field from another of `inputs` and some numbers moved.
fn mixed(inputs: &[Value]) -> Vec<Value> {
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    let mut seen: BTreeSet<String> = inputs.iter().map(canonical_json).collect();
    let mut found = Vec::new();
    for _ in 0..MIXED {
        let Some(Value::Object(mut fields)) = inputs.get(random.below(inputs.len())).cloned()
        else {
            break;
        };
        for (name, value) in &mut fields {
            let other = &inputs[random.below(inputs.len())];
            if let Some(taken) = other.get(name) {
                *value = taken.clone();
            }
            if random.below(3) == 0 {
                move_numbers(value, &mut random);
            }
        }
        let input = Value::Object(fields);
        if seen.insert(canonical_json(&input)) {
            found.push(input);
        }
    }
    found
}

/// Changes numbers by a little, to a part of their size or to a multiple of it, because a rule can
/// fail far above every number that the feature names. They stay what the field accepts: no
/// sign appears where none was, and none gets larger than the largest number a feature may use.
fn move_numbers(value: &mut Value, random: &mut Random) {
    match value {
        Value::Number(number) => {
            let Some(old) = number.as_u64().filter(|&old| old < super::MAX_SAFE_NAT) else {
                return;
            };
            *value = Value::from(match random.below(5) {
                0 => old + 1,
                1 => old.saturating_sub(1),
                2 => old / 2,
                3 => (old.saturating_mul(2 + random.below(99) as u64)).min(super::MAX_SAFE_NAT),
                _ => random.below(usize::try_from(old).unwrap_or(usize::MAX)) as u64,
            });
        }
        Value::Array(items) => (items.iter_mut()).for_each(|item| move_numbers(item, random)),
        Value::Object(fields) => (fields.values_mut()).for_each(|item| move_numbers(item, random)),
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    #[test]
    fn mixed_inputs_are_new_the_same_each_time_and_of_the_same_shape() {
        let inputs = [
            json!({"a": 5, "on": true, "list": [1, 2]}),
            json!({"a": 9_007_199_254_740_991_u64, "on": false, "list": []}),
        ];
        let found = mixed(&inputs);
        assert!(found.len() > 20, "{}", found.len());
        assert_eq!(found, mixed(&inputs));
        for input in &found {
            assert!(!inputs.contains(input));
            assert!(
                input["a"]
                    .as_u64()
                    .is_some_and(|a| a <= super::super::MAX_SAFE_NAT)
            );
            assert!(
                input["on"].is_boolean() && input["list"].is_array(),
                "{input}"
            );
        }
        assert_eq!(mixed(&[]), Vec::<Value>::new());
    }

    #[test]
    fn a_hand_written_spec_gives_its_numbers_and_strings() {
        let code = "def f (n : Nat) := if n > 99 then \"big\" else \"a\\n\"";
        let found = samples(Path::new("."), None, code).expect("samples");
        assert_eq!(found.inputs, Vec::<Value>::new());
        for nat in [0, 10, 98, 99, 100] {
            assert!(found.nats.contains(&nat), "{nat}");
        }
        assert_eq!(found.strings, ["", "a", "big"].map(str::to_owned).into());
    }
}
