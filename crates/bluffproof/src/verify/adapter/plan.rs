//! The inputs an adapter gets, with the oracle's answer to each.

use std::collections::{BTreeMap, BTreeSet};
use std::hash::{BuildHasher as _, RandomState};

use serde_json::Value;

use super::super::parity::{ParityRequirements, TrustedOracle, canonical_json};
use crate::gherkin::sampler::sample_input;
use crate::gherkin::{FeatureSpec, harness};

/// The random inputs with a fixed seed, and as many with a seed that is new in each run.
const SAMPLES: u64 = 500;

pub(super) struct Case {
    /// Canonical JSON.
    pub(super) input: String,
    pub(super) expected: Expected,
}

#[derive(Clone)]
pub(super) struct Expected {
    pub(super) json: String,
    /// The oracle has no output for the input, so no answer agrees with it.
    pub(super) rejected: bool,
}

pub(super) struct Plan<'a> {
    pub(super) feature: &'a FeatureSpec,
    pub(super) cases: Vec<Case>,
    pub(super) seed: u32,
}

pub(super) type Plans<'a> = BTreeMap<&'a str, Plan<'a>>;

/// The seed that `BLUFFPROOF_PARITY_SEED` asks for, or the one of the last run if that failed, or
/// else a new one.
fn choose_seed(asked: Option<&str>, failed: Option<u32>) -> Result<u32, String> {
    match asked {
        Some(seed) => seed
            .trim()
            .parse()
            .map_err(|_| "BLUFFPROOF_PARITY_SEED must be a whole number below 2^32".into()),
        None => Ok(failed
            .unwrap_or_else(|| u32::try_from(RandomState::new().hash_one(0) >> 32).unwrap_or(0))),
    }
}

/// The inputs of `feature` in the order they are compared.
fn inputs(feature: &FeatureSpec, requirements: &ParityRequirements<'_>, seed: u32) -> Vec<String> {
    let scenarios = feature.scenarios.iter();
    let mut inputs: Vec<String> = scenarios
        .map(|scenario| canonical_json(&Value::Object(scenario.input.clone())))
        .collect();
    inputs.extend_from_slice(requirements.inputs.required(&feature.slug));
    if let Some(cells) = harness::exhaustive_inputs(feature) {
        inputs.extend(cells.iter().map(canonical_json));
        return inputs;
    }
    let favourites = requirements.inputs.favourites(feature);
    for start in [0, u64::from(seed)] {
        inputs.extend((0..SAMPLES).map(|offset| {
            canonical_json(&sample_input(feature, &favourites, start << 32 | offset))
        }));
    }
    inputs
}

/// Asks the oracle about every input of `targets` at once.
pub(super) fn plan_all<'a>(
    targets: impl Iterator<Item = &'a FeatureSpec>,
    requirements: &ParityRequirements<'a>,
    oracle: &TrustedOracle,
    seed: Option<&str>,
) -> Result<Plans<'a>, String> {
    let mut planned = Vec::new();
    let mut questions = BTreeSet::new();
    for feature in targets {
        let seed = choose_seed(seed, requirements.inputs.failed_seed(&feature.slug))?;
        let inputs = inputs(feature, requirements, seed);
        let invalid = harness::invalid_inputs(feature);
        let route = &feature.slug;
        questions
            .extend((inputs.iter().chain(&invalid)).map(|input| (route.clone(), input.clone())));
        planned.push((feature, seed, inputs, invalid));
    }
    let answers = oracle.answers(questions)?;
    let answer = |feature: &FeatureSpec, input: &str| {
        let reply = &answers[&(feature.slug.clone(), input.to_owned())];
        Expected {
            json: reply.json.clone(),
            rejected: reply.rejected,
        }
    };
    let mut plans = Plans::new();
    for (feature, seed, inputs, invalid) in planned {
        if let Some(input) = (invalid.iter()).find(|input| !answer(feature, input).rejected) {
            return Err(format!(
                "the oracle of spec {:?} accepts the invalid input {input}. Run `bluffproof compile` to restore the generated parts of its Lean module.",
                feature.slug
            ));
        }
        let cases = inputs.into_iter().map(|input| Case {
            expected: answer(feature, &input),
            input,
        });
        let plan = Plan {
            feature,
            cases: cases.collect(),
            seed,
        };
        plans.insert(&feature.slug, plan);
    }
    Ok(plans)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_seed_from_the_environment_is_used_or_refused() {
        assert_eq!(choose_seed(Some("4294967295"), Some(3)), Ok(u32::MAX));
        for wrong in ["4294967296", "-1", "x", ""] {
            assert!(choose_seed(Some(wrong), None).is_err(), "{wrong}");
        }
        assert_eq!(choose_seed(None, Some(3)), Ok(3));
        let fresh: BTreeSet<_> = (0..20)
            .filter_map(|_| choose_seed(None, None).ok())
            .collect();
        assert!(fresh.len() > 1);
    }
}
