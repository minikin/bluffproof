//! Draws random inputs of a feature and simplifies the ones that fail, for adapters that answer
//! over a socket. The generated Rust, TypeScript and Python tests carry the same logic themselves.

use std::iter;
use std::ops::Range;

use serde_json::{Map, Value, json};

use super::harness::sample_value;
use super::machine::sequences;
use super::{FeatureSpec, Fields, KnownWireType};

const MAX_SAFE_NAT: u64 = 9_007_199_254_740_991;
const MAX_ITEMS: u64 = 16;
const MAX_REPEATS: usize = 64;

/// Values to favour, because a rule or a scenario names them.
#[derive(Debug, Default)]
pub(crate) struct Favourites {
    pub(super) nats: Vec<u64>,
    pub(super) strings: Vec<String>,
}

/// Draws one input. `nats` and `strings` hold the values already placed in it, so fields can
/// equal each other, differ by one, or add up to one another.
pub(super) struct Sampler<'a> {
    state: u64,
    favourites: &'a Favourites,
    nats: Vec<u64>,
    strings: Vec<String>,
}

/// The input of `feature` that `seed` stands for.
pub(crate) fn sample_input(feature: &FeatureSpec, favourites: &Favourites, seed: u64) -> Value {
    if let Some(machine) = &feature.machine {
        return sequences::sample(feature, machine, favourites, seed);
    }
    Sampler::new(favourites, seed).object(&feature.input)
}

/// The inputs one step simpler than `input`, the largest steps first. They are made one at a
/// time, because a long array has too many of them to hold at once.
pub(crate) fn simpler_inputs<'a>(
    feature: &'a FeatureSpec,
    input: &'a Value,
) -> Box<dyn Iterator<Item = Value> + 'a> {
    if let Some(machine) = &feature.machine {
        return sequences::simpler(machine, input);
    }
    match input {
        Value::Object(object) => simpler_objects(&feature.input, object),
        _ => Box::new(iter::empty()),
    }
}

impl<'a> Sampler<'a> {
    pub(super) fn new(favourites: &'a Favourites, seed: u64) -> Self {
        Self {
            state: seed,
            favourites,
            nats: Vec::new(),
            strings: Vec::new(),
        }
    }
}

impl Sampler<'_> {
    /// Lets the values drawn next relate to `value`.
    pub(super) fn place(&mut self, value: &Value) {
        self.nats.extend(value.as_u64());
        self.strings.extend(value.as_str().map(str::to_owned));
    }

    /// The splitmix64 generator.
    pub(super) fn below(&mut self, limit: u64) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut value = self.state;
        value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (value ^ (value >> 31)) % limit.max(1)
    }

    pub(super) fn index(&mut self, length: usize) -> usize {
        usize::try_from(self.below(length as u64)).unwrap_or(0)
    }

    fn known_nat(&mut self) -> u64 {
        let placed = self.index(self.nats.len());
        let favourite = self.index(self.favourites.nats.len());
        let favourite = self.favourites.nats.get(favourite).copied().unwrap_or(0);
        if self.below(2) == 0 {
            favourite
        } else {
            self.nats.get(placed).copied().unwrap_or(favourite)
        }
    }

    /// `base`, or a number next to it.
    pub(super) fn near(&mut self, base: u64) -> u64 {
        (base + self.below(3)).saturating_sub(1).min(MAX_SAFE_NAT)
    }

    fn nat(&mut self) -> u64 {
        match self.below(8) {
            0 => self.below(2) * MAX_SAFE_NAT,
            1 => self.below(16),
            2 | 3 => {
                let known = self.known_nat();
                self.near(known)
            }
            4 => {
                let (left, right) = (self.known_nat(), self.known_nat());
                let sum = self.below(2) == 0;
                self.near(if sum {
                    left + right
                } else {
                    left.abs_diff(right)
                })
            }
            _ => {
                let bits = self.below(54);
                self.below(1 << bits)
            }
        }
    }

    fn string(&mut self) -> String {
        let number = self.below(1 << 53).to_string();
        match self.below(8) {
            0 => String::new(),
            1 => String::from("a\"b\\é\n😀"),
            2 | 3 => {
                let index = self.index(self.favourites.strings.len());
                self.favourites
                    .strings
                    .get(index)
                    .cloned()
                    .unwrap_or(number)
            }
            4 => {
                let index = self.index(self.strings.len());
                self.strings.get(index).cloned().unwrap_or(number)
            }
            5 => {
                let unit = ["a", "é", "😀", "e\u{301}"][self.index(4)];
                unit.repeat(self.index(MAX_REPEATS))
            }
            _ => number,
        }
    }

    fn placed_nat(&mut self) -> u64 {
        let value = self.nat();
        self.nats.push(value);
        value
    }

    fn object(&mut self, fields: &Fields) -> Value {
        let fields = fields.iter();
        Value::Object(
            fields
                .map(|(key, ty)| (key.clone(), self.value(ty)))
                .collect(),
        )
    }

    pub(super) fn value(&mut self, ty: &KnownWireType) -> Value {
        match ty {
            KnownWireType::Nat => json!(self.placed_nat()),
            KnownWireType::Int => {
                let size = i64::try_from(self.placed_nat()).unwrap_or(0);
                json!(if self.below(2) == 0 { size } else { -size })
            }
            KnownWireType::Bool => json!(self.below(2) == 0),
            KnownWireType::String => {
                let value = self.string();
                self.strings.push(value.clone());
                Value::String(value)
            }
            KnownWireType::Enum { variants, .. } => json!(variants[self.index(variants.len())]),
            KnownWireType::Object { fields, .. } => self.object(fields),
            KnownWireType::Array(item) => Value::Array(
                (0..self.below(MAX_ITEMS))
                    .map(|_| self.value(item))
                    .collect(),
            ),
            KnownWireType::Option(inner) => {
                if self.below(4) == 0 {
                    Value::Null
                } else {
                    self.value(inner)
                }
            }
        }
    }
}

/// The runs of neighbours in `length` items, longest runs first.
fn windows(length: usize) -> impl Iterator<Item = Range<usize>> {
    halves(length).flat_map(move |size| {
        (0..=length - size)
            .step_by(size)
            .map(move |at| at..at + size)
    })
}

/// `start`, its half, a quarter of it and so on, down to 1.
pub(super) fn halves<T: Copy + PartialOrd + From<u8> + std::ops::Div<Output = T>>(
    start: T,
) -> impl Iterator<Item = T> {
    iter::successors(Some(start), |size| Some(*size / T::from(2)))
        .take_while(|size| *size > T::from(0))
}

/// `items` without one run of neighbours. A run equal to the one before it is left out, because
/// the same items remain.
pub(super) fn shorter<T: Clone + PartialEq>(items: Vec<T>) -> impl Iterator<Item = Vec<T>> {
    windows(items.len()).filter_map(move |run| {
        let before = run.start.checked_sub(run.len());
        let repeated = before.is_some_and(|start| items[start..run.start] == items[run.clone()]);
        (!repeated).then(|| [&items[..run.start], &items[run.end..]].concat())
    })
}

/// `items` with each item in one run of neighbours replaced by `plain`.
fn plainer<T: Clone + PartialEq>(items: Vec<T>, plain: T) -> impl Iterator<Item = Vec<T>> {
    windows(items.len()).filter_map(move |run| {
        let changes = items[run.clone()].iter().any(|item| *item != plain);
        changes.then(|| {
            let mut copy = items.clone();
            copy[run].fill(plain.clone());
            copy
        })
    })
}

pub(super) type Simpler<'a> = Box<dyn Iterator<Item = Value> + 'a>;

pub(super) fn simpler_objects<'a>(
    fields: &'a Fields,
    object: &'a Map<String, Value>,
) -> Simpler<'a> {
    Box::new(fields.iter().flat_map(move |(key, ty)| {
        let old = object.get(key).into_iter();
        old.flat_map(move |old| simpler_values(ty, old))
            .map(move |new| {
                let mut copy = object.clone();
                copy.insert(key.clone(), new);
                Value::Object(copy)
            })
    }))
}

fn simpler_integers(value: i64) -> impl Iterator<Item = Value> {
    halves(value.unsigned_abs())
        .filter_map(|step| i64::try_from(step).ok())
        .map(move |step| json!(value - value.signum() * step))
        .chain((value < 0).then(|| json!(-value)))
}

fn simpler_strings(value: &str) -> impl Iterator<Item = Value> {
    let chars: Vec<char> = value.chars().collect();
    shorter(chars.clone())
        .chain(plainer(chars, 'a'))
        .map(|chars| Value::String(chars.into_iter().collect()))
}

fn simpler_arrays<'a>(item: &'a KnownWireType, items: &'a [Value]) -> Simpler<'a> {
    let changed = items.iter().enumerate().flat_map(move |(index, old)| {
        simpler_values(item, old).map(move |new| {
            let mut copy = items.to_vec();
            copy[index] = new;
            Value::Array(copy)
        })
    });
    let whole = shorter(items.to_vec()).chain(plainer(items.to_vec(), sample_value(item)));
    Box::new(whole.map(Value::Array).chain(changed))
}

fn simpler_values<'a>(ty: &'a KnownWireType, value: &'a Value) -> Simpler<'a> {
    match (ty, value) {
        (KnownWireType::Nat | KnownWireType::Int, Value::Number(number)) => {
            Box::new(number.as_i64().into_iter().flat_map(simpler_integers))
        }
        (KnownWireType::Option(inner), value) if !value.is_null() => {
            Box::new(iter::once(Value::Null).chain(simpler_values(inner, value)))
        }
        (KnownWireType::Bool, Value::Bool(true)) => Box::new(iter::once(json!(false))),
        (KnownWireType::String, Value::String(value)) => Box::new(simpler_strings(value)),
        (KnownWireType::Enum { variants, .. }, value) => {
            let before = variants.iter().take_while(move |variant| value != *variant);
            Box::new(before.map(|variant| json!(variant)))
        }
        (KnownWireType::Array(item), Value::Array(items)) => simpler_arrays(item, items),
        (KnownWireType::Object { fields, .. }, Value::Object(object)) => {
            simpler_objects(fields, object)
        }
        _ => Box::new(iter::empty()),
    }
}

#[cfg(test)]
mod tests {
    use super::super::inputs::ParityInputs;
    use super::super::parse_feature;
    use super::*;

    const EVERY_TYPE: &str = "@slug(01-all) @int(debt) @optional(note, owner) @enum(tier: basic, gold)
Feature: All
  Rule: Totals reach 5000
    Scenario: One
      Given order
        \"\"\"
        {\"total\": 5000, \"debt\": -3, \"note\": \"hi\", \"tier\": \"gold\", \"paid\": true, \"owner\": {\"age\": 4}, \"lines\": [{\"sku\": \"a\", \"qty\": 2}]}
        \"\"\"
      Then ok is true
";

    fn feature(source: &str) -> FeatureSpec {
        parse_feature(None, source).expect("feature")
    }

    /// Simplifies `input` as long as `fails` holds, as the runner does.
    fn shrink(feature: &FeatureSpec, input: Value, fails: impl Fn(&Value) -> bool) -> Value {
        let mut best = input;
        loop {
            let next = simpler_inputs(feature, &best).find(&fails);
            match next {
                Some(next) => best = next,
                None => return best,
            }
        }
    }

    #[test]
    fn every_sample_and_every_simpler_input_fits_the_feature() {
        let feature = feature(EVERY_TYPE);
        let favourites = ParityInputs::default().favourites(&feature);
        for seed in 0..500 {
            let input = sample_input(&feature, &favourites, seed);
            ParityInputs::check(&feature, &input).expect("sample");
            for simpler in simpler_inputs(&feature, &input).take(200) {
                ParityInputs::check(&feature, &simpler).expect("simpler input");
                assert_ne!(simpler, input);
            }
        }
    }

    #[test]
    fn a_seed_always_draws_the_same_input_and_seeds_differ() {
        let feature = feature(EVERY_TYPE);
        let favourites = ParityInputs::default().favourites(&feature);
        let draw = |seed| sample_input(&feature, &favourites, seed).to_string();
        let first: Vec<_> = (0..200).map(draw).collect();
        assert_eq!(first, (0..200).map(draw).collect::<Vec<_>>());
        let distinct: std::collections::BTreeSet<_> = first.iter().collect();
        assert!(distinct.len() > 190, "{}", distinct.len());
    }

    #[test]
    fn samples_reach_the_numbers_a_rule_names() {
        let feature = feature(EVERY_TYPE);
        let favourites = ParityInputs::default().favourites(&feature);
        let totals: std::collections::BTreeSet<_> = (0..1_000)
            .filter_map(|seed| sample_input(&feature, &favourites, seed)["total"].as_u64())
            .collect();
        for total in [4_999, 5_000, 5_001, 0, MAX_SAFE_NAT] {
            assert!(totals.contains(&total), "{total}");
        }
    }

    #[test]
    fn a_failure_shrinks_to_the_boundary_and_everything_else_becomes_plain() {
        let feature = feature(EVERY_TYPE);
        let favourites = ParityInputs::default().favourites(&feature);
        let fails = |input: &Value| input["total"].as_u64() >= Some(5_000);
        let found = (0..1_000_000)
            .map(|seed| sample_input(&feature, &favourites, seed))
            .find(fails)
            .expect("failing sample");
        assert_eq!(
            shrink(&feature, found, fails),
            json!({"total": 5_000, "debt": 0, "note": null, "tier": "basic", "paid": false, "owner": null, "lines": []})
        );
    }

    #[test]
    fn negative_numbers_and_list_items_shrink_too() {
        let feature = feature(EVERY_TYPE);
        let input = json!({"total": 9, "debt": -700, "note": "xyz", "tier": "gold", "paid": true, "owner": {"age": 8},
            "lines": [{"sku": "q", "qty": 1}, {"sku": "ab", "qty": 90}, {"sku": "c", "qty": 3}]});
        let fails = |input: &Value| {
            let lines = input["lines"].as_array().expect("lines");
            input["debt"].as_i64() <= Some(-12)
                && lines.iter().any(|line| line["qty"].as_u64() >= Some(33))
        };
        assert_eq!(
            shrink(&feature, input, fails),
            json!({"total": 0, "debt": -12, "note": null, "tier": "basic", "paid": false, "owner": null, "lines": [{"sku": "", "qty": 33}]})
        );
    }
}
