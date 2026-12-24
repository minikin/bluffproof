//! Inputs built from the constants of a feature and its model, a stage at a time. Every stage has
//! its own budget and stops there, so the inputs are the same in each run and their number stays
//! bounded.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::ControlFlow;

use serde_json::{Map, Value, json};

use super::super::harness::sample_value;
use super::super::ranges::{NumberRange, end_inputs};
use super::super::{FeatureSpec, Fields, KnownWireType};
use super::code::CodeConstants;
use super::{Constants, MAX_SAFE_NAT};
use crate::verify::canonical_json;

/// Constants up to these sizes also give strings (in characters) and arrays of that length.
const MAX_STRING_LENGTH: u64 = 10_000;
const MAX_ARRAY_LENGTH: u64 = 5_000;

/// Longer arrays are only tried with every other field as in the scenario.
const SHORT_ARRAY_LENGTH: u64 = 100;

/// Inputs above `LARGE` bytes of JSON share `LARGE_BYTES`.
const LARGE: usize = 1_000;
const LARGE_BYTES: usize = 8_000_000;

/// Combining constants uses at most this many of them.
const CORE_CONSTANTS: usize = 16;

/// Relations between number fields grow with the cube of their count.
const RELATED_FIELDS: usize = 8;

/// The most inputs of each stage.
const RANGE_ENDS: usize = 1_000;
const FIRST_SCENARIO: usize = 5_000;
const OTHER_SCENARIOS: usize = 2_000;
const TEXTS: usize = 2_000;
const LISTS: usize = 1_500;
const CHOICES: usize = 2_000;
const PRODUCTS: usize = 800;
const PERCENTAGES: usize = 1_500;
const SUMS: usize = 800;
const PAIRS: usize = 1_500;
const COMBINATIONS: usize = 1_000;
const CODE: usize = 3_000;

/// Text that code often changes by accident: white space, line ends, NUL, a byte order mark, and
/// characters that normalization or a change of case replaces.
const PLAIN_TEXTS: &[&str] = &[
    " ",
    " a ",
    "a\t",
    "a\nb",
    "a\r\nb",
    "a\u{0}b",
    "a\u{2028}b",
    "\u{a0}a",
    "\u{feff}a",
    "\u{fffd}",
    "A",
    "\u{e9}",
    "e\u{301}",
    "\u{212b}",
    "\u{fb01}",
    "\u{df}",
    "\u{130}",
    "a\"b\\",
];

/// What a text of a given length is made of: one byte, two bytes, a surrogate pair, and two
/// characters that show as one.
const UNITS: [&str; 4] = ["a", "\u{e9}", "\u{1f600}", "e\u{301}"];

/// A length that common limits such as 255, 1,024 and 4,096 cut.
const LONG_TEXT: usize = 5_000;

type Flow = ControlFlow<()>;
type Emit<'a> = dyn FnMut(Value) -> Flow + 'a;

/// The distinct inputs so far, without the scenarios themselves.
struct Inputs {
    seen: BTreeSet<String>,
    found: Vec<Value>,
    large: usize,
}

impl Inputs {
    /// Adds what `candidates` emits, up to `budget` new inputs.
    fn stage(&mut self, budget: usize, candidates: impl FnOnce(&mut Emit<'_>) -> Flow) {
        let end = self.found.len() + budget;
        // Most stages repeat inputs of earlier ones, which costs time and adds nothing.
        let mut attempts = budget * 20;
        let _ = candidates(&mut |candidate| {
            if self.found.len() >= end || attempts == 0 {
                return ControlFlow::Break(());
            }
            attempts -= 1;
            let text = canonical_json(&candidate);
            let size = text.len();
            if size > LARGE && self.large + size > LARGE_BYTES {
                return ControlFlow::Continue(());
            }
            if self.seen.insert(text) {
                if size > LARGE {
                    self.large += size;
                }
                self.found.push(candidate);
            }
            ControlFlow::Continue(())
        });
    }
}

/// Inputs that differ from a scenario where a rule can change its result. `model` holds the
/// constants of the Lean model and its theorem statements.
pub(super) fn guided_inputs(feature: &FeatureSpec, model: &Constants) -> Vec<Value> {
    let guide = Guide::new(feature, model);
    let bases: Vec<Value> = feature
        .scenarios
        .iter()
        .map(|scenario| Value::Object(scenario.input.clone()))
        .collect();
    let mut inputs = Inputs {
        seen: bases.iter().map(canonical_json).collect(),
        found: Vec::new(),
        large: 0,
    };
    let fields = &feature.input;
    let Some((first, others)) = bases.split_first() else {
        return Vec::new();
    };
    inputs.stage(RANGE_ENDS, |emit| {
        end_inputs(feature).into_iter().try_for_each(emit)
    });
    inputs.stage(FIRST_SCENARIO, |emit| {
        guide.one_field(fields, first, emit)?;
        guide.whole_percentages(first, emit)
    });
    inputs.stage(OTHER_SCENARIOS, |emit| {
        others
            .iter()
            .try_for_each(|base| guide.one_field(fields, base, emit))
    });
    inputs.stage(TEXTS, |emit| {
        bases
            .iter()
            .try_for_each(|base| guide.one_text(fields, base, emit))
    });
    inputs.stage(LISTS, |emit| {
        bases.iter().try_for_each(|base| guide.one_list(base, emit))
    });
    inputs.stage(CHOICES, |emit| {
        bases.iter().try_for_each(|base| guide.choices(base, emit))
    });
    inputs.stage(PRODUCTS, |emit| {
        bases.iter().try_for_each(|base| guide.products(base, emit))
    });
    inputs.stage(PERCENTAGES, |emit| guide.percentages(first, emit));
    inputs.stage(SUMS, |emit| {
        bases.iter().try_for_each(|base| guide.sums(base, emit))
    });
    inputs.stage(PAIRS, |emit| guide.pairs(first, PAIRS, emit));
    inputs.stage(COMBINATIONS, |emit| {
        guide.combinations(first, COMBINATIONS, emit)
    });
    inputs.found
}

/// A constant of the production code.
#[derive(Clone, Copy)]
pub(super) enum Planted<'a> {
    Number(u64),
    Text(&'a str),
}

/// Each scenario with one field at a constant of the production code, and then next to it. `known`
/// holds the inputs there are already, and none of them gives way to these. Every constant gets a
/// turn before one gets a second field, and `report` counts those that a limit cut short.
pub(super) fn code_inputs(
    feature: &FeatureSpec,
    code: &Constants,
    known: &[Value],
    report: &mut CodeConstants,
) -> Vec<Value> {
    let bases = feature.scenarios.iter();
    let bases: Vec<_> = bases
        .map(|case| (&feature.input, case.input.clone().into()))
        .collect();
    planted_inputs(&bases, code, known, &BTreeMap::new(), report)
}

/// The same for `bases`, objects with their fields. `repeated` says for how many numbers of
/// commands, of those that a constant gives, there is a sequence already.
pub(in crate::gherkin) fn planted_inputs(
    bases: &[(&Fields, Value)],
    code: &Constants,
    known: &[Value],
    repeated: &BTreeMap<u64, bool>,
    report: &mut CodeConstants,
) -> Vec<Value> {
    let values = bases.iter().map(|(_, base)| base);
    let mut inputs = Inputs {
        seen: values.chain(known).map(canonical_json).collect(),
        found: Vec::new(),
        large: 0,
    };
    let numbers = code.nats.iter().copied().map(Planted::Number);
    let texts = code.strings.iter().map(|text| Planted::Text(text));
    let exact: Vec<_> = numbers.chain(texts).collect();
    let turn = |nat| Turns::of_repeat(repeated.get(&nat));
    let own = exact.iter().map(|constant| match constant {
        Planted::Number(nat) => turn(*nat),
        Planted::Text(_) => Turns::default(),
    });
    let mut turns: Vec<_> = own.collect();
    for (fields, base) in bases {
        inputs.in_turn(fields, base, &exact, &mut turns);
    }
    let beside = code.boundaries();
    let near: Vec<_> = beside.iter().copied().map(Planted::Number).collect();
    let mut near_turns: Vec<_> = beside.iter().copied().map(turn).collect();
    for (fields, base) in bases {
        inputs.in_turn(fields, base, &near, &mut near_turns);
    }
    let near_turns: BTreeMap<u64, Turns> = beside.into_iter().zip(near_turns).collect();
    for (constant, own) in exact.iter().zip(turns) {
        report.add_turns(*constant, own, constant.beside(&near_turns));
    }
    report.inputs = inputs.found.len();
    inputs.found
}

/// How many of the inputs with a constant are compared, and how many there are.
#[derive(Clone, Copy, Default)]
struct Turns {
    tried: usize,
    all: usize,
}

impl Turns {
    /// A number of commands, and whether a sequence has it.
    fn of_repeat(tried: Option<&bool>) -> Self {
        Self {
            tried: usize::from(tried == Some(&true)),
            all: usize::from(tried.is_some()),
        }
    }

    fn is_cut(self) -> bool {
        self.tried < self.all
    }
}

impl Planted<'_> {
    /// What `turns` says of the two numbers next to this one.
    fn beside(self, turns: &BTreeMap<u64, Turns>) -> Turns {
        let Self::Number(nat) = self else {
            return Turns::default();
        };
        let beside = [nat.checked_sub(1), nat.checked_add(1)];
        let found = beside.iter().flatten().filter_map(|nat| turns.get(nat));
        found.fold(Turns::default(), |sum, turns| Turns {
            tried: sum.tried + turns.tried,
            all: sum.all + turns.all,
        })
    }
}

impl CodeConstants {
    /// Counts a constant by its own inputs and those with the numbers next to it.
    fn add_turns(&mut self, constant: Planted<'_>, own: Turns, near: Turns) {
        if own.all + near.all == 0 {
            self.fit_no_field += 1;
            return;
        }
        if own.tried + near.tried == 0 {
            self.left_out += 1;
            return;
        }
        match constant {
            Planted::Number(_) => self.numbers += 1,
            Planted::Text(_) => self.texts += 1,
        }
        self.partly_tried += usize::from(own.is_cut());
        self.near_partly_tried += usize::from(near.is_cut());
    }
}

/// Whether a field can hold `constant`, or a number next to it.
pub(super) fn fits(fields: &Fields, constant: Planted<'_>) -> bool {
    let near = match constant {
        Planted::Number(nat) => [nat.checked_sub(1), nat.checked_add(1)],
        Planted::Text(_) => [None, None],
    };
    let near = near.into_iter().flatten().map(Planted::Number);
    std::iter::once(constant)
        .chain(near)
        .any(|constant| fields.values().any(|ty| holds(ty, constant)))
}

/// Whether [`planted`] gives any value.
fn holds(ty: &KnownWireType, constant: Planted<'_>) -> bool {
    match (ty, constant) {
        (KnownWireType::Option(inner), _) => holds(inner, constant),
        (KnownWireType::Object { fields, .. }, _) => fields.values().any(|ty| holds(ty, constant)),
        (KnownWireType::Array(element), _) => {
            matches!(constant, Planted::Number(length) if length <= SHORT_ARRAY_LENGTH)
                || holds(element, constant)
        }
        (KnownWireType::String, Planted::Text(_)) => true,
        (KnownWireType::String, Planted::Number(length)) => length <= 64,
        (_, Planted::Number(nat)) => NumberRange::of(ty).is_some_and(|range| {
            signed_values(range, &[nat]).any(|value| number(range, value).is_some())
        }),
        _ => false,
    }
}

impl Inputs {
    /// Adds `base` with one field at one of `constants`, and counts the inputs of each in `turns`.
    fn in_turn(
        &mut self,
        fields: &Fields,
        base: &Value,
        constants: &[Planted<'_>],
        turns: &mut [Turns],
    ) {
        if self.found.len() >= CODE {
            for (constant, turns) in constants.iter().zip(turns) {
                let fits = fields.values().any(|ty| holds(ty, *constant));
                turns.all += usize::from(fits);
            }
            return;
        }
        let places: Vec<Vec<(&String, Value)>> = (constants.iter().enumerate())
            .map(|(at, constant)| {
                let mut places = planted_fields(fields, base, *constant);
                // Another field first for each constant, so that the limit treats fields alike.
                let shift = at % places.len().max(1);
                places.rotate_left(shift);
                places
            })
            .collect();
        for (places, turns) in places.iter().zip(turns.iter_mut()) {
            turns.all += places.len();
        }
        let most = places.iter().map(Vec::len).max().unwrap_or(0);
        for turn in 0..most {
            for (places, turns) in places.iter().zip(turns.iter_mut()) {
                if let Some((key, new)) = places.get(turn) {
                    let mut input = base.clone();
                    input[*key] = new.clone();
                    turns.tried += usize::from(self.compares(input));
                }
            }
        }
    }

    /// Adds an input from the code unless a limit is reached, and returns whether it is one of the
    /// inputs now.
    fn compares(&mut self, input: Value) -> bool {
        let text = canonical_json(&input);
        if self.seen.contains(&text) {
            return true;
        }
        let large = if text.len() > LARGE { text.len() } else { 0 };
        if self.found.len() >= CODE || self.large + large > LARGE_BYTES {
            return false;
        }
        self.large += large;
        self.seen.insert(text);
        self.found.push(input);
        true
    }
}

/// Each field with each of its values that holds `constant`.
fn planted_fields<'f>(
    fields: &'f Fields,
    base: &Value,
    constant: Planted<'_>,
) -> Vec<(&'f String, Value)> {
    let mut found = Vec::new();
    for (key, ty) in fields {
        let old = base.get(key).cloned().unwrap_or_else(|| sample_value(ty));
        found.extend(
            planted(ty, &old, constant)
                .into_iter()
                .map(|new| (key, new)),
        );
    }
    found
}

/// The values of type `ty` that hold `constant` in one place and are `base` elsewhere. A number is
/// also the length of a text or an array.
fn planted(ty: &KnownWireType, base: &Value, constant: Planted<'_>) -> Vec<Value> {
    match (ty, constant) {
        (KnownWireType::Option(inner), _) if base.is_null() => {
            planted(inner, &sample_value(inner), constant)
        }
        (KnownWireType::Option(inner), _) => planted(inner, base, constant),
        (KnownWireType::Object { fields, .. }, _) => planted_fields(fields, base, constant)
            .into_iter()
            .map(|(key, new)| {
                let mut copy = base.clone();
                copy[key] = new;
                copy
            })
            .collect(),
        (KnownWireType::Array(element), _) => planted_items(element, base, constant),
        (KnownWireType::String, Planted::Text(text)) => vec![json!(text)],
        (KnownWireType::String, Planted::Number(length)) if length <= 64 => {
            text(UNITS[0], length).into_iter().collect()
        }
        (_, Planted::Number(nat)) => NumberRange::of(ty).map_or_else(Vec::new, |range| {
            signed_values(range, &[nat])
                .filter_map(|value| number(range, value))
                .collect()
        }),
        _ => Vec::new(),
    }
}

fn planted_items(element: &KnownWireType, base: &Value, constant: Planted<'_>) -> Vec<Value> {
    let items = base.as_array().map_or(&[][..], Vec::as_slice);
    let first = items.first().cloned();
    let first = first.unwrap_or_else(|| sample_value(element));
    let rest = items.get(1..).unwrap_or_default();
    let mut found: Vec<Value> = planted(element, &first, constant)
        .into_iter()
        .map(|new| [&[new], rest].concat().into())
        .collect();
    if let Planted::Number(length) = constant
        && length <= SHORT_ARRAY_LENGTH
        && let Ok(length) = usize::try_from(length)
    {
        let repeated = items.iter().chain(std::iter::repeat(&first));
        found.push(repeated.take(length).cloned().collect());
    }
    found
}

/// A field outside arrays, found by its JSON pointer.
struct Leaf<'a> {
    path: String,
    ty: &'a KnownWireType,
    optional: bool,
}

impl Leaf<'_> {
    /// The numbers the leaf can hold, when it is a number.
    fn range(&self) -> Option<NumberRange> {
        NumberRange::of(self.ty)
    }

    fn put(&self, base: &Value, new: Value) -> Option<Value> {
        let mut copy = base.clone();
        *copy.pointer_mut(&self.path)? = new;
        Some(copy)
    }
}

struct Guide<'a> {
    fields: Vec<Leaf<'a>>,
    /// Every constant with its neighbours.
    nats: BTreeSet<u64>,
    /// The constants that decide most, on their own and with their neighbours.
    core: Vec<u64>,
    near_core: Vec<u64>,
    /// The constants of the model and of the rules.
    model: Vec<u64>,
    /// The same with their neighbours.
    near_model: Vec<u64>,
    strings: BTreeSet<String>,
}

/// At most `budget` values near `base`, an object with `fields` that is part of a scenario of
/// `feature`: numbers at the constants and next to them, and numbers that relate to each other.
pub(in crate::gherkin) fn near(
    feature: &FeatureSpec,
    model: &Constants,
    fields: &Fields,
    base: &Value,
    budget: usize,
) -> Vec<Value> {
    let guide = Guide::over(fields, feature, model);
    let mut inputs = Inputs {
        seen: BTreeSet::from([canonical_json(base)]),
        found: Vec::new(),
        large: 0,
    };
    inputs.stage(budget / 2, |emit| guide.related(base, emit));
    inputs.stage(budget / 4, |emit| {
        (guide.objects(fields, base, false).into_iter()).try_for_each(emit)
    });
    inputs.stage(budget / 4, |emit| guide.sums(base, emit));
    inputs.found
}

impl<'a> Guide<'a> {
    fn new(feature: &'a FeatureSpec, model: &Constants) -> Self {
        Self::over(&feature.input, feature, model)
    }

    fn over(over: &'a Fields, feature: &FeatureSpec, model: &Constants) -> Self {
        let mut rules = Constants::of_rules(feature);
        rules.merge(model);
        let mut all = Constants::of_feature(feature);
        all.merge(model);
        let core = if all.nats.len() <= CORE_CONSTANTS || rules.nats.is_empty() {
            &all
        } else {
            &rules
        };
        let core = spread(&core.nats);
        let near = |nats: &[u64]| {
            let mut near = Constants {
                nats: nats.iter().copied().collect(),
                ..Constants::default()
            }
            .boundaries();
            near.extend([0, 1]);
            near.into_iter().collect::<Vec<_>>()
        };
        let model = spread(&rules.nats);
        let near_model = near(&model);
        let mut wide = all.clone();
        wide.nats.extend(quotients(&core));
        let mut fields = Vec::new();
        leaves(over, "", &mut fields);
        Self {
            fields,
            nats: wide.boundaries(),
            near_core: near(&core),
            core,
            model,
            near_model,
            strings: all.strings,
        }
    }

    fn numbers(&self) -> impl Iterator<Item = (&Leaf<'a>, NumberRange)> {
        self.fields
            .iter()
            .filter_map(|leaf| Some((leaf, leaf.range()?)))
            .take(RELATED_FIELDS)
    }

    /// `base` with each field set to each value worth trying there, or related to the others.
    fn one_field(&self, fields: &Fields, base: &Value, emit: &mut Emit<'_>) -> Flow {
        for new in self.objects(fields, base, false) {
            emit(new)?;
        }
        self.related(base, emit)
    }

    /// The same for longer and stranger text, and for longer arrays.
    fn one_text(&self, fields: &Fields, base: &Value, emit: &mut Emit<'_>) -> Flow {
        self.objects(fields, base, true)
            .into_iter()
            .try_for_each(emit)
    }

    /// With 100 among the constants a number may be a percentage, and rounding with floating
    /// point goes wrong at only a few of them.
    fn whole_percentages(&self, base: &Value, emit: &mut Emit<'_>) -> Flow {
        if self.core.contains(&100) {
            for (leaf, range) in self.numbers() {
                for percent in 0..=100 {
                    number(range, percent)
                        .and_then(|percent| leaf.put(base, percent))
                        .map_or(ControlFlow::Continue(()), &mut *emit)?;
                }
            }
        }
        ControlFlow::Continue(())
    }

    /// `base` with one field replaced, for every field and every value to try there.
    fn objects(&self, fields: &Fields, base: &Value, large: bool) -> Vec<Value> {
        let base = base.as_object().cloned().unwrap_or_default();
        let mut found = Vec::new();
        for (key, ty) in fields {
            let old = base.get(key).cloned().unwrap_or_else(|| sample_value(ty));
            for new in self.values(ty, &old, large) {
                let mut copy: Map<String, Value> = base.clone();
                copy.insert(key.clone(), new);
                found.push(Value::Object(copy));
            }
        }
        found
    }

    /// The values to try for a field that now holds `base`: the usual ones, or with `large` only
    /// the text and the arrays that take longer to compare.
    fn values(&self, ty: &KnownWireType, base: &Value, large: bool) -> Vec<Value> {
        match ty {
            KnownWireType::Option(inner) => {
                let present = if base.is_null() {
                    sample_value(inner)
                } else {
                    base.clone()
                };
                let null = (!large).then_some(Value::Null).into_iter();
                null.chain(self.values(inner, &present, large)).collect()
            }
            KnownWireType::Object { fields, .. } => self.objects(fields, base, large),
            KnownWireType::Array(element) => {
                let items = base.as_array().cloned().unwrap_or_default();
                let first = items.first().cloned();
                let first = first.unwrap_or_else(|| sample_value(element));
                let mut found: Vec<Value> = lengths(&self.nats, MAX_ARRAY_LENGTH)
                    .filter(|&length| (length > SHORT_ARRAY_LENGTH) == large)
                    .filter_map(|length| {
                        let length = usize::try_from(length).ok()?;
                        let repeated = items.iter().chain(std::iter::repeat(&first));
                        Some(Value::Array(repeated.take(length).cloned().collect()))
                    })
                    .collect();
                if !large {
                    found.push(json!([]));
                }
                for new in self.values(element, &first, large) {
                    let rest = items.iter().skip(1).cloned();
                    found.push(Value::Array(std::iter::once(new).chain(rest).collect()));
                }
                found
            }
            KnownWireType::String if large => self.texts(),
            KnownWireType::String => {
                let known = self.strings.iter().map(|text| json!(text));
                let lengths = lengths(&self.nats, 64).filter_map(|length| text(UNITS[0], length));
                known.chain([json!("")]).chain(lengths).collect()
            }
            _ if large => Vec::new(),
            KnownWireType::Nat | KnownWireType::Int | KnownWireType::Ranged { .. } => {
                numbers(ty, std::iter::once(&0).chain(&self.nats))
            }
            KnownWireType::Bool => vec![json!(false), json!(true)],
            KnownWireType::Enum { variants, .. } => {
                variants.iter().map(|variant| json!(variant)).collect()
            }
        }
    }

    /// Each constant text changed in ways a careless comparison ignores, text at each length in
    /// characters of one to four bytes, and `PLAIN_TEXTS`.
    fn texts(&self) -> Vec<Value> {
        let mut found: BTreeSet<String> = PLAIN_TEXTS.iter().map(|text| (*text).into()).collect();
        for text in &self.strings {
            let mut chars = text.chars();
            let without_first: String = chars.by_ref().skip(1).collect();
            let mut without_last = text.clone();
            without_last.pop();
            found.extend([
                text.to_lowercase(),
                text.to_uppercase(),
                format!(" {text}"),
                format!("{text} "),
                format!("a{text}"),
                format!("{text}a"),
                without_first,
                without_last,
            ]);
        }
        let mut found: Vec<Value> = found.into_iter().map(Value::String).collect();
        for length in lengths(&self.nats, MAX_STRING_LENGTH) {
            found.extend(UNITS.iter().filter_map(|unit| text(unit, length)));
        }
        let long = UNITS.concat().chars().cycle().take(LONG_TEXT).collect();
        found.push(Value::String(long));
        found
    }

    /// `base` with one number equal to another, to the sum or difference of two others, or to the
    /// sum of all others, and one to either side of that.
    fn related(&self, base: &Value, emit: &mut Emit<'_>) -> Flow {
        let numbers: Vec<_> = self.numbers().collect();
        for (target, range) in &numbers {
            let others: Vec<i128> = numbers
                .iter()
                .filter(|(leaf, _)| leaf.path != target.path)
                .map(|(leaf, _)| number_at(base, &leaf.path))
                .collect();
            let mut centers = BTreeSet::from([others.iter().sum()]);
            for (index, left) in others.iter().enumerate() {
                centers.insert(*left);
                for right in &others[index + 1..] {
                    centers.extend([left + right, left - right]);
                }
            }
            for center in centers {
                for center in [center, -center] {
                    put_near(target, *range, base, center, emit)?;
                }
            }
        }
        ControlFlow::Continue(())
    }

    /// `base` with one array changed so that a sum, a neighbour or the order of its items matters.
    fn one_list(&self, base: &Value, emit: &mut Emit<'_>) -> Flow {
        for leaf in &self.fields {
            if let KnownWireType::Array(element) = leaf.ty {
                for items in self.lists(element, base.pointer(&leaf.path)) {
                    if let Some(copy) = leaf.put(base, Value::Array(items)) {
                        emit(copy)?;
                    }
                }
            }
        }
        ControlFlow::Continue(())
    }

    fn lists(&self, element: &KnownWireType, old: Option<&Value>) -> Vec<Vec<Value>> {
        let mut items = old.and_then(Value::as_array).cloned().unwrap_or_default();
        if items.is_empty() {
            items.push(sample_value(element));
        }
        let mut parts = Vec::new();
        element_leaves(element, "", &mut parts);
        let numbers: Vec<_> = (parts.iter())
            .filter_map(|leaf| Some((leaf, leaf.range()?)))
            .collect();
        let mut blank = items[0].clone();
        for (leaf, _) in &numbers {
            blank = leaf.put(&blank, sample_value(leaf.ty)).unwrap_or(blank);
        }
        let mut pair = items.clone();
        if pair.len() < 2 {
            pair.push(items[0].clone());
        }
        let mut found = Vec::new();
        for (leaf, range) in &numbers {
            self.sums_of_items(&items, leaf, *range, &mut found);
            // A number next to those of the item before it, and a constant at the end.
            for (other, _) in &numbers {
                let before = number_at(&pair[0], &other.path);
                for near in before - 1..=before + 1 {
                    found.extend(with_number(&pair, 1, (leaf, *range), near));
                }
            }
            for near in signed_values(*range, &self.near_core) {
                found.extend(with_number(&pair, pair.len() - 1, (leaf, *range), near));
            }
        }
        for leaf in &parts {
            // Text and choices equal to those of the item before it.
            if let Some(same) = pair[0].pointer(&leaf.path)
                && let Some(new) = leaf.put(&pair[1], same.clone())
            {
                let mut copy = pair.clone();
                copy[1] = new;
                found.push(copy);
            }
        }
        self.padded_lengths(&items, &blank, &mut found);
        let mut again = items.clone();
        again.push(items[0].clone());
        found.push(again);
        items.reverse();
        found.push(items);
        found
    }

    /// The sum of one number over all items, on each constant and next to it.
    fn sums_of_items(
        &self,
        items: &[Value],
        leaf: &Leaf<'_>,
        range: NumberRange,
        found: &mut Vec<Vec<Value>>,
    ) {
        let rest: i128 = items[1..]
            .iter()
            .map(|item| number_at(item, &leaf.path))
            .sum();
        for total in signed_values(range, &self.near_core) {
            let mut whole = items.to_vec();
            let mut wanted = total - rest;
            if number(range, wanted).is_none() {
                whole.truncate(1);
                wanted = total;
            }
            found.extend(with_number(&whole, 0, (leaf, range), wanted));
        }
    }

    /// Items that add nothing to a sum, so a length limit is tried within the other limits.
    fn padded_lengths(&self, items: &[Value], blank: &Value, found: &mut Vec<Vec<Value>>) {
        for &length in self
            .near_core
            .iter()
            .filter(|&&near| near <= SHORT_ARRAY_LENGTH)
        {
            let length = usize::try_from(length).unwrap_or(0);
            let padded = items.iter().chain(std::iter::repeat(blank));
            found.push(padded.take(length).cloned().collect());
        }
    }

    /// Each value of a field with few of them, together with the values of every other field.
    fn choices(&self, base: &Value, emit: &mut Emit<'_>) -> Flow {
        for leaf in &self.fields {
            let mut choices = match leaf.ty {
                KnownWireType::Bool | KnownWireType::Enum { .. } => {
                    self.values(leaf.ty, &Value::Null, false)
                }
                _ => Vec::new(),
            };
            if leaf.optional {
                choices.push(Value::Null);
            }
            for choice in choices {
                let Some(base) = leaf.put(base, choice) else {
                    continue;
                };
                self.vary_others(&leaf.path, &base, emit)?;
            }
        }
        ControlFlow::Continue(())
    }

    /// Emits `base` once for each value of each field other than the one at `kept`.
    fn vary_others(&self, kept: &str, base: &Value, emit: &mut Emit<'_>) -> Flow {
        for other in self.fields.iter().filter(|other| other.path != kept) {
            if let KnownWireType::Array(element) = other.ty {
                for items in self.lists(element, base.pointer(&other.path)) {
                    if let Some(copy) = other.put(base, Value::Array(items)) {
                        emit(copy)?;
                    }
                }
            }
            for value in self.few_values(other, &self.near_core) {
                if let Some(copy) = other.put(base, value) {
                    emit(copy)?;
                }
            }
        }
        ControlFlow::Continue(())
    }

    /// Two numbers whose product is a constant, or one step to either side of it.
    fn products(&self, base: &Value, emit: &mut Emit<'_>) -> Flow {
        for (left, left_range) in self.numbers() {
            for (right, right_range) in self.numbers() {
                if left.path == right.path {
                    continue;
                }
                for &constant in self.core.iter().filter(|&&constant| constant > 1) {
                    let constant = i128::from(constant);
                    let divisors = [1, 2, 10].into_iter();
                    let divisors = divisors.chain(self.core.iter().map(|&near| i128::from(near)));
                    let exact = divisors.filter(|by| *by > 0 && constant % by == 0).take(6);
                    let given = Some(number_at(base, &left.path)).filter(|given| *given > 0);
                    for factor in given.into_iter().chain(exact) {
                        let with_left =
                            number(left_range, factor).and_then(|factor| left.put(base, factor));
                        if let Some(base) = with_left {
                            put_near(right, right_range, &base, constant / factor, emit)?;
                        }
                    }
                }
            }
        }
        ControlFlow::Continue(())
    }

    /// One number at a share of another, such as 90 of 100, and one step to either side. The
    /// largest numbers come up as well, where a floating-point product or quotient is rounded.
    fn percentages(&self, base: &Value, emit: &mut Emit<'_>) -> Flow {
        let max = i128::from(MAX_SAFE_NAT);
        // Whether a share of the whole falls just below a whole number depends on its last digit.
        let largest = (0..10).map(|less| Some(max - less));
        let small = [max / 100, 33, 7, 1].map(Some);
        let wholes = std::iter::once(None).chain(largest).chain(small);
        for whole in wholes {
            for (of, of_range) in self.numbers() {
                let whole = whole.unwrap_or_else(|| number_at(base, &of.path));
                // The largest numbers of a field with a range are those next to its end.
                let whole = if of_range.contains(whole) {
                    whole
                } else {
                    whole - max + i128::from(of_range.max)
                };
                let with_whole = number(of_range, whole).and_then(|whole| of.put(base, whole));
                let Some(base) = with_whole else { continue };
                for (part, part_range) in self.numbers() {
                    if part.path == of.path {
                        continue;
                    }
                    let scales = [100_u64, 1_000, 10_000].into_iter();
                    for scale in scales.filter(|scale| self.model.contains(scale)) {
                        for &share in (self.model.iter())
                            .filter(|&&share| 0 < share && share <= 2 * scale && share != scale)
                        {
                            let exact = whole * i128::from(share) / i128::from(scale);
                            put_near(part, part_range, &base, exact, emit)?;
                        }
                    }
                }
            }
        }
        ControlFlow::Continue(())
    }

    /// Two numbers whose sum or difference is a constant.
    fn sums(&self, base: &Value, emit: &mut Emit<'_>) -> Flow {
        for constant in self.core.iter().filter(|&&constant| constant > 0) {
            for (left, left_range) in self.numbers() {
                for (right, right_range) in self.numbers() {
                    if left.path == right.path {
                        continue;
                    }
                    for value in signed_values(left_range, &self.core) {
                        let with_left =
                            number(left_range, value).and_then(|value| left.put(base, value));
                        let Some(base) = with_left else { continue };
                        let constant = i128::from(*constant);
                        for sum in [value + constant, value - constant, constant - value] {
                            let new = number(right_range, sum);
                            if let Some(copy) = new.and_then(|new| right.put(&base, new)) {
                                emit(copy)?;
                            }
                        }
                    }
                }
            }
        }
        ControlFlow::Continue(())
    }

    /// Two fields at the constants or next to them. When there are more pairs than `budget`, the
    /// ones tried are spread evenly over all of them.
    fn pairs(&self, base: &Value, budget: usize, emit: &mut Emit<'_>) -> Flow {
        let values: Vec<_> = self
            .fields
            .iter()
            .map(|leaf| self.few_values(leaf, &self.near_core))
            .collect();
        let couples: Vec<_> = (0..values.len())
            .flat_map(|left| (left + 1..values.len()).map(move |right| (left, right)))
            .collect();
        let sizes: Vec<_> = couples
            .iter()
            .map(|&(left, right)| values[left].len() * values[right].len())
            .collect();
        for index in spread_indexes(sizes.iter().sum(), budget) {
            let mut index = index;
            let mut couple = 0;
            while index >= sizes[couple] {
                index -= sizes[couple];
                couple += 1;
            }
            let (left, right) = couples[couple];
            let first = &values[left][index / values[right].len()];
            let second = &values[right][index % values[right].len()];
            let copy = (self.fields[left].put(base, first.clone()))
                .and_then(|copy| self.fields[right].put(&copy, second.clone()));
            if let Some(copy) = copy {
                emit(copy)?;
            }
        }
        ControlFlow::Continue(())
    }

    /// Every field at once at the constants of the model, or an even share of those combinations.
    fn combinations(&self, base: &Value, budget: usize, emit: &mut Emit<'_>) -> Flow {
        let fields: Vec<_> = self
            .fields
            .iter()
            .map(|leaf| (leaf, self.few_values(leaf, &self.near_model)))
            .filter(|(_, values)| !values.is_empty())
            .collect();
        let total = fields.iter().fold(1_usize, |total, (_, values)| {
            total.saturating_mul(values.len())
        });
        for mut index in spread_indexes(total, budget) {
            let mut copy = Some(base.clone());
            for (leaf, values) in &fields {
                copy = copy.and_then(|copy| leaf.put(&copy, values[index % values.len()].clone()));
                index /= values.len();
            }
            if let Some(copy) = copy {
                emit(copy)?;
            }
        }
        ControlFlow::Continue(())
    }

    /// The values of a field for combining it with others. Arrays have none.
    fn few_values(&self, leaf: &Leaf<'_>, near: &[u64]) -> Vec<Value> {
        let mut found = match leaf.ty {
            KnownWireType::Nat | KnownWireType::Int | KnownWireType::Ranged { .. } => {
                numbers(leaf.ty, near)
            }
            KnownWireType::Bool | KnownWireType::Enum { .. } => {
                self.values(leaf.ty, &Value::Null, false)
            }
            KnownWireType::String => {
                let known = self.strings.iter().take(CORE_CONSTANTS);
                known.map(|text| json!(text)).chain([json!("")]).collect()
            }
            KnownWireType::Object { .. } | KnownWireType::Array(_) | KnownWireType::Option(_) => {
                Vec::new()
            }
        };
        if leaf.optional && !found.is_empty() {
            found.push(Value::Null);
        }
        found
    }
}

/// At most `CORE_CONSTANTS` of `nats`, spread evenly from the smallest to the largest.
fn spread(nats: &BTreeSet<u64>) -> Vec<u64> {
    let nats: Vec<_> = nats
        .iter()
        .copied()
        .filter(|&nat| nat <= MAX_SAFE_NAT)
        .collect();
    let count = nats.len().min(CORE_CONSTANTS);
    (0..count)
        .map(|index| nats[index * (nats.len() - 1) / (count - 1).max(1)])
        .collect()
}

/// `budget` numbers below `total`, or all of them. The steps have no common factor with the
/// sizes that make up `total`, so no field keeps one value.
fn spread_indexes(total: usize, budget: usize) -> impl Iterator<Item = usize> {
    let step = if total <= budget {
        1
    } else {
        1_000_003 % total
    };
    let step = if step == 0 || total.is_multiple_of(1_000_003) {
        1
    } else {
        step
    };
    (0..total.min(budget)).map(move |index| {
        let wide = index as u128 * step as u128 % total as u128;
        usize::try_from(wide).unwrap_or(0)
    })
}

/// Where an input times one constant meets another, such as 60 in `minutes * 60 = 3600`.
fn quotients(core: &[u64]) -> BTreeSet<u64> {
    let by = |divisor: u64| core.iter().map(move |constant| constant / divisor);
    let divisors = core.iter().filter(|&&divisor| divisor > 1);
    divisors
        .flat_map(|&divisor| by(divisor))
        .filter(|&nat| nat > 1)
        .collect()
}

fn leaves<'a>(fields: &'a Fields, prefix: &str, found: &mut Vec<Leaf<'a>>) {
    for (key, ty) in fields {
        let path = format!("{prefix}/{}", key.replace('~', "~0").replace('/', "~1"));
        element_leaves(ty, &path, found);
    }
}

fn element_leaves<'a>(ty: &'a KnownWireType, path: &str, found: &mut Vec<Leaf<'a>>) {
    let (ty, optional) = match ty {
        KnownWireType::Option(inner) => (&**inner, true),
        other => (other, false),
    };
    if let KnownWireType::Object { fields, .. } = ty {
        leaves(fields, path, found);
    } else {
        found.push(Leaf {
            path: path.to_owned(),
            ty,
            optional,
        });
    }
}

fn number_at(base: &Value, path: &str) -> i128 {
    let value = base.pointer(path).and_then(Value::as_i64);
    i128::from(value.unwrap_or(0))
}

/// `value` as a number of the wire, when `range` holds it.
fn number(range: NumberRange, value: i128) -> Option<Value> {
    range
        .contains(value)
        .then(|| i64::try_from(value).ok())
        .flatten()
        .map(Value::from)
}

/// `items` with the number at `leaf` of item `at` set to `value`, when the field can hold it.
fn with_number(
    items: &[Value],
    at: usize,
    (leaf, range): (&Leaf<'_>, NumberRange),
    value: i128,
) -> Option<Vec<Value>> {
    let new = number(range, value).and_then(|new| leaf.put(&items[at], new))?;
    let mut copy = items.to_vec();
    copy[at] = new;
    Some(copy)
}

fn signed_values(range: NumberRange, nats: &[u64]) -> impl Iterator<Item = i128> {
    nats.iter().flat_map(move |&nat| {
        let nat = i128::from(nat);
        std::iter::once(nat).chain((range.min < 0 && nat > 0).then_some(-nat))
    })
}

/// The numbers of `nats` that a field of type `ty` can hold, with the ends of its range.
fn numbers<'n>(ty: &KnownWireType, nats: impl IntoIterator<Item = &'n u64>) -> Vec<Value> {
    let Some(range) = NumberRange::of(ty) else {
        return Vec::new();
    };
    let nats: Vec<u64> = nats.into_iter().copied().collect();
    let mut found: Vec<Value> = signed_values(range, &nats)
        .filter_map(|value| number(range, value))
        .collect();
    if matches!(ty, KnownWireType::Ranged { .. }) {
        let ends = [range.min, range.min + 1, range.max - 1, range.max];
        found.extend(ends.into_iter().filter_map(|end| number(range, end.into())));
    }
    found
}

fn put_near(
    leaf: &Leaf<'_>,
    range: NumberRange,
    base: &Value,
    center: i128,
    emit: &mut Emit<'_>,
) -> Flow {
    for near in [center, center - 1, center + 1] {
        if let Some(copy) = number(range, near).and_then(|near| leaf.put(base, near)) {
            emit(copy)?;
        }
    }
    ControlFlow::Continue(())
}

/// The numbers near constants up to `limit`, to use as lengths.
fn lengths(nats: &BTreeSet<u64>, limit: u64) -> impl Iterator<Item = u64> {
    nats.range(..=limit + 1).copied()
}

/// `length` characters made of `unit`.
fn text(unit: &str, length: u64) -> Option<Value> {
    let length = usize::try_from(length).ok()?;
    Some(Value::String(unit.chars().cycle().take(length).collect()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gherkin::parse_feature;

    fn inputs(source: &str, model: &[u64], strings: &[&str]) -> Vec<Value> {
        let feature = parse_feature(Some("01-example"), source).expect("feature");
        let model = Constants {
            nats: model.iter().copied().collect(),
            strings: strings.iter().map(|text| (*text).to_owned()).collect(),
        };
        let found = guided_inputs(&feature, &model);
        let again = guided_inputs(&feature, &model);
        assert_eq!(found, again, "the inputs are the same in every run");
        let distinct: BTreeSet<_> = found.iter().map(canonical_json).collect();
        assert_eq!(distinct.len(), found.len());
        for input in &found {
            super::super::check_object(&feature.input, input, "input").expect("valid input");
        }
        found
    }

    const METER: &str = "Feature: Meter
  Rule: Warn at 90 of 100
    Scenario: Low
      Given used is 5, quota is 20, minutes is 3
      Then level is 0
";

    #[test]
    fn numbers_meet_constants_through_products_sums_and_percentages() {
        let found = inputs(METER, &[60, 80, 3_600, 5_000], &[]);
        let row = |used: u64, quota: u64, minutes: u64| json!({"used": used, "quota": quota, "minutes": minutes});
        for expected in [
            // minutes * 60 = 3600
            row(5, 20, 59),
            row(5, 20, 61),
            // used * quota = 5000, and one step to either side
            row(5, 1_000, 3),
            row(5, 999, 3),
            row(2, 2_500, 3),
            // used is 90 of 100 parts of quota
            row(18, 20, 3),
            row(17, 20, 3),
            // the largest quotas whose share is not a whole number, where division rounds up
            row(8_106_479_329_266_890, 9_007_199_254_740_989, 3),
            // used + quota = 5000
            row(100, 4_900, 3),
            // two fields at constants at once
            row(60, 90, 3),
        ] {
            assert!(found.contains(&expected), "{expected}");
        }
        // 5 is the scenario itself.
        for percent in (0..=100).filter(|percent| *percent != 5) {
            assert!(found.contains(&row(percent, 20, 3)), "{percent}");
        }
    }

    #[test]
    fn lists_reach_a_sum_a_length_and_their_neighbours_for_each_choice() {
        let source = "@enum(tier: basic, gold)
Feature: Cart
  Rule: At most 12 lines and 100 units
    Scenario: Two
      Given cart
        \"\"\"
        {\"tier\": \"basic\", \"lines\": [{\"sku\": \"a\", \"qty\": 2}, {\"sku\": \"b\", \"qty\": 7}]}
        \"\"\"
      Then ok is true
";
        let found = inputs(source, &[], &[]);
        let line = |sku: &str, qty: u64| json!({"sku": sku, "qty": qty});
        let row = |tier: &str, lines: Vec<Value>| json!({"tier": tier, "lines": lines});
        for tier in ["basic", "gold"] {
            for sum in [99, 100, 101] {
                let expected = row(tier, vec![line("a", sum - 7), line("b", 7)]);
                assert!(found.contains(&expected), "{expected}");
            }
            for length in [11, 12, 13] {
                let mut lines = vec![line("a", 2), line("b", 7)];
                lines.resize(length, line("a", 0));
                assert!(found.contains(&row(tier, lines)), "{tier} {length}");
            }
            for lines in [
                vec![line("b", 7), line("a", 2)],
                vec![line("a", 2), line("a", 7)],
                vec![line("a", 2), line("b", 1)],
                vec![line("a", 2), line("b", 2)],
                vec![line("a", 2), line("b", 7), line("a", 2)],
            ] {
                let expected = row(tier, lines);
                assert!(found.contains(&expected), "{expected}");
            }
        }
    }

    #[test]
    fn text_comes_in_every_form_and_length() {
        let source = "Feature: Note
  Rule: At most 2,000 characters
    Scenario: Short
      Given note is hello, ids is 3
      Then ok is true
";
        let found = inputs(source, &[], &["Gold"]);
        let texts: BTreeSet<&str> = found
            .iter()
            .filter_map(|row| row["note"].as_str())
            .collect();
        for text in [
            "gold", "GOLD", " Gold", "Gold ", "aGold", "Golda", "old", "Gol", "a\r\nb", "a\0b",
            "\u{e9}", "e\u{301}", "\u{fffd}",
        ] {
            assert!(texts.contains(text), "{text:?}");
        }
        for length in [1_999, 2_000, 2_001] {
            for unit in UNITS {
                let expected: String = unit.chars().cycle().take(length).collect();
                assert!(texts.contains(expected.as_str()), "{length} {unit}");
            }
        }
    }

    #[test]
    fn the_number_and_the_size_of_the_inputs_are_bounded() {
        let fields: Vec<String> = (0..12)
            .map(|index| format!("n{index} is {index}"))
            .collect();
        let source = format!(
            "Feature: Wide\n  Rule: Many\n    Scenario: One\n      Given {}, text is a\n      Then ok is true\n",
            fields.join(", ")
        );
        let constants: Vec<u64> = (1..=400).map(|index| index * 23).collect();
        let found = inputs(&source, &constants, &[]);
        assert!(found.len() <= 20_000, "{}", found.len());
        let large: usize = found
            .iter()
            .map(|input| canonical_json(input).len())
            .filter(|size| *size > LARGE)
            .sum();
        assert!(large <= LARGE_BYTES, "{large}");
    }
}
