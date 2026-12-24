//! The sequences of commands that an adapter of a `@stateful` feature gets, and the shorter ones
//! that are tried after a failure.

use std::collections::{BTreeMap, BTreeSet};
use std::iter;
use std::ops::RangeInclusive;

use serde_json::{Map, Value, json};

use super::super::harness::sampled_domain_size;
use super::super::inputs::code::CodeConstants;
use super::super::inputs::{Constants, check_object, check_value, near, planted_inputs};
use super::super::ranges::{NumberRange, ends_of_fields};
use super::super::sampler::{Favourites, Sampler, halves, shorter, simpler_objects};
use super::super::{FeatureSpec, Fields, KnownWireType};
use super::Machine;
use crate::verify::canonical_json;

/// The longest random sequence.
const MAX_COMMANDS: u64 = 50;
/// A constant up to this size is also tried as a number of commands.
const MAX_REPEATS: u64 = 256;
/// The constants that also stand for a number of commands.
pub(in crate::gherkin) const REPEATS: RangeInclusive<u64> = 1..=MAX_REPEATS;
/// The most commands in all sequences that repeat a command.
const REPEATED_COMMANDS: usize = 40_000;
/// The same for the constants of the production code.
const REPEATED_FOR_CODE: usize = 20_000;
/// Above this many commands, their pairs are left to chance.
pub(crate) const MAX_PAIRED: usize = 16;
/// Two numbers are lowered together only in a sequence with at most this many of them.
const RELATED_NUMBERS: usize = 16;

fn input(setup: &Value, commands: &[Value]) -> Value {
    json!({"setup": setup, "commands": commands})
}

pub(crate) fn commands(input: &Value) -> &[Value] {
    input["commands"].as_array().map_or(&[], Vec::as_slice)
}

fn name(command: &Value) -> &str {
    command["name"].as_str().unwrap_or_default()
}

/// Whether `value` is an input of `machine`, for the saved sequences of a corpus.
pub(in crate::gherkin) fn check(machine: &Machine, value: &Value) -> Result<(), String> {
    let object = value.as_object().ok_or("input is not an object")?;
    let (Some(setup), Some(list), 2) = (object.get("setup"), object.get("commands"), object.len())
    else {
        return Err("input must have the fields \"setup\" and \"commands\" and no others".into());
    };
    check_object(&machine.setup, setup, "input.setup")?;
    let list = list.as_array().ok_or("input.commands is not an array")?;
    for (index, command) in list.iter().enumerate() {
        let at = format!("input.commands[{index}]");
        let known = machine
            .commands
            .get(name(command))
            .ok_or_else(|| format!("{at}.name is not a command of the feature"))?;
        if command.as_object().is_none_or(|object| object.len() != 2) {
            return Err(format!(
                "{at} must have the fields \"name\" and \"args\" and no others"
            ));
        }
        check_object(&known.args, &command["args"], &format!("{at}.args"))?;
    }
    Ok(())
}

/// Draws the commands of one sequence. Half of the arguments repeat an earlier one with the same
/// name, or lie next to it, so that keys meet again and clocks move by small steps.
struct Drawer<'a> {
    machine: &'a Machine,
    sampler: Sampler<'a>,
    earlier: BTreeMap<&'a str, Vec<Value>>,
}

impl<'a> Drawer<'a> {
    fn new(machine: &'a Machine, favourites: &'a Favourites, seed: u64) -> Self {
        Self {
            machine,
            sampler: Sampler::new(favourites, seed),
            earlier: BTreeMap::new(),
        }
    }

    fn below(&mut self, limit: u64) -> u64 {
        self.sampler.below(limit)
    }

    fn pick<'v>(&mut self, values: &'v [Value]) -> Option<&'v Value> {
        let index = self.sampler.index(values.len());
        values.get(index)
    }

    /// The setup of a scenario, or a random one.
    fn setup(&mut self, feature: &'a FeatureSpec) -> Value {
        if self.machine.setup.is_empty() {
            return json!({});
        }
        let setups: Vec<Value> = (feature.scenarios.iter())
            .filter_map(|scenario| scenario.input.get("setup").cloned())
            .collect();
        let known = self.pick(&setups).cloned();
        let machine = self.machine;
        match known {
            Some(known) if self.below(2) == 0 => {
                self.remember(&machine.setup, &known);
                known
            }
            _ => self.fields(&machine.setup),
        }
    }

    fn remember(&mut self, fields: &'a Fields, values: &Value) {
        for key in fields.keys() {
            let value = &values[key];
            self.sampler.place(value);
            self.earlier.entry(key).or_default().push(value.clone());
        }
    }

    fn fields(&mut self, fields: &'a Fields) -> Value {
        let mut values = Map::new();
        for (key, ty) in fields {
            let value = self.value(key, ty);
            self.earlier.entry(key).or_default().push(value.clone());
            values.insert(key.clone(), value);
        }
        Value::Object(values)
    }

    fn value(&mut self, key: &str, ty: &KnownWireType) -> Value {
        let earlier = self.earlier.get(key).cloned().unwrap_or_default();
        if self.below(2) == 0
            && let Some(old) = self.pick(&earlier).cloned()
            && check_value(ty, &old, key).is_ok()
        {
            let next = self.near(old.clone());
            // The number next to an end of a range is outside.
            let new = if check_value(ty, &next, key).is_ok() {
                next
            } else {
                old
            };
            self.sampler.place(&new);
            return new;
        }
        self.sampler.value(ty)
    }

    /// `value`, or a number next to it.
    fn near(&mut self, value: Value) -> Value {
        match value.as_u64() {
            Some(number) => json!(self.sampler.near(number)),
            None => value,
        }
    }

    fn command(&mut self, name: &'a str) -> Value {
        let machine = self.machine;
        let args = self.fields(&machine.commands[name].args);
        json!({"name": name, "args": args})
    }

    /// A name, half of the time the one before.
    fn next_name(&mut self, before: Option<&'a str>) -> &'a str {
        let machine = self.machine;
        let names: Vec<&'a str> = machine.commands.keys().map(String::as_str).collect();
        let index = self.sampler.index(names.len());
        match before {
            Some(before) if self.below(3) == 0 => before,
            _ => names[index],
        }
    }
}

/// The sequence that `seed` stands for.
pub(in crate::gherkin) fn sample(
    feature: &FeatureSpec,
    machine: &Machine,
    favourites: &Favourites,
    seed: u64,
) -> Value {
    let mut drawer = Drawer::new(machine, favourites, seed);
    let setup = drawer.setup(feature);
    // Short sequences reach unusual setups often, and long ones reach unusual states.
    let longest = [MAX_COMMANDS, MAX_COMMANDS, 8, 3][drawer.sampler.index(4)];
    let length = 1 + drawer.below(longest);
    let mut before = None;
    let mut commands = Vec::new();
    for _ in 0..length {
        let name = drawer.next_name(before);
        commands.push(drawer.command(name));
        before = Some(name);
    }
    input(&setup, &commands)
}

/// Names in an order in which each pair of commands stands next to each other.
fn paired_names(machine: &Machine) -> Vec<&str> {
    let names: Vec<_> = machine.commands.keys().map(String::as_str).collect();
    if names.len() > MAX_PAIRED {
        return names;
    }
    names
        .iter()
        .flat_map(|first| names.iter().flat_map(move |second| [*first, *second]))
        .collect()
}

/// Sequences that reach every command and every pair of commands, with other arguments each time.
fn paired(feature: &FeatureSpec, machine: &Machine, favourites: &Favourites) -> Vec<Value> {
    const ROUNDS: u64 = 4;
    let names = paired_names(machine);
    let mut found = Vec::new();
    for round in 0..ROUNDS {
        for (index, names) in (0..).zip(names.chunks(48)) {
            let mut drawer = Drawer::new(machine, favourites, (7 + round) << 40 | index);
            let setup = drawer.setup(feature);
            let commands: Vec<_> = names.iter().map(|name| drawer.command(name)).collect();
            found.push(input(&setup, &commands));
        }
    }
    found
}

/// Whether `commands` has every command, and every pair of them side by side where that many are
/// planned.
pub(crate) fn uncovered<'v>(
    machine: &Machine,
    sequences: impl Iterator<Item = &'v Value>,
) -> Option<String> {
    let mut missing: BTreeSet<(&str, Option<&str>)> = BTreeSet::new();
    let names = || machine.commands.keys().map(String::as_str);
    for first in names() {
        missing.insert((first, None));
        if machine.commands.len() <= MAX_PAIRED {
            missing.extend(names().map(|second| (first, Some(second))));
        }
    }
    for sequence in sequences {
        let list = commands(sequence);
        for (index, command) in list.iter().enumerate() {
            missing.remove(&(name(command), None));
            let next = list.get(index + 1).map(name);
            missing.remove(&(name(command), next));
        }
    }
    missing.into_iter().next().map(|(first, second)| {
        second.map_or_else(
            || format!("no sequence runs the command {first:?}"),
            |second| format!("no sequence runs {second:?} right after {first:?}"),
        )
    })
}

/// A copy of `args` with another number or text in each field, so that repeated commands do not
/// all name the same thing.
fn varied(fields: &Fields, args: &Value, index: u64) -> Value {
    let mut args = args.clone();
    for (key, ty) in fields {
        if let Some(range) = NumberRange::of(ty) {
            args[key] = json!(range.after(args[key].as_i64().unwrap_or(0), index));
        } else if matches!(ty, KnownWireType::String) {
            args[key] = json!(format!("k{index}"));
        }
    }
    args
}

/// Repeats each command as often as a constant says, with one more and one less, and runs every
/// command after it. A limit such as "five attempts" shows only then. Also says for each number of
/// commands whether `budget` had room for all of its sequences.
fn repeated(
    feature: &FeatureSpec,
    machine: &Machine,
    constants: &Constants,
    budget: usize,
) -> (Vec<Value>, BTreeMap<u64, bool>) {
    let scenarios = || feature.scenarios.iter();
    let Some(setup) = scenarios().find_map(|scenario| scenario.input.get("setup")) else {
        return Default::default();
    };
    let examples = examples(feature);
    let mut found = Vec::new();
    let mut total = 0;
    let counts = constants.boundaries().into_iter();
    let counts = counts.filter(|&count| (2..=MAX_REPEATS + 1).contains(&count));
    let mut tried: BTreeMap<u64, bool> = counts.map(|count| (count, false)).collect();
    for (&count, done) in &mut tried {
        for (command, example) in &examples {
            let fields = &machine.commands[*command].args;
            for vary in [false, true] {
                if vary && fields.is_empty() {
                    continue;
                }
                let copies = (0..count).map(|index| {
                    let args = &example["args"];
                    let args = if vary {
                        varied(fields, args, index)
                    } else {
                        args.clone()
                    };
                    json!({"name": command, "args": args})
                });
                let others = examples.values().map(|other| (*other).clone());
                let sequence: Vec<_> = copies.chain(others).chain([(*example).clone()]).collect();
                total += sequence.len();
                if total <= budget {
                    found.push(input(setup, &sequence));
                }
            }
        }
        *done = total <= budget;
        if !*done {
            break;
        }
    }
    (found, tried)
}

/// The key of the setup in [`flat`], before those of the commands.
const SETUP: &str = "0";

/// The key of the command `name` at `index` in [`flat`].
fn slot(index: usize, name: &str) -> String {
    format!("{:06}:{name}", index + 1)
}

/// The setup and the arguments of `scenario` as one object, so that values which decide a rule are
/// found in it as in an input without commands.
fn flat(machine: &Machine, scenario: &Value) -> (Fields, Value) {
    let object = |fields: &Fields| KnownWireType::Object {
        type_name: String::new(),
        fields: fields.clone(),
    };
    let mut fields = Fields::from([(SETUP.to_owned(), object(&machine.setup))]);
    let mut values = Map::from_iter([(SETUP.to_owned(), scenario["setup"].clone())]);
    for (index, command) in commands(scenario).iter().enumerate() {
        let name = name(command);
        fields.insert(slot(index, name), object(&machine.commands[name].args));
        values.insert(slot(index, name), command["args"].clone());
    }
    (fields, Value::Object(values))
}

/// The sequence that [`flat`] made one object of.
fn unflat(flat: &Value) -> Value {
    let slots = flat.as_object().into_iter().flatten();
    let commands = slots.filter_map(|(slot, args)| {
        let (_, name) = slot.split_once(':')?;
        Some(json!({"name": name, "args": args}))
    });
    input(&flat[SETUP], &commands.collect::<Vec<_>>())
}

/// Sequences that a rule, a scenario or the model makes likely to show a mistake. `model` holds
/// the constants of the Lean model.
pub(in crate::gherkin) fn guided(
    feature: &FeatureSpec,
    machine: &Machine,
    model: &Constants,
    favourites: &Favourites,
) -> Vec<Value> {
    const NEAR_SCENARIOS: usize = 3_000;
    let mut found = paired(feature, machine, favourites);
    let mut constants = Constants::of_feature(feature);
    constants.merge(model);
    found.extend(repeated(feature, machine, &constants, REPEATED_COMMANDS).0);
    found.extend(range_ends(feature, machine));
    let budget = (NEAR_SCENARIOS / feature.scenarios.len().max(1)).max(20);
    for scenario in &feature.scenarios {
        let scenario = Value::Object(scenario.input.clone());
        let (fields, base) = flat(machine, &scenario);
        let near = near(feature, model, &fields, &base, budget);
        found.extend(near.iter().map(unflat));
    }
    found
}

/// `values` with every number that has a range at one end of it.
fn at_ends(fields: &Fields, values: &Value, upper: bool) -> Value {
    let mut values = values.clone();
    for (key, ty) in fields {
        if let Some(range) = NumberRange::of(ty) {
            values[key] = json!(if upper { range.max } else { range.min });
        }
    }
    values
}

/// Short sequences that repeat one command and then run every command, with the values of the
/// scenarios and with all numbers at an end of their range. A total passes its limit in them.
pub(in crate::gherkin) fn repeated_at_ends(feature: &FeatureSpec, machine: &Machine) -> Vec<Value> {
    const TIMES: [usize; 4] = [2, 3, 5, 10];
    let mut found = Vec::new();
    let Some(setup) = (feature.scenarios.iter()).find_map(|scenario| scenario.input.get("setup"))
    else {
        return found;
    };
    let examples = examples(feature);
    let variants = |fields: &Fields, values: &Value| {
        let ends = [true, false].map(|upper| at_ends(fields, values, upper));
        let [upper, lower] = ends;
        let mut variants = vec![values.clone(), upper, lower];
        variants.dedup();
        variants
    };
    for setup in variants(&machine.setup, setup) {
        for (command, example) in &examples {
            for args in variants(&machine.commands[*command].args, &example["args"]) {
                let command = json!({"name": command, "args": args});
                for times in TIMES {
                    let others = examples.values().map(|other| (*other).clone());
                    let copies = iter::repeat_n(command.clone(), times);
                    found.push(input(&setup, &copies.chain(others).collect::<Vec<_>>()));
                }
            }
        }
    }
    found
}

/// The last use of each command in the scenarios.
fn examples(feature: &FeatureSpec) -> BTreeMap<&str, &Value> {
    (feature.scenarios.iter())
        .filter_map(|scenario| scenario.input.get("commands")?.as_array())
        .flatten()
        .map(|command| (name(command), command))
        .collect()
}

/// The first use of each command, and the first setup, with each number that has a range at the two
/// ends of it.
fn range_ends(feature: &FeatureSpec, machine: &Machine) -> Vec<Value> {
    let mut found = Vec::new();
    if feature.ranges.is_empty() {
        return found;
    }
    let mut seen = BTreeSet::new();
    for scenario in &feature.scenarios {
        let scenario = Value::Object(scenario.input.clone());
        let (mut fields, base) = flat(machine, &scenario);
        fields.retain(|slot, _| {
            let name = slot.split_once(':').map_or(SETUP, |(_, name)| name);
            seen.insert(name.to_owned())
        });
        found.extend(ends_of_fields(&fields, &base).iter().map(unflat));
    }
    found
}

/// Sequences with a constant of the production code in one field, and with commands repeated as
/// often as one says. `known` holds the inputs there are already.
pub(in crate::gherkin) fn from_code(
    feature: &FeatureSpec,
    machine: &Machine,
    code: &Constants,
    known: &[Value],
    report: &mut CodeConstants,
) -> Vec<Value> {
    let scenarios = feature.scenarios.iter();
    let rows: Vec<_> = scenarios
        .map(|case| flat(machine, &case.input.clone().into()))
        .collect();
    let rows: Vec<_> = (rows.iter())
        .map(|(fields, base)| (fields, base.clone()))
        .collect();
    let (mut found, tried) = repeated(feature, machine, code, REPEATED_FOR_CODE);
    let planted = planted_inputs(&rows, code, &[], &tried, report);
    found.extend(planted.iter().map(unflat));
    let mut seen: BTreeSet<String> = known.iter().map(canonical_json).collect();
    found.retain(|input| seen.insert(canonical_json(input)));
    report.inputs = found.len();
    found
}

/// Inputs that the oracle has to refuse.
pub(in crate::gherkin) fn invalid(feature: &FeatureSpec, machine: &Machine) -> Vec<String> {
    let base = Value::Object(feature.scenarios[0].input.clone());
    let mut found = vec![json!([]), json!({})];
    let mut change = |change: &dyn Fn(&mut Value)| {
        let mut copy = base.clone();
        change(&mut copy);
        found.push(copy);
    };
    change(&|input| input["__unexpected"] = Value::Null);
    change(&|input| input["commands"] = json!({}));
    change(&|input| input["commands"][0]["name"] = json!("__unknown"));
    change(&|input| input["commands"][0]["args"]["__unexpected"] = Value::Null);
    change(&|input| input["commands"][0]["__unexpected"] = Value::Null);
    change(&|input| input["setup"]["__unexpected"] = Value::Null);
    for (key, ty) in &machine.setup {
        for wrong in super::super::harness::wrong_values(ty) {
            change(&|input| input["setup"][key] = wrong.clone());
        }
    }
    for (index, command) in commands(&base).iter().enumerate() {
        let Some(known) = machine.commands.get(name(command)) else {
            continue;
        };
        for (key, ty) in &known.args {
            for wrong in super::super::harness::wrong_values(ty) {
                change(&|input| input["commands"][index]["args"][key] = wrong.clone());
            }
        }
    }
    found.iter().map(Value::to_string).collect()
}

/// `input` without the commands after the first one whose step differs.
pub(crate) fn cut(input: &Value, expected: &Value, actual: &Value) -> Option<Value> {
    let list = commands(input);
    let steps = |value: &Value| value["steps"].as_array().cloned().unwrap_or_default();
    let (expected, actual) = (steps(expected), steps(actual));
    if actual.is_empty() {
        return None;
    }
    let same = expected
        .iter()
        .zip(&actual)
        .take_while(|(one, other)| one == other);
    let end = same.count() + 1;
    (end < list.len()).then(|| self::input(&input["setup"], &list[..end]))
}

/// Every number in `value` by its JSON pointer.
fn numbers(value: &Value, path: &str, found: &mut Vec<(String, i64)>) {
    match value {
        Value::Number(number) => {
            found.extend(number.as_i64().map(|number| (path.to_owned(), number)));
        }
        Value::Array(items) => {
            for (index, item) in items.iter().enumerate() {
                numbers(item, &format!("{path}/{index}"), found);
            }
        }
        Value::Object(fields) => {
            for (key, field) in fields {
                numbers(field, &format!("{path}/{key}"), found);
            }
        }
        _ => {}
    }
}

/// `input` with two numbers lowered by the same amount. A mistake at `later = earlier + limit`
/// stays only while they move together.
fn lowered<'a>(machine: &'a Machine, input: &'a Value) -> impl Iterator<Item = Value> + 'a {
    let mut found = Vec::new();
    numbers(input, "", &mut found);
    if found.len() > RELATED_NUMBERS {
        found.clear();
    }
    let pairs: Vec<_> = (0..found.len())
        .flat_map(|first| (first + 1..found.len()).map(move |second| (first, second)))
        .collect();
    let input = input.clone();
    pairs.into_iter().flat_map(move |(first, second)| {
        let ((one, small), (other, large)) = (found[first].clone(), found[second].clone());
        let input = input.clone();
        let most = u64::try_from(small.min(large)).unwrap_or(0);
        halves(most).filter_map(move |step| {
            let step = i64::try_from(step).ok()?;
            let mut copy = input.clone();
            *copy.pointer_mut(&one)? = json!(small - step);
            *copy.pointer_mut(&other)? = json!(large - step);
            // Both have to stay in their ranges.
            check(machine, &copy).is_ok().then_some(copy)
        })
    })
}

/// The sequences one step simpler than `input`: fewer commands first, then simpler arguments.
pub(in crate::gherkin) fn simpler<'a>(
    machine: &'a Machine,
    value: &'a Value,
) -> Box<dyn Iterator<Item = Value> + 'a> {
    let list = commands(value);
    let setup = &value["setup"];
    let fewer = shorter(list.to_vec())
        .filter(|rest| !rest.is_empty())
        .map(move |rest| input(setup, &rest));
    let Some(values) = setup.as_object() else {
        return Box::new(iter::empty());
    };
    let setups = simpler_objects(&machine.setup, values).map(move |setup| input(&setup, list));
    let changed = list.iter().enumerate().flat_map(move |(index, command)| {
        let known = machine.commands.get(name(command));
        let args = command["args"].as_object();
        known.zip(args).into_iter().flat_map(move |(known, args)| {
            simpler_objects(&known.args, args).map(move |args| {
                let mut copy = list.to_vec();
                copy[index]["args"] = args;
                input(setup, &copy)
            })
        })
    });
    Box::new(
        fewer
            .chain(setups)
            .chain(changed)
            .chain(lowered(machine, value)),
    )
}

/// Whether the compared `inputs` leave a command, a pair of commands or long sequences out.
pub(crate) fn gap<'v>(machine: &Machine, inputs: impl Iterator<Item = &'v str>) -> Option<String> {
    const LONG: usize = 10;
    const LONG_SEQUENCES: usize = 100;
    let inputs: Vec<Value> = inputs
        .filter_map(|input| serde_json::from_str(input).ok())
        .collect();
    let long = (inputs.iter()).filter(|input| commands(input).len() >= LONG);
    let long = long.count();
    let fewest =
        few_setups(machine).map_or(LONG_SEQUENCES, |setups| LONG_SEQUENCES.min(30 * setups));
    uncovered(machine, inputs.iter()).or_else(|| {
        (long < fewest).then(|| {
            format!(
                "it needs at least {fewest} sequences with {LONG} commands or more, found {long}"
            )
        })
    })
}

/// The number of setups when the feature has one command, and that can take only one value for each
/// argument. Its sequences differ only in their length and their setup, and a run reaches most of the
/// 50 lengths.
fn few_setups(machine: &Machine) -> Option<usize> {
    let plain = |command: &super::Command| sampled_domain_size(&command.args) == 1;
    let is_one = machine.commands.len() == 1 && machine.commands.values().all(plain);
    is_one.then(|| sampled_domain_size(&machine.setup))
}

/// The fewest distinct sequences that a suite has to compare.
pub(in crate::gherkin) fn distinct_floor(machine: &Machine) -> usize {
    few_setups(machine).map_or(200, |setups| (40 * setups).min(200))
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::super::super::sampler::{sample_input, simpler_inputs};
    use super::super::super::{harness, inputs, parse_feature};
    use super::*;

    const LEASE: &str = include_str!("../../../tests/fixtures/stateful/lease.feature");

    fn lease() -> FeatureSpec {
        parse_feature(Some("02-lease"), LEASE).unwrap()
    }

    fn sampled(feature: &FeatureSpec, count: u64) -> Vec<Value> {
        let guide = Constants::of_feature(feature).guide(&[]);
        let favourites = inputs::favourites(&guide);
        (0..count)
            .map(|seed| sample_input(feature, &favourites, seed))
            .collect()
    }

    fn reached(feature: &FeatureSpec) -> Vec<Value> {
        let machine = feature.machine.as_ref().unwrap();
        let favourites = inputs::favourites(&Constants::of_feature(feature).guide(&[]));
        guided(feature, machine, &Constants::default(), &favourites)
    }

    #[test]
    fn sampled_sequences_are_valid_distinct_and_long_enough() {
        let feature = lease();
        let machine = feature.machine.as_ref().unwrap();
        let all = sampled(&feature, 1_000);
        for value in &all {
            check(machine, value).unwrap();
        }
        let distinct: BTreeSet<_> = all.iter().map(Value::to_string).collect();
        assert!(distinct.len() > 900, "{}", distinct.len());
        let texts: Vec<_> = distinct.iter().map(String::as_str).collect();
        assert_eq!(gap(machine, texts.into_iter()), None);
        // The same client comes back, and so does the same time.
        let again = all.iter().filter(|value| {
            let list = commands(value);
            let clients: BTreeSet<_> = list
                .iter()
                .map(|command| &command["args"]["client"])
                .map(Value::to_string)
                .collect();
            clients.len() < list.len()
        });
        assert!(again.count() > 600);
    }

    #[test]
    fn a_feature_with_one_command_without_values_reaches_its_floors() {
        for given in [
            "",
            "Given fast is false",
            "Given fast is false and safe is true",
        ] {
            let text = format!(
                "@slug(01-counter)\n@stateful\nFeature: Counter\n\n  Rule: Each ticket is one more\n\n    Scenario: One\n      {given}\n      When next\n      Then ticket is 1\n"
            );
            let feature = parse_feature(Some("01-counter"), &text).unwrap();
            let machine = feature.machine.as_ref().unwrap();
            let all = sampled(&feature, 1_000);
            let distinct: BTreeSet<_> = all.iter().map(Value::to_string).collect();
            assert!(distinct.len() >= distinct_floor(machine), "{given}");
            assert_eq!(gap(machine, distinct.iter().map(String::as_str)), None);
            let short = distinct.iter().take(20).map(String::as_str);
            assert!(gap(machine, short).is_some(), "{given}");
        }
    }

    #[test]
    fn guided_sequences_alone_reach_every_pair_and_count() {
        let feature = lease();
        let machine = feature.machine.as_ref().unwrap();
        let all = reached(&feature);
        assert_eq!(uncovered(machine, all.iter()), None);
        for value in &all {
            check(machine, value).unwrap();
        }
        // The ttl of 30 could also be a number of attempts.
        let longest = |name: &str| {
            let runs = all.iter().map(|value| {
                commands(value)
                    .iter()
                    .take_while(|command| super::name(command) == name)
                    .count()
            });
            runs.collect::<BTreeSet<_>>()
        };
        for count in [29, 30, 31] {
            assert!(
                longest("release").iter().any(|&run| run >= count),
                "{count}"
            );
        }
        assert!(all.len() < 8_000, "{}", all.len());
    }

    #[test]
    fn what_no_sequence_runs_is_named() {
        let feature = lease();
        let machine = feature.machine.as_ref().unwrap();
        let sequence = |names: &[&str]| {
            let list = names.iter().map(|name| json!({"name": name, "args": {}}));
            json!({"setup": {}, "commands": list.collect::<Vec<_>>()})
        };
        let one = sequence(&["acquire", "acquire"]);
        let text = uncovered(machine, [&one].into_iter()).unwrap();
        assert_eq!(text, "no sequence runs \"release\" right after \"acquire\"");
        let two = sequence(&["acquire", "acquire", "release", "release"]);
        let text = uncovered(machine, [&two].into_iter()).unwrap();
        assert_eq!(text, "no sequence runs \"acquire\" right after \"release\"");
        let three = sequence(&["release", "acquire"]);
        assert_eq!(uncovered(machine, [&two, &three].into_iter()), None);
        let short = [two.to_string(), three.to_string()];
        let text = gap(machine, short.iter().map(String::as_str)).unwrap();
        assert!(
            text.contains("at least 100 sequences with 10 commands"),
            "{text}"
        );
    }

    /// A lease that never ends shows after two commands, wherever it was found.
    #[test]
    fn a_long_sequence_gets_as_short_as_the_mistake_allows() {
        let feature = lease();
        let fails = |value: &Value| {
            let ttl = value["setup"]["ttl"].as_u64().unwrap();
            let mut held: Option<(String, u64)> = None;
            commands(value).iter().any(|command| {
                let client = command["args"]["client"].to_string();
                if super::name(command) == "release" {
                    held = held.take().filter(|(holder, _)| *holder != client);
                    return false;
                }
                let now = command["args"]["now"].as_u64().unwrap();
                match &held {
                    Some((holder, since)) if *holder != client => now >= since + ttl,
                    _ => {
                        held = Some((client, now));
                        false
                    }
                }
            })
        };
        let mut found = 0;
        for mut value in sampled(&feature, 200) {
            if !fails(&value) {
                continue;
            }
            found += 1;
            loop {
                let next = simpler_inputs(&feature, &value)
                    .take(5_000)
                    .find(|next| fails(next));
                let Some(next) = next else { break };
                value = next;
            }
            assert_eq!(commands(&value).len(), 2, "{value}");
            assert_eq!(value["setup"]["ttl"], 0, "{value}");
        }
        assert!(found > 20, "{found}");
    }

    #[test]
    fn a_failing_sequence_ends_with_the_step_that_differs() {
        let list = [
            json!({"name": "a"}),
            json!({"name": "b"}),
            json!({"name": "c"}),
        ];
        let value = input(&json!({}), &list);
        let steps = |values: &[u64]| json!({"steps": values});
        let shorter = cut(&value, &steps(&[1, 2, 3]), &steps(&[1, 9, 3])).unwrap();
        assert_eq!(commands(&shorter).len(), 2);
        assert_eq!(cut(&value, &steps(&[1, 2, 3]), &steps(&[1, 2, 9])), None);
        assert_eq!(cut(&value, &steps(&[1, 2, 3]), &json!("panicked: x")), None);
    }

    const RANGED: &str = "@slug(03-meter)
@stateful
@int(shift) @range(limit, 10..5000) @range(shift, -720..-20) @range(day, 1..7) @range(total, 0..90)
Feature: Meter

  Rule: The total never passes 90

    Scenario: One
      Given limit is 60
      When enter
      And add: shift is -30 and day is 7
      Then total is 7
      And add: shift is -40 and day is 1
      Then total is 8
    Scenario: Two
      Given limit is 70
      When read: day is 2
      Then total is 0
";

    #[test]
    fn numbers_stay_in_their_ranges_and_reach_both_ends() {
        let text = RANGED.replace("      And add", "      When add");
        let feature = parse_feature(Some("03-meter"), &text).unwrap();
        let machine = feature.machine.as_ref().unwrap();
        let sides = |name: &str| (feature.ranges[name].input, feature.ranges[name].output);
        assert_eq!(sides("limit"), (true, false));
        assert_eq!(sides("total"), (false, true));

        let code = Constants::for_tests(&[4, 300, 90_000]);
        let mut report = CodeConstants::default();
        let guided = reached(&feature);
        let planted = from_code(&feature, machine, &code, &guided, &mut report);
        let sampled = sampled(&feature, 1_000);
        for value in guided.iter().chain(&planted).chain(&sampled) {
            check(machine, value).unwrap();
        }
        let args = |values: &[Value], name: &str, key: &str| -> BTreeSet<i64> {
            let commands = values.iter().flat_map(commands);
            let named = commands.filter(|command| super::name(command) == name);
            named
                .filter_map(|command| command["args"][key].as_i64())
                .collect()
        };
        for values in [&guided, &sampled] {
            for (name, key, min, max) in [
                ("add", "shift", -720, -20),
                ("add", "day", 1, 7),
                ("read", "day", 1, 7),
            ] {
                let found = args(values, name, key);
                assert_eq!((found.first(), found.last()), (Some(&min), Some(&max)));
            }
            let limits: BTreeSet<_> = (values.iter())
                .filter_map(|value| value["setup"]["limit"].as_i64())
                .collect();
            assert_eq!((limits.first(), limits.last()), (Some(&10), Some(&5000)));
        }

        // Also a simpler sequence stays inside, and the simplest one has the numbers closest to zero.
        for value in sampled.iter().take(200) {
            for simpler in simpler_inputs(&feature, value).take(300) {
                check(machine, &simpler).unwrap();
            }
        }
        let fails = |value: &Value| {
            let mut entered = false;
            commands(value).iter().any(|command| {
                entered |= super::name(command) == "enter";
                entered && super::name(command) == "add"
            })
        };
        let mut value = sampled.into_iter().find(fails).unwrap();
        loop {
            let next = simpler_inputs(&feature, &value).find(fails);
            let Some(next) = next else { break };
            value = next;
        }
        let shortest = json!({"setup": {"limit": 10}, "commands": [
            {"name": "enter", "args": {}}, {"name": "add", "args": {"day": 1, "shift": -20}}
        ]});
        assert_eq!(value, shortest);
    }

    #[test]
    fn constants_of_the_code_give_values_and_numbers_of_commands() {
        let text = "@slug(04-login)
@stateful
Feature: Login

  Rule: The account locks

    Scenario: One
      When login: correct is false
      Then allowed is false
";
        let feature = parse_feature(Some("04-login"), text).unwrap();
        let machine = feature.machine.as_ref().unwrap();
        let mut report = CodeConstants::default();
        let code = Constants::for_tests(&[7, 100_000]);
        let found = from_code(&feature, machine, &code, &[], &mut report);
        let lengths: BTreeSet<_> = found.iter().map(|value| commands(value).len()).collect();
        // One more than each count, for the command after them and the last one.
        assert_eq!(lengths, BTreeSet::from([8, 9, 10]));
        assert_eq!((report.numbers, report.fit_no_field), (1, 1));
        assert_eq!((report.left_out, report.partly_tried), (0, 0));
        assert_eq!(report.inputs, found.len());

        let feature = lease();
        let machine = feature.machine.as_ref().unwrap();
        let known = reached(&feature);
        let code = Constants::for_tests(&[777]);
        let mut report = CodeConstants::default();
        let found = from_code(&feature, machine, &code, &known, &mut report);
        assert_eq!((report.numbers, report.partly_tried), (1, 0));
        let has = |test: &dyn Fn(&Value) -> bool| found.iter().any(test);
        assert!(has(&|value| value["setup"]["ttl"] == 777));
        assert!(has(&|value| commands(value)[0]["args"]["now"] == 777));
        assert!(found.iter().all(|value| !known.contains(value)));

        // What the budget has no room for is counted.
        let many: Vec<u64> = (1..=100).map(|index| 100 + index).collect();
        let mut report = CodeConstants::default();
        from_code(
            &parse_feature(Some("04-login"), text).unwrap(),
            parse_feature(Some("04-login"), text)
                .unwrap()
                .machine
                .as_ref()
                .unwrap(),
            &Constants::for_tests(&many),
            &[],
            &mut report,
        );
        assert!(report.left_out > 0 && report.numbers > 0, "{report:?}");
        assert_eq!(report.left_out + report.numbers, 100, "{report:?}");
    }

    #[test]
    fn saved_sequences_have_to_fit_the_feature() {
        let feature = lease();
        let machine = feature.machine.as_ref().unwrap();
        for text in harness::invalid_inputs(&feature) {
            let value: Value = serde_json::from_str(&text).unwrap();
            assert!(check(machine, &value).is_err(), "{text}");
        }
    }
}
