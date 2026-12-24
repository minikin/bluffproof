//! The inputs `bluffproof verify` makes every parity suite compare: saved failing inputs, and
//! inputs at the constants of the Lean model, the theorem statements, the feature and the code.

pub(crate) mod code;
mod guided;
mod search;
pub(super) use guided::{near, planted_inputs};

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::io::ErrorKind;
use std::path::Path;

use serde_json::{Value, json};

use self::code::{CodeConstants, CodeReader};
use super::harness::exhaustive_inputs;
use super::machine::sequences;
use super::ranges::NumberRange;
use super::sampler::Favourites;
use super::{FeatureSpec, Fields, KnownWireType};
use crate::verify::canonical_json;
pub(crate) use search::{Samples, samples};

const MAX_SAFE_NAT: u64 = 9_007_199_254_740_991;

/// Number and String literals that decide what a model does.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Constants {
    nats: BTreeSet<u64>,
    strings: BTreeSet<String>,
}

impl Constants {
    #[cfg(test)]
    pub(super) fn for_tests(nats: &[u64]) -> Self {
        Self {
            nats: nats.iter().copied().collect(),
            ..Self::default()
        }
    }

    /// The numbers in the rule titles.
    fn of_rules(feature: &FeatureSpec) -> Self {
        let nats = feature.rules.iter().flat_map(|rule| numbers_in(rule));
        Self {
            nats: nats.collect(),
            ..Self::default()
        }
    }

    /// The numbers in the rule titles, and the numbers and strings in the scenario rows.
    pub(super) fn of_feature(feature: &FeatureSpec) -> Self {
        let mut found = Self::of_rules(feature);
        for scenario in &feature.scenarios {
            if feature.machine.is_some() {
                found.add_sequence(scenario);
                continue;
            }
            for value in scenario.input.values().chain(scenario.output.values()) {
                found.add(value);
            }
        }
        found
    }

    /// The numbers and texts of a sequence, without the names of its commands.
    fn add_sequence(&mut self, scenario: &super::Scenario) {
        let list = |values: &serde_json::Map<String, Value>, key: &str| {
            values
                .get(key)
                .and_then(Value::as_array)
                .cloned()
                .unwrap_or_default()
        };
        self.add(&scenario.input["setup"]);
        for command in list(&scenario.input, "commands") {
            self.add(&command["args"]);
        }
        for step in list(&scenario.output, "steps") {
            self.add(&step);
        }
    }

    fn add(&mut self, value: &Value) {
        match value {
            Value::Number(number) => {
                let size = number.as_i64().map(i64::unsigned_abs);
                self.nats.extend(size.or_else(|| number.as_u64()));
            }
            Value::String(text) => {
                self.strings.insert(text.clone());
            }
            Value::Array(items) => items.iter().for_each(|item| self.add(item)),
            Value::Object(fields) => fields.values().for_each(|field| self.add(field)),
            Value::Null | Value::Bool(_) => {}
        }
    }

    pub(super) fn merge(&mut self, other: &Self) {
        self.nats.extend(&other.nats);
        self.strings.extend(other.strings.iter().cloned());
    }

    /// Every constant is kept as its magnitude, and an Int field tries both signs. Each one with the numbers on both sides of it.
    pub(super) fn boundaries(&self) -> BTreeSet<u64> {
        self.nats
            .iter()
            .flat_map(|&nat| [nat.checked_sub(1), Some(nat), nat.checked_add(1)])
            .flatten()
            .filter(|&nat| nat <= MAX_SAFE_NAT)
            .collect()
    }

    /// What a parity test reads: the inputs to compare first, and the values to favour.
    pub(super) fn guide(&self, inputs: &[Value]) -> Value {
        json!({"inputs": inputs, "nats": self.boundaries(), "strings": self.strings})
    }
}

/// The whole numbers in `text`, with `,` and `_` read as separators inside a number.
fn numbers_in(text: &str) -> Vec<u64> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    let mut index = 0;
    while index < bytes.len() {
        if !bytes[index].is_ascii_digit() {
            index += 1;
            continue;
        }
        let mut digits = String::new();
        while let Some(&byte) = bytes.get(index) {
            let group = bytes[index + 1..]
                .iter()
                .take_while(|next| next.is_ascii_digit())
                .count();
            if byte.is_ascii_digit() {
                digits.push(char::from(byte));
            } else if !(byte == b'_' && group > 0 || byte == b',' && group == 3) {
                break;
            }
            index += 1;
        }
        found.extend(digits.parse::<u64>().ok());
    }
    found
}

/// The guided inputs of each selected feature that is sampled rather than enumerated.
#[derive(Debug, Default)]
pub(crate) struct ParityInputs {
    guides: BTreeMap<String, Value>,
    required: BTreeMap<String, Vec<String>>,
    failed_seeds: BTreeMap<String, u32>,
    /// What the production code of each feature added.
    pub(crate) code: Vec<CodeConstants>,
}

impl ParityInputs {
    pub(crate) fn plan(
        root: &Path,
        features: &[FeatureSpec],
        all_slugs: &[String],
        extract: impl FnOnce(&[&FeatureSpec]) -> Result<BTreeMap<String, Constants>, String>,
    ) -> Result<Self, String> {
        check_corpus_files(root, all_slugs)?;
        let mut saved = BTreeMap::new();
        for feature in features {
            saved.insert(feature.slug.as_str(), read_corpus(root, feature)?);
        }
        let sampled: Vec<_> = features
            .iter()
            .filter(|feature| exhaustive_inputs(feature).is_none())
            .collect();
        let mut planned = Self::default();
        if sampled.is_empty() {
            return Ok(planned);
        }
        let models = extract(&sampled)?;
        let mut reader = CodeReader::new(root);
        for feature in sampled {
            let model = models.get(&feature.module).ok_or_else(|| {
                format!("the Lean model constants of {} are missing", feature.module)
            })?;
            let mut constants = Constants::of_feature(feature);
            constants.merge(model);
            let mut inputs = saved.remove(feature.slug.as_str()).unwrap_or_default();
            inputs.extend(guided_for(feature, model, &constants));
            let (code, mut report) = reader.read(root, feature, &constants);
            inputs.extend(match &feature.machine {
                Some(machine) => {
                    sequences::from_code(feature, machine, &code, &inputs, &mut report)
                }
                None => guided::code_inputs(feature, &code, &inputs, &mut report),
            });
            // Without a file to read, as for a feature that only Go tests, there is nothing to say.
            if report.files + report.skipped_files > 0 {
                planned.code.push(report);
            }
            planned.required.insert(
                feature.slug.clone(),
                inputs.iter().map(canonical_json).collect(),
            );
            planned
                .guides
                .insert(feature.slug.clone(), constants.guide(&inputs));
        }
        Ok(planned)
    }

    /// The file named by `BLUFFPROOF_PARITY_INPUTS`: a JSON object with one guide per feature
    /// slug, each on its own line. A generated Rust test reads only the line of its own spec,
    /// because its parser knows only the types of that spec.
    pub(crate) fn file(&self) -> String {
        let lines: Vec<_> = self
            .guides
            .iter()
            .map(|(slug, guide)| format!("{}:{guide}", json!(slug)))
            .collect();
        format!("{{\n{}\n}}\n", lines.join(",\n"))
    }

    /// The canonical JSON of each input a suite for `slug` must compare.
    pub(crate) fn required(&self, slug: &str) -> &[String] {
        self.required.get(slug).map_or(&[], Vec::as_slice)
    }

    /// Repeats the random inputs of the last run for each feature that failed in it.
    pub(crate) fn repeat_failed(mut self, root: &Path) -> Self {
        self.failed_seeds = failed_seeds(root);
        // An adapter gets every input of the other features anyway.
        let sampled = &self.required;
        self.failed_seeds
            .retain(|slug, _| sampled.contains_key(slug));
        self
    }

    /// The seed of the last run, if an adapter of the feature failed in it.
    pub(crate) fn failed_seed(&self, slug: &str) -> Option<u32> {
        self.failed_seeds.get(slug).copied()
    }

    /// The values that random inputs of `feature` should often hold.
    pub(crate) fn favourites(&self, feature: &FeatureSpec) -> Favourites {
        let own;
        let guide = if let Some(guide) = self.guides.get(&feature.slug) {
            guide
        } else {
            own = Constants::of_feature(feature).guide(&[]);
            &own
        };
        favourites(guide)
    }

    #[cfg(test)]
    pub(crate) fn with_required(slug: &str, inputs: &[&str]) -> Self {
        let inputs = inputs.iter().map(|input| (*input).to_owned());
        Self {
            required: BTreeMap::from([(slug.to_owned(), inputs.collect())]),
            ..Self::default()
        }
    }

    #[cfg(test)]
    pub(super) fn check(feature: &FeatureSpec, input: &Value) -> Result<(), String> {
        check_input(feature, input)
    }
}

/// Inputs, or sequences of commands, at the constants of the model. `all` holds those of the feature
/// too.
fn guided_for(feature: &FeatureSpec, model: &Constants, all: &Constants) -> Vec<Value> {
    match &feature.machine {
        Some(machine) => sequences::guided(feature, machine, model, &favourites(&all.guide(&[]))),
        None => guided::guided_inputs(feature, model),
    }
}

pub(super) fn favourites(guide: &Value) -> Favourites {
    let list = |key: &str| guide[key].as_array().into_iter().flatten();
    Favourites {
        nats: list("nats").filter_map(Value::as_u64).collect(),
        strings: list("strings")
            .filter_map(|text| text.as_str().map(str::to_owned))
            .collect(),
    }
}

fn check_input(feature: &FeatureSpec, input: &Value) -> Result<(), String> {
    match &feature.machine {
        Some(machine) => sequences::check(machine, input),
        None => check_object(&feature.input, input, "input"),
    }
}

/// Reads the constants of the compiled modules of `features`. `extract` runs `model_constants.lean`
/// on the module names. Any failure is an error, because parity without the model's constants would miss
/// the bugs next to them.
pub(crate) fn model_constants(
    features: &[&FeatureSpec],
    extract: impl FnOnce(&[String]) -> Result<String, String>,
) -> Result<BTreeMap<String, Constants>, String> {
    #[derive(serde::Deserialize)]
    struct Row {
        module: String,
        nats: Vec<u64>,
        strings: Vec<String>,
    }
    let failed = |detail: &str| {
        format!(
            "Could not read the constants of the Lean model, which parity needs to choose its inputs:\n{detail}"
        )
    };
    let modules: Vec<String> = features
        .iter()
        .map(|feature| format!("Specs.{}", feature.module))
        .collect();
    let stdout = extract(&modules).map_err(|err| failed(&err))?;
    let mut found = BTreeMap::new();
    for line in stdout.lines() {
        let row: Row = serde_json::from_str(line)
            .map_err(|err| failed(&format!("unexpected output {line:?}: {err}")))?;
        let module = row.module.strip_prefix("Specs.").unwrap_or(&row.module);
        found.insert(
            module.to_owned(),
            Constants {
                nats: row.nats.into_iter().collect(),
                strings: row.strings.into_iter().collect(),
            },
        );
    }
    for feature in features {
        if !found.contains_key(&feature.module) {
            return Err(failed(&format!("no output for Specs.{}", feature.module)));
        }
    }
    Ok(found)
}

const CORPUS: &str = "specs/corpus";

pub(crate) fn corpus_file(slug: &str) -> String {
    format!("{CORPUS}/{slug}.jsonl")
}

/// Refuses a corpus that would be ignored: a link, or a file no feature owns.
fn check_corpus_files(root: &Path, all_slugs: &[String]) -> Result<(), String> {
    let directory = root.join(CORPUS);
    match fs::symlink_metadata(&directory) {
        Ok(meta) if meta.is_dir() => {}
        Ok(_) => {
            return Err(format!(
                "{CORPUS} must be a directory, not a file or a link"
            ));
        }
        Err(err) if matches!(err.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => {
            return Ok(());
        }
        Err(err) => return Err(format!("reading {CORPUS}: {err}")),
    }
    let entries = fs::read_dir(&directory).map_err(|err| format!("reading {CORPUS}: {err}"))?;
    for entry in entries {
        let name = entry
            .map_err(|err| format!("reading {CORPUS}: {err}"))?
            .file_name();
        let name = name.to_string_lossy();
        if let Some(stem) = name.strip_suffix(".jsonl")
            && !all_slugs.iter().any(|slug| slug == stem)
        {
            return Err(format!(
                "{CORPUS}/{name} holds failing inputs for {stem:?}, but no feature has that slug. Rename the file after the feature's new slug, or delete it with the feature."
            ));
        }
    }
    Ok(())
}

/// The saved failing inputs of `feature`, in file order.
fn read_corpus(root: &Path, feature: &FeatureSpec) -> Result<Vec<Value>, String> {
    let name = corpus_file(&feature.slug);
    let path = root.join(&name);
    match fs::symlink_metadata(&path) {
        Ok(meta) if meta.is_file() => {}
        Ok(_) => return Err(format!("{name} must be a regular file")),
        Err(err) if matches!(err.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => {
            return Ok(Vec::new());
        }
        Err(err) => return Err(format!("reading {name}: {err}")),
    }
    let source = fs::read_to_string(&path).map_err(|err| format!("reading {name}: {err}"))?;
    let mut inputs = Vec::new();
    for (index, line) in source.lines().enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        let input = serde_json::from_str(line)
            .map_err(|err| err.to_string())
            .and_then(|input| check_input(feature, &input).map(|()| input))
            .map_err(|err| {
                format!(
                    "{name} line {} is not an input of this feature: {err}. Correct the line, or delete it if the feature no longer accepts it.",
                    index + 1
                )
            })?;
        inputs.push(input);
    }
    Ok(inputs)
}

pub(super) fn check_object(fields: &Fields, value: &Value, at: &str) -> Result<(), String> {
    let Value::Object(object) = value else {
        return Err(format!("{at} is not an object"));
    };
    if let Some(extra) = object.keys().find(|key| !fields.contains_key(*key)) {
        return Err(format!("{at} has an unknown field {extra:?}"));
    }
    for (key, ty) in fields {
        let field = object
            .get(key)
            .ok_or_else(|| format!("{at} has no field {key:?}"))?;
        check_value(ty, field, &format!("{at}.{key}"))?;
    }
    Ok(())
}

fn check_items(element: &KnownWireType, value: &Value, at: &str) -> Result<(), String> {
    let items = value
        .as_array()
        .ok_or_else(|| format!("{at} is not an array"))?;
    for (index, item) in items.iter().enumerate() {
        check_value(element, item, &format!("{at}[{index}]"))?;
    }
    Ok(())
}

fn check_range(range: NumberRange, value: &Value, at: &str) -> Result<(), String> {
    let inside = matches!(value, Value::Number(number) if super::is_safe_int(number))
        && (value.as_i64()).is_some_and(|number| range.contains(number.into()));
    if inside {
        return Ok(());
    }
    Err(format!(
        "{at} is not a whole number in its range {range}, both ends included"
    ))
}

pub(super) fn check_value(ty: &KnownWireType, value: &Value, at: &str) -> Result<(), String> {
    let (matches, wanted) = match ty {
        KnownWireType::Nat => (
            value.as_u64().is_some_and(|nat| nat <= MAX_SAFE_NAT),
            "a whole number up to 9007199254740991",
        ),
        KnownWireType::Int => (
            matches!(value, Value::Number(number) if super::is_safe_int(number)),
            "a whole number from -9007199254740991 to 9007199254740991",
        ),
        KnownWireType::Ranged { range, .. } => return check_range(*range, value, at),
        KnownWireType::Option(_) if value.is_null() => return Ok(()),
        KnownWireType::Option(inner) => return check_value(inner, value, at),
        KnownWireType::Bool => (value.is_boolean(), "true or false"),
        KnownWireType::String => (value.is_string(), "a string"),
        KnownWireType::Enum { variants, .. } => (
            value
                .as_str()
                .is_some_and(|text| variants.iter().any(|variant| variant == text)),
            "one of the enum values",
        ),
        KnownWireType::Object { fields, .. } => return check_object(fields, value, at),
        KnownWireType::Array(element) => return check_items(element, value, at),
    };
    if matches {
        Ok(())
    } else {
        Err(format!("{at} is not {wanted}"))
    }
}

/// The seeds of features whose last run failed. An adapter gets the same inputs again until it
/// passes, because a failure can depend on more inputs than the saved ones.
const FAILED_SEEDS: &str = "formal/.lake/bluffproof/failed-seeds.json";

fn failed_seeds(root: &Path) -> BTreeMap<String, u32> {
    // Without a readable file, the next inputs are as random as those of any other run.
    let text = fs::read(root.join(FAILED_SEEDS)).unwrap_or_default();
    let kept: BTreeMap<String, Value> = serde_json::from_slice(&text).unwrap_or_default();
    kept.into_iter()
        .filter_map(|(slug, seed)| Some((slug, u32::try_from(seed.as_u64()?).ok()?)))
        .collect()
}

/// Notes the seed of each feature that failed, and forgets the one of a feature that passed with it.
pub(crate) fn remember_seeds<'a>(
    root: &Path,
    ran: impl Iterator<Item = (&'a String, &'a (u32, bool))> + Clone,
) -> Result<(), String> {
    let old = failed_seeds(root);
    let mut seeds = old.clone();
    for (slug, (seed, _)) in ran.clone().filter(|(_, (_, passed))| *passed) {
        if seeds.get(slug) == Some(seed) {
            seeds.remove(slug);
        }
    }
    let failed = ran.filter(|(_, (_, passed))| !passed);
    seeds.extend(failed.map(|(slug, (seed, _))| (slug.clone(), *seed)));
    if seeds == old {
        return Ok(());
    }
    let text = json!(seeds).to_string();
    crate::agents::write_in_project(root, Path::new(FAILED_SEEDS), text.as_bytes())
}

/// Adds the failing `inputs` a suite reported to the feature's corpus, and returns the note for
/// the report. Only a failed run saves inputs, so a run that passes never changes `specs/`.
/// Existing lines are never changed or removed.
pub(crate) fn save_failing_inputs(
    root: &Path,
    feature: &FeatureSpec,
    inputs: &[Value],
) -> Result<String, String> {
    if exhaustive_inputs(feature).is_some() {
        return Ok("Every run already compares each input of this feature.".into());
    }
    let name = corpus_file(&feature.slug);
    let mut known: BTreeSet<String> = read_corpus(root, feature)?
        .iter()
        .map(canonical_json)
        .collect();
    let mut added = String::new();
    for input in inputs {
        check_input(feature, input)?;
        let line = canonical_json(input);
        if known.insert(line.clone()) {
            let _ = writeln!(added, "{line}");
        }
    }
    if added.is_empty() {
        return Ok(format!("The failing input is already in {name}."));
    }
    let path = root.join(&name);
    if fs::read(&path).is_ok_and(|old| !old.is_empty() && !old.ends_with(b"\n")) {
        added.insert(0, '\n');
    }
    crate::project_fs::ProjectRoot::new(root)
        .append(&path, added.as_bytes())
        .map_err(|err| format!("writing {name}: {err}"))?;
    let saved = match added.trim().lines().count() {
        1 => "the failing input".to_owned(),
        count => format!("{count} inputs that led to the failure"),
    };
    Ok(format!(
        "Saved {saved} to {name}. Commit that file: every later run compares it first."
    ))
}

#[cfg(test)]
pub(super) fn guided_for_tests(feature: &FeatureSpec, nats: &[u64]) -> Vec<Value> {
    let nats = nats.iter().copied().collect();
    let strings = BTreeSet::new();
    guided::guided_inputs(feature, &Constants { nats, strings })
}

#[cfg(test)]
pub(super) fn check_for_tests(feature: &FeatureSpec, input: &Value) -> Result<(), String> {
    check_object(&feature.input, input, "input")
}

#[cfg(test)]
mod tests {
    use super::guided::guided_inputs;
    use super::*;

    const RATE_LIMIT: &str = "\
Feature: Rate limit
  Rule: At most 1,000 units and 5_000 calls
    Scenario: Accepted
      Given limit is 10
      And used is 4
      And cost is 3
      And plan is \"free\"
      Then left is 77
";

    fn feature(source: &str) -> FeatureSpec {
        super::super::parse_feature(Some("01-example"), source).expect("parse feature")
    }

    fn no_model(features: &[&FeatureSpec]) -> BTreeMap<String, Constants> {
        features
            .iter()
            .map(|feature| (feature.module.clone(), Constants::default()))
            .collect()
    }

    #[test]
    fn a_failed_seed_is_used_until_the_feature_passes_with_it() {
        let directory = tempfile::tempdir().expect("project");
        let root = directory.path();
        fs::create_dir(root.join("formal")).expect("formal");
        let note = |slug: &str, seed: u32, passed: bool| {
            let ran = BTreeMap::from([(slug.to_owned(), (seed, passed))]);
            remember_seeds(root, ran.iter()).expect("write");
            failed_seeds(root)
        };
        assert_eq!(note("a", 1, true), BTreeMap::new());
        assert!(!root.join(FAILED_SEEDS).exists());
        let failed = BTreeMap::from([("a".to_owned(), 5)]);
        assert_eq!(note("a", 5, false), failed);
        // Another seed, or another feature, says nothing about this one.
        assert_eq!(note("a", 6, true), failed);
        assert_eq!(note("b", 5, true), failed);
        assert_eq!(note("a", 5, true), BTreeMap::new());
        // An invalid entry costs only itself.
        let mixed = r#"{"a": 5, "b": "7", "c": 4294967296, "d": -1, "e": null}"#;
        fs::write(root.join(FAILED_SEEDS), mixed).expect("entries");
        assert_eq!(failed_seeds(root), failed);
        fs::write(root.join(FAILED_SEEDS), "[").expect("damage");
        assert_eq!(failed_seeds(root), BTreeMap::new());
    }

    #[test]
    fn numbers_in_rules_read_digit_separators() {
        for (text, numbers) in [
            ("at least 100", vec![100]),
            ("1,000 or 5_000 units", vec![1_000, 5_000]),
            ("between 3,4 and 1,0000", vec![3, 4, 1, 0]),
            ("1,234,567, then 8", vec![1_234_567, 8]),
            ("é 7_ x99999999999999999999999", vec![7]),
            ("none", vec![]),
        ] {
            assert_eq!(numbers_in(text), numbers, "{text}");
        }
    }

    #[test]
    fn boundaries_stay_in_the_json_safe_range() {
        let constants = Constants {
            nats: BTreeSet::from([0, 7, MAX_SAFE_NAT, MAX_SAFE_NAT + 1, u64::MAX]),
            ..Constants::default()
        };
        assert_eq!(
            constants.boundaries().into_iter().collect::<Vec<_>>(),
            [0, 1, 6, 7, 8, MAX_SAFE_NAT - 1, MAX_SAFE_NAT]
        );
    }

    #[test]
    fn guided_inputs_place_each_constant_and_relation_in_each_number_field() {
        let feature = feature(RATE_LIMIT);
        let mut constants = Constants::of_feature(&feature);
        assert_eq!(constants.nats, BTreeSet::from([3, 4, 10, 77, 1_000, 5_000]));
        constants.nats.insert(500);
        constants.strings.insert("gold".into());
        let inputs = guided_inputs(&feature, &constants);
        let distinct: BTreeSet<_> = inputs.iter().map(canonical_json).collect();
        assert_eq!(distinct.len(), inputs.len());
        let row = |limit: u64, used: u64, cost: u64, plan: &str| json!({"limit": limit, "used": used, "cost": cost, "plan": plan});
        for nat in [0, 499, 500, 501, 999, 1_000, 1_001] {
            for expected in [
                row(nat, 4, 3, "free"),
                row(10, nat, 3, "free"),
                row(10, 4, nat, "free"),
            ] {
                assert!(inputs.contains(&expected), "{expected}");
            }
        }
        // limit next to used + cost, and next to each of them.
        for limit in [6, 7, 8, 5, 2] {
            assert!(inputs.contains(&row(limit, 4, 3, "free")), "{limit}");
        }
        for plan in ["gold", "gol", "golda", "", "aaa"] {
            assert!(inputs.contains(&row(10, 4, 3, plan)), "{plan}");
        }
        assert!(
            !inputs.contains(&row(10, 4, 3, "free")),
            "the scenario itself"
        );
    }

    #[test]
    fn guided_inputs_try_both_signs_and_null() {
        let feature = feature(
            "@int(delta, base) @optional(limit, note)
Feature: Signed
  Rule: At least 30
    Scenario: Change
      Given delta is -7, base is 100, limit is 5, note is abc
      Then ok is true
",
        );
        let constants = Constants::of_feature(&feature);
        assert_eq!(constants.nats, BTreeSet::from([5, 7, 30, 100]));
        let inputs = guided_inputs(&feature, &constants);
        let row = |delta: i64, limit: Value, note: Value| json!({"delta": delta, "base": 100, "limit": limit, "note": note});
        for size in [29, 30, 31] {
            for delta in [size, -size] {
                let expected = row(delta, json!(5), json!("abc"));
                assert!(inputs.contains(&expected), "{expected}");
            }
        }
        for expected in [
            row(-7, Value::Null, json!("abc")),
            row(-7, json!(30), json!("abc")),
            row(-7, json!(5), Value::Null),
            row(-7, json!(5), json!("")),
            // delta next to limit - base.
            row(-95, json!(5), json!("abc")),
            row(-96, json!(5), json!("abc")),
            row(-94, json!(5), json!("abc")),
        ] {
            assert!(inputs.contains(&expected), "{expected}");
        }
        for input in &inputs {
            assert_eq!(check_object(&feature.input, input, "input"), Ok(()));
            assert!(
                input["limit"].is_null() || input["limit"].is_u64(),
                "{input}"
            );
        }
        for (delta, limit) in [
            ("-0", "5"),
            ("-9007199254740992", "5"),
            ("null", "5"),
            ("1", "-1"),
        ] {
            let raw = format!(r#"{{"delta":{delta},"base":0,"limit":{limit},"note":null}}"#);
            let input = serde_json::from_str(&raw).expect("JSON");
            assert!(
                check_object(&feature.input, &input, "input").is_err(),
                "{raw}"
            );
        }
    }

    #[test]
    fn constants_from_the_code_only_add_inputs() {
        let feature = feature(
            r#"@int(delta) @range(delta, -800..5000)
Feature: Code
  Scenario: One
    Given this value:
      """json
      {"delta": 1, "count": 2, "plan": "free", "tags": ["a"]}
      """
    Then ok is true
  Scenario: Two
    Given this value:
      """json
      {"delta": 2, "count": 7, "plan": "gold", "tags": []}
      """
    Then ok is true
"#,
        );
        let model = Constants::of_feature(&feature);
        let known = guided_inputs(&feature, &model);
        let code = Constants {
            nats: BTreeSet::from([777, 6000]),
            strings: BTreeSet::from(["promo".to_owned()]),
        };
        let code_inputs = |code: &Constants| {
            let mut report = CodeConstants::default();
            let added = guided::code_inputs(&feature, code, &known, &mut report);
            assert_eq!(added.len(), report.inputs);
            (added, report)
        };
        let (added, report) = code_inputs(&code);
        let counts = (
            report.numbers,
            report.texts,
            report.left_out,
            report.partly_tried,
        );
        assert_eq!(counts, (2, 1, 0, 0));
        let row = |delta: i64, count: u64, plan: &str| json!({"delta": delta, "count": count, "plan": plan, "tags": ["a"]});
        for expected in [
            row(777, 2, "free"),
            row(-777, 2, "free"),
            row(776, 2, "free"),
            row(-778, 2, "free"),
            row(1, 777, "free"),
            row(1, 6001, "free"),
            row(1, 2, "promo"),
            json!({"delta": 2, "count": 6000, "plan": "gold", "tags": []}),
        ] {
            assert!(added.contains(&expected), "{expected}");
        }
        for input in &added {
            assert_eq!(check_object(&feature.input, input, "input"), Ok(()));
            assert!(!known.contains(input), "{input}");
        }
        assert_eq!(code_inputs(&Constants::default()).0, Vec::<Value>::new());

        // At the limit every scenario still has the exact constants.
        let many = Constants {
            nats: (10_000..10_100).collect(),
            strings: BTreeSet::new(),
        };
        let (added, _) = code_inputs(&many);
        assert!(added.len() <= 3_000, "{}", added.len());
        for number in 10_000..10_100 {
            assert_eq!(
                added
                    .iter()
                    .filter(|input| input["count"] == number)
                    .count(),
                2
            );
        }
    }

    #[test]
    fn every_constant_of_the_code_gets_a_turn_or_is_counted() {
        let numbers: Vec<_> = (1..=35)
            .map(|field| format!("\"f{field:02}\": 1"))
            .collect();
        let source = |numbers: &str| {
            format!(
                "@range(small, 0..9)\nFeature: Wide\n  Scenario: One\n    Given this value:\n      \"\"\"json\n      {{{numbers}, \"small\": 1}}\n      \"\"\"\n    Then ok is true\n"
            )
        };
        let wide = feature(&source(&numbers.join(", ")));
        let code = Constants {
            nats: (0..99)
                .map(|index| 1_000 + index * 13)
                .chain([777_777])
                .collect(),
            strings: BTreeSet::from(["promo".to_owned()]),
        };
        let mut report = CodeConstants::default();
        let added = guided::code_inputs(&wide, &code, &[], &mut report);
        assert_eq!((added.len(), report.inputs), (3_000, 3_000));
        let fields = |number: u64| {
            (added.iter())
                .filter(|input| {
                    input
                        .as_object()
                        .expect("input")
                        .values()
                        .any(|value| *value == number)
                })
                .count()
        };
        // 100 numbers in 35 fields are 3,500 inputs, so each gets 30 of the fields.
        for number in &code.nats {
            assert_eq!(fields(*number), 30, "{number}");
        }
        for field in 1..=35 {
            let name = format!("f{field:02}");
            let tried = added.iter().filter(|input| input[&name] != 1).count();
            assert!((80..=95).contains(&tried), "{name}: {tried}");
        }
        assert_eq!((report.numbers, report.texts), (100, 0));
        assert_eq!((report.left_out, report.partly_tried), (0, 100));
        assert_eq!((report.near_partly_tried, report.fit_no_field), (100, 1));

        // Thirty of the fields leave room for the constants and none for the numbers beside them.
        let thirty = feature(&source(&numbers[..30].join(", ")));
        let mut report = CodeConstants::default();
        let added = guided::code_inputs(&thirty, &code, &[], &mut report);
        assert_eq!(added.len(), 3_000);
        assert_eq!((report.partly_tried, report.near_partly_tried), (0, 100));

        // No field can hold these.
        let narrow = feature(&source("\"on\": true"));
        let mut report = CodeConstants::default();
        let added = guided::code_inputs(&narrow, &code, &[], &mut report);
        assert_eq!(added, Vec::<Value>::new());
        assert_eq!(
            (report.numbers, report.left_out, report.fit_no_field),
            (0, 0, 101)
        );
    }

    #[test]
    fn failing_inputs_are_appended_once_and_replayed_first() {
        let dir = tempfile::tempdir().expect("project");
        let root = dir.path();
        let feature = [feature(RATE_LIMIT)];
        let slugs = ["01-example".to_owned()];
        let failing = json!({"used": 1, "limit": 2, "cost": 3, "plan": "é\n"});
        let saved = root.join("specs/corpus/01-example.jsonl");
        for note in ["Saved the failing input", "already in"] {
            let found = save_failing_inputs(root, &feature[0], std::slice::from_ref(&failing))
                .expect("save input");
            assert!(found.contains(note), "{found}");
            let line = fs::read_to_string(&saved).expect("corpus");
            assert_eq!(line, format!("{}\n", canonical_json(&failing)));
        }
        // An entry somebody added by hand, without a final newline, survives the next append.
        let by_hand = canonical_json(&json!({"used": 9, "limit": 9, "cost": 9, "plan": "x"}));
        fs::write(&saved, &by_hand).expect("edit corpus");
        save_failing_inputs(root, &feature[0], std::slice::from_ref(&failing)).expect("append");
        let planned = ParityInputs::plan(root, &feature, &slugs, |sampled| Ok(no_model(sampled)))
            .expect("plan");
        assert_eq!(
            planned.required("01-example")[..2],
            [by_hand, canonical_json(&failing)]
        );
        assert!(
            save_failing_inputs(root, &feature[0], &[json!({"used": 1})]).is_err(),
            "an input outside the schema must not enter the corpus"
        );
    }

    #[test]
    fn a_linked_corpus_and_a_failed_extraction_are_errors() {
        let dir = tempfile::tempdir().expect("project");
        let root = dir.path();
        let feature = [feature(RATE_LIMIT)];
        let slugs = ["01-example".to_owned()];
        let failed = ParityInputs::plan(root, &feature, &slugs, |_| Err("no Lean".into()));
        assert_eq!(failed.expect_err("extraction failure"), "no Lean");
        let missing = ParityInputs::plan(root, &feature, &slugs, |_| Ok(BTreeMap::new()));
        assert!(missing.expect_err("missing module").contains("Example"));
        #[cfg(unix)]
        {
            fs::create_dir_all(root.join("specs")).expect("specs");
            fs::create_dir(root.join("elsewhere")).expect("other directory");
            std::os::unix::fs::symlink(root.join("elsewhere"), root.join(CORPUS)).expect("link");
            let linked =
                ParityInputs::plan(root, &feature, &slugs, |sampled| Ok(no_model(sampled)));
            assert!(
                linked
                    .expect_err("linked corpus")
                    .contains("not a file or a link")
            );
        }
    }

    #[test]
    fn extractor_failures_and_partial_output_are_errors() {
        let feature = feature(RATE_LIMIT);
        for (output, expected) in [
            (Err("broken".to_owned()), "broken"),
            (Ok(String::new()), "no output for Specs.Example"),
            (Ok("noise\n".to_owned()), "unexpected output \"noise\""),
        ] {
            let err = model_constants(&[&feature], |modules| {
                assert_eq!(modules, ["Specs.Example"]);
                output
            })
            .expect_err("extraction must fail");
            assert!(err.contains(expected), "{expected}: {err}");
        }
    }
}
