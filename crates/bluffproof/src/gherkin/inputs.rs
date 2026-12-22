//! The inputs `bluffproof verify` makes every parity suite compare: saved failing inputs, and
//! inputs at the constants of the Lean model, the theorem statements and the feature.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::fs;
use std::io::{ErrorKind, Write as _};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use serde_json::{Map, Value, json};

use super::harness::{exhaustive_inputs, sample_value};
use super::{FeatureSpec, Fields, KnownWireType};
use crate::verify::{TempDirGuard, canonical_json, suite_process};

const EXTRACTOR: &str = include_str!("model_constants.lean");
const EXTRACTOR_TIMEOUT: Duration = Duration::from_secs(300);

const MAX_SAFE_NAT: u64 = 9_007_199_254_740_991;

/// Guided inputs built on the first scenario are always compared. The other scenarios add
/// inputs until there are this many.
const GUIDED_INPUTS: usize = 5_000;

/// The longest string and array built from a constant that may be a length limit.
const MAX_STRING_LENGTH: u64 = 1_024;
const MAX_ARRAY_LENGTH: u64 = 256;

/// Relations between number fields grow with the cube of their count.
const MAX_RELATED_FIELDS: usize = 6;

/// Number and String literals that decide what a model does.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Constants {
    nats: BTreeSet<u64>,
    strings: BTreeSet<String>,
}

impl Constants {
    /// The numbers in the rule titles, and the numbers and strings in the scenario rows.
    pub(super) fn of_feature(feature: &FeatureSpec) -> Self {
        let mut found = Self::default();
        for rule in &feature.rules {
            found.nats.extend(numbers_in(rule));
        }
        for scenario in &feature.scenarios {
            for value in scenario.input.values().chain(scenario.output.values()) {
                found.add(value);
            }
        }
        found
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

    fn merge(&mut self, other: &Self) {
        self.nats.extend(&other.nats);
        self.strings.extend(other.strings.iter().cloned());
    }

    /// Every constant is kept as its magnitude, and an Int field tries both signs. Each one with the numbers on both sides of it.
    fn boundaries(&self) -> BTreeSet<u64> {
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
        for feature in sampled {
            let mut constants = Constants::of_feature(feature);
            constants.merge(models.get(&feature.module).ok_or_else(|| {
                format!("the Lean model constants of {} are missing", feature.module)
            })?);
            let mut inputs = saved.remove(feature.slug.as_str()).unwrap_or_default();
            inputs.extend(guided_inputs(feature, &constants));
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

    /// The file named by `BLUFFPROOF_PARITY_INPUTS`: one guide per feature slug.
    pub(crate) fn file(&self) -> String {
        json!(self.guides).to_string()
    }

    /// The canonical JSON of each input a suite for `slug` must compare.
    pub(crate) fn required(&self, slug: &str) -> &[String] {
        self.required.get(slug).map_or(&[], Vec::as_slice)
    }
}

/// Runs the constant extractor on the compiled modules of `features`. Any failure is an error,
/// because parity without the model's constants would miss the bugs next to them.
pub(crate) fn model_constants(
    formal_dir: &Path,
    features: &[&FeatureSpec],
    path_env: &OsStr,
    elan_home: Option<&Path>,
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
    let dir = TempDirGuard::new("bluffproof-constants").map_err(|err| failed(&err))?;
    let script = dir.path().join("model_constants.lean");
    fs::write(&script, EXTRACTOR).map_err(|err| failed(&err.to_string()))?;
    let mut command = Command::new("lake");
    command
        .args(["env", "lean", "--run"])
        .arg(&script)
        .arg(packages_dir(formal_dir))
        .args(
            features
                .iter()
                .map(|feature| format!("Specs.{}", feature.module)),
        )
        .current_dir(formal_dir)
        .env("PATH", path_env);
    if let Some(home) = elan_home {
        command.env("ELAN_HOME", home);
    }
    let output = suite_process::output(command, EXTRACTOR_TIMEOUT).map_err(|err| failed(&err))?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(failed(format!("{stdout}{stderr}").trim()));
    }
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

/// Where Lake keeps downloaded packages, whose constants are not the project's.
fn packages_dir(formal_dir: &Path) -> PathBuf {
    let configured = fs::read(formal_dir.join("lake-manifest.json"))
        .ok()
        .and_then(|bytes| serde_json::from_slice::<Value>(&bytes).ok())
        .and_then(|manifest| manifest["packagesDir"].as_str().map(PathBuf::from));
    formal_dir.join(configured.unwrap_or_else(|| PathBuf::from(".lake/packages")))
}

/// Inputs that differ from a scenario in one field, which takes each value next to a constant,
/// or in one number field, which takes a value next to another field or to the sum or the
/// difference of two others.
fn guided_inputs(feature: &FeatureSpec, constants: &Constants) -> Vec<Value> {
    let guide = Guide {
        nats: constants.boundaries(),
        strings: &constants.strings,
    };
    let mut seen: BTreeSet<String> = feature
        .scenarios
        .iter()
        .map(|scenario| canonical_json(&Value::Object(scenario.input.clone())))
        .collect();
    let mut found = Vec::new();
    for (index, scenario) in feature.scenarios.iter().enumerate() {
        let candidates = guide
            .objects(&feature.input, &scenario.input)
            .into_iter()
            .chain(related_inputs(&feature.input, &scenario.input));
        for candidate in candidates {
            if index > 0 && found.len() >= GUIDED_INPUTS {
                return found;
            }
            if seen.insert(canonical_json(&candidate)) {
                found.push(candidate);
            }
        }
    }
    found
}

struct Guide<'a> {
    nats: BTreeSet<u64>,
    strings: &'a BTreeSet<String>,
}

impl Guide<'_> {
    /// `base` with one field replaced, for every field and every value to try there.
    fn objects(&self, fields: &Fields, base: &Map<String, Value>) -> Vec<Value> {
        let mut found = Vec::new();
        for (key, ty) in fields {
            let old = base.get(key).cloned().unwrap_or_else(|| sample_value(ty));
            for new in self.values(ty, &old) {
                let mut copy = base.clone();
                copy.insert(key.clone(), new);
                found.push(Value::Object(copy));
            }
        }
        found
    }

    fn values(&self, ty: &KnownWireType, base: &Value) -> Vec<Value> {
        let lengths = |limit: u64| {
            self.nats
                .iter()
                .take_while(move |&&nat| nat <= limit)
                .filter_map(|&nat| usize::try_from(nat).ok())
        };
        match ty {
            KnownWireType::Nat => (std::iter::once(&0).chain(&self.nats))
                .map(|nat| json!(nat))
                .collect(),
            KnownWireType::Int => (std::iter::once(&0).chain(&self.nats))
                .filter_map(|&nat| i64::try_from(nat).ok())
                .flat_map(|size| [json!(size), json!(-size)])
                .collect(),
            KnownWireType::Option(inner) => {
                let present = if base.is_null() {
                    sample_value(inner)
                } else {
                    base.clone()
                };
                std::iter::once(Value::Null)
                    .chain(self.values(inner, &present))
                    .collect()
            }
            KnownWireType::Bool => vec![json!(false), json!(true)],
            KnownWireType::Enum { variants, .. } => {
                variants.iter().map(|variant| json!(variant)).collect()
            }
            KnownWireType::String => {
                let mut texts: BTreeSet<String> = lengths(MAX_STRING_LENGTH)
                    .map(|length| "a".repeat(length))
                    .collect();
                texts.insert(String::new());
                for text in self.strings {
                    let mut shorter = text.clone();
                    shorter.pop();
                    texts.extend([shorter, format!("{text}a"), text.clone()]);
                }
                texts.into_iter().map(Value::String).collect()
            }
            KnownWireType::Object { fields, .. } => {
                self.objects(fields, base.as_object().unwrap_or(&Map::new()))
            }
            KnownWireType::Array(element) => {
                let items = base.as_array().cloned().unwrap_or_default();
                let first = items.first().cloned();
                let first = first.unwrap_or_else(|| sample_value(element));
                let mut found: Vec<Value> = lengths(MAX_ARRAY_LENGTH)
                    .map(|length| {
                        let repeated = items.iter().chain(std::iter::repeat(&first));
                        Value::Array(repeated.take(length).cloned().collect())
                    })
                    .collect();
                found.push(json!([]));
                for new in self.values(element, &first) {
                    let rest = items.iter().skip(1).cloned();
                    found.push(Value::Array(std::iter::once(new).chain(rest).collect()));
                }
                found
            }
        }
    }
}

/// `base` with one number field equal to another or to the sum or difference of two others,
/// and one to either side of that.
fn related_inputs(fields: &Fields, base: &Map<String, Value>) -> Vec<Value> {
    let base = Value::Object(base.clone());
    let mut paths = Vec::new();
    number_paths(fields, "", &mut paths);
    paths.truncate(MAX_RELATED_FIELDS);
    let value = |path: &String| base.pointer(path).and_then(Value::as_i64).unwrap_or(0);
    let mut found = Vec::new();
    for (target, signed) in &paths {
        let mut centers = BTreeSet::new();
        for (left, _) in paths.iter().filter(|(path, _)| path != target) {
            centers.insert(value(left));
            for (right, _) in (paths.iter()).filter(|(path, _)| path != target && path > left) {
                centers.insert(value(left).saturating_add(value(right)));
                centers.insert(value(left).saturating_sub(value(right)));
            }
        }
        let near = Constants {
            nats: centers.iter().map(|center| center.unsigned_abs()).collect(),
            ..Constants::default()
        };
        for nat in near.boundaries() {
            let negative = i64::try_from(nat).map_or(0, |nat| -nat);
            let mut numbers = vec![json!(nat)];
            if *signed && negative < 0 {
                numbers.push(json!(negative));
            }
            for number in numbers {
                let mut copy = base.clone();
                if let Some(slot) = copy.pointer_mut(target) {
                    *slot = number;
                    found.push(copy);
                }
            }
        }
    }
    found
}

/// The JSON pointers of the number fields outside arrays, and whether each is signed.
fn number_paths(fields: &Fields, prefix: &str, found: &mut Vec<(String, bool)>) {
    for (key, ty) in fields {
        let path = format!("{prefix}/{}", key.replace('~', "~0").replace('/', "~1"));
        let present = match ty {
            KnownWireType::Option(inner) => inner,
            other => other,
        };
        match present {
            KnownWireType::Nat => found.push((path, false)),
            KnownWireType::Int => found.push((path, true)),
            KnownWireType::Object { fields, .. } => number_paths(fields, &path, found),
            _ => {}
        }
    }
}

const CORPUS: &str = "specs/corpus";

fn corpus_file(slug: &str) -> String {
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
            .and_then(|input| check_object(&feature.input, &input, "input").map(|()| input))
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

fn check_object(fields: &Fields, value: &Value, at: &str) -> Result<(), String> {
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

fn check_value(ty: &KnownWireType, value: &Value, at: &str) -> Result<(), String> {
    let (matches, wanted) = match ty {
        KnownWireType::Nat => (
            value.as_u64().is_some_and(|nat| nat <= MAX_SAFE_NAT),
            "a whole number up to 9007199254740991",
        ),
        KnownWireType::Int => (
            value
                .as_i64()
                .is_some_and(|int| int.unsigned_abs() <= MAX_SAFE_NAT),
            "a whole number from -9007199254740991 to 9007199254740991",
        ),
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
        KnownWireType::Array(element) => {
            let items = value
                .as_array()
                .ok_or_else(|| format!("{at} is not an array"))?;
            for (index, item) in items.iter().enumerate() {
                check_value(element, item, &format!("{at}[{index}]"))?;
            }
            return Ok(());
        }
    };
    if matches {
        Ok(())
    } else {
        Err(format!("{at} is not {wanted}"))
    }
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
        check_object(&feature.input, input, "input")?;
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
    let write = || {
        fs::create_dir_all(root.join(CORPUS))?;
        fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&path)?
            .write_all(added.as_bytes())
    };
    write().map_err(|err: std::io::Error| format!("writing {name}: {err}"))?;
    Ok(format!(
        "Saved the failing input to {name}. Commit that file: every later run compares it first."
    ))
}

#[cfg(test)]
mod tests {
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

    #[cfg(unix)]
    #[test]
    fn extractor_failures_and_partial_output_are_errors() {
        use std::os::unix::fs::PermissionsExt;
        let dir = tempfile::tempdir().expect("fake toolchain");
        let feature = feature(RATE_LIMIT);
        let lake = dir.path().join("lake");
        let path = std::env::join_paths(std::iter::once(dir.path().to_path_buf()).chain(
            std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default()),
        ))
        .expect("PATH");
        for (script, expected) in [
            ("echo broken >&2; exit 1", "broken"),
            ("exit 0", "no output for Specs.Example"),
            ("echo noise", "unexpected output \"noise\""),
        ] {
            fs::write(&lake, format!("#!/bin/sh\n{script}\n")).expect("write lake");
            fs::set_permissions(&lake, fs::Permissions::from_mode(0o755)).expect("chmod");
            // `Command` resolves the program on the PATH given to the child.
            let err = model_constants(dir.path(), &[&feature], &path, None)
                .expect_err("extraction must fail");
            assert!(err.contains(expected), "{expected}: {err}");
        }
    }
}
