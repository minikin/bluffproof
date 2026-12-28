use std::collections::{BTreeMap, BTreeSet};

use serde::Deserialize;

use super::tokens::canonical_lean_name;
use super::{AuditRecords, AuditedModule, AuditedTheorem, AxiomAudit, DiscoveredSpec};
use crate::gherkin::compiler::GeneratedBlocks;

const ALLOWED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// One line the audit programs print.
#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
enum AuditRecord {
    Module(AuditedModule),
    /// A declaration or environment entry that can change what proven code does.
    Forbidden {
        reason: String,
        name: String,
        module: String,
    },
    Disallowed {
        name: String,
        axiom: String,
    },
    Theorem(TheoremRecord),
    Complete {
        modules: usize,
        specs: usize,
        theorems: usize,
    },
}

#[derive(Debug, Deserialize)]
pub(super) struct TheoremRecord {
    /// The index of the spec whose module declares the theorem.
    pub(super) spec: usize,
    pub(super) name: String,
    /// The name without the private prefix.
    pub(super) user: String,
    pub(super) private: bool,
    /// Lean derived the theorem from another declaration, so no `theorem` command states it.
    pub(super) generated: bool,
    /// The statement holds by its form alone.
    pub(super) trivial: bool,
    pub(super) axioms: Vec<String>,
}

/// One line the meaning check prints.
#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
enum MeaningRecord {
    Rejected {
        message: String,
    },
    Theorem {
        spec: usize,
        name: String,
    },
    /// How many generated examples of a compiled feature hold when they are elaborated again.
    Examples {
        module: String,
        count: usize,
    },
    Complete {
        specs: usize,
        theorems: usize,
    },
}

/// The union of the axioms the audited theorems of `module` depend on.
pub(crate) fn module_axioms(audit: &AxiomAudit, module: &str) -> BTreeSet<String> {
    // Keys order by module first, and the empty printed name is the least key of a module.
    let first = AuditedTheorem {
        module: module.to_owned(),
        printed: String::new(),
    };
    audit
        .range(first..)
        .take_while(|(key, _)| key.module == module)
        .flat_map(|(_, axioms)| axioms.iter().cloned())
        .collect()
}

/// Every audited theorem with its declaring module, public and private.
pub(super) fn audited_theorems(specs: &[DiscoveredSpec]) -> impl Iterator<Item = (usize, &str)> {
    specs.iter().enumerate().flat_map(|(idx, spec)| {
        spec.theorems
            .iter()
            .chain(&spec.private_theorems)
            .map(move |thm| (idx, thm.as_str()))
    })
}

fn parse_records<'a, T: Deserialize<'a>>(output: &'a str) -> Result<Vec<T>, String> {
    output
        .lines()
        .map(|line| {
            serde_json::from_str(line)
                .map_err(|err| format!("malformed audit line: {line} ({err})"))
        })
        .collect()
}

fn collect_audit_records(lines: Vec<AuditRecord>) -> Result<AuditRecords, String> {
    let mut records = AuditRecords::default();
    for record in lines {
        match record {
            AuditRecord::Module(module) => records.modules.push(module),
            AuditRecord::Forbidden {
                reason,
                name,
                module,
            } => records.forbidden.push((reason, name, module)),
            AuditRecord::Disallowed { name, axiom } => records.disallowed.push((name, axiom)),
            AuditRecord::Theorem(theorem) => records.theorems.push(theorem),
            AuditRecord::Complete { .. } => {
                return Err("the audit printed more than one completion record".into());
            }
        }
    }
    Ok(records)
}

/// Parses the main audit's output. The last line counts the others, so output that was cut short
/// or repeated fails.
pub(crate) fn parse_audit(output: &str, spec_count: usize) -> Result<AuditRecords, String> {
    let mut lines = parse_records::<AuditRecord>(output)?;
    let Some(AuditRecord::Complete {
        modules,
        specs,
        theorems,
    }) = lines.pop()
    else {
        return Err("the audit did not finish: its completion record is missing".into());
    };
    let records = collect_audit_records(lines)?;
    let unique: BTreeSet<&str> = records.modules.iter().map(|m| m.name.as_str()).collect();
    if (modules, specs, theorems) != (records.modules.len(), spec_count, records.theorems.len())
        || unique.len() != modules
        || records.theorems.iter().any(|theorem| theorem.spec >= specs)
    {
        return Err("the audit's records do not match its completion record".into());
    }
    Ok(records)
}

/// The theorems the audit found, by the index of their spec and the name a user writes.
type FoundTheorems<'a> = BTreeMap<(usize, String), Vec<&'a TheoremRecord>>;

fn collect_audited_theorems(
    bdd_modules: &BTreeMap<String, GeneratedBlocks>,
    specs: &[DiscoveredSpec],
    found: &FoundTheorems<'_>,
) -> Result<(AxiomAudit, Vec<bool>), String> {
    let mut audit = AxiomAudit::new();
    let mut meaningful = vec![false; specs.len()];
    let mut missing = Vec::new();
    for (idx, declared) in audited_theorems(specs) {
        let spec = &specs[idx];
        let module = &spec.module_name;
        let Some(theorem) = single_record(found, idx, declared, module)? else {
            missing.push(format!("{declared} ({module})"));
            continue;
        };
        check_theorem(theorem, declared, spec, bdd_modules.contains_key(module))?;
        meaningful[idx] |= !theorem.trivial;
        audit.insert(
            AuditedTheorem {
                module: module.clone(),
                printed: theorem.name.clone(),
            },
            theorem.axioms.clone(),
        );
    }
    if !missing.is_empty() {
        return Err(format!(
            "missing audit records for theorem(s): {}",
            missing.join(", ")
        ));
    }
    Ok((audit, meaningful))
}

/// Checks the audit's records against the theorems the sources declare.
pub(crate) fn verify_audit(
    bdd_modules: &BTreeMap<String, GeneratedBlocks>,
    specs: &[DiscoveredSpec],
    records: &AuditRecords,
) -> Result<AxiomAudit, String> {
    reject_forbidden(records)?;
    let found = found_theorems(specs, records)?;
    let (audit, meaningful) = collect_audited_theorems(bdd_modules, specs, &found)?;
    if let Some(idx) = meaningful.iter().position(|found| !found) {
        return Err(format!(
            "{} proves nothing: it needs at least one theorem about its model",
            specs[idx].module_name
        ));
    }
    Ok(audit)
}

fn reject_forbidden(records: &AuditRecords) -> Result<(), String> {
    if let Some((reason, name, module)) = records.forbidden.first() {
        return Err(forbidden_message(reason, name, module));
    }
    if let Some((name, axiom)) = records.disallowed.first() {
        let kind = if records.theorems.iter().any(|theorem| theorem.name == *name) {
            "theorem"
        } else {
            "declaration"
        };
        return Err(format!("{kind} '{name}' uses disallowed axiom '{axiom}'"));
    }
    Ok(())
}

/// Groups the audit's theorems by name. One that no source declares is an error.
fn found_theorems<'a>(
    specs: &[DiscoveredSpec],
    records: &'a AuditRecords,
) -> Result<FoundTheorems<'a>, String> {
    let mut found = FoundTheorems::new();
    for theorem in &records.theorems {
        let spec = &specs[theorem.spec];
        let user = canonical_lean_name(&theorem.user).unwrap_or_else(|| theorem.user.clone());
        // A `module` file lists theorems without `public` with the public ones, but Lean still
        // gives them private names.
        let listed = spec.theorems.contains(&user)
            || theorem.private && spec.private_theorems.contains(&user);
        if !theorem.generated && !listed {
            let (kind, place) = if theorem.private {
                ("private", "the axiom audit")
            } else {
                ("public", "audited Check coverage")
            };
            return Err(format!(
                "elaborated {kind} theorem '{}' in {} is missing from {place}",
                theorem.user, spec.module_name
            ));
        }
        found.entry((theorem.spec, user)).or_default().push(theorem);
    }
    Ok(found)
}

/// The one record of a declared theorem, or `None` when the audit has none.
fn single_record<'a>(
    found: &FoundTheorems<'a>,
    spec: usize,
    declared: &str,
    module: &str,
) -> Result<Option<&'a TheoremRecord>, String> {
    match found.get(&(spec, declared.to_owned())).map(Vec::as_slice) {
        None => Ok(None),
        Some([theorem]) => Ok(Some(theorem)),
        Some(several) => Err(format!(
            "ambiguous axiom audit: theorem {declared} resolves to {} declarations in {module}",
            several.len()
        )),
    }
}

/// Refuses a theorem that rests on another axiom or, when it is public, states nothing.
fn check_theorem(
    theorem: &TheoremRecord,
    declared: &str,
    spec: &DiscoveredSpec,
    is_bdd: bool,
) -> Result<(), String> {
    let disallowed = theorem
        .axioms
        .iter()
        .find(|axiom| !ALLOWED_AXIOMS.contains(&axiom.as_str()));
    if let Some(axiom) = disallowed {
        return Err(format!(
            "theorem '{}' uses disallowed axiom '{axiom}'",
            theorem.name
        ));
    }
    if !theorem.trivial || !spec.theorems.iter().any(|name| name == declared) {
        return Ok(());
    }
    if is_bdd {
        return Err(format!(
            "VACUOUS_THM:{}:tautological conclusion",
            theorem.name
        ));
    }
    Err(format!(
        "theorem '{declared}' in {} states nothing about the model: its conclusion holds by its form alone, such as `True` or `x = x`",
        spec.module_name
    ))
}

const SIMPLE_FORBIDDEN_LABELS: &[(&str, &str)] = &[
    (
        "attribute",
        "forbidden runtime initializer, export, @[implemented_by], or @[extern] attribute",
    ),
    ("axiom", "forbidden elaborated axiom"),
    ("opaque", "forbidden elaborated opaque declaration"),
    ("unsafe", "forbidden elaborated unsafe declaration"),
];

fn detailed_forbidden_message(reason: &str, name: &str, module: &str) -> Option<String> {
    let msg = match reason {
        "reserved" => format!(
            "declaration '{name}' in {module} uses a name the Lean compiler reserves, which can replace the compiled code of another definition. Rename it."
        ),
        "elaborator" => format!(
            "declaration '{name}' in {module} uses Lean's elaborator, so it could change the build that checks it. Models and proofs cannot contain metaprograms."
        ),
        "macro" => {
            format!("forbidden macro in {module}: it changes the meaning of the syntax '{name}'")
        }
        "scoped" => format!(
            "instance '{name}' in {module} is `scoped`, so it changes what the text after an `open` means. Declare it without `scoped`."
        ),
        "oracle" => format!(
            "the oracle's `main` uses '{name}' from {module}. It may use only its own module, Specs.OracleWire, the Lean toolchain and the `evalWireJson` of each spec, so that every reply comes from a proven model. Move the code into one of these."
        ),
        "extension" => format!(
            "{module} registers an entry with the Lean extension '{name}', which is not known to be harmless data: such an entry can run code or change what other text means. Remove the attribute or command that adds it. If a newer Lean release added this extension, update Bluffproof."
        ),
        _ => return None,
    };
    Some(msg)
}

fn forbidden_message(reason: &str, name: &str, module: &str) -> String {
    if let Some((_, label)) = SIMPLE_FORBIDDEN_LABELS
        .iter()
        .find(|&&(key, _)| key == reason)
    {
        return format!("{label} on '{name}' in {module}");
    }
    detailed_forbidden_message(reason, name, module)
        .unwrap_or_else(|| format!("forbidden {reason} '{name}' in {module}"))
}

/// Whether `user` is a public theorem that discovery found in the source of `spec`.
fn is_listed(spec: &DiscoveredSpec, user: &str) -> bool {
    let name = canonical_lean_name(user);
    spec.theorems
        .iter()
        .any(|theorem| theorem == name.as_deref().unwrap_or(user))
}

/// What the meaning check refuses, without what only follows from something else it refuses.
fn rejections(records: &[MeaningRecord]) -> Option<String> {
    let rejected = records.iter().filter_map(|record| match record {
        MeaningRecord::Rejected { message } => Some(message.as_str()),
        _ => None,
    });
    // An instance or a name that hides another also changes statements and examples.
    let is_cause = |text: &&str| text.starts_with("INSTANCE:") || text.starts_with("NAME:");
    let is_effect = |text: &&str| text.starts_with("STATEMENT:") || text.starts_with("EXAMPLE:");
    let (mut shown, rest): (Vec<_>, Vec<_>) = rejected.partition(is_cause);
    let hides = !shown.is_empty();
    shown.extend(rest.into_iter().filter(|text| !(hides && is_effect(text))));
    (!shown.is_empty()).then(|| shown.join("\n"))
}

/// Fails unless Lean checked one example for each scenario.
fn check_example_counts(
    bdd_modules: &BTreeMap<String, GeneratedBlocks>,
    specs: &[DiscoveredSpec],
    examples: &BTreeMap<&str, usize>,
) -> Result<(), String> {
    for spec in specs {
        let Some(blocks) = bdd_modules.get(&spec.module_name) else {
            continue;
        };
        let checked = examples.get(spec.module_name.as_str()).copied();
        if checked != Some(blocks.scenarios) {
            return Err(format!(
                "EXAMPLE:{}:the generated block states {} scenarios, but Lean checks {} examples in it",
                spec.module_name,
                blocks.scenarios,
                checked.unwrap_or(0)
            ));
        }
    }
    Ok(())
}

fn process_meaning_records<'a>(
    lines: &'a [MeaningRecord],
    expected: &mut BTreeSet<(usize, &'a str)>,
) -> Result<BTreeMap<&'a str, usize>, String> {
    let mut examples = BTreeMap::new();
    for record in lines {
        match record {
            MeaningRecord::Rejected { message } => return Err(message.clone()),
            MeaningRecord::Theorem { spec, name } => {
                if !expected.remove(&(*spec, name.as_str())) {
                    return Err(format!("unexpected audit record for theorem '{name}'"));
                }
            }
            MeaningRecord::Examples { module, count } => {
                if examples.insert(module.as_str(), *count).is_some() {
                    return Err(format!("unexpected audit record for module '{module}'"));
                }
            }
            MeaningRecord::Complete { .. } => {
                return Err("the audit printed more than one completion record".into());
            }
        }
    }
    Ok(examples)
}

/// Checks the output of the meaning check against the theorems the main audit found.
pub(crate) fn verify_meaning(
    bdd_modules: &BTreeMap<String, GeneratedBlocks>,
    specs: &[DiscoveredSpec],
    records: &AuditRecords,
    output: &str,
) -> Result<(), String> {
    let is_bdd = |spec: usize| bdd_modules.contains_key(&specs[spec].module_name);
    let mut lines = parse_records::<MeaningRecord>(output)?;
    if let Some(message) = rejections(&lines) {
        return Err(message);
    }
    let complete = lines.pop();
    let mut expected: BTreeSet<(usize, &str)> = records
        .theorems
        .iter()
        .filter(|theorem| is_bdd(theorem.spec) && is_listed(&specs[theorem.spec], &theorem.user))
        .map(|theorem| (theorem.spec, theorem.name.as_str()))
        .collect();
    let expected_count = expected.len();
    let expected_specs = (0..specs.len()).filter(|&spec| is_bdd(spec)).count();
    let examples = process_meaning_records(&lines, &mut expected)?;
    if let Some((_, name)) = expected.first() {
        return Err(format!("missing audit record for theorem '{name}'"));
    }
    check_example_counts(bdd_modules, specs, &examples)?;
    if !matches!(complete, Some(MeaningRecord::Complete { specs, theorems })
        if (specs, theorems) == (expected_specs, expected_count))
    {
        return Err("the audit did not finish: its completion record is missing or wrong".into());
    }
    Ok(())
}
