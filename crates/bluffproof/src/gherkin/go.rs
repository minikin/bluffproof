//! The Go parity test. It is an adapter: `bluffproof verify` chooses the inputs and compares the
//! outputs. Each feature gets a directory, because Go puts all files of one into a package:
//!
//! - `bluffproof_test.go` is generated as a whole.
//! - `adapter_test.go` holds `evaluate`. It is written once and then belongs to the project.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use super::compiler::{exists_or_symlink, read_optional};
use super::harness::{live_code, schema_hash, substitute};
use super::machine::stateful_go;
use super::{FeatureSpec, Fields, KnownWireType, catch_all};
use crate::verify::{InitLanguage, to_pascal_case};

const TEMPLATE: &str = include_str!("templates/parity.go.txt");
const ADAPTER: &str = include_str!("templates/adapter.go.txt");
const GENERATED: &str = "bluffproof_test.go";
const ADAPTER_FILE: &str = "adapter_test.go";
/// What the scaffolded `evaluate` calls.
const PLACEHOLDER: &str = "notConnected";

/// The directory of the test for `slug`, relative to the project.
pub(super) fn directory(slug: &str) -> String {
    format!("tests/{}_oracle", slug.replace('-', "_"))
}

/// The generated file in a directory of the form that `directory` gives.
pub(super) fn generated_file_in(directory: &Path) -> Option<PathBuf> {
    let name = directory.file_name()?.to_str()?;
    let is_directory = fs::symlink_metadata(directory).is_ok_and(|meta| meta.is_dir());
    let file = directory.join(GENERATED);
    (name.ends_with("_oracle") && is_directory && exists_or_symlink(&file)).then_some(file)
}

pub(super) fn is_generated_name(path: &Path) -> bool {
    path.file_name().is_some_and(|name| name == GENERATED)
}

pub(super) fn generated_path(root: &Path, slug: &str) -> PathBuf {
    root.join(directory(slug)).join(GENERATED)
}

pub(super) fn adapter_path(root: &Path, slug: &str) -> PathBuf {
    root.join(directory(slug)).join(ADAPTER_FILE)
}

/// `go.mod` for a project without one. Its name only matters to other modules.
pub(super) fn module_file(root: &Path) -> String {
    let name = root.canonicalize().unwrap_or_else(|_| root.to_path_buf());
    let name = name.file_name().unwrap_or_default().to_string_lossy();
    let name: String = (name.to_lowercase().chars())
        .map(|ch| if ch.is_ascii_alphanumeric() { ch } else { '-' })
        .collect();
    let name = match name.trim_matches('-') {
        "" => "project",
        name => name,
    };
    format!("module example.com/{name}\n\ngo 1.21\n")
}

pub(super) fn render(feature: &FeatureSpec) -> String {
    let schema = schema_hash(feature);
    let types = Types::render(feature);
    let parts = feature
        .machine
        .as_ref()
        .map_or_else(Parts::stateless, stateful_go::parts);
    substitute(
        TEMPLATE,
        &[
            ("@slug@", &feature.slug),
            ("@schema@", &schema),
            ("@types@", &types),
            ("@connect@", &parts.connect),
            ("@subject@", parts.subject),
            ("@place@", parts.place),
            ("@cause@", parts.cause),
            ("@exit@", parts.exit),
            ("@call@", parts.call),
            ("@run@", &parts.run),
        ],
    )
}

/// What the generated test calls and how it reports it.
pub(super) struct Parts {
    pub(super) connect: String,
    pub(super) subject: &'static str,
    pub(super) place: &'static str,
    pub(super) cause: &'static str,
    pub(super) exit: &'static str,
    pub(super) call: &'static str,
    pub(super) run: String,
}

impl Parts {
    fn stateless() -> Self {
        Self {
            connect: "// notConnected stands in for your code until evaluate in adapter_test.go calls it.\nfunc notConnected(Input) Output {\n\tpanic(\"evaluate in adapter_test.go does not call your code yet\")\n}\n\n// TestParity gives evaluate the inputs that bluffproof verify sends, and returns what it computes.\n".into(),
            subject: "evaluate",
            place: "",
            cause: "\t\t\t\tanswer.Message = fmt.Sprintf(\"%v%s\", cause, parityOrigin())\n",
            exit: "\t\t\t\tanswer.Message = \"evaluate called runtime.Goexit\"\n",
            call: "\t\tvar input Input\n\t\tif err := json.Unmarshal(message.Input, &input); err != nil {\n\t\t\tpanic(fmt.Sprintf(\"cannot read the input: %v\", err))\n\t\t}\n\t\toutput := evaluate(input)\n\t\treturned = true\n\t\tplain, err := parityPlain(reflect.ValueOf(output), \"output\")\n",
            run: String::new(),
        }
    }
}

/// The adapter that compile writes for `feature`.
fn scaffold(feature: &FeatureSpec) -> String {
    (feature.machine.as_ref()).map_or_else(|| ADAPTER.into(), stateful_go::scaffold)
}

/// The adapter file to write for `feature`: a new one, or the one of the slug it had before.
/// `None` keeps the file that is there.
pub(super) fn plan_adapter(
    root: &Path,
    feature: &FeatureSpec,
    previous: Option<&str>,
    force: bool,
) -> Result<Option<(PathBuf, String)>, String> {
    let path = adapter_path(root, &feature.slug);
    if force {
        return Ok(Some((path, scaffold(feature))));
    }
    if exists_or_symlink(&path) {
        return Ok(None);
    }
    let moved = match previous {
        Some(slug) => {
            check_only_own_files(root, slug, &feature.slug)?;
            read_optional(&adapter_path(root, slug))?
        }
        None => None,
    };
    Ok(Some((path, moved.unwrap_or_else(|| scaffold(feature)))))
}

/// Where the adapter file goes and where it was, when it moves. Its mode moves with it.
pub(super) fn moved_adapter(
    root: &Path,
    planned: Option<&(PathBuf, String)>,
    previous: Option<&str>,
) -> Option<(PathBuf, PathBuf)> {
    let old = adapter_path(root, previous?);
    let (new, _) = planned?;
    old.is_file().then(|| (new.clone(), old))
}

/// Compile moves the two files it knows. Other files of the package would stay behind.
fn check_only_own_files(root: &Path, old: &str, new: &str) -> Result<(), String> {
    let old = directory(old);
    let entries = fs::read_dir(root.join(&old)).map_err(|err| format!("reading {old}: {err}"))?;
    for entry in entries {
        let name = entry
            .map_err(|err| format!("reading {old}: {err}"))?
            .file_name();
        if name != GENERATED && name != ADAPTER_FILE {
            return Err(format!(
                "the feature has a new slug, and {old} holds files of yours, such as {}. Rename the directory to {}, then run `bluffproof compile` again.",
                name.to_string_lossy(),
                directory(new)
            ));
        }
    }
    Ok(())
}

/// The Go files next to the generated one, and their text.
fn own_files(root: &Path, feature: &FeatureSpec) -> Result<Vec<(String, String)>, String> {
    let directory = directory(&feature.slug);
    let failed = |err| format!("reading {directory}: {err}");
    let mut files = Vec::new();
    for entry in fs::read_dir(root.join(&directory)).map_err(failed)? {
        let entry = entry.map_err(failed)?;
        let name = entry.file_name().to_string_lossy().into_owned();
        let is_go = Path::new(&name).extension().is_some_and(|ext| ext == "go");
        if is_go && name != GENERATED {
            let shown = format!("{directory}/{name}");
            let source = fs::read_to_string(entry.path())
                .map_err(|err| format!("reading {shown}: {err}"))?;
            files.push((shown, source));
        }
    }
    files.sort();
    Ok(files)
}

/// Refuses an adapter that is not connected or asks the oracle. Returns a warning for each file
/// that hides panics.
pub(super) fn check_adapter(root: &Path, feature: &FeatureSpec) -> Result<Vec<String>, String> {
    let mut warnings = Vec::new();
    for (name, source) in own_files(root, feature)? {
        let code = live_code(&source, true, InitLanguage::Go);
        let uses = |word: &str| {
            code.split(|ch: char| !(ch.is_alphanumeric() || ch == '_'))
                .any(|token| token == word)
        };
        if uses(PLACEHOLDER) {
            return Err(format!(
                "{name} still calls {PLACEHOLDER}, so it does not test your code. Import your package there, and let evaluate return what your code computes for the input."
            ));
        }
        // Text counts here, because the name of the variable stands in a string.
        if live_code(&source, false, InitLanguage::Go).contains("ORACLE_BIN") {
            return Err(format!(
                "{name} uses the oracle, so evaluate could return the model's own answer. Call only the production implementation there."
            ));
        }
        if let Some(at) = catch_all::find(&code, InitLanguage::Go) {
            let line = 1 + code[..at].matches('\n').count();
            warnings.push(format!(
                "{name}:{line}: recover catches every panic, so a crash of the implementation can pass for an answer. Remove it, because the generated test reports panics."
            ));
        }
    }
    Ok(warnings)
}

/// Declares the Go types of a feature, laid out as `gofmt` does.
struct Types<'a> {
    /// The Go name of each named type, by its Lean name.
    names: BTreeMap<&'a str, String>,
    taken: BTreeSet<String>,
    declared: BTreeSet<String>,
    out: String,
}

impl<'a> Types<'a> {
    fn render(feature: &'a FeatureSpec) -> String {
        let mut types = Types {
            names: BTreeMap::new(),
            taken: BTreeSet::from(["Input".into(), "Output".into(), "TestParity".into()]),
            declared: BTreeSet::new(),
            out: String::new(),
        };
        if let Some(machine) = &feature.machine {
            let groups = machine.groups();
            types.taken = groups.iter().map(|(name, _)| name.clone()).collect();
            types.taken.insert("TestParity".into());
            for (_, fields) in &groups {
                types.name_all(fields);
            }
            for (name, fields) in &groups {
                types.object(name, fields);
            }
            return types.out;
        }
        types.name_all(&feature.input);
        types.name_all(&feature.output);
        types.object("Input", &feature.input);
        types.object("Output", &feature.output);
        types.out
    }

    /// `name`, or the next free one. Two paths can give one name, such as `a.b` and `aB`.
    fn claim(&mut self, mut name: String) -> String {
        while !self.taken.insert(name.clone()) {
            name.push('_');
        }
        name
    }

    fn name_all(&mut self, fields: &'a Fields) {
        for ty in fields.values() {
            self.name(ty);
        }
    }

    fn name(&mut self, ty: &'a KnownWireType) {
        match ty {
            // Fields of the same name share a type in a stateful feature.
            KnownWireType::Enum { name, .. } if self.names.contains_key(name.as_str()) => {}
            KnownWireType::Enum { name, .. } => {
                let short = name.strip_suffix("_Enum").unwrap_or(name);
                let go = self.claim(type_name(short));
                self.names.insert(name, go);
            }
            KnownWireType::Object {
                type_name: name,
                fields,
            } => {
                let go = self.claim(type_name(name));
                self.names.insert(name, go);
                self.name_all(fields);
            }
            KnownWireType::Array(inner) | KnownWireType::Option(inner) => self.name(inner),
            KnownWireType::Nat
            | KnownWireType::Int
            | KnownWireType::Ranged { .. }
            | KnownWireType::Bool
            | KnownWireType::String => {}
        }
    }

    fn reference(&self, ty: &KnownWireType) -> String {
        match ty {
            KnownWireType::Nat | KnownWireType::Ranged { signed: false, .. } => "uint64".into(),
            KnownWireType::Int | KnownWireType::Ranged { signed: true, .. } => "int64".into(),
            KnownWireType::Bool => "bool".into(),
            KnownWireType::String => "string".into(),
            KnownWireType::Enum { name, .. }
            | KnownWireType::Object {
                type_name: name, ..
            } => self.names[name.as_str()].clone(),
            KnownWireType::Array(item) => format!("[]{}", self.reference(item)),
            KnownWireType::Option(inner) => format!("*{}", self.reference(inner)),
        }
    }

    fn object(&mut self, name: &str, fields: &Fields) {
        let rows: Vec<_> = fields
            .iter()
            .map(|(key, ty)| (to_pascal_case(key), self.reference(ty), key))
            .collect();
        let names = rows.iter().map(|row| row.0.len()).max().unwrap_or(0);
        let types = rows.iter().map(|row| row.1.len()).max().unwrap_or(0);
        if rows.is_empty() {
            let _ = writeln!(self.out, "type {name} struct{{}}\n");
        } else {
            let _ = writeln!(self.out, "type {name} struct {{");
            for (field, ty, key) in &rows {
                let _ = writeln!(self.out, "\t{field:names$} {ty:types$} `json:\"{key}\"`");
            }
            self.out.push_str("}\n\n");
        }
        for ty in fields.values() {
            self.declare(ty);
        }
    }

    /// Declares the named types in `ty`.
    fn declare(&mut self, ty: &KnownWireType) {
        match ty {
            KnownWireType::Enum { name, variants } => {
                let name = self.names[name.as_str()].clone();
                if self.declared.insert(name.clone()) {
                    self.enumeration(&name, variants);
                }
            }
            KnownWireType::Object {
                type_name: name,
                fields,
            } => {
                let name = self.names[name.as_str()].clone();
                self.object(&name, fields);
            }
            KnownWireType::Array(inner) | KnownWireType::Option(inner) => self.declare(inner),
            _ => {}
        }
    }

    fn enumeration(&mut self, name: &str, variants: &[String]) {
        let constants: Vec<_> = variants
            .iter()
            .map(|variant| self.claim(format!("{name}{}", to_pascal_case(variant))))
            .collect();
        let width = constants.iter().map(String::len).max().unwrap_or(0);
        let _ = writeln!(self.out, "type {name} string\n\nconst (");
        for (constant, variant) in constants.iter().zip(variants) {
            let _ = writeln!(self.out, "\t{constant:width$} {name} = {variant:?}");
        }
        self.out.push_str(")\n\n");
    }
}

/// `InputLinesItem` for the Lean type `SpecInput_Lines_Item`.
fn type_name(lean: &str) -> String {
    lean.strip_prefix("Spec").unwrap_or(lean).replace('_', "")
}
