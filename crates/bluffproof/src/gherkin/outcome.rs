//! What a successful `init` or `compile` tells the person who ran it.

use std::fs;
use std::path::{Path, PathBuf};

use serde_json::{Map, Value, json};

use super::compiler::{
    PlannedCompile, describe_fields, describe_type, exists_or_symlink, read_optional, spec_path,
};
use super::machine::Machine;
use super::placeholder;
use super::{FeatureSpec, Fields};
use crate::diagnostics::{Code, CommandReport, Failure, Stage};

/// How the fields of one feature were read.
struct Types {
    slug: String,
    module: String,
    /// The fields of each part of a stateful feature, as in `acquire(client: String)`.
    machine: Option<Vec<(String, String)>>,
    input: Vec<(String, String)>,
    output: Vec<(String, String)>,
}

impl Types {
    fn new(feature: &FeatureSpec) -> Self {
        let describe = |fields: &Fields| {
            fields
                .iter()
                .map(|(name, ty)| (name.clone(), describe_type(ty)))
                .collect()
        };
        Self {
            slug: feature.slug.clone(),
            module: feature.module.clone(),
            machine: feature.machine.as_ref().map(machine_parts),
            input: describe(&feature.input),
            output: describe(&feature.output),
        }
    }

    fn line(&self) -> String {
        let list = |fields: &[(String, String)]| {
            let fields: Vec<_> = fields
                .iter()
                .map(|(name, ty)| format!("{name}: {ty}"))
                .collect();
            fields.join(", ")
        };
        if let Some(parts) = &self.machine {
            let parts: Vec<_> = parts
                .iter()
                .map(|(name, text)| format!("{name}{text}"))
                .collect();
            return format!("{}: {}", self.module, parts.join("; "));
        }
        format!(
            "{}: {} => {}",
            self.module,
            list(&self.input),
            list(&self.output)
        )
    }

    fn json(&self) -> Value {
        let object = |fields: &[(String, String)]| -> Map<String, Value> {
            fields
                .iter()
                .map(|(name, ty)| (name.clone(), json!(ty)))
                .collect()
        };
        if let Some(parts) = &self.machine {
            let parts = parts
                .iter()
                .map(|(name, text)| json!(format!("{name}{text}")));
            return json!({
                "slug": self.slug,
                "module": self.module,
                "stateful": parts.collect::<Vec<_>>(),
            });
        }
        json!({
            "slug": self.slug,
            "module": self.module,
            "input": object(&self.input),
            "output": object(&self.output),
        })
    }
}

/// What a stateful feature declares: the setup, each command with its result, and the state.
fn machine_parts(machine: &Machine) -> Vec<(String, String)> {
    let list = |fields: &Fields| describe_fields(fields);
    let mut parts = Vec::new();
    if machine.has_setup() {
        parts.push(("setup".into(), format!("({})", list(&machine.setup))));
    }
    for (name, command) in &machine.commands {
        let mut text = format!("({})", list(&command.args));
        if !command.result.is_empty() {
            text.push_str(" => ");
            text.push_str(&list(&command.result));
        }
        parts.push((name.clone(), text));
    }
    if let Some(state) = &machine.state {
        parts.push(("state".into(), format!("({})", list(state))));
    }
    parts
}

/// The result of a run. The default, for `compile --check`, prints nothing.
#[derive(Default)]
pub(crate) struct Outcome {
    created: Vec<PathBuf>,
    updated: Vec<PathBuf>,
    removed: Vec<PathBuf>,
    agent_files: usize,
    /// Places the feature moved away from code `compile` keeps.
    pub(super) notes: Vec<String>,
    /// Code that no longer fits the feature.
    stale: Vec<String>,
    /// What `compile` has printed about `OpenSpec` already.
    pub(super) openspec_notes: Vec<String>,
    features: Vec<Types>,
    next: Option<String>,
    /// There is no project to compile, so `next` is all there is to say.
    no_feature: bool,
}

impl Outcome {
    pub(super) fn no_feature() -> Self {
        Self {
            next: Some(
                "No feature in this project, so nothing was compiled or installed.\nNext: add a feature with `bluffproof init <slug> --bdd`."
                    .into(),
            ),
            no_feature: true,
            ..Self::default()
        }
    }

    /// Compares the planned files with the disk, so it has to run before they are written.
    pub(super) fn planned<'a>(
        planned: &'a PlannedCompile,
        extra: impl Iterator<Item = (&'a Path, &'a str)>,
    ) -> Self {
        let mut outcome = Self {
            removed: planned.removals.clone(),
            agent_files: planned
                .installation
                .as_ref()
                .map_or(0, |installation| installation.write_targets().count()),
            next: Some(
                "Next: add a feature with `bluffproof init <slug> --bdd`, or run `bluffproof verify`."
                    .into(),
            ),
            ..Self::default()
        };
        let files = planned
            .files
            .iter()
            .map(|(path, content)| (path.as_path(), content.as_str()));
        for (path, content) in extra.chain(files) {
            if !exists_or_symlink(path) {
                outcome.created.push(path.to_path_buf());
            } else if fs::read(path).ok().as_deref() != Some(content.as_bytes()) {
                outcome.updated.push(path.to_path_buf());
            }
        }
        outcome
    }

    /// Looks at the written modules for stale code and the next step.
    pub(super) fn finish(&mut self, root: &Path, features: &[FeatureSpec]) -> Result<(), String> {
        self.stale = placeholder::stale_edits(root, features)?;
        self.features = features.iter().map(Types::new).collect();
        let mut unfinished = Vec::new();
        let one = features.iter().any(|feature| feature.machine.is_none());
        let what = if one { "evaluate" } else { "the model" };
        for feature in features {
            let path = spec_path(root, feature);
            if let Some(source) = read_optional(&path)?
                && placeholder::is_unfinished(&source)?
            {
                unfinished.push((relative(root, &path), feature.module.as_str()));
            }
        }
        self.next = Some(match unfinished.as_slice() {
            [] => "Next: run `bluffproof verify --require-suites`.".into(),
            [(path, module)] => format!(
                "Next: write {what} and prove the rules in {path}. Check it with `bluffproof verify --proof-only --spec {module}`, connect your code in the parity test, then run `bluffproof verify --require-suites`. `bluffproof guide` explains each step."
            ),
            _ => format!(
                "Next: write {what} and prove the rules in:\n{}\nCheck one with `bluffproof verify --proof-only --spec <Name>`, connect your code in the parity tests, then run `bluffproof verify --require-suites`. `bluffproof guide` explains each step.",
                unfinished
                    .iter()
                    .map(|(path, _)| format!("  {path}"))
                    .collect::<Vec<_>>()
                    .join("\n")
            ),
        });
        Ok(())
    }

    /// Lists the files this run wrote.
    fn print_written(&self, root: &Path) {
        for (label, paths) in [
            ("Created", &self.created),
            ("Updated", &self.updated),
            ("Removed", &self.removed),
        ] {
            if !paths.is_empty() {
                println!("{label}:");
                for path in paths {
                    println!("  {}", relative(root, path));
                }
            }
        }
        match self.agent_files {
            0 if self.created.is_empty() && self.updated.is_empty() && self.removed.is_empty() => {
                println!("Every generated file is up to date.");
            }
            0 => {}
            1 => println!("Installed or updated 1 agent file."),
            count => println!("Installed or updated {count} agent files."),
        }
    }

    /// Prints the summary and returns the exit code, which says whether edited code is stale.
    pub(crate) fn print(&self, root: &Path) -> i32 {
        let Some(next) = &self.next else {
            return 0;
        };
        if self.no_feature {
            println!("{next}");
            return 0;
        }
        self.print_written(root);
        if !self.features.is_empty() {
            println!("Fields read from the scenarios, input => output:");
            for feature in &self.features {
                println!("  {}", feature.line());
            }
        }
        for note in &self.notes {
            eprintln!("note: {note}");
        }
        if self.stale.is_empty() {
            println!("{next}");
            return 0;
        }
        eprintln!(
            "error: the generated files are written, but code outside them no longer fits the feature:\n{}",
            self.stale.join("\n")
        );
        Code::StaleEdit.exit_code()
    }

    pub(super) fn print_json(&self, root: &Path) -> i32 {
        let names = |paths: &[PathBuf]| {
            let names: Vec<_> = paths.iter().map(|path| relative(root, path)).collect();
            json!(names)
        };
        let nothing = self.next.iter().filter(|_| self.no_feature);
        let notes: Vec<&String> = nothing
            .chain(&self.openspec_notes)
            .chain(&self.notes)
            .collect();
        let details: Map<String, Value> = [
            ("created".into(), names(&self.created)),
            ("updated".into(), names(&self.updated)),
            ("removed".into(), names(&self.removed)),
            ("agentFiles".into(), json!(self.agent_files)),
            ("notes".into(), json!(notes)),
            (
                "features".into(),
                self.features.iter().map(Types::json).collect(),
            ),
        ]
        .into_iter()
        .collect();
        let report = CommandReport::new("compile", details);
        if self.stale.is_empty() {
            report.print();
            return 0;
        }
        let failure = Failure::at(Stage::Compile, Code::StaleEdit)(self.stale.join("\n"));
        report.failed(root, &[failure]).print();
        Code::StaleEdit.exit_code()
    }
}

fn relative(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .display()
        .to_string()
}
