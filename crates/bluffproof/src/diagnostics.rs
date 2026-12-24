//! Failures with a stable code, a place in the project and a next step.
//!
//! Inside a stage an error is still a string. It becomes a [`Failure`] where it leaves the
//! stage, and a [`Diagnostic`] when it is reported.

use std::collections::BTreeMap;
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};
use serde_json::{Map, Value, json};

use crate::config::Config;
use crate::gherkin::{self, FeatureSpec, Scenario};
use crate::lean_audit::bdd_rules;
use crate::proof_cache::BUILD_CHANGED;
use crate::report::{self, SuiteReportEntry, VerifyReport, clip_line, is_shell_safe, strip_ansi};
use crate::sequence_text;
use crate::verify::{STOPPED, UNREADABLE, strip_numeric_prefix};

/// What the Axiom Audit says about each compiled file that Lean would not have written.
pub(crate) const FOREIGN_BUILD: &str = "so nothing is proved. Run `lake clean` in formal/";

pub(crate) const SCHEMA_VERSION: u32 = 1;

/// The most bytes a failed run prints, in any format but Markdown.
pub(crate) const MAX_OUTPUT: usize = 16_000;

/// The complete log of the last failed run, from the project root.
const LOG_PATH: &str = "formal/.lake/bluffproof/last-failure.log";

const MAX_DIAGNOSTICS: usize = 100;
const MAX_ANNOTATIONS: usize = 10;
const MESSAGE_BYTES: usize = 600;
const VALUE_BYTES: usize = 1_000;

macro_rules! codes {
    ($($name:ident $id:literal exit $exit:literal: $meaning:literal, $hint:literal;)*) => {
        /// What went wrong. The identifiers are part of the JSON report, so they never change
        /// meaning.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
        pub(crate) enum Code {
            $(#[serde(rename = $id)] $name,)*
        }

        impl Code {
            #[cfg(test)]
            const ALL: &'static [Self] = &[$(Self::$name,)*];

            pub(crate) const fn id(self) -> &'static str {
                match self { $(Self::$name => $id,)* }
            }

            pub(crate) const fn exit_code(self) -> i32 {
                match self { $(Self::$name => $exit,)* }
            }

            /// One line for the reference page.
            #[cfg(test)]
            const fn meaning(self) -> &'static str {
                match self { $(Self::$name => $meaning,)* }
            }

            const fn hint(self) -> &'static str {
                match self { $(Self::$name => $hint,)* }
            }
        }
    };
}

codes! {
    Internal "BP001" exit 1:
        "Unexpected error, such as a file that cannot be read or written",
        "Fix the cause in the message";
    Output "BP002" exit 1:
        "A report file could not be written",
        "Make the report path writable";
    Stamp "BP003" exit 1:
        "The project changed while `verify` ran, or the verification stamp could not be written",
        "Stop editing the project while `verify` runs";
    Config "BP011" exit 2:
        "Invalid configuration, or an unknown `--spec` or `--suite`",
        "Correct .bluffproof.toml or the option";
    Toolchain "BP012" exit 2:
        "Lean, Lake or the pinned toolchain is missing",
        "Run `bluffproof toolchain --local`";
    ReportPath "BP013" exit 2:
        "A report path is a verification input",
        "Write the report to another path";
    Setup "BP014" exit 2:
        "`doctor` found a suite or an oracle that cannot run",
        "Fix the cause in the message";
    Comparison "BP015" exit 2:
        "`check-approved` or `plan` could not compare the project with the commit",
        "Fix the cause in the message";
    ProofCache "BP016" exit 2:
        "`--save-proofs` could not save the proofs",
        "Fix the cause in the message";
    Project "BP017" exit 2:
        "There is no Bluffproof project in this directory",
        "Create the project as the message says";
    Feature "BP101" exit 2:
        "A feature or an OpenSpec spec does not parse, or two of them collide",
        "Ask the user to correct the feature";
    OutOfSync "BP102" exit 10:
        "Generated files do not match the features",
        "Run `bluffproof compile`";
    StaleEdit "BP103" exit 10:
        "A model or theorem you wrote no longer fits the feature",
        "Update the Lean code at the named line";
    AgentFiles "BP104" exit 10:
        "Agent files are missing or out of date",
        "Run `bluffproof agents`";
    Forbidden "BP201" exit 11:
        "A Lean file or a Lake setting could weaken the proofs",
        "Remove what the message names";
    Build "BP202" exit 11:
        "Lean reports an error or a warning, or cannot compute a scenario",
        "Fix the Lean code at the named line";
    RuleUnproved "BP203" exit 11:
        "The theorem of a rule is not proved",
        "Prove the theorem, and correct the model if the rule does not hold for it";
    RuleMissing "BP204" exit 11:
        "A rule has no theorem of its own, or a theorem says nothing",
        "State the rule as a theorem about the model, or run `bluffproof compile` for a stub";
    Kernel "BP205" exit 11:
        "The Lean kernel rejected a module",
        "Fix the module it names";
    Audit "BP206" exit 11:
        "The Axiom Audit rejected a theorem or a decoder, or could not run",
        "Prove the theorem without extra axioms, and keep the generated decoder";
    Meaning "BP207" exit 11:
        "Lean text means something else than it says, for example through an instance, a hidden hypothesis or a name that hides another",
        "Remove or rename what the message names";
    TrackedBuild "BP208" exit 11:
        "Git tracks a file in a build directory of Lake, which could hold another proof",
        "Run `git rm -r --cached` on the directory, delete it and add it to `.gitignore`";
    ForeignBuild "BP209" exit 11:
        "The build directory holds a compiled file that Lean would not have written",
        "Find out what wrote the file, and run `lake clean` in `formal/`";
    Scenario "BP211" exit 12:
        "The model gives a different result than a scenario",
        "Correct `evaluate` in the Lean model";
    Replay "BP212" exit 12:
        "The compiled oracle gives a different result than a scenario",
        "Correct `evaluate` in the Lean model";
    Mismatch "BP301" exit 13:
        "The implementation and the model give different results",
        "Fix the implementation";
    Suite "BP302" exit 13:
        "A parity suite failed without naming an input",
        "Fix the test failure in the suite's output";
    Evidence "BP303" exit 13:
        "A suite passed without comparing enough inputs with the oracle",
        "Make the suite run every parity test, so that it compares the implementation with the oracle";
    ParitySetup "BP304" exit 13:
        "The parity suites could not start, or do not cover every spec",
        "Fix the cause in the message";
    Strength "BP305" exit 13:
        "The inputs that a suite compares notice fewer faults than `min_percent` asks for",
        "Add the inputs that the report names, as scenarios or in specs/corpus";
    Unscored "BP306" exit 13:
        "`min_percent` is set, but a spec has no strength score, a part of the model without a fault that was compared, or a limit that no input reached",
        "Fix the cause in the message, or take `min_percent` out of the configuration";
    Range "BP307" exit 13:
        "The model's result for a compared input is too large for the interface to carry",
        "Say in the feature what happens for large inputs";
    Weakening "BP401" exit 14:
        "`diff --fail-on-weakening` found something removed, changed or loosened",
        "Ask a human to review the change";
    Unapproved "BP402" exit 15:
        "`check-approved` found a protected file that differs",
        "Restore the files, or have a human approve a commit that holds them";
}

/// Where a run stopped. Stages that are a field of the JSON report have the name of that field.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) enum Stage {
    Config,
    Toolchain,
    SpecDiscovery,
    ForbiddenScan,
    LakeBuild,
    KernelCheck,
    AxiomAudit,
    BddScenarios,
    OracleParity,
    Output,
    Stamp,
    Compile,
    Doctor,
    Agents,
    CheckApproved,
    Plan,
    ProofCache,
    Strength,
}

/// The stages that the other report formats name, with those names.
const STAGE_LABELS: [(&str, Stage); 13] = [
    ("Config", Stage::Config),
    ("Toolchain", Stage::Toolchain),
    ("Spec Discovery", Stage::SpecDiscovery),
    ("Forbidden Scan", Stage::ForbiddenScan),
    ("Lake Build", Stage::LakeBuild),
    ("Kernel Check", Stage::KernelCheck),
    ("Axiom Audit", Stage::AxiomAudit),
    ("Corpus", Stage::BddScenarios),
    ("Oracle Parity", Stage::OracleParity),
    ("Output", Stage::Output),
    ("Stamp", Stage::Stamp),
    ("Proof Cache", Stage::ProofCache),
    ("Strength", Stage::Strength),
];

impl Stage {
    /// The stage behind the name that the other report formats show.
    fn from_label(label: &str) -> Option<Self> {
        STAGE_LABELS
            .iter()
            .find(|(name, _)| *name == label)
            .map(|&(_, stage)| stage)
    }

    /// The code of an error the stage does not describe further.
    pub(crate) const fn code(self) -> Code {
        match self {
            Self::ForbiddenScan
            | Self::LakeBuild
            | Self::KernelCheck
            | Self::AxiomAudit
            | Self::BddScenarios => self.proof_code(),
            Self::Config => Code::Config,
            Self::Toolchain => Code::Toolchain,
            Self::SpecDiscovery => Code::Feature,
            Self::OracleParity => Code::ParitySetup,
            Self::Output => Code::Output,
            Self::Stamp => Code::Stamp,
            Self::Doctor => Code::Setup,
            Self::CheckApproved | Self::Plan => Code::Comparison,
            Self::ProofCache => Code::ProofCache,
            Self::Strength => Code::Strength,
            Self::Compile | Self::Agents => Code::Internal,
        }
    }

    /// The code of a stage that checks the proofs.
    const fn proof_code(self) -> Code {
        match self {
            Self::ForbiddenScan => Code::Forbidden,
            Self::LakeBuild => Code::Build,
            Self::KernelCheck => Code::Kernel,
            Self::AxiomAudit => Code::Audit,
            _ => Code::Replay,
        }
    }
}

/// A file from the project root, and a line in it when one is known.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Location {
    pub(crate) file: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) line: Option<usize>,
}

impl fmt::Display for Location {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.line {
            Some(line) => write!(f, "{}:{line}", self.file),
            None => f.write_str(&self.file),
        }
    }
}

/// An error that left a stage.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Failure {
    pub(crate) stage: Stage,
    pub(crate) code: Code,
    pub(crate) message: String,
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl Failure {
    /// For `map_err`: gives the error of a stage its code.
    pub(crate) fn at<E: Into<String>>(stage: Stage, code: Code) -> impl Fn(E) -> Self {
        move |message| Self {
            stage,
            code,
            message: message.into(),
        }
    }

    /// One diagnostic, or one per line for a code whose message is a list.
    pub(crate) fn diagnostics(&self, root: &Path) -> Vec<Diagnostic> {
        let build = |text: &str| {
            let mut found = Diagnostic::new(self.stage, self.code, relative_text(root, text));
            if self.code == Code::OutOfSync && !text.ends_with(". Run `bluffproof compile`.") {
                found.hint = "Fix the cause in the message, then run `bluffproof compile`.".into();
            }
            found.set_place(locate(root, text));
            found
        };
        if matches!(self.code, Code::StaleEdit | Code::AgentFiles) {
            self.message
                .lines()
                .filter(|line| !line.is_empty() && !line.starts_with("Run `"))
                .take(MAX_DIAGNOSTICS)
                .map(build)
                .collect()
        } else {
            vec![build(&self.message)]
        }
    }
}

/// An input on which the implementation, or the oracle, does not give the expected output.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Counterexample {
    pub(crate) input: Value,
    pub(crate) expected: Value,
    pub(crate) actual: Value,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) suite: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) seed: Option<u64>,
    /// The steps of a sequence of commands, for the human report. They are made before the values
    /// are clipped.
    #[serde(skip)]
    pub(crate) steps: Option<String>,
}

/// One entry of `diagnostics` in the JSON report.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Diagnostic {
    pub(crate) code: Code,
    pub(crate) stage: Stage,
    pub(crate) message: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) counterexample: Option<Counterexample>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) rule: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) scenario: Option<String>,
    /// The feature or `OpenSpec` file.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) spec: Option<Location>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) lean: Option<Location>,
    /// Any other file, such as a parity test or the configuration.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) file: Option<Location>,
    pub(crate) hint: String,
}

impl Diagnostic {
    pub(crate) fn new(stage: Stage, code: Code, message: impl AsRef<str>) -> Self {
        Self {
            code,
            stage,
            message: clip_text(message.as_ref(), MESSAGE_BYTES),
            counterexample: None,
            rule: None,
            scenario: None,
            spec: None,
            lean: None,
            file: None,
            hint: match code {
                Code::RuleMissing => empty_theorem_hint(message.as_ref()),
                Code::StaleEdit => check_module_hint(message.as_ref()),
                _ => None,
            }
            .unwrap_or_else(|| format!("{}.", code.hint())),
        }
    }

    fn set_place(&mut self, place: Option<Location>) {
        let Some(place) = place else { return };
        let path = Path::new(&place.file);
        let is = |wanted: &str| path.extension().is_some_and(|ext| ext == wanted);
        if is("lean") {
            self.lean = Some(place);
        } else if gherkin::feature_stem(path).is_some() || path.ends_with("spec.md") {
            self.spec = Some(place);
        } else {
            self.file = Some(place);
        }
    }

    /// The places to open, the feature first.
    fn places(&self) -> impl Iterator<Item = &Location> {
        [&self.spec, &self.lean, &self.file].into_iter().flatten()
    }

    /// Cuts every text to `max` bytes, so a report of a few diagnostics has a known size.
    pub(crate) fn shrink(&mut self, max: usize) {
        let texts = [&mut self.rule, &mut self.scenario]
            .into_iter()
            .flatten()
            .chain([&mut self.message, &mut self.hint]);
        for text in texts {
            *text = clip_text(text, max);
        }
        for place in [&mut self.spec, &mut self.lean, &mut self.file]
            .into_iter()
            .flatten()
        {
            place.file = clip_line(&place.file, max);
        }
        if let Some(found) = &mut self.counterexample {
            for value in [&mut found.input, &mut found.expected, &mut found.actual] {
                *value = clip_value(std::mem::take(value), max);
            }
            found.steps = None;
            if let Some(suite) = &mut found.suite {
                *suite = clip_line(suite, max);
            }
        }
    }

    /// The lines of the human report.
    pub(crate) fn human(&self) -> String {
        let mut out = format!("{} {}", self.code.id(), self.message);
        for place in self.places() {
            out.push_str("\n  at ");
            out.push_str(&place.to_string());
        }
        out
    }
}

/// What to do about a check module out of step, which is no matter of one line. `None` for any
/// other message.
fn check_module_hint(message: &str) -> Option<String> {
    let hint = if message.contains("missing paired check module") {
        "Add the check module that the message names."
    } else if message.contains("missing `#print axioms") {
        "Add the line that the message names to the check module."
    } else {
        return None;
    };
    Some(hint.into())
}

/// What to do about a theorem that says nothing. `None` when the theorem is missing.
fn empty_theorem_hint(message: &str) -> Option<String> {
    const HINTS: [(&str, &str); 7] = [
        (
            "same statement as",
            "Prove what this rule promises. When it repeats the other rule, ask the human to remove one",
        ),
        (
            "missing model reference",
            "State the theorem about `evaluate input`, or in a `@stateful` feature about what a command returns",
        ),
        (
            "missing universal input parameter",
            "State the theorem for every input, as in `(input : SpecInput)`. A fixed input belongs in a scenario",
        ),
        (
            "contradictory hypothesis",
            "Correct the hypotheses: no input meets all of them, so the theorem says nothing",
        ),
        (
            "tautological conclusion",
            "State what the rule promises about `evaluate input`, or about what a command returns: this holds for any model",
        ),
        (
            "proves nothing",
            "Write a theorem that says what the model promises",
        ),
        (
            "states nothing about the model",
            "Write a theorem that says what the model promises",
        ),
    ];
    let (_, fix) = HINTS.iter().find(|(reason, _)| message.contains(reason))?;
    Some(format!(
        "{fix}. For a helper lemma, write `private theorem`."
    ))
}

fn clip_text(text: &str, max: usize) -> String {
    clip_line(strip_ansi(text).trim(), max)
}

/// `value`, or the start of its JSON text when that is longer than `max`.
fn clip_value(value: Value, max: usize) -> Value {
    let text = value
        .as_str()
        .map_or_else(|| value.to_string(), str::to_owned);
    if text.len() <= max {
        value
    } else {
        Value::String(clip_line(&text, max))
    }
}

/// `text` without the project root in front of its paths.
fn relative_text(root: &Path, text: &str) -> String {
    match root.to_str() {
        Some(root) if root.len() > 1 => text.replace(&format!("{root}/"), ""),
        _ => text.to_owned(),
    }
}

fn relative(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .display()
        .to_string()
}

fn located(root: &Path, place: Option<(&Path, usize)>) -> Option<Location> {
    place.map(|(path, line)| Location {
        file: relative(root, path),
        line: (line > 0).then_some(line),
    })
}

/// The file `text` starts with, as `<path>:<line>`, `<path>: line <line>` or `<path> is ...`.
fn locate(root: &Path, text: &str) -> Option<Location> {
    let line = text.lines().next()?;
    let line = line.strip_prefix("reading ").unwrap_or(line);
    let (end, path) = line
        .char_indices()
        .filter(|(_, ch)| matches!(ch, ':' | ' '))
        .map(|(at, _)| (at, root.join(&line[..at])))
        .find(|(at, path)| *at > 0 && path.starts_with(root) && path.is_file())?;
    let rest = &line[end..];
    let rest = rest
        .strip_prefix(": line ")
        .or_else(|| rest.strip_prefix(':'))
        .unwrap_or_default();
    let digits = rest.split(|ch: char| !ch.is_ascii_digit()).next()?;
    Some(Location {
        file: relative(root, &path),
        line: digits.parse().ok(),
    })
}

/// The names in `text`, whole: `Specs.Cart` is not one of those in `Specs.CartItems.total`.
fn lean_names(text: &str) -> impl Iterator<Item = &str> {
    text.split(|ch: char| !(ch.is_alphanumeric() || "_'!?.«»".contains(ch)))
        .map(|name| name.trim_end_matches('.'))
        .filter(|name| !name.is_empty())
}

/// Whether `text` names `module` or something in it.
pub(crate) fn names_module(text: &str, module: &str) -> bool {
    lean_names(text).any(|name| {
        name.strip_prefix(module)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
    })
}

/// Whether `text` holds the name `name`, alone or after a namespace.
fn mentions(text: &str, name: &str) -> bool {
    lean_names(text).any(|found| found.rsplit('.').next() == Some(name))
}

/// The line and module of a message that says `line <n> of <module>`.
fn stated_place(text: &str) -> Option<(usize, &str)> {
    text.match_indices("line ").find_map(|(at, word)| {
        let (line, rest) = text[at + word.len()..].split_once(" of ")?;
        Some((line.parse().ok()?, lean_names(rest).next()?))
    })
}

/// How the meaning check starts its messages.
const MEANING_LABELS: [&str; 6] = [
    "INSTANCE:",
    "NAME:",
    "STATEMENT:",
    "EXAMPLE:",
    "INVALID_MODEL:",
    "SOURCE:",
];

/// What a line of a compiled Lean module belongs to.
#[derive(Debug, PartialEq, Eq)]
enum LeanItem {
    /// The generated example of a scenario, counted from zero.
    Example(usize),
    /// The theorem of a rule, by the rule's number.
    Rule(usize),
    Other,
}

/// Reads outward from `line`, counted from one. This only places messages, so it goes by the
/// layout `compile` writes and not by Lean's grammar.
fn lean_item(source: &str, line: usize) -> LeanItem {
    let before: Vec<&str> = source.lines().take(line).map(str::trim_start).collect();
    let block = before
        .iter()
        .rposition(|text| text.starts_with("-- BEGIN GENERATED EXAMPLES"));
    if let Some(begin) = block
        && !before[begin..]
            .iter()
            .any(|text| text.starts_with("-- END GENERATED EXAMPLES"))
    {
        let examples = before[begin..]
            .iter()
            .filter(|text| text.starts_with("example"))
            .count();
        return examples
            .checked_sub(1)
            .map_or(LeanItem::Other, LeanItem::Example);
    }
    for (at, text) in before.iter().enumerate().rev() {
        let mut words = text
            .split_whitespace()
            .skip_while(|word| word.starts_with("@[") || matches!(*word, "public" | "protected"));
        match words.next() {
            Some("theorem" | "lemma") => {
                let name = words.next().unwrap_or_default();
                let name = name.rsplit('.').next().unwrap_or(name);
                let named = name
                    .strip_prefix("rule_")
                    .and_then(|rest| rest.split('_').next());
                let annotated = before[..at]
                    .last()
                    .and_then(|text| text.strip_prefix("-- Rule "))
                    .and_then(|rest| rest.split(':').next());
                return annotated
                    .or(named)
                    .and_then(|number| number.parse().ok())
                    .map_or(LeanItem::Other, LeanItem::Rule);
            }
            Some(
                "def" | "abbrev" | "example" | "instance" | "structure" | "inductive" | "private"
                | "namespace" | "end" | "macro" | "syntax" | "open",
            ) => return LeanItem::Other,
            _ => {}
        }
    }
    LeanItem::Other
}

/// The features of a project, to name the scenario or rule behind a Lean line.
struct Index<'a> {
    root: &'a Path,
    features: Vec<FeatureSpec>,
    model_values: &'a [ModelValue],
}

impl<'a> Index<'a> {
    fn load(root: &'a Path, config_path: Option<&Path>) -> Self {
        Self {
            root,
            features: gherkin::compiler::feature_index(root, config_path),
            model_values: &[],
        }
    }

    fn by_slug(&self, slug: &str) -> Option<&FeatureSpec> {
        self.features
            .iter()
            .find(|feature| feature.slug == slug || strip_numeric_prefix(&feature.slug) == slug)
    }

    fn by_lean_file(&self, file: &str) -> Option<&FeatureSpec> {
        let module = Path::new(file).file_stem()?.to_str()?;
        self.features
            .iter()
            .find(|feature| feature.module == module)
    }

    /// Names rule `number` of `feature`, counted from one.
    fn set_rule(&self, found: &mut Diagnostic, feature: &FeatureSpec, number: usize) -> bool {
        let Some((_, title, _)) = bdd_rules(&feature.rules).find(|(at, _, _)| *at == number) else {
            return false;
        };
        found.rule = Some(title.to_owned());
        found.spec = located(
            self.root,
            feature
                .rule_place(number - 1)
                .or_else(|| feature.title_place()),
        );
        true
    }

    fn set_scenario(&self, found: &mut Diagnostic, feature: &FeatureSpec, scenario: &Scenario) {
        found.scenario = Some(scenario.title.clone());
        found.spec = located(self.root, feature.scenario_place(scenario));
    }

    /// The line of the model that computes the expected output.
    fn model_place(&self, feature: &FeatureSpec) -> Option<Location> {
        let file = format!("formal/Specs/{}.lean", feature.module);
        let source = fs::read_to_string(self.root.join(&file)).ok()?;
        // `evaluate` is generated for a sequence of commands, and the model starts at `init`.
        let start = if feature.machine.is_some() {
            "init"
        } else {
            "evaluate"
        };
        let defines = |line: &str| {
            let rest = line.trim_start().strip_prefix("def ");
            let rest = rest.and_then(|rest| rest.trim_start().strip_prefix(start));
            rest.is_some_and(|rest| rest.starts_with([' ', '(', '{', '[', ':']))
        };
        let line = source.lines().position(defines);
        Some(Location {
            file,
            line: line.map(|line| line + 1),
        })
    }

    /// The diagnostic of an error Lean reports at `line` of `file`.
    fn lean_error(&self, stage: Stage, file: &str, line: usize, message: &str) -> Diagnostic {
        let source = fs::read_to_string(self.root.join(file)).unwrap_or_default();
        let feature = self.by_lean_file(file);
        let joined = message.lines().map(str::trim).collect::<Vec<_>>().join(" ");
        let mut found = match (feature, lean_item(&source, line)) {
            (Some(feature), LeanItem::Example(at)) if at < feature.scenarios.len() => {
                self.example(stage, feature, at, &joined)
            }
            (Some(feature), LeanItem::Rule(number)) => {
                let mut found = Diagnostic::new(stage, Code::RuleUnproved, message);
                if self.set_rule(&mut found, feature, number) {
                    let title = found.rule.as_deref().unwrap_or_default();
                    found.message = clip_text(
                        &format!("rule {title:?} is not proved: {message}"),
                        MESSAGE_BYTES,
                    );
                }
                found
            }
            _ => Diagnostic::new(stage, stage.code(), message),
        };
        if message.contains("set_option") {
            found.hint.push_str(" Where Lean advises `set_option`, set the option under `[leanOptions]` in formal/lakefile.toml, as in `maxRecDepth = 2000`.");
        }
        found.lean = Some(Location {
            file: file.to_owned(),
            line: Some(line),
        });
        found
    }

    /// The error of a generated example. The model decides whether its result is wrong, or only
    /// more than Lean can compute in a proof.
    fn example(&self, stage: Stage, feature: &FeatureSpec, at: usize, lean: &str) -> Diagnostic {
        let scenario = &feature.scenarios[at];
        let expected = json!(scenario.output);
        let input = json!(scenario.input);
        let short = |value: &Value| clip_line(&value.to_string(), 160);
        let title = &scenario.title;
        let returned = (self.model_values.iter())
            .find(|value| value.module == feature.module && value.scenario == at)
            .map(|value| &value.value);
        let mut found = match returned {
            Some(value) if *value == expected => {
                let mut found = Diagnostic::new(
                    stage,
                    Code::Build,
                    format!(
                        "Lean cannot compute scenario {title:?} in a proof, although the model returns the expected {}. Lean: {lean}",
                        short(value)
                    ),
                );
                found.hint = "Keep the result. Above the examples, write `attribute [simp] f` for each recursive function `f` that `evaluate` uses, or prove the step Lean stops at as a `@[simp] private theorem`.".into();
                found
            }
            Some(value) => {
                let mut found = Diagnostic::new(
                    stage,
                    Code::Scenario,
                    format!(
                        "scenario {title:?} fails in the Lean model: evaluate returns {} for {}, but the scenario expects {}.",
                        short(value),
                        short(&input),
                        short(&expected)
                    ),
                );
                found.counterexample = Some(Counterexample {
                    input: clip_value(input, VALUE_BYTES),
                    expected: clip_value(expected, VALUE_BYTES),
                    actual: clip_value(value.clone(), VALUE_BYTES),
                    suite: None,
                    seed: None,
                    steps: None,
                });
                found
            }
            None => Diagnostic::new(
                stage,
                Code::Scenario,
                format!(
                    "scenario {title:?} fails in the Lean model: evaluate must return {} for {}. Lean: {lean}",
                    short(&expected),
                    short(&input),
                ),
            ),
        };
        self.set_scenario(&mut found, feature, scenario);
        found
    }

    fn forbidden(&self, text: &str) -> Vec<Diagnostic> {
        let stage = Stage::ForbiddenScan;
        text.lines()
            .filter_map(|entry| {
                let place = locate(self.root, entry)?;
                let line = place.line?;
                let (_, what) = entry.split_once(": ")?;
                let mut found = if what == "forbidden 'sorry'" {
                    self.lean_error(stage, &place.file, line, "its theorem uses `sorry`")
                } else {
                    Diagnostic::new(stage, Code::Forbidden, what)
                };
                if found.code == Code::Forbidden {
                    what.clone_into(&mut found.message);
                }
                found.lean = Some(place);
                Some(found)
            })
            .collect()
    }

    /// The errors of a `lake build` log, or its warnings when `--wfail` stopped on those alone.
    /// A broken definition comes first, since the examples and theorems about it fail with it.
    fn build(&self, log: &str) -> Vec<Diagnostic> {
        let messages = lean_messages(log);
        let errors = messages.iter().any(|message| message.error);
        let mut found: Vec<_> = messages
            .iter()
            .filter(|message| message.error == errors)
            .take(MAX_DIAGNOSTICS)
            .map(|message| {
                let path = Path::new(&message.file);
                let file = if path.is_absolute() {
                    relative(self.root, path)
                } else {
                    format!("formal/{}", message.file)
                };
                let mut found =
                    self.lean_error(Stage::LakeBuild, &file, message.line, &message.text);
                if !errors {
                    proved_with_warning(&mut found, &message.text);
                }
                found
            })
            .collect();
        found.sort_by_key(|diagnostic| match diagnostic.code {
            Code::Scenario => 1,
            Code::RuleUnproved => 2,
            _ => 0,
        });
        found
    }

    /// `text` names a scenario as `spec "<slug>", route "<route>", scenario "<title>"`.
    fn replay(&self, text: &str) -> Diagnostic {
        let mut found = Diagnostic::new(Stage::BddScenarios, Code::Replay, headline(text));
        let feature = self
            .features
            .iter()
            .find(|feature| text.contains(&format!("spec {:?}, ", feature.slug)));
        let Some(feature) = feature else {
            return found;
        };
        found.lean = self.model_place(feature);
        found.spec = located(self.root, feature.title_place());
        for scenario in &feature.scenarios {
            let expected = json!(scenario.output);
            let prefix = format!("scenario {:?}: expected {expected}, got ", scenario.title);
            if let Some((_, actual)) = text.split_once(&prefix) {
                self.set_scenario(&mut found, feature, scenario);
                found.counterexample = Some(Counterexample {
                    input: json!(scenario.input),
                    expected,
                    actual: parse_value(actual.lines().next().unwrap_or_default()),
                    suite: None,
                    seed: None,
                    steps: None,
                });
                break;
            }
        }
        found
    }

    /// An axiom or kernel error, with the rule whose theorem it names.
    fn proof(&self, stage: Stage, text: &str) -> Diagnostic {
        // Each of these lines names a problem of its own, so everything in the diagnostic has to
        // come from the first one, which is the headline.
        let is_meaning = |line: &str| MEANING_LABELS.iter().any(|label| line.starts_with(label));
        let text = text
            .lines()
            .find(|line| is_meaning(line) || line.starts_with("VACUOUS_THM:"))
            .unwrap_or(text);
        let says_nothing = [
            "tautological",
            "VACUOUS_THM:",
            "proves nothing",
            "states nothing about the model",
        ];
        let code = if is_meaning(text) {
            Code::Meaning
        } else if says_nothing.iter().any(|said| text.contains(said)) {
            Code::RuleMissing
        } else {
            stage.code()
        };
        let mut found = Diagnostic::new(stage, code, headline(text));
        let place = stated_place(text)
            .and_then(|(line, module)| Some((Some(line), self.lean_file(module)?)));
        let place = place.or_else(|| {
            lean_names(text).find_map(|name| self.lean_file(name).map(|file| (None, file)))
        });
        let Some((line, file)) = place else {
            return found;
        };
        if let Some(feature) = self.by_lean_file(&file) {
            let named = bdd_rules(&feature.rules)
                .find(|(_, _, name)| mentions(text, name))
                .map(|(number, _, _)| number);
            if let Some(number) = named {
                self.set_rule(&mut found, feature, number);
            }
        }
        found.lean = Some(Location { file, line });
        found
    }

    /// The file of the module that declares `name`: the longest start of the name that is the
    /// module of a feature or a file in `formal`.
    fn lean_file(&self, name: &str) -> Option<String> {
        let name = name.strip_prefix("Specs.")?;
        name.char_indices()
            .filter(|(_, ch)| *ch == '.')
            .map(|(at, _)| at)
            .chain([name.len()])
            .rev()
            .map(|end| &name[..end])
            .find_map(|module| {
                let file = format!("formal/Specs/{}.lean", module.replace('.', "/"));
                let is_feature = self.features.iter().any(|feature| feature.module == module);
                (is_feature || self.root.join(&file).is_file()).then_some(file)
            })
    }

    /// The feature that a suite recorded a failing input for, or else the one its output names.
    fn feature_of(&self, shrunk: Option<&(String, Value)>, text: &str) -> Option<&FeatureSpec> {
        let named = || {
            let place = |feature: &&FeatureSpec| text.find(&format!("spec {:?}", feature.slug));
            let named = self
                .features
                .iter()
                .filter(|feature| place(feature).is_some());
            named.min_by_key(place)
        };
        shrunk
            .and_then(|(slug, _)| self.by_slug(slug))
            .or_else(named)
    }

    fn suite(&self, suite: &SuiteReportEntry, facts: &SuiteFacts) -> Diagnostic {
        let stage = Stage::OracleParity;
        let name = &suite.language;
        let text = strip_ansi(&suite.detail);
        let shrunk = facts.failing.first();
        // The outputs in this message are both the oracle's, so they say nothing about the
        // implementation.
        let distrusted = facts.exited_zero && text.contains(DISTRUSTED_REPLY);
        let witness = (!distrusted)
            .then(|| report::counterexample(&text, shrunk.map(|(_, input)| input)))
            .flatten();
        let Some(mut witness) = witness else {
            let (code, message) = if let Some((_, input)) = shrunk {
                (Code::Mismatch, format!("its parity test fails for {input}"))
            } else if facts.exited_zero {
                (Code::Evidence, headline(&text))
            } else if let Some(problem) = &facts.problem {
                (Code::Suite, headline(problem))
            } else if never_started(&text) {
                (Code::ParitySetup, headline(&text))
            } else {
                (Code::Suite, failure_line(&text))
            };
            let mut found =
                Diagnostic::new(stage, code, format!("the {name} suite failed: {message}"));
            found.spec = self
                .feature_of(shrunk, &text)
                .and_then(|feature| located(self.root, feature.title_place()));
            explain_missing_module(&mut found);
            self.explain_go(&mut found);
            return found;
        };
        witness.suite = Some(name.clone());
        witness.seed = parity_seed(&text);
        let shown = |value: &Value| {
            let text = value
                .as_str()
                .map_or_else(|| value.to_string(), str::to_owned);
            // A line of a diff can end with the comma of a longer object.
            clip_line(text.replace('\n', " ").trim_end_matches(','), 160)
        };
        let one_input = || {
            let [input, expected, actual] =
                [&witness.input, &witness.expected, &witness.actual].map(shown);
            (format!("for {input}"), input, expected, actual)
        };
        let mut sequence = None;
        let (at, place, expected, actual) =
            sequence_text::Difference::of(&witness).map_or_else(one_input, |steps| {
                let (place, expected, actual) = steps.summary();
                sequence = Some(steps.shown(&witness.input["setup"]));
                (format!("at {place}"), place, expected, actual)
            });
        let mut found = Diagnostic::new(
            stage,
            Code::Mismatch,
            format!(
                "the {name} suite disagrees with the model {at}: expected {expected}, got {actual}"
            ),
        );
        found.hint = mismatch_hint(&text, &witness, (&place, &expected), shown);
        let only = match self.features.as_slice() {
            [only] => Some(only),
            _ => None,
        };
        let feature = self.feature_of(shrunk, &text).or(only);
        if let Some(feature) = feature {
            found.lean = self.model_place(feature);
            found.spec = located(self.root, feature.title_place());
            let input = witness.input.as_object();
            let scenario = feature
                .scenarios
                .iter()
                .find(|scenario| Some(&scenario.input) == input);
            if let Some(scenario) = scenario {
                self.set_scenario(&mut found, feature, scenario);
            }
            // With several rules, nothing tells which of them this input falls under.
            if let ([only], None) = (feature.rules.as_slice(), &found.scenario) {
                found.rule = Some(only.clone());
                found.spec = located(self.root, feature.rule_place(0));
            }
        }
        explain_output_range(&mut found, &witness);
        Self::explain_range(&mut found, &witness);
        self.explain_keys(&mut found, &witness, feature);
        for value in [
            &mut witness.input,
            &mut witness.expected,
            &mut witness.actual,
        ] {
            *value = clip_value(std::mem::take(value), VALUE_BYTES);
        }
        witness.steps = sequence;
        found.counterexample = Some(witness);
        found
    }
}

/// What to do about `witness`, which `text` describes.
/// `place` is the input or the command that `expected` belongs to.
fn mismatch_hint(
    text: &str,
    witness: &Counterexample,
    (place, expected): (&str, &str),
    shown: impl Fn(&Value) -> String,
) -> String {
    let input = shown(&witness.input);
    if text.contains(sequence_text::LEAKED) {
        sequence_text::LEAKED.to_owned()
    } else if text.contains(KEEPS_STATE) {
        format!(
            "Find what evaluate keeps between calls, such as a global variable or a cache. {input} got the first wrong answer. That input or one before it can have changed the state."
        )
    } else if text.contains(PROCESS_ENDED) {
        format!(
            "Find out why the process ended. The suite's output can tell. {input} was the last case, but an earlier one can be the cause."
        )
    } else {
        format!("Fix the implementation so that {place} gives {expected}.")
    }
}

/// Follows the input that passed at one time and failed at another.
pub(crate) const KEEPS_STATE: &str = "So evaluate keeps state between calls, or uses something besides its input, such as a map's order, the time or a random number.";

/// Says that an input may be innocent.
pub(crate) const PROCESS_ENDED: &str = "The process ended during this case, so no simpler input could be tried. The cause can be an earlier case, for example a goroutine or a thread that it started and that failed later. What the suite printed can tell more.";

impl Index<'_> {
    /// The model's own result does not fit the interface, so the code is not to blame.
    fn explain_range(found: &mut Diagnostic, witness: &Counterexample) {
        let Some((field, _)) =
            refused_result(witness).filter(|(_, rest)| rest.starts_with("exceeds MAX_SAFE_INT"))
        else {
            return;
        };
        let input = clip_line(&compact(&witness.input), 160);
        found.code = Code::Range;
        found.message = format!(
            "the {} suite compared input {input}, for which the model's own result {field:?} has a magnitude above 9007199254740991, the largest that JSON carries exactly. This says nothing about your code.",
            witness.suite.as_deref().unwrap_or_default()
        );
        found.hint = "Ask the user to add a rule and a scenario to the feature that say what happens for large inputs, such as a cap, then follow it in the model and in your code.".into();
    }

    /// An output with other keys than the model's is a matter of the names the adapter returns.
    fn explain_keys(
        &self,
        found: &mut Diagnostic,
        witness: &Counterexample,
        feature: Option<&FeatureSpec>,
    ) {
        let Some((missing, extra)) = key_differences(&witness.expected, &witness.actual) else {
            return;
        };
        let suite = witness.suite.as_deref().unwrap_or_default();
        let test = feature.and_then(|feature| {
            gherkin::harness::generated_tests(self.root, feature)
                .into_iter()
                .find(|(tag, _)| tag.eq_ignore_ascii_case(suite))
                .map(|(_, path)| relative(self.root, &path))
        });
        let adapter = test.as_ref().map_or_else(
            || "the parity test".to_owned(),
            |path| format!("`evaluate` in {path}"),
        );
        found.message = format!(
            "the {suite} suite: the output for {} has other keys than the model's: missing [{missing}], not in the model [{extra}]",
            clip_line(&compact(&witness.input), 160)
        );
        found.hint = format!(
            "Return the keys of the feature's output from {adapter}. If your code uses other names, map them there."
        );
        found.file = test.map(|file| Location { file, line: None });
    }
}

impl Index<'_> {
    /// Go names the place of what it cannot find or compile.
    fn explain_go(&self, found: &mut Diagnostic) {
        let text = &found.message;
        if text.contains("does not contain main module") || text.contains("go.mod file not found") {
            found.hint = format!(
                "The tests are outside the Go module where the command runs. Give the suite a `cwd` in .bluffproof.toml with the go.mod of the tests: {GO_LAYOUTS}"
            );
            return;
        }
        let Some((before, after)) = text.split_once(".go:") else {
            return;
        };
        let line: usize = match after.split(':').next().map(str::parse) {
            Some(Ok(line)) => line,
            _ => return,
        };
        let path = before.rsplit(' ').next().unwrap_or_default();
        let file = format!("{path}.go");
        let hint = go_import_hint(after)
            .unwrap_or_else(|| format!("Correct the Go code at {file}:{line}."));
        found.hint = hint;
        // A suite with a `cwd` names its files from there.
        found.file = self.root.join(&file).is_file().then_some(Location {
            file,
            line: Some(line),
        });
    }
}

/// The section of the guide about a `go.mod` that is not in the main folder.
pub(crate) const GO_LAYOUTS: &str =
    "https://github.com/minikin/bluffproof/blob/main/docs/guides/go.md#other-layouts";

/// What to do about an import that Go cannot resolve.
fn go_import_hint(error: &str) -> Option<String> {
    let hint = if let Some((_, rest)) = error.split_once("no required module provides package ") {
        let package = rest.split([';', ' ']).next().unwrap_or_default();
        format!(
            "For a package of your own, correct the path of that import. For one of another module, run `go get {package}`."
        )
    } else if error.contains(" is not in std") || error.contains("local import ") {
        "Import your own package by its full path: the module name in go.mod, then the directory, as in `example.com/shop/cart`.".into()
    } else if error.contains("missing go.sum entry") {
        "Run `go mod tidy` in the directory of go.mod, and commit go.mod and go.sum.".into()
    } else {
        return None;
    };
    Some(hint)
}

/// Whether `verify` could not start the suite, because of what `Suite::check` found.
fn never_started(text: &str) -> bool {
    let missing = text.starts_with("program ") && text.contains(" is missing");
    missing || text.starts_with("working directory does not exist")
}

/// The keys `actual` lacks and the ones it has beyond `expected`, when both are outputs and their
/// keys differ.
fn key_differences(expected: &Value, actual: &Value) -> Option<(String, String)> {
    let object = |value: &Value| {
        let parsed = value.as_str().map_or_else(|| value.clone(), parse_value);
        match parsed {
            // A rejection is not an output.
            Value::Object(map) if !(map.len() == 1 && map.contains_key("error")) => Some(map),
            _ => None,
        }
    };
    let (expected, actual) = (object(expected)?, object(actual)?);
    let only = |these: &Map<String, Value>, those: &Map<String, Value>| {
        let names: Vec<_> = these
            .keys()
            .filter(|key| !those.contains_key(*key))
            .map(|key| format!("{key:?}"))
            .collect();
        clip_line(&names.join(", "), 160)
    };
    let found = (only(&expected, &actual), only(&actual, &expected));
    (!found.0.is_empty() || !found.1.is_empty()).then_some(found)
}

fn compact(value: &Value) -> String {
    value
        .as_str()
        .map_or_else(|| value.to_string(), str::to_owned)
}

/// Node names the file it cannot import, and wants the extension that bundlers leave out.
fn explain_missing_module(found: &mut Diagnostic) {
    let Some((_, rest)) = found
        .message
        .split_once("ERR_MODULE_NOT_FOUND]: Cannot find module '")
    else {
        return;
    };
    let path = Path::new(rest.split('\'').next().unwrap_or_default());
    let names: Vec<_> = modules_beside(path)
        .iter()
        .filter_map(|file| Some(format!("`{}`", file.file_name()?.to_str()?)))
        .collect();
    found.hint = if names.is_empty() {
        "There is no such file: correct the path of that import.".to_owned()
    } else {
        format!(
            "Import {} by its full name: Node does not guess an extension.",
            names.join(" or ")
        )
    };
}

/// The modules that an import of `path` can have meant: `path` with an extension added, or for a
/// JavaScript name the TypeScript source it would be built from.
fn modules_beside(path: &Path) -> Vec<PathBuf> {
    let added = ["ts", "mts", "cts", "js", "mjs", "cjs"].map(|extension| {
        let mut name = path.as_os_str().to_owned();
        name.push(".");
        name.push(extension);
        PathBuf::from(name)
    });
    let source = [("js", "ts"), ("mjs", "mts"), ("cjs", "cts")]
        .iter()
        .find(|(built, _)| path.extension().is_some_and(|found| found == *built))
        .map(|(_, extension)| path.with_extension(extension));
    added
        .into_iter()
        .chain(source)
        .filter(|file| file.is_file())
        .collect()
}

/// A theorem that only draws warnings is proved. `verify` still stops on every warning.
fn proved_with_warning(found: &mut Diagnostic, lean: &str) {
    let Some(title) = found.rule.as_deref() else {
        return;
    };
    let warning = lean.lines().next().unwrap_or_default();
    // Such a theorem is not proved.
    if found.code != Code::RuleUnproved || lean.contains("sorry") {
        return;
    }
    let unused = warning
        .split_once("Variable name `")
        .filter(|(_, rest)| rest.contains("is not explicitly referenced"))
        .or_else(|| warning.split_once("unused variable `"))
        .and_then(|(_, rest)| rest.split('`').next());
    found.code = Code::Build;
    found.message = clip_text(
        &format!("rule {title:?} is proved, but Lean warns about its theorem: {warning}"),
        MESSAGE_BYTES,
    );
    found.hint = unused.map_or_else(
        || "Fix the warning at the named line: `verify` stops on every warning.".to_owned(),
        |name| {
            format!(
                "Remove `{name}` from the theorem's statement, or use it: `verify` stops on every warning."
            )
        },
    );
}

/// The model's own result is outside a `@range` of the output, so the code is not to blame.
fn explain_output_range(found: &mut Diagnostic, witness: &Counterexample) {
    let refused = refused_result(witness)
        .and_then(|(field, rest)| Some((field, rest.strip_prefix("is ")?)))
        .filter(|(_, rest)| rest.contains(", outside its range "));
    let Some((field, rest)) = refused else {
        return;
    };
    let input = clip_line(&witness.input.to_string(), 160);
    found.message = format!(
        "for {input} the model's own result `{field}` is {rest}. This says nothing about your code"
    );
    let function = if is_sequence(witness) {
        ""
    } else {
        "`evaluate` in "
    };
    found.hint = format!(
        "Correct {function}the Lean model, or ask whoever owns the rules whether the `@range` of `{field}` is right. If no caller can pass such an input, a `@range` for the input can say so."
    );
}

/// Whether the input is a sequence of commands.
fn is_sequence(witness: &Counterexample) -> bool {
    witness.input.get("commands").is_some_and(Value::is_array)
}

/// The field of the model's own result that the oracle refused, and why. A command of a sequence has
/// fields such as `next.result.ticket`, and `state.held` for the state after it.
fn refused_result(witness: &Counterexample) -> Option<(&str, &str)> {
    let error = witness.expected.get("error")?.as_str()?;
    let (field, rest) = error.strip_prefix("field '")?.split_once("' ")?;
    if is_sequence(witness) {
        let is_result = field.starts_with("state.") || field.contains(".result.");
        if is_result {
            return Some((field, rest));
        }
    }
    Some((field.strip_prefix("result.")?, rest))
}

/// Starts the error of a suite whose log of oracle replies is not what the oracle answers.
pub(crate) const DISTRUSTED_REPLY: &str = "the logged oracle reply for spec";

/// What a suite run showed besides its output.
#[derive(Clone, Debug, Default)]
pub(crate) struct SuiteFacts {
    /// The slug and the shrunk input of each failure a generated parity test recorded.
    pub(crate) failing: Vec<(String, Value)>,
    /// The runner passed, and `verify` rejected its evidence.
    pub(crate) exited_zero: bool,
    /// Why `verify` rejected an adapter. An error that the adapter prints then only follows from it.
    pub(crate) problem: Option<String>,
}

/// What a model returns for the scenario at `scenario`, counted from zero.
#[derive(Clone, Debug)]
pub(crate) struct ModelValue {
    pub(crate) module: String,
    pub(crate) scenario: usize,
    pub(crate) value: Value,
}

/// The file, from `formal/`, and the line of each error in a Lake log.
pub(crate) fn lean_errors(log: &str) -> Vec<(String, usize)> {
    let errors = lean_messages(log).into_iter().filter(|found| found.error);
    errors.map(|found| (found.file, found.line)).collect()
}

struct LeanMessage {
    error: bool,
    file: String,
    line: usize,
    text: String,
}

/// The `error: <file>:<line>:<column>: <text>` entries of a Lake log, with the lines under each.
fn lean_messages(log: &str) -> Vec<LeanMessage> {
    const LINES: usize = 8;
    let mut found: Vec<LeanMessage> = Vec::new();
    let mut open = false;
    let mut lines = 0;
    for raw in log.lines() {
        let line = strip_ansi(raw);
        let entry = [("error: ", true), ("warning: ", false)]
            .into_iter()
            .find_map(|(prefix, error)| Some((error, line.strip_prefix(prefix)?)))
            .and_then(|(error, rest)| {
                let end = rest.find(".lean:")? + ".lean".len();
                let mut parts = rest[end + 1..].splitn(3, ':');
                let number = parts.next()?.parse().ok()?;
                parts.next()?.parse::<usize>().ok()?;
                Some(LeanMessage {
                    error,
                    file: rest[..end].trim_start_matches("./").to_owned(),
                    line: number,
                    text: parts.next()?.trim().to_owned(),
                })
            });
        if let Some(message) = entry {
            found.push(message);
            (open, lines) = (true, 0);
            continue;
        }
        let ends = ["error: ", "warning: ", "info: ", "trace: ", "Some required"]
            .iter()
            .any(|prefix| line.starts_with(prefix))
            || line.starts_with(['✔', '✖', '⚠', 'ℹ']);
        open &= !ends;
        if open
            && lines < LINES
            && !line.trim().is_empty()
            && let Some(last) = found.last_mut()
        {
            last.text.push('\n');
            last.text.push_str(line.trim_end());
            lines += 1;
        }
    }
    found
}

/// JSON when `text` is JSON, else the text itself.
pub(crate) fn parse_value(text: &str) -> Value {
    serde_json::from_str(text.trim()).unwrap_or_else(|_| Value::String(text.trim().to_owned()))
}

/// The seed a failing generated parity test prints.
fn parity_seed(text: &str) -> Option<u64> {
    let (_, rest) = text.rsplit_once("BLUFFPROOF_PARITY_SEED=")?;
    rest.split(|ch: char| !ch.is_ascii_digit())
        .next()?
        .parse()
        .ok()
}

/// The first line of `text` that says something: a line that ends in a colon introduces the next.
fn headline(text: &str) -> String {
    let mut lines = text.lines().map(str::trim).filter(|line| !line.is_empty());
    let first = lines.next().unwrap_or("no output");
    match lines.next() {
        Some(next) if first.ends_with(':') => format!("{first} {next}"),
        _ => first.to_owned(),
    }
}

/// The line of a test log that most likely says why it failed.
fn failure_line(text: &str) -> String {
    let lines = || text.lines().map(str::trim).filter(|line| !line.is_empty());
    let found = ["panicked at", "Error [ERR_", "Error: ", "error: ", "FAIL"]
        .iter()
        .find_map(|word| lines().find(|line| line.contains(word)))
        // For Go code that cannot be compiled or found, the line with `FAIL` names only the package.
        .filter(|line| !line.ends_with("[build failed]") && !line.ends_with("[setup failed]"))
        .or_else(|| lines().find(|line| is_go_error(line)))
        .or_else(|| lines().next_back());
    match found {
        Some(line) if line.ends_with([':', '-']) => {
            let next = lines().skip_while(|other| *other != line).nth(1);
            next.map_or_else(|| line.to_owned(), |next| format!("{line} {next}"))
        }
        // TAP puts a number sign in front of what the test printed.
        Some(line) => line.trim_start_matches("# ").to_owned(),
        None => "it printed nothing".into(),
    }
}

/// Whether `line` is an error of the Go compiler: `file.go:9:10: undefined: x`.
fn is_go_error(line: &str) -> bool {
    line.split_once(".go:")
        .is_some_and(|(_, place)| place.starts_with(|ch: char| ch.is_ascii_digit()))
}

/// Fills in what a failed `verify` tells people, agents and scripts, and returns its exit code.
/// `code` is what the stages returned: a run they call passed keeps 0.
pub(crate) fn conclude(
    root: &Path,
    config_path: Option<&Path>,
    report: &mut VerifyReport,
    code: i32,
) -> i32 {
    if code == 0 {
        report.decision = report.decide(0);
        return 0;
    }
    let stage = report::failed_stage_name(report)
        .and_then(Stage::from_label)
        .unwrap_or(Stage::Output);
    let text = report.failure_excerpt.clone().unwrap_or_default();
    // The first line names the stage again.
    let body = match text.split_once('\n') {
        Some((first, rest)) if first.ends_with("failed:") && stage != Stage::OracleParity => rest,
        _ => &text,
    };
    let mut found = stage_diagnostics(root, config_path, report, stage, body);
    if found.is_empty() {
        let failure = Failure::at(stage, stage.code())(if body.trim().is_empty() {
            "verification failed without a message"
        } else {
            body
        });
        found = failure.diagnostics(root);
    }
    found.sort_by_key(|diagnostic| diagnostic.counterexample.is_none());
    report.failed_stage = Some(stage);
    report.log_path = write_log(root, report);
    report.next_action = found
        .first()
        .map(|first| next_action(root, config_path, first));
    let code = found.first().map_or(1, |first| first.code.exit_code());
    report.diagnostics = found;
    report.decision = report.decide(code);
    code
}

/// What the failed `stage` says went wrong, read from what it recorded or printed.
fn stage_diagnostics(
    root: &Path,
    config_path: Option<&Path>,
    report: &VerifyReport,
    stage: Stage,
    body: &str,
) -> Vec<Diagnostic> {
    let index = || Index::load(root, config_path);
    if let Some(failure) = &report.failure {
        let mut found = failure.diagnostics(root);
        if failure.code == Code::RuleMissing {
            name_missing_rule(&index(), &mut found);
        }
        return found;
    }
    if let Some((code, message)) = not_judged(stage, body) {
        return Failure::at(stage, code)(message).diagnostics(root);
    }
    match stage {
        Stage::ForbiddenScan => index().forbidden(body),
        Stage::LakeBuild => {
            let mut index = index();
            index.model_values = &report.model_values;
            index.build(body)
        }
        Stage::BddScenarios => vec![index().replay(body)],
        Stage::KernelCheck | Stage::AxiomAudit => vec![index().proof(stage, body)],
        Stage::OracleParity => suite_diagnostics(&index(), report),
        _ => Vec::new(),
    }
}

/// The failures where Lean had no chance to judge the project, with the line that says why.
fn not_judged(stage: Stage, body: &str) -> Option<(Code, &str)> {
    if !matches!(
        stage,
        Stage::LakeBuild | Stage::KernelCheck | Stage::AxiomAudit
    ) {
        return None;
    }
    body.lines().find_map(|line| {
        if line.starts_with(STOPPED) || line.starts_with(UNREADABLE) {
            Some((Code::Internal, line))
        } else if line.starts_with(BUILD_CHANGED) {
            Some((Code::Stamp, line))
        } else if line.contains(FOREIGN_BUILD) {
            let message = line.strip_prefix("uncaught exception: ").unwrap_or(line);
            Some((Code::ForeignBuild, message))
        } else {
            None
        }
    })
}

fn suite_diagnostics(index: &Index<'_>, report: &VerifyReport) -> Vec<Diagnostic> {
    let facts = SuiteFacts::default();
    report
        .suites
        .iter()
        .filter(|suite| !suite.passed)
        .take(MAX_DIAGNOSTICS)
        .map(|suite| {
            let facts = report.suite_facts.get(&suite.language).unwrap_or(&facts);
            index.suite(suite, facts)
        })
        .collect()
}

/// Puts a failure to write the reports or the stamp in front of what `verify` found before.
pub(crate) fn conclude_late(
    report: &mut VerifyReport,
    stage: Stage,
    code: Code,
    message: &str,
) -> i32 {
    let first = Diagnostic::new(stage, code, message);
    let code = first.code.exit_code();
    report.decision = report.decide(code);
    report.failed_stage = Some(stage);
    report.next_action = Some(format!(
        "{} Then run `bluffproof verify` again.",
        first.hint
    ));
    report.diagnostics.insert(0, first);
    code
}

fn name_missing_rule(index: &Index<'_>, found: &mut [Diagnostic]) {
    for diagnostic in found {
        let Some(place) = &diagnostic.lean else {
            continue;
        };
        let Some(feature) = index.by_lean_file(&place.file) else {
            continue;
        };
        let message = diagnostic.message.clone();
        let rule = bdd_rules(&feature.rules).find(|(number, title, name)| {
            message.contains(&format!("Rule {number}: {title} (")) || mentions(&message, name)
        });
        if let Some((number, _, _)) = rule {
            index.set_rule(diagnostic, feature, number);
        }
    }
}

/// The hint of the first diagnostic and the smallest command that checks the fix.
fn next_action(root: &Path, config_path: Option<&Path>, first: &Diagnostic) -> String {
    // `--spec` takes the specs only, not a helper module beside them.
    let module = first
        .lean
        .as_ref()
        .and_then(|place| {
            place
                .file
                .strip_prefix("formal/Specs/")?
                .strip_suffix(".lean")
        })
        .filter(|name| is_shell_safe(name) && !name.contains('/') && *name != "OracleWire");
    let command = match first.code {
        Code::Forbidden
        | Code::Build
        | Code::RuleUnproved
        | Code::RuleMissing
        | Code::Kernel
        | Code::Audit
        | Code::Meaning
        | Code::Scenario
        | Code::Replay => module.map_or_else(
            || "bluffproof verify --proof-only".to_owned(),
            |module| format!("bluffproof verify --proof-only --spec {module}"),
        ),
        Code::Strength | Code::Unscored => "bluffproof verify --require-suites".to_owned(),
        Code::Mismatch | Code::Range | Code::Suite | Code::Evidence => {
            let suite = first
                .counterexample
                .as_ref()
                .and_then(|found| found.suite.as_deref())
                .filter(|name| is_shell_safe(name) && is_configured(root, config_path, name));
            suite.map_or_else(
                || "bluffproof verify --require-suites".to_owned(),
                |suite| format!("bluffproof verify --suite {suite} --require-suites"),
            )
        }
        _ => "bluffproof verify".to_owned(),
    };
    format!("{} Then run `{command}`.", first.hint)
}

fn is_configured(root: &Path, config_path: Option<&Path>, name: &str) -> bool {
    matches!(Config::load(root, config_path), Ok(Some((_, config)))
        if config.suites.as_ref().is_some_and(|suites| suites.contains_key(name)))
}

/// Writes everything the failed run captured to [`LOG_PATH`], and returns that path.
fn write_log(root: &Path, report: &VerifyReport) -> Option<String> {
    let text = report::full_log(report);
    if text.trim().is_empty() || !root.join("formal").is_dir() {
        return None;
    }
    match crate::agents::write_in_project(root, Path::new(LOG_PATH), text.as_bytes()) {
        Ok(()) => Some(LOG_PATH.into()),
        Err(err) => {
            eprintln!("warning: could not write the complete log: {err}");
            None
        }
    }
}

/// The JSON of a failed run, cut until it fits in [`MAX_OUTPUT`].
pub(crate) fn fit<T: Clone + Serialize + Shrink>(report: &T) -> String {
    const STEPS: [(usize, usize, usize); 8] = [
        (5_000, 20, 40),
        (5_000, 20, 5),
        (3_000, 10, 5),
        (1_500, 10, 3),
        (800, 6, 2),
        (400, 4, 1),
        (200, 3, 1),
        (100, 2, 1),
    ];
    let mut text = String::new();
    for (bytes, items, passed) in STEPS {
        let mut smaller = report.clone();
        smaller.shrink(bytes, items, passed);
        text = to_json(&smaller);
        if text.len() < MAX_OUTPUT {
            break;
        }
    }
    text
}

pub(crate) fn to_json(report: &impl Serialize) -> String {
    serde_json::to_string_pretty(report).expect("report fields serialize to JSON")
}

pub(crate) trait Shrink {
    /// Cuts each text to `bytes`, and lists to `items`, or `passed` for lists of what is fine.
    fn shrink(&mut self, bytes: usize, items: usize, passed: usize);
}

/// The fields about a failure that the reports of `check-approved` and `plan` share with the
/// others.
#[derive(Default, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct Outcome {
    failed_stage: Option<Stage>,
    diagnostics: Vec<Diagnostic>,
    next_action: Option<String>,
    log_path: Option<String>,
}

impl Outcome {
    pub(crate) fn failed(stage: Stage, code: Code, message: &str) -> Self {
        let found = Diagnostic::new(stage, code, message);
        Self {
            failed_stage: Some(stage),
            next_action: Some(found.hint.clone()),
            diagnostics: vec![found],
            log_path: None,
        }
    }

    /// The report of a command that could not decide, with `details` that only it has.
    pub(crate) fn error(
        command: &'static str,
        stage: Stage,
        message: &str,
        details: Value,
    ) -> Value {
        let mut report = json!({
            "schemaVersion": SCHEMA_VERSION,
            "command": command,
            "decision": "error",
            "error": message,
        });
        for part in [json!(Self::failed(stage, stage.code(), message)), details] {
            if let (Value::Object(report), Value::Object(part)) = (&mut report, part) {
                report.extend(part);
            }
        }
        report
    }
}

/// The JSON report of `compile`, `doctor` and `agents`.
#[derive(Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct CommandReport {
    schema_version: u32,
    command: &'static str,
    passed: bool,
    failed_stage: Option<Stage>,
    diagnostics: Vec<Diagnostic>,
    next_action: Option<String>,
    log_path: Option<String>,
    /// How many entries of each list [`fit`] left out.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    omitted: BTreeMap<String, usize>,
    /// What only this command reports.
    #[serde(flatten)]
    details: Map<String, Value>,
}

impl CommandReport {
    pub(crate) fn new(command: &'static str, details: Map<String, Value>) -> Self {
        Self {
            schema_version: SCHEMA_VERSION,
            command,
            passed: true,
            failed_stage: None,
            diagnostics: Vec::new(),
            next_action: None,
            log_path: None,
            omitted: BTreeMap::new(),
            details,
        }
    }

    pub(crate) fn failed(mut self, root: &Path, failures: &[Failure]) -> Self {
        self.diagnostics = failures
            .iter()
            .flat_map(|failure| failure.diagnostics(root))
            .collect();
        self.passed = self.diagnostics.is_empty();
        if let Some(first) = self.diagnostics.first() {
            let again = format!("`bluffproof {}`", self.command);
            self.failed_stage = Some(first.stage);
            self.next_action = Some(if first.hint.contains(&again) {
                first.hint.clone()
            } else {
                format!("{} Then run {again}.", first.hint)
            });
        }
        self
    }

    /// A passing report is what the command found out, so nothing of it is left out.
    pub(crate) fn to_json(&self) -> String {
        if self.passed {
            to_json(self)
        } else {
            fit(self)
        }
    }

    pub(crate) fn print(&self) {
        println!("{}", self.to_json());
    }

    fn leave_out(&mut self, name: &str, count: usize) {
        if count > 0 {
            self.omitted.insert(name.to_owned(), count);
        }
    }
}

impl Shrink for CommandReport {
    fn shrink(&mut self, bytes: usize, items: usize, passed: usize) {
        self.leave_out("diagnostics", self.diagnostics.len().saturating_sub(items));
        self.diagnostics.truncate(items);
        for found in &mut self.diagnostics {
            found.shrink(bytes);
        }
        if let Some(next) = &mut self.next_action {
            *next = clip_line(next, bytes);
        }
        let kept = passed.max(items);
        let long: Vec<_> = (self.details.iter())
            .filter_map(|(name, value)| Some((name.clone(), value.as_array()?.len())))
            .collect();
        for (name, length) in long {
            self.leave_out(&name, length.saturating_sub(kept));
        }
        for value in self.details.values_mut() {
            match value {
                Value::Array(list) => {
                    list.truncate(kept);
                    for item in list {
                        *item = clip_value(std::mem::take(item), bytes);
                    }
                }
                Value::String(text) => *text = clip_line(text, bytes),
                _ => {}
            }
        }
    }
}

/// GitHub workflow commands that show the first diagnostics on the lines they name.
pub(crate) fn annotations(root: &Path, diagnostics: &[Diagnostic]) -> String {
    let workspace = std::env::var_os("GITHUB_WORKSPACE").map(PathBuf::from);
    annotate(&below_workspace(root, workspace.as_deref()), diagnostics)
}

/// The project directory relative to the workspace, whichever links lead to either.
fn below_workspace(root: &Path, workspace: Option<&Path>) -> PathBuf {
    let resolved = |path: &Path| path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    workspace
        .and_then(|workspace| {
            let root = resolved(root);
            root.strip_prefix(resolved(workspace))
                .ok()
                .map(Path::to_path_buf)
        })
        .unwrap_or_default()
}

fn annotate(prefix: &Path, diagnostics: &[Diagnostic]) -> String {
    let data = |text: &str| {
        text.replace('%', "%25")
            .replace('\r', "%0D")
            .replace('\n', "%0A")
    };
    let property = |text: &str| data(text).replace(':', "%3A").replace(',', "%2C");
    let mut lines = Vec::new();
    for found in diagnostics {
        let title = property(&format!("Bluffproof {}", found.code.id()));
        let message = data(&format!("{}\n{}", found.message, found.hint));
        let places: Vec<_> = found.places().collect();
        if places.is_empty() {
            lines.push(format!("::error title={title}::{message}\n"));
        }
        for place in places {
            let file = property(&prefix.join(&place.file).display().to_string());
            let line = place
                .line
                .map_or_else(String::new, |line| format!(",line={line}"));
            lines.push(format!(
                "::error file={file}{line},title={title}::{message}\n"
            ));
        }
    }
    lines.truncate(MAX_ANNOTATIONS);
    lines.concat()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::report::{Decision, GateStatus};

    #[test]
    fn the_reference_page_lists_every_code() {
        let page = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/reference");
        // Published crates have no workspace documentation.
        let Ok(page) = fs::read_to_string(page.join("json-report.md")) else {
            return;
        };
        let documented: Vec<_> = page
            .lines()
            .filter(|line| line.starts_with("| `BP"))
            .collect();
        let expected: Vec<_> = Code::ALL
            .iter()
            .map(|code| {
                let (id, exit, meaning) = (code.id(), code.exit_code(), code.meaning());
                assert_eq!(json!(code), id);
                format!("| `{id}` | {exit} | {meaning} |")
            })
            .collect();
        assert_eq!(documented, expected);
    }

    #[test]
    fn lean_lines_belong_to_the_example_or_rule_around_them() {
        let source = "\
def evaluate (input : SpecInput) : SpecOutput :=
  { fee := 7 }
-- BEGIN GENERATED EXAMPLES (do not edit)
-- Scenario: One
example : evaluate { total := 1 } = { fee := 7 } := by
  first | decide | rfl
-- Scenario: Two
example : evaluate { total := 2 } = { fee := 7 } := by rfl
-- END GENERATED EXAMPLES
theorem helper : True := by
  trivial
-- Rule 2: Renamed
theorem my_name : True := by
  trivial
@[simp] theorem rule_3_title : True := by
  trivial
end Specs.Shipping
";
        for (line, expected) in [
            (2, LeanItem::Other),
            (3, LeanItem::Other),
            (5, LeanItem::Example(0)),
            (6, LeanItem::Example(0)),
            (8, LeanItem::Example(1)),
            (11, LeanItem::Other),
            (14, LeanItem::Rule(2)),
            (16, LeanItem::Rule(3)),
            (17, LeanItem::Other),
        ] {
            assert_eq!(lean_item(source, line), expected, "line {line}");
        }
    }

    #[test]
    fn the_workspace_may_be_named_through_a_link() {
        let dir = tempfile::tempdir().expect("directory");
        let link = dir.path().join("link");
        std::fs::create_dir_all(dir.path().join("work/app")).expect("project");
        std::os::unix::fs::symlink("work", &link).expect("link");
        let root = dir.path().join("work/app");
        for workspace in [&link, &dir.path().join("work")] {
            assert_eq!(below_workspace(&root, Some(workspace)), Path::new("app"));
        }
        assert_eq!(
            below_workspace(&link.join("app"), Some(&dir.path().join("work"))),
            Path::new("app")
        );
        assert_eq!(
            below_workspace(&root, Some(&dir.path().join("other"))),
            Path::new("")
        );
        assert_eq!(below_workspace(&root, None), Path::new(""));
    }

    #[test]
    fn annotations_are_escaped_and_capped() {
        let mut found = Diagnostic::new(Stage::OracleParity, Code::Mismatch, "100%\n::error::x");
        found.hint = "a\rb".into();
        found.spec = Some(Location {
            file: "specs/a,b:c%.feature".into(),
            line: Some(3),
        });
        found.lean = Some(Location {
            file: "formal/Specs/A.lean".into(),
            line: None,
        });
        assert_eq!(
            annotate(Path::new("app"), std::slice::from_ref(&found)),
            "::error file=app/specs/a%2Cb%3Ac%25.feature,line=3,title=Bluffproof BP301::100%25%0A::error::x%0Aa%0Db\n\
             ::error file=app/formal/Specs/A.lean,title=Bluffproof BP301::100%25%0A::error::x%0Aa%0Db\n"
        );
        let many = vec![found; 30];
        assert_eq!(annotate(Path::new(""), &many).lines().count(), 10);
        let nowhere = Diagnostic::new(Stage::Config, Code::Config, "bad");
        assert!(
            annotate(Path::new(""), &[nowhere]).starts_with("::error title=Bluffproof BP011::bad")
        );
    }

    #[test]
    fn a_run_that_could_not_judge_the_proofs_does_not_call_them_bad() {
        for (text, code, decision) in [
            (
                "partial\nThe process ended with signal: 9 (SIGKILL). Memory ran out.",
                Code::Internal,
                Decision::Error,
            ),
            (
                "Lean could not read the compiled modules, so nothing is proved.\nStack overflow",
                Code::Internal,
                Decision::Error,
            ),
            (
                "the build output changed during the run, so nothing is proved.",
                Code::Stamp,
                Decision::Error,
            ),
            (
                "uncaught exception: a compiled module imports «../Low», a name that can stand for another file, so nothing is proved. Run `lake clean` in formal/, or `bluffproof verify --fresh`.",
                Code::ForeignBuild,
                Decision::Failed,
            ),
            (
                "Specs.Shipping proves nothing: it needs at least one theorem about its model",
                Code::RuleMissing,
                Decision::Failed,
            ),
        ] {
            let mut report = VerifyReport {
                forbidden_scan: GateStatus::Passed,
                lake_build: GateStatus::Passed,
                kernel_check: GateStatus::Passed,
                axiom_audit: GateStatus::Failed,
                failure_excerpt: Some(format!("Axiom audit failed:\n{text}")),
                ..VerifyReport::default()
            };
            let root = tempfile::tempdir().expect("root");
            let exit = conclude(root.path(), None, &mut report, 1);
            assert_eq!(exit, code.exit_code());
            assert_eq!(report.diagnostics[0].code, code);
            assert_eq!(report.decision, decision);
        }
    }

    #[test]
    fn a_meaning_error_names_the_place_of_the_problem_in_its_headline() {
        let feature = |slug: &str| {
            let source = "Feature: Count\n  Rule: Count\n    Scenario: One\n      Given value is 1\n      Then result is 1\n  Rule: Count all\n    Scenario: Two\n      Given value is 2\n      Then result is 2\n";
            gherkin::parse_feature(Some(slug), source).expect("feature")
        };
        let index = Index {
            root: Path::new("/nowhere"),
            features: vec![
                feature("01-cart"),
                feature("02-cart-items"),
                feature("03-order"),
            ],
            model_values: &[],
        };
        let other = "NAME:Specs.Cart.max:line 7 of Specs.Cart: the text `max` hides `Max.max`";
        for (first, file, line) in [
            (
                "NAME:Specs.CartItems.max:line 12 of Specs.CartItems: the text `max` hides `Max.max`",
                "formal/Specs/CartItems.lean",
                Some(12),
            ),
            (
                "NAME:Specs.CartItems.max:line 3 of Specs.Order writes `max`",
                "formal/Specs/Order.lean",
                Some(3),
            ),
            (
                "STATEMENT:Specs.CartItems.rule_2_count_all:it states something else",
                "formal/Specs/CartItems.lean",
                None,
            ),
        ] {
            for text in [first.to_owned(), format!("{first}\n{other}")] {
                let found = index.proof(Stage::AxiomAudit, &text);
                assert_eq!(found.message, first);
                let place = found.lean.as_ref().expect("a place");
                assert_eq!((place.file.as_str(), place.line), (file, line), "{first}");
                let module = file
                    .trim_start_matches("formal/Specs/")
                    .trim_end_matches(".lean");
                let next = next_action(Path::new("/nowhere"), None, &found);
                assert!(next.ends_with(&format!("--spec {module}`.")), "{next}");
            }
        }
        let empty = "VACUOUS_THM:Specs.Order.rule_1_count:tautological conclusion: `x` holds";
        for (text, code) in [
            (format!("{other}\n{empty}"), Code::Meaning),
            (format!("{empty}\n{other}"), Code::RuleMissing),
        ] {
            let found = index.proof(Stage::AxiomAudit, &text);
            assert_eq!(found.code, code, "{text}");
            assert_eq!(text.lines().next(), Some(found.message.as_str()));
        }
        let text = "leanchecker: Specs.CartItems.rule_2_count_all fails after Specs.Cart";
        let found = index.proof(Stage::KernelCheck, text);
        assert_eq!(
            found.lean.expect("a place").file,
            "formal/Specs/CartItems.lean"
        );
        assert_eq!(found.rule.as_deref(), Some("Count all"));
    }

    #[test]
    fn the_hint_for_an_empty_theorem_fits_its_reason() {
        for (reason, fix) in [
            ("missing model reference", "about `evaluate input`"),
            ("contradictory hypothesis", "Correct the hypotheses"),
            ("tautological conclusion", "holds for any model"),
            ("same statement as rule_1_kept", "repeats the other rule"),
        ] {
            let failure = Failure::at(Stage::AxiomAudit, Code::RuleMissing)(format!(
                "VACUOUS_THM:Specs.Shipping.t:{reason}"
            ));
            let found = failure.diagnostics(Path::new("."));
            assert!(found[0].hint.contains(fix), "{found:?}");
        }
        assert_eq!(empty_theorem_hint("rule 1 has no theorem"), None);
    }

    /// What a suite that printed `detail` is reported as.
    fn suite_failure(detail: &str) -> Diagnostic {
        let entry = SuiteReportEntry {
            language: "Python".into(),
            command: "true".into(),
            passed: false,
            duration_ms: 1,
            detail: detail.into(),
            oracle_replies: None,
            suite_reported_comparisons: None,
            comparison_mode: None,
        };
        let index = Index {
            root: Path::new("."),
            features: Vec::new(),
            model_values: &[],
        };
        index.suite(&entry, &SuiteFacts::default())
    }

    #[test]
    fn a_model_result_too_large_for_the_interface_does_not_blame_the_code() {
        let found = suite_failure(
            "counterexample input: {\"value\":4503599627370496}\nexpected: {\"error\":\"field 'result.result' exceeds MAX_SAFE_INT (9007199254740991)\"}\nactual: {\"result\":9007199254740992}",
        );
        assert_eq!(found.code, Code::Range);
        assert!(found.message.contains("4503599627370496"), "{found:?}");
        assert!(
            found.message.contains("says nothing about your code"),
            "{found:?}"
        );
        assert!(found.message.contains("has a magnitude above"), "{found:?}");
        assert!(!found.hint.contains("No setting"), "{found:?}");
        assert!(
            !found.hint.starts_with("Fix the implementation"),
            "{found:?}"
        );
        assert!(found.counterexample.is_some());
    }

    #[test]
    fn a_wrong_output_key_is_named() {
        let found = suite_failure(
            "counterexample input: {\"total\":1}\nexpected: {\"fee\":7}\nactual: {\"free\":7}",
        );
        assert_eq!(found.code, Code::Mismatch);
        assert!(
            found
                .message
                .contains("missing [\"fee\"], not in the model [\"free\"]"),
            "{found:?}"
        );
        assert!(found.hint.contains("the parity test"), "{found:?}");
        // A rejection is not an output with other keys.
        let found = suite_failure(
            "counterexample input: 1\nexpected: {\"error\":\"no\"}\nactual: {\"fee\":7}",
        );
        assert!(
            found.hint.starts_with("Fix the implementation"),
            "{found:?}"
        );
    }

    /// The oracle refuses the whole sequence, and only the command that made the number is named.
    #[test]
    fn a_sequence_that_the_model_cannot_answer_does_not_blame_the_code() {
        let failure = |error: &str| {
            suite_failure(&format!(
                "counterexample input: {{\"setup\":{{}},\"commands\":[{{\"name\":\"add\",\"args\":{{\"count\":9}}}}]}}\nexpected: {{\"error\":\"{error}\"}}\nactual: {{\"steps\":[{{\"result\":{{\"total\":9}}}}]}}"
            ))
        };
        let large = "exceeds MAX_SAFE_INT (9007199254740991)";
        for field in ["add.result.total", "state.total"] {
            let found = failure(&format!("field '{field}' {large}"));
            assert_eq!(found.code, Code::Range, "{found:?}");
            assert!(found.message.contains(field), "{found:?}");
            assert!(found.hint.starts_with("Ask the user"), "{found:?}");
        }
        let found = failure("field 'add.result.total' is 9, outside its range 0..5");
        let own = "the model's own result `add.result.total` is 9, outside its range 0..5";
        assert!(found.message.contains(own), "{found:?}");
        assert!(
            found.hint.starts_with("Correct the Lean model"),
            "{found:?}"
        );
    }

    #[test]
    fn a_module_that_node_cannot_find_is_the_headline() {
        let project = tempfile::tempdir().expect("project");
        let src = project.path().join("src");
        fs::create_dir(&src).expect("src");
        for file in ["twice.ts", "price.calc.ts"] {
            fs::write(src.join(file), "").expect("module");
        }
        let failure = |import: &str| {
            let path = src.join(import);
            suite_failure(&format!(
                "TAP version 13\n#     throw new ERR_MODULE_NOT_FOUND(\n# Error [ERR_MODULE_NOT_FOUND]: Cannot find module '{}' imported from /p/tests/a.ts\nnot ok 1\n  error: 'test failed'",
                path.display()
            ))
        };
        let found = failure("twice");
        assert!(found.message.contains("Cannot find module"), "{found:?}");
        for (import, name) in [
            ("twice", "twice.ts"),
            ("price.calc", "price.calc.ts"),
            ("twice.js", "twice.ts"),
        ] {
            let hint = failure(import).hint;
            assert!(hint.starts_with(&format!("Import `{name}` by")), "{hint}");
        }
        for import in ["gone", "gone.ts"] {
            let hint = failure(import).hint;
            assert!(hint.starts_with("There is no such file"), "{hint}");
        }
    }

    #[test]
    fn a_forged_oracle_reply_is_missing_evidence_and_not_a_counterexample() {
        let entry = SuiteReportEntry {
            language: "both".into(),
            command: "true".into(),
            passed: false,
            duration_ms: 1,
            detail: format!(
                "{DISTRUSTED_REPLY} \"a\" is not what the oracle answers\ncounterexample input: 1\nexpected: 2\nactual: 3"
            ),
            oracle_replies: None,
            suite_reported_comparisons: None,
            comparison_mode: None,
        };
        let facts = SuiteFacts {
            failing: Vec::new(),
            exited_zero: true,
            problem: None,
        };
        let index = Index {
            root: Path::new("."),
            features: Vec::new(),
            model_values: &[],
        };
        let found = index.suite(&entry, &facts);
        assert_eq!(found.code, Code::Evidence);
        assert_eq!(found.counterexample, None);
    }

    fn failed_suite(detail: &str, facts: &SuiteFacts) -> Diagnostic {
        let entry = SuiteReportEntry {
            language: "Go".into(),
            command: "go test".into(),
            passed: false,
            duration_ms: 1,
            detail: detail.into(),
            oracle_replies: None,
            suite_reported_comparisons: None,
            comparison_mode: None,
        };
        let index = Index {
            root: Path::new("."),
            features: Vec::new(),
            model_values: &[],
        };
        index.suite(&entry, facts)
    }

    #[test]
    fn the_first_line_names_the_cause_and_not_what_follows_from_it() {
        let facts = SuiteFacts::default();
        for (output, cause) in [
            (
                "FAIL\tx/tests/a [setup failed]\nFAIL\n# x/tests/a\ntests/a/adapter_test.go:3:8: no required module provides package y; to add it:\n\tgo get y",
                "to add it: go get y",
            ),
            (
                "FAIL\t./tests/... [setup failed]\nFAIL\n# ./tests/...\npattern ./tests/...: directory prefix tests does not contain modules",
                "pattern ./tests/...: directory prefix",
            ),
            (
                "FAIL\tx/tests/a [build failed]\nFAIL\ntests/a/adapter_test.go:3:8: undefined: z",
                "undefined: z",
            ),
        ] {
            let found = failed_suite(output, &facts);
            assert!(found.message.contains(cause), "{}", found.message);
            assert_eq!(found.code, Code::Suite);
        }
        let refusal = "the go adapter of spec \"a\" failed: an answer has the id 0";
        let facts = SuiteFacts {
            problem: Some(refusal.into()),
            ..SuiteFacts::default()
        };
        let found = failed_suite(
            &format!("{refusal}\n\nBrokenPipeError: [Errno 32] Broken pipe"),
            &facts,
        );
        assert_eq!(found.code, Code::Suite);
        assert!(found.message.ends_with(refusal), "{}", found.message);
    }

    #[test]
    fn a_go_test_that_cannot_run_has_a_next_step() {
        let at = "tests/a/adapter_test.go:3:8:";
        for (output, code, hint) in [
            (
                "program go is missing; install Go 1.21 or later".to_owned(),
                Code::ParitySetup,
                "Fix the cause in the message.",
            ),
            (
                "FAIL\t./tests/... [setup failed]\nFAIL\n# ./tests/...\npattern ./tests/...: directory prefix tests does not contain main module or its selected dependencies".to_owned(),
                Code::Suite,
                "Give the suite a `cwd`",
            ),
            (
                format!("# x/tests/a\n{at} no required module provides package x/crat; to add it:\n\tgo get x/crat\nFAIL\tx/tests/a [setup failed]\nFAIL"),
                Code::Suite,
                "correct the path of that import. For one of another module, run `go get x/crat`.",
            ),
            (
                format!("{at} package cart is not in std (/go/src/cart)\nFAIL\tx/tests/a [setup failed]"),
                Code::Suite,
                "the module name in go.mod",
            ),
            (
                format!("{at} missing go.sum entry for module providing package y; to add:\n\tgo get -t x\nFAIL\tx/tests/a [setup failed]"),
                Code::Suite,
                "go mod tidy",
            ),
            (
                format!("# x/tests/a [x/tests/a.test]\n{at} undefined: z\nFAIL\tx/tests/a [build failed]\nFAIL"),
                Code::Suite,
                "Correct the Go code at tests/a/adapter_test.go:3.",
            ),
        ] {
            let found = failed_suite(&output, &SuiteFacts::default());
            assert_eq!(found.code, code, "{found:?}");
            assert!(found.hint.contains(hint), "{found:?}");
        }
    }

    #[test]
    fn the_hint_does_not_ask_to_fix_an_input_that_can_be_innocent() {
        let facts = SuiteFacts::default();
        for (note, hint) in [
            (KEEPS_STATE, "keeps between calls"),
            (PROCESS_ENDED, "why the process ended"),
            ("", "Fix the implementation so that {\"n\":1} gives 2"),
        ] {
            let text = format!(
                "counterexample input: {{\"n\":1}}\nexpected: 2\nactual: 3\n{note}\nseed: 1"
            );
            let found = failed_suite(&text, &facts);
            assert_eq!(found.code, Code::Mismatch);
            assert!(found.hint.contains(hint), "{}", found.hint);
            assert_eq!(
                found.hint.contains("Fix the implementation"),
                note.is_empty()
            );
        }
    }

    #[test]
    fn any_failed_report_fits_the_limit() {
        let long = "\u{1}\"é".repeat(100_000);
        let mut found = Diagnostic::new(Stage::OracleParity, Code::Mismatch, "x");
        found.message.clone_from(&long);
        found.rule = Some(long.clone());
        found.scenario = Some(long.clone());
        found.counterexample = Some(Counterexample {
            input: json!({ "text": long }),
            expected: json!([long]),
            actual: json!(long),
            suite: Some(long.clone()),
            seed: Some(1),
            steps: Some(long.clone()),
        });
        let suite = SuiteReportEntry {
            language: long.clone(),
            command: long.clone(),
            passed: false,
            duration_ms: 1,
            detail: long.clone(),
            oracle_replies: None,
            suite_reported_comparisons: None,
            comparison_mode: None,
        };
        let report = VerifyReport {
            diagnostics: vec![found; 200],
            next_action: Some(long.clone()),
            failure_excerpt: Some(long),
            suites: vec![suite; 50],
            ..VerifyReport::default()
        };
        let text = report.to_json();
        assert!(text.len() < MAX_OUTPUT, "{}", text.len());
        serde_json::from_str::<VerifyReport>(&text).expect("a report that parses");
        assert!(report::render_human(&report).len() < MAX_OUTPUT);
    }

    #[test]
    fn lake_errors_keep_their_own_lines_only() {
        let log = "\
✖ [5/17] Building Specs.A
trace: .> lean Specs/A.lean:1:1: no
warning: Specs/A.lean:3:1: unused
error: Specs/A.lean:4:5: unsolved goals
case isTrue
Some required targets logged failures:
- Specs.A
error: build failed
";
        let found = lean_messages(log);
        let shown: Vec<_> = found
            .iter()
            .map(|message| (message.error, message.line, message.text.as_str()))
            .collect();
        assert_eq!(
            shown,
            [
                (false, 3, "unused"),
                (true, 4, "unsolved goals\ncase isTrue")
            ]
        );
    }

    #[test]
    fn a_file_is_found_in_front_of_a_message_only_when_it_exists() {
        let dir = tempfile::tempdir().expect("project");
        let root = dir.path();
        fs::write(root.join("a b.feature"), "").expect("feature");
        let place = |text: &str| locate(root, text).map(|place| place.to_string());
        assert_eq!(
            place("a b.feature: line 4: bad").as_deref(),
            Some("a b.feature:4")
        );
        assert_eq!(
            place("a b.feature:7: bad").as_deref(),
            Some("a b.feature:7")
        );
        assert_eq!(place("a b.feature is gone").as_deref(), Some("a b.feature"));
        assert_eq!(place("c.feature: line 4: bad"), None);
        assert_eq!(place("/etc/hosts: line 1: bad"), None);
    }

    #[test]
    fn a_shortened_command_report_counts_what_it_leaves_out() {
        let names: Vec<_> = (0..50).map(|number| format!("feature {number}")).collect();
        let mut details = Map::new();
        details.insert("features".into(), json!(names));
        details.insert("notes".into(), json!(["one"]));
        let failures: Vec<_> = (0..30)
            .map(|number| Failure::at(Stage::Compile, Code::Build)(format!("failure {number}")))
            .collect();

        let passed = CommandReport::new("compile", details.clone());
        let report: Value = serde_json::from_str(&passed.to_json()).expect("JSON");
        assert_eq!(report["features"].as_array().map(Vec::len), Some(50));
        assert!(report.get("omitted").is_none(), "{report}");

        let failed = CommandReport::new("compile", details).failed(Path::new("."), &failures);
        let report: Value = serde_json::from_str(&failed.to_json()).expect("JSON");
        assert_eq!(report["features"].as_array().map(Vec::len), Some(40));
        assert_eq!(report["diagnostics"].as_array().map(Vec::len), Some(20));
        assert_eq!(
            report["omitted"],
            json!({"diagnostics": 10, "features": 10})
        );
    }

    #[test]
    fn every_stage_has_the_code_of_its_failures() {
        use Stage::*;
        for (stage, code) in [
            (Config, Code::Config),
            (Toolchain, Code::Toolchain),
            (SpecDiscovery, Code::Feature),
            (ForbiddenScan, Code::Forbidden),
            (LakeBuild, Code::Build),
            (KernelCheck, Code::Kernel),
            (AxiomAudit, Code::Audit),
            (BddScenarios, Code::Replay),
            (OracleParity, Code::ParitySetup),
            (Output, Code::Output),
            (Stamp, Code::Stamp),
            (Compile, Code::Internal),
            (Doctor, Code::Setup),
            (Agents, Code::Internal),
            (CheckApproved, Code::Comparison),
            (Plan, Code::Comparison),
            (ProofCache, Code::ProofCache),
        ] {
            assert_eq!(stage.code(), code, "{stage:?}");
        }
    }
}
