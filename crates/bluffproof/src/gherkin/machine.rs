//! `@stateful` features: a scenario is a setup and a sequence of commands, each with its result and
//! the state after it.
//!
//! The rest of the crate sees one input, `{"setup": {}, "commands": [{"name": "", "args": {}}]}`,
//! and one output, `{"steps": [{"result": {}, "state": {}}]}`, so a whole sequence is one case.

pub(super) mod lean;
pub(crate) mod sequences;
pub(super) mod stateful;
pub(super) mod stateful_go;

use std::collections::BTreeMap;

use serde_json::{Map, Value, json};

use super::{
    Attachment, Bindings, Clause, Columns, Dialect, Feature, Fields, Line, Scenario, SeenTags,
    Site, Step, WireType, error, infer_object, key_valid, known_fields, merge, read_bindings,
    substitute,
};
use crate::verify::to_pascal_case;

/// The fields of one command.
#[derive(Debug, Clone, Default)]
pub(crate) struct Command {
    pub(super) args: Fields,
    pub(super) result: Fields,
}

/// What a stateful feature declares.
#[derive(Debug, Clone)]
pub(crate) struct Machine {
    pub(super) setup: Fields,
    pub(crate) commands: BTreeMap<String, Command>,
    /// The state that the implementation shows after each command, if the feature names any.
    pub(super) state: Option<Fields>,
}

impl Machine {
    pub(super) fn has_setup(&self) -> bool {
        !self.setup.is_empty()
    }

    /// Every group of fields with the name of its type.
    pub(super) fn groups(&self) -> Vec<(String, &Fields)> {
        let mut groups = vec![("Setup".to_owned(), &self.setup)];
        for (name, command) in &self.commands {
            groups.push((args_type(name), &command.args));
            groups.push((result_type(name), &command.result));
        }
        groups.extend(self.state.as_ref().map(|state| ("Observed".into(), state)));
        groups
    }

    /// The groups that hold what goes in, and those that hold what comes out.
    pub(super) fn sides(&self) -> (Vec<&Fields>, Vec<&Fields>) {
        let commands = || self.commands.values();
        let inputs = std::iter::once(&self.setup).chain(commands().map(|command| &command.args));
        let outputs = (commands().map(|command| &command.result)).chain(&self.state);
        (inputs.collect(), outputs.collect())
    }

    /// The types of the fields, in the order of [`Self::groups`].
    pub(super) fn types(&self) -> impl Iterator<Item = &super::KnownWireType> {
        self.groups()
            .into_iter()
            .flat_map(|(_, fields)| fields.values())
            .collect::<Vec<_>>()
            .into_iter()
    }
}

pub(super) fn args_type(command: &str) -> String {
    format!("{}Args", to_pascal_case(command))
}

pub(super) fn result_type(command: &str) -> String {
    format!("{}Result", to_pascal_case(command))
}

const SETUP_FIRST: &str = "the Given steps of a stateful scenario are its setup, so they come before the first When; write what happens later as a command, as in `When acquire: client is \"a\"`";
const COMMAND_FORM: &str = "write one command with its values, as in `When acquire: client is \"a\" and now is 0`, or only its name if it takes none, as in `When reset`";

/// Refuses steps in an order that is no sequence: setup, then commands that each come before their
/// results. In a background there is only setup.
pub(super) fn check_order(steps: &[Step<'_>], background: bool) -> Result<(), String> {
    let mut started = background;
    for step in steps {
        let line = step.text.0;
        match step.clause {
            Clause::Given if started && !background => return Err(error(line, SETUP_FIRST)),
            Clause::When | Clause::Then if background => {
                return Err(error(
                    line,
                    "the Background of a stateful feature holds only Given steps, which are the setup of every scenario",
                ));
            }
            Clause::Then if !started => {
                return Err(error(
                    line,
                    "a Then in a stateful feature is the result of the command before it, and there is no When yet",
                ));
            }
            Clause::When => started = true,
            Clause::Given | Clause::Then => {}
        }
    }
    Ok(())
}

/// One command of a scenario with what the steps after it say.
struct Act {
    line: usize,
    name: String,
    args: Bindings,
    result: Bindings,
    state: Option<Bindings>,
}

impl Act {
    fn command(&self) -> Value {
        json!({"name": self.name, "args": self.args})
    }

    fn step(&self) -> Value {
        let mut step = Map::from_iter([("result".to_owned(), json!(self.result))]);
        step.extend((self.state.iter()).map(|state| ("state".to_owned(), json!(state))));
        Value::Object(step)
    }
}

/// How the text of the steps is read.
struct Reader<'r, 'e> {
    values: Option<&'r Columns>,
    enums: &'r BTreeMap<&'e str, Vec<String>>,
    words: Vec<(usize, String, String)>,
    dialect: Dialect,
}

impl Reader<'_, '_> {
    fn bindings(
        &mut self,
        text: Line<'_>,
        attachment: &Attachment<'_>,
        dest: &mut Bindings,
    ) -> Result<(), String> {
        let (values, enums, dialect) = (self.values, self.enums, self.dialect);
        let source = (text, attachment);
        read_bindings(source, values, dest, enums, &mut self.words, dialect)
    }

    fn command(&mut self, step: &Step<'_>) -> Result<Act, String> {
        let (line, text) = step.text;
        let (name, rest) = split_command(line, text, &step.attachment)?;
        let mut args = Bindings::new();
        if !rest.is_empty() || !matches!(step.attachment, Attachment::None) {
            self.bindings((line, rest), &step.attachment, &mut args)?;
        }
        Ok(Act {
            line,
            name: name.to_owned(),
            args,
            result: Bindings::new(),
            state: None,
        })
    }

    fn sequence<'a>(
        &mut self,
        steps: &mut dyn Iterator<Item = &'a Step<'a>>,
    ) -> Result<(Bindings, Vec<Act>), String> {
        let mut setup = Bindings::new();
        let mut acts: Vec<Act> = Vec::new();
        for step in steps {
            match (step.clause, acts.last_mut()) {
                (Clause::Given, _) => self.bindings(step.text, &step.attachment, &mut setup)?,
                (Clause::When, _) => acts.push(self.command(step)?),
                (Clause::Then, Some(act)) => self.outcome(step, act)?,
                (Clause::Then, None) => {
                    return Err(error(step.text.0, "a Then needs a When before it"));
                }
            }
        }
        Ok((setup, acts))
    }

    fn outcome(&mut self, step: &Step<'_>, act: &mut Act) -> Result<(), String> {
        let (line, text) = step.text;
        let Some(rest) = state_text(text, &step.attachment) else {
            return self.bindings(step.text, &step.attachment, &mut act.result);
        };
        let state = act.state.get_or_insert_default();
        self.bindings((line, rest), &step.attachment, state)
    }
}

/// The name of the command in a `When` step and the text of its values.
fn split_command<'t>(
    line: usize,
    text: &'t str,
    attachment: &Attachment<'_>,
) -> Result<(&'t str, &'t str), String> {
    let text = text.trim();
    let end = text
        .find(|ch: char| ch == ':' || ch.is_whitespace())
        .unwrap_or(text.len());
    let (name, rest) = text.split_at(end);
    if name.starts_with('<') {
        return Err(error(
            line,
            "the name of a command cannot come from an Examples column; write a scenario for each command",
        ));
    }
    let rest = rest.trim_start();
    let values = rest.strip_prefix(':').map(str::trim_start);
    let bare = matches!(attachment, Attachment::None);
    match values {
        Some("") if bare => {
            return Err(error(
                line,
                format!("`{name}:` has no values after its colon; {COMMAND_FORM}"),
            ));
        }
        None if !rest.is_empty() => {
            return Err(error(
                line,
                format!("`{text}` is not a command; {COMMAND_FORM}"),
            ));
        }
        _ => {}
    }
    check_command_name(line, name)?;
    Ok((name, values.unwrap_or_default()))
}

fn check_command_name(line: usize, name: &str) -> Result<(), String> {
    if key_valid(name) && name != "state" {
        return Ok(());
    }
    Err(error(
        line,
        format!(
            "{name:?} cannot be the name of a command. Start it with a lowercase letter, use only letters and digits, and avoid `state` and the words of Lean, as in `{}`",
            if name == "state" {
                "readState"
            } else {
                "addItem"
            }
        ),
    ))
}

/// The bindings of a `state:` step, or `None` for a step about the result.
fn state_text<'t>(text: &'t str, attachment: &Attachment<'_>) -> Option<&'t str> {
    let rest = text.trim().strip_prefix("state")?.trim_start();
    if let Some(values) = rest.strip_prefix(':') {
        return Some(values.trim_start());
    }
    (rest.is_empty() && !matches!(attachment, Attachment::None)).then_some(rest)
}

/// Reads the steps of one scenario.
pub(super) fn scenario<'a>(
    (line, name): Line<'_>,
    steps: &mut dyn Iterator<Item = &'a Step<'a>>,
    values: Option<&Columns>,
    enums: &BTreeMap<&str, Vec<String>>,
    dialect: Dialect,
) -> Result<Scenario, String> {
    let title = substitute(name, values, line, Site::Title, dialect)?.into_owned();
    if title.contains(['\n', '\r']) {
        return Err(error(line, "scenario title must fit on one line"));
    }
    let mut reader = Reader {
        values,
        enums,
        words: Vec::new(),
        dialect,
    };
    let (setup, acts) = reader.sequence(steps)?;
    if acts
        .iter()
        .all(|act| act.result.is_empty() && act.state.is_none())
    {
        return Err(error(
            line,
            "a stateful scenario needs at least one When with a Then after it",
        ));
    }
    check_words(reader.words, &setup, &acts)?;
    let commands: Vec<_> = acts.iter().map(Act::command).collect();
    let results: Vec<_> = acts.iter().map(Act::step).collect();
    Ok(Scenario {
        line,
        lines: super::StepLines::default(),
        title,
        input: Map::from_iter([
            ("setup".to_owned(), json!(setup)),
            ("commands".to_owned(), json!(commands)),
        ]),
        output: Map::from_iter([("steps".to_owned(), json!(results))]),
        commands: acts.iter().map(|act| act.line).collect(),
    })
}

fn check_words(
    words: Vec<(usize, String, String)>,
    setup: &Bindings,
    acts: &[Act],
) -> Result<(), String> {
    let mut known = setup.clone();
    for act in acts {
        for fields in [Some(&act.args), Some(&act.result), act.state.as_ref()] {
            known.extend(
                fields
                    .into_iter()
                    .flatten()
                    .map(|(key, _)| (key.clone(), Value::Null)),
            );
        }
    }
    super::check_field_words(words, &known, &Bindings::new())
}

/// The types of one group of fields, and the line that first used it.
struct Slot {
    ty: WireType,
    line: usize,
}

struct Inference<'f, 'a> {
    feature: &'f Feature<'a>,
    seen: SeenTags,
    slots: BTreeMap<String, Slot>,
}

impl Inference<'_, '_> {
    /// Adds the values that `line` binds to the group of the type `name`, called `context` in
    /// messages.
    fn add(
        &mut self,
        (line, values): (usize, &Value),
        name: &str,
        context: &str,
    ) -> Result<(), String> {
        let empty = Bindings::new();
        let values = values.as_object().unwrap_or(&empty);
        let next = infer_object(values, name, self.feature, &mut self.seen)
            .map_err(|message| error(line, message))?;
        let slot = self.slots.entry(name.to_owned()).or_insert(Slot {
            ty: WireType::Unknown,
            line,
        });
        merge(&mut slot.ty, next, context).map_err(|message| {
            error(
                line,
                format!(
                    "{message}; line {} binds other fields or types, and they must be the same everywhere",
                    slot.line
                ),
            )
        })
    }

    /// Adds the arguments, the result and the state of one command.
    fn act(
        &mut self,
        name: &str,
        (line, command, step): (usize, &Value, &Value),
    ) -> Result<(), String> {
        self.add((line, &command["args"]), &args_type(name), name)?;
        let context = format!("the result of {name}");
        self.add((line, &step["result"]), &result_type(name), &context)?;
        match step.get("state") {
            Some(state) => self.add((line, state), "Observed", "state"),
            None => Ok(()),
        }
    }

    fn command(&mut self, name: &str) -> Result<Command, String> {
        Ok(Command {
            args: self.fields(&args_type(name))?.unwrap_or_default(),
            result: self.fields(&result_type(name))?.unwrap_or_default(),
        })
    }

    fn fields(&mut self, name: &str) -> Result<Option<Fields>, String> {
        let Some(slot) = self.slots.remove(name) else {
            return Ok(None);
        };
        let WireType::Object { fields, .. } = slot.ty else {
            return Ok(None);
        };
        known_fields(fields, "")
            .map(Some)
            .map_err(|message| error(slot.line, message))
    }
}

fn items(value: Option<&Value>) -> &[Value] {
    value.and_then(Value::as_array).map_or(&[], Vec::as_slice)
}

/// Every command of every scenario with its line, its input and its step.
fn acts(scenario: &Scenario) -> impl Iterator<Item = (usize, &Value, &Value)> {
    let commands = items(scenario.input.get("commands"));
    let steps = items(scenario.output.get("steps"));
    (scenario.commands.iter().copied())
        .zip(commands)
        .zip(steps)
        .map(|((line, command), step)| (line, command, step))
}

/// Refuses a command without a `state:` step when another command has one.
fn check_state_steps(feature: &Feature<'_>) -> Result<(), String> {
    let every = || feature.scenarios.iter().flat_map(acts);
    let shows = every().find(|(_, _, step)| step.get("state").is_some());
    let lacks = every().find(|(_, _, step)| step.get("state").is_none());
    let (Some((other, ..)), Some((line, ..))) = (shows, lacks) else {
        return Ok(());
    };
    Err(error(
        line,
        format!(
            "this command has no `state:` step, but the one on line {other} has; write the state after every command, as in `And state: held is true`, or after none"
        ),
    ))
}

/// The machine that the scenarios of `feature` describe, and the tags that some value used.
pub(super) fn infer(feature: &Feature<'_>) -> Result<(Machine, SeenTags), String> {
    let title = feature.title.map_or(1, |(line, _)| line);
    if feature.scenarios.is_empty() {
        return Err(error(title, "Feature requires at least one scenario"));
    }
    let mut inference = Inference {
        feature,
        seen: SeenTags::default(),
        slots: BTreeMap::new(),
    };
    let mut names: BTreeMap<String, usize> = BTreeMap::new();
    check_state_steps(feature)?;
    for scenario in &feature.scenarios {
        inference.add((scenario.line, &scenario.input["setup"]), "Setup", "setup")?;
        for (line, command, step) in acts(scenario) {
            let name = command["name"].as_str().unwrap_or_default();
            names.entry(name.to_owned()).or_insert(line);
            inference.act(name, (line, command, step))?;
        }
    }
    check_type_names(&names)?;
    let commands = (names.into_keys())
        .map(|name| Ok((name.clone(), inference.command(&name)?)))
        .collect::<Result<_, String>>()?;
    let machine = Machine {
        setup: inference.fields("Setup")?.unwrap_or_default(),
        commands,
        state: inference.fields("Observed")?,
    };
    Ok((machine, inference.seen))
}

/// `addItem` and `additem` have types and functions with different names, but two commands whose
/// generated names are equal would share them.
fn check_type_names(names: &BTreeMap<String, usize>) -> Result<(), String> {
    let mut types: BTreeMap<String, &str> = BTreeMap::new();
    for (name, line) in names {
        if let Some(other) = types.insert(args_type(name), name) {
            return Err(error(
                *line,
                format!("the commands {other:?} and {name:?} need names that differ more"),
            ));
        }
    }
    Ok(())
}
