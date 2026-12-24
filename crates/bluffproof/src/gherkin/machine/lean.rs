//! The Lean module of a `@stateful` feature. A person writes the state and one function for each
//! command. Everything that connects them is generated, so that the machine the oracle runs is the
//! machine the rules are about.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::ops::Range;

use serde_json::Value;

use super::super::compiler::{
    Place, lean_string, render_declarations, render_object, render_structure, validate_object,
};
use super::super::{Bindings, FeatureSpec, Fields, KnownWireType, Scenario};
use super::{Command, Machine, args_type, result_type};
use crate::lean_audit::lean_field_name;
use crate::verify::to_pascal_case;

/// The name of the function that runs `command`. A plain `get` or `set` would hide names of Lean.
pub(in crate::gherkin) fn handler(command: &str) -> String {
    format!("on{}", to_pascal_case(command))
}

/// Adds the declarations of `ty`, with an enum that several groups use only once.
fn declare(out: &mut String, ty: &KnownWireType, seen: &mut BTreeSet<String>) {
    match ty {
        KnownWireType::Enum { name, .. } => {
            if seen.insert(name.clone()) {
                render_declarations(out, ty);
            }
        }
        KnownWireType::Object { type_name, fields } => {
            for field in fields.values() {
                declare(out, field, seen);
            }
            render_structure(out, type_name, fields);
        }
        KnownWireType::Array(element) | KnownWireType::Option(element) => {
            declare(out, element, seen);
        }
        _ => {}
    }
}

/// An inductive type with a constructor for each command. `fields` gives the group it carries.
fn sum<'m>(
    machine: &'m Machine,
    name: &str,
    argument: &str,
    ty: fn(&str) -> String,
    fields: fn(&'m Command) -> &'m Fields,
) -> String {
    let mut out = format!("inductive {name} where\n");
    for (command, parts) in &machine.commands {
        let ctor = lean_field_name(command);
        if fields(parts).is_empty() {
            let _ = writeln!(out, "  | {ctor}");
        } else {
            let _ = writeln!(out, "  | {ctor} ({argument} : {})", ty(command));
        }
    }
    out.push_str("  deriving Repr, DecidableEq\n\n");
    out
}

/// The declarations of the types block.
pub(in crate::gherkin) fn types(machine: &Machine) -> String {
    let mut out = String::new();
    let mut seen = BTreeSet::new();
    for (type_name, fields) in machine.groups() {
        if !fields.is_empty() {
            let fields = fields.clone();
            declare(
                &mut out,
                &KnownWireType::Object { type_name, fields },
                &mut seen,
            );
        }
    }
    out.push_str(&sum(machine, "Command", "args", args_type, |command| {
        &command.args
    }));
    out.push_str(&sum(machine, "Result", "result", result_type, |command| {
        &command.result
    }));
    let state = if machine.state.is_some() {
        "  state : Observed\n"
    } else {
        ""
    };
    let setup = if machine.has_setup() {
        "  setup : Setup\n"
    } else {
        ""
    };
    let mut decode = String::new();
    let mut encode = String::new();
    for (name, command) in &machine.commands {
        let ctor = lean_field_name(name);
        let text = lean_string(name);
        let _ = if command.args.is_empty() {
            writeln!(decode, "    | {text} => return .{ctor}")
        } else {
            writeln!(
                decode,
                "    | {text} => return .{ctor} (← json.getObjValAs? {} \"args\")",
                args_type(name)
            )
        };
        let _ = if command.result.is_empty() {
            writeln!(encode, "    | .{ctor} => Json.mkObj []")
        } else {
            writeln!(encode, "    | .{ctor} result => Lean.toJson result")
        };
    }
    let _ = write!(
        out,
        "instance : FromJson Command where
  fromJson? json := do
    match ← json.getObjValAs? String \"name\" with
{decode}    | name => throw s!\"unknown command '{{name}}'\"

instance : ToJson Result where
  toJson
{encode}
/-- What one command returned{}. -/
structure Step where
  result : Result
{state}  deriving Repr, DecidableEq, ToJson

structure SpecInput where
{setup}  commands : List Command
  deriving Repr, DecidableEq, FromJson

structure SpecOutput where
  steps : List Step
  deriving Repr, DecidableEq, ToJson

",
        if machine.state.is_some() {
            ", and the state after it"
        } else {
            ""
        }
    );
    out
}

/// The parameters or arguments of the setup and what follows it. A feature without a setup has
/// none.
fn with_setup(machine: &Machine, setup: &str, rest: &str) -> String {
    let setup = if machine.has_setup() { setup } else { "" };
    [setup, rest]
        .into_iter()
        .filter(|part| !part.is_empty())
        .collect::<Vec<_>>()
        .join(" ")
}

const SETUP: &str = "(setup : Setup)";

/// What the author of the model writes besides `State`: each function with its signature.
pub(in crate::gherkin) fn functions(machine: &Machine) -> Vec<(String, String)> {
    let mut functions = Vec::new();
    let mut add = |name: String, params: &str, result: &str| {
        let params = with_setup(machine, SETUP, params);
        let space = if params.is_empty() { "" } else { " " };
        let text = format!("def {name}{space}{params} : {result}");
        functions.push((name, text));
    };
    add("init".into(), "", "State");
    for (name, command) in &machine.commands {
        let params = if command.args.is_empty() {
            "(state : State)".to_owned()
        } else {
            format!("(state : State) (args : {})", args_type(name))
        };
        let result = if command.result.is_empty() {
            "State".to_owned()
        } else {
            format!("State × {}", result_type(name))
        };
        add(handler(name), &params, &result);
    }
    if machine.state.is_some() {
        add("observe".into(), "(state : State)", "Observed");
    }
    functions
}

const STATE_STUB: &str = "/-- What the model remembers from one command to the next. -/
structure State where
  deriving Repr, DecidableEq";

/// The model that a person has to write.
pub(in crate::gherkin) fn stub(machine: &Machine) -> String {
    let mut out = format!("\n{STATE_STUB}\n");
    for (_, signature) in functions(machine) {
        let _ = write!(out, "\n{signature} :=\n  sorry\n");
    }
    out.push('\n');
    out
}

/// Whether `model` holds nothing but text that [`stub`] writes, for this feature or an earlier
/// version of it.
pub(in crate::gherkin) fn is_untouched(model: &str) -> bool {
    let model = model.trim();
    if model.is_empty() {
        return true;
    }
    let Some(rest) = model.strip_prefix(STATE_STUB) else {
        return false;
    };
    rest.split("\n\n").all(|part| {
        let part = part.trim();
        part.is_empty()
            || part
                .strip_prefix("def ")
                .and_then(|part| part.strip_suffix(" :=\n  sorry"))
                .is_some_and(|signature| !signature.contains(":=") && !signature.contains('\n'))
    })
}

/// The functions that the model lacks, each as its signature. `live` is the text of the module
/// without comments and literals, and `model` the place of the model in it.
pub(in crate::gherkin) fn missing(
    machine: &Machine,
    live: &str,
    model: Range<usize>,
) -> Vec<String> {
    let words: Vec<_> = live[..model.end].split_whitespace().collect();
    let defined = |name: &str| {
        words.windows(2).any(|pair| {
            // The parameters can follow without a space.
            let found = pair[1]
                .split(['(', '{', '[', ':'])
                .next()
                .unwrap_or_default();
            matches!(pair[0], "def" | "abbrev") && found == name
        })
    };
    functions(machine)
        .into_iter()
        .filter(|(name, _)| !defined(name))
        .map(|(_, signature)| signature)
        .collect()
}

/// The generated part of the machine: `step`, the runs and the states they reach.
fn runs(machine: &Machine) -> String {
    let setup = with_setup(machine, "setup", "");
    let call = |name: &str, rest: &str| {
        let args = with_setup(machine, "setup", rest);
        let space = if args.is_empty() { "" } else { " " };
        format!("{name}{space}{args}")
    };
    let params = |rest: &str| with_setup(machine, SETUP, rest);
    let mut arms = String::new();
    for (name, command) in &machine.commands {
        let ctor = lean_field_name(name);
        let handler = handler(name);
        let (pattern, call) = if command.args.is_empty() {
            (format!(".{ctor}"), call(&handler, "state"))
        } else {
            (format!(".{ctor} args"), call(&handler, "state args"))
        };
        let _ = if command.result.is_empty() {
            writeln!(arms, "  | {pattern} => ({call}, .{ctor})")
        } else {
            writeln!(
                arms,
                "  | {pattern} =>\n    let next := {call}\n    (next.1, .{ctor} next.2)"
            )
        };
    }
    let shown = if machine.state.is_some() {
        format!(", state := {}", call("observe", "next.1"))
    } else {
        String::new()
    };
    let start = call("init", "");
    let start = if setup.is_empty() {
        start
    } else {
        format!("({start})")
    };
    let input = if setup.is_empty() {
        "init"
    } else {
        "input.setup (init input.setup)"
    };
    let family = if setup.is_empty() {
        "Reachable".to_owned()
    } else {
        format!("Reachable {SETUP}")
    };
    format!(
        "/-- Runs one command: the next state and what the command returned. -/
def step {step} : Command → State × Result
{arms}
/-- Runs `commands` one after the other from `state`. -/
def runFrom {step} : List Command → List Step
  | [] => []
  | command :: rest =>
    let next := {step_call}
    {{ result := next.2{shown} }} :: {run_call} rest

def evaluate (input : SpecInput) : SpecOutput :=
  {{ steps := runFrom {input} input.commands }}

/-- The states that some sequence of commands leads to. -/
inductive {family} : State → Prop where
  | start : {reachable} {start}
  | next {{state : State}} (command : Command) (before : {reachable} state) :
      {reachable} ({step_state} command).1
",
        step = params("(state : State)"),
        step_call = call("step", "state command"),
        run_call = call("runFrom", "next.1"),
        reachable = call("Reachable", ""),
        step_state = call("step", "state"),
    )
}

/// Checks the fields of a group that is an object in `context`.
fn check(out: &mut String, fields: &Fields, expr: &str, context: &str, spaces: usize) {
    validate_object(out, fields, expr, context, spaces);
}

/// The machine and the decoder.
pub(in crate::gherkin) fn wire(feature: &FeatureSpec, machine: &Machine) -> String {
    let mut out = format!(
        "\n{}\ndef evalWireJson (j : Json) : Except String Json := do\n",
        runs(machine)
    );
    let object = |fields: &[&str]| {
        fields
            .iter()
            .map(|field| ((*field).to_owned(), KnownWireType::Bool))
            .collect::<Fields>()
    };
    check(&mut out, &object(&["commands", "setup"]), "j", "payload", 4);
    out.push_str("    let setup ← OracleWire.getObjField \"payload\" \"setup\" j\n");
    check(&mut out, &machine.setup, "setup", "payload.setup", 4);
    out.push_str("    for command in (← OracleWire.getArrElems \"payload.commands\" (← OracleWire.getObjField \"payload\" \"commands\" j)) do\n");
    check(
        &mut out,
        &object(&["args", "name"]),
        "command",
        "payload.commands[]",
        6,
    );
    out.push_str("      let args ← OracleWire.getObjField \"payload.commands[]\" \"args\" command\n      match ← command.getObjValAs? String \"name\" with\n");
    for (name, command) in &machine.commands {
        let _ = writeln!(out, "      | {} =>", lean_string(name));
        check(&mut out, &command.args, "args", &format!("{name}.args"), 8);
    }
    let _ = write!(
        out,
        "      | name => throw s!\"payload.commands[].name: unknown command '{{name}}'\"
    let input ← Lean.fromJson? (α := SpecInput) j
    let output := _root_.Specs.{}.evaluate input
    let encoded := Lean.toJson output
",
        feature.module
    );
    out.push_str("    for (done, step) in output.steps.zip (← OracleWire.getArrElems \"result.steps\" (← OracleWire.getObjField \"result\" \"steps\" encoded)) do\n");
    let parts: &[&str] = if machine.state.is_some() {
        &["result", "state"]
    } else {
        &["result"]
    };
    check(&mut out, &object(parts), "step", "result.steps[]", 6);
    if let Some(state) = &machine.state {
        out.push_str(
            "      let state ← OracleWire.getObjField \"result.steps[]\" \"state\" step\n",
        );
        check(&mut out, state, "state", "state", 6);
    }
    out.push_str("      let result ← OracleWire.getObjField \"result.steps[]\" \"result\" step\n      match done.result with\n");
    for (name, command) in &machine.commands {
        let ctor = lean_field_name(name);
        let rest = if command.result.is_empty() { "" } else { " _" };
        let _ = writeln!(out, "      | .{ctor}{rest} =>");
        check(
            &mut out,
            &command.result,
            "result",
            &format!("{name}.result"),
            8,
        );
    }
    out.push_str("    pure encoded\n");
    out
}

fn object<'v>(value: &'v Value, key: &str) -> Result<&'v Bindings, String> {
    value
        .get(key)
        .and_then(Value::as_object)
        .ok_or_else(|| format!("missing object {key:?} in a stateful scenario"))
}

fn list<'v>(value: &'v Bindings, key: &str) -> Result<&'v Vec<Value>, String> {
    value
        .get(key)
        .and_then(Value::as_array)
        .ok_or_else(|| format!("missing list {key:?} in a stateful scenario"))
}

/// `.name { … }`, or `.name` when the command carries nothing.
fn constructor(
    name: &str,
    ty: &str,
    fields: &Fields,
    values: &Bindings,
    place: Place,
) -> Result<String, String> {
    let ctor = lean_field_name(name);
    if fields.is_empty() {
        return Ok(format!(".{ctor}"));
    }
    Ok(format!(
        ".{ctor} {}",
        render_object(fields, values, ty, place)?
    ))
}

fn example_setup(machine: &Machine, scenario: &Scenario) -> Result<String, String> {
    if !machine.has_setup() {
        return Ok(String::new());
    }
    let setup = scenario.input.get("setup").and_then(Value::as_object);
    let setup = setup.ok_or("missing setup in a stateful scenario")?;
    let setup = render_object(&machine.setup, setup, "Setup", Place::Inner)?;
    Ok(format!("setup := {setup}, "))
}

/// The input and the output of a scenario as Lean terms.
pub(in crate::gherkin) fn example(
    machine: &Machine,
    scenario: &Scenario,
) -> Result<(String, String), String> {
    let mut commands = Vec::new();
    let mut steps = Vec::new();
    for (command, step) in list(&scenario.input, "commands")?
        .iter()
        .zip(list(&scenario.output, "steps")?)
    {
        let name = command["name"].as_str().unwrap_or_default();
        let parts = (machine.commands.get(name)).ok_or_else(|| format!("no command {name:?}"))?;
        let args = object(command, "args")?;
        commands.push(constructor(
            name,
            &args_type(name),
            &parts.args,
            args,
            Place::Inner,
        )?);
        let result = object(step, "result")?;
        let mut text = format!(
            "{{ result := {}",
            constructor(
                name,
                &result_type(name),
                &parts.result,
                result,
                Place::Statement
            )?
        );
        if let Some(state) = &machine.state {
            let state = render_object(state, object(step, "state")?, "Observed", Place::Statement)?;
            let _ = write!(text, ", state := {state}");
        }
        text.push_str(" }");
        steps.push(text);
    }
    let setup = example_setup(machine, scenario)?;
    Ok((
        format!("{{ {setup}commands := [{}] }}", commands.join(", ")),
        format!("{{ steps := [{}] }}", steps.join(", ")),
    ))
}

/// The tactic that computes an example, with everything the simplifier may unfold.
pub(in crate::gherkin) fn example_proof(machine: &Machine) -> String {
    let names: Vec<_> = functions(machine)
        .into_iter()
        .map(|(name, _)| name)
        .collect();
    format!(
        "first | decide | rfl | decide +kernel | (simp [evaluate, runFrom, step, {}]; done)",
        names.join(", ")
    )
}

/// What a theorem stub says until somebody states the rule.
pub(in crate::gherkin) fn stub_statement(has_setup: bool) -> String {
    let (params, state) = if has_setup {
        ("(setup : Setup) (state : State)", "setup state")
    } else {
        ("(state : State)", "state")
    };
    format!(
        " {params}\n    (h : Reachable {state}) :\n    step {state} = step {state} := by\n  sorry\n"
    )
}
