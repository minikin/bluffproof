//! What the generated Go test of a `@stateful` feature has instead of a call of `evaluate`.

use std::fmt::Write as _;

use super::super::compiler::describe_fields;
use super::super::go::Parts;
use super::stateful::contract;
use super::{Machine, args_type, result_type};
use crate::verify::to_pascal_case;

const RUN: &str = include_str!("../templates/stateful-run.go.txt");

pub(in crate::gherkin) fn parts(machine: &Machine) -> Parts {
    let mut commands = String::new();
    for (name, command) in &machine.commands {
        let args = if command.args.is_empty() {
            String::new()
        } else {
            format!("parityArgs[{}](command.Args)", args_type(name))
        };
        let call = format!("adapter.{}({args})", to_pascal_case(name));
        let result = if command.result.is_empty() {
            ""
        } else {
            "result = "
        };
        let _ = writeln!(commands, "\t\tcase {name:?}:\n\t\t\t{result}{call}");
    }
    let setup = if machine.has_setup() {
        "input.Setup"
    } else {
        ""
    };
    let state = if machine.state.is_some() {
        "\t\tif step[\"state\"], err = parityPlain(reflect.ValueOf(adapter.observe()), *place+\".state\"); err != nil {\n\t\t\treturn nil, err\n\t\t}\n"
    } else {
        ""
    };
    Parts {
        connect: "// notConnected stands in for your code until adapter_test.go calls it.\nfunc notConnected[T any]() T {\n\tpanic(\"adapter_test.go does not call your code yet\")\n}\n\n// TestParity runs the sequences that bluffproof verify sends, and returns what the adapter answers.\n".into(),
        subject: "the adapter",
        place: "\t\tplace := \"start\"\n",
        cause: "\t\t\t\tanswer.Message = fmt.Sprintf(\"%s: %v%s\", place, cause, parityOrigin())\n",
        exit: "\t\t\t\tanswer.Message = place + \": the code called runtime.Goexit\"\n",
        call: "\t\tplain, err := parityRun(message.Input, &place)\n\t\treturned = true\n",
        run: super::super::harness::substitute(
            RUN,
            &[("@setup@", setup), ("@commands@", &commands), ("@state@", state)],
        ),
    }
}

/// The adapter that compile writes. It belongs to the project from then on.
pub(in crate::gherkin) fn scaffold(machine: &Machine) -> String {
    let setup = if machine.has_setup() {
        "setup Setup"
    } else {
        ""
    };
    let mut out = format!(
        "package oracle\n\n// adapter calls your code. Import your package above, keep the object under test in a field, and\n// replace every notConnected. The types are in bluffproof_test.go.\n//\n// `bluffproof compile` writes this file once. After that it is yours.\ntype adapter struct{{}}\n\n// start creates everything that the commands change. Each sequence of commands gets a new adapter, so\n// nothing may be left of earlier sequences.\nfunc start({setup}) *adapter {{\n\treturn notConnected[*adapter]()\n}}\n"
    );
    for (name, command) in &machine.commands {
        let method = to_pascal_case(name);
        let args = if command.args.is_empty() {
            String::new()
        } else {
            format!("args {}", args_type(name))
        };
        let (returns, body) = if command.result.is_empty() {
            (String::new(), "notConnected[any]()".to_owned())
        } else {
            let ty = result_type(name);
            (format!(" {ty}"), format!("return notConnected[{ty}]()"))
        };
        let _ = write!(
            out,
            "\n// {method} runs the command {name}. {}\nfunc (a *adapter) {method}({args}){returns} {{\n\t{body}\n}}\n",
            contract(command)
        );
    }
    if let Some(state) = &machine.state {
        let _ = write!(
            out,
            "\n// observe returns the state after a command: {}.\nfunc (a *adapter) observe() Observed {{\n\treturn notConnected[Observed]()\n}}\n",
            describe_fields(state)
        );
    }
    out
}
