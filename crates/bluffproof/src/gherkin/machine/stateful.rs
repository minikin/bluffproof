//! The generated test of a `@stateful` feature in Rust, TypeScript and Python. It is an adapter:
//! `bluffproof verify` chooses the sequences and compares the answers. The project fills in
//! `Adapter`, between the two generated regions.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::Path;

use super::super::compiler::describe_fields;
use super::super::harness::{
    npm_has_dependency, schema_hash, substitute, typed_lines, typescript_imports,
};
use super::super::{FeatureSpec, Fields, KnownWireType};
use super::{Command, Machine, args_type, result_type};
use crate::verify::InitLanguage;

const RUST: &str = concat!(
    include_str!("../templates/stateful.rs.txt"),
    include_str!("../templates/parity-json.rs.txt"),
    include_str!("../templates/stateful-end.rs.txt")
);
const PYTHON: &str = include_str!("../templates/stateful.py.txt");
const TYPESCRIPT: &str = include_str!("../templates/stateful.ts.txt");

/// The keywords of Rust 2024, with those that it reserves for later.
const RUST_WORDS: [&str; 52] = [
    "as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum", "extern",
    "false", "fn", "for", "gen", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut",
    "pub", "ref", "return", "self", "Self", "static", "struct", "super", "trait", "true", "type",
    "unsafe", "use", "where", "while", "abstract", "become", "box", "do", "final", "macro",
    "override", "priv", "try", "typeof", "unsized", "virtual", "yield",
];
const PYTHON_WORDS: [&str; 35] = [
    "False", "None", "True", "and", "as", "assert", "async", "await", "break", "class", "continue",
    "def", "del", "elif", "else", "except", "finally", "for", "from", "global", "if", "import",
    "in", "is", "lambda", "nonlocal", "not", "or", "pass", "raise", "return", "try", "while",
    "with", "yield",
];

/// Whether `source` has the test of a stateful feature.
pub(in crate::gherkin) fn is_stateful_test(source: &str) -> bool {
    source
        .lines()
        .any(|line| line.contains("SCHEMA") && line.contains("= ") && line.contains("sha256:"))
}

/// The test at `path` was written while the feature was of the other kind.
pub(in crate::gherkin) fn changed_kind(path: &Path, stateful: bool) -> String {
    let (now, before) = if stateful {
        ("is @stateful now", "evaluate")
    } else {
        ("is not @stateful any more", "Adapter")
    };
    format!(
        "the feature {now}, so its parity test needs another adapter than the {before} in {}. Keep a copy of that code, run `bluffproof compile --force-tests`, and connect the new adapter.",
        path.display()
    )
}

/// The name that marks an adapter of a stateful feature as not connected.
pub(in crate::gherkin) fn unconnected(
    feature: &FeatureSpec,
    language: InitLanguage,
) -> Option<&'static str> {
    feature.machine.as_ref()?;
    Some(match language {
        InitLanguage::TypeScript | InitLanguage::Go => "notConnected",
        InitLanguage::Rust | InitLanguage::Python => "not_connected",
    })
}

pub(in crate::gherkin) fn render(
    root: &Path,
    feature: &FeatureSpec,
    machine: &Machine,
    language: InitLanguage,
) -> String {
    let methods = methods(machine, language);
    let writer = Writer { machine, methods };
    let schema = schema_hash(feature);
    let (template, parts) = match language {
        InitLanguage::Rust => (typed_lines(feature, RUST), writer.rust()),
        InitLanguage::Python => (PYTHON.to_owned(), writer.python()),
        InitLanguage::TypeScript | InitLanguage::Go => (TYPESCRIPT.to_owned(), writer.typescript()),
    };
    let vitest = npm_has_dependency(root, "vitest");
    // Vitest stops a test after 5 seconds, and verify has limits of its own.
    let timeout = if vitest { ", 600_000" } else { "" };
    substitute(
        &template,
        &[
            ("@slug@", &feature.slug),
            ("@schema@", &schema),
            ("@imports@", typescript_imports(root, false)),
            ("@timeout@", timeout),
            ("@types@", &parts.types),
            ("@adapter@", &parts.adapter),
            ("@start@", &parts.start),
            ("@args@", &parts.args),
            ("@commands@", &parts.commands),
            ("@step@", &parts.step),
        ],
    )
}

/// `tryAcquire` as `try_acquire`.
fn snake(name: &str) -> String {
    let mut out = String::new();
    for ch in name.chars() {
        if ch.is_ascii_uppercase() {
            out.push('_');
        }
        out.push(ch.to_ascii_lowercase());
    }
    out
}

/// The method for each command, in the order of the commands.
fn methods(machine: &Machine, language: InitLanguage) -> Vec<String> {
    let words: &[&str] = match language {
        InitLanguage::Rust => &RUST_WORDS,
        InitLanguage::Python => &PYTHON_WORDS,
        // A method can have the name of any other keyword. In Go it starts with a capital letter,
        // and no keyword does.
        InitLanguage::TypeScript | InitLanguage::Go => &["constructor"],
    };
    let mut taken: BTreeSet<String> = words.iter().map(|word| (*word).to_owned()).collect();
    taken.extend(["start".to_owned(), "observe".to_owned()]);
    let method = |name: &String| {
        let mut method = match language {
            InitLanguage::Rust | InitLanguage::Python => snake(name),
            InitLanguage::TypeScript | InitLanguage::Go => name.clone(),
        };
        while !taken.insert(method.clone()) {
            method.push('_');
        }
        method
    };
    machine.commands.keys().map(method).collect()
}

/// The parts of a test that depend on the commands.
#[derive(Default)]
struct Parts {
    types: String,
    adapter: String,
    start: String,
    args: String,
    commands: String,
    step: String,
}

struct Writer<'a> {
    machine: &'a Machine,
    methods: Vec<String>,
}

/// What a method takes and returns, for the comment above it.
pub(super) fn contract(command: &Command) -> String {
    let mut text = String::new();
    if !command.args.is_empty() {
        let _ = write!(text, "Takes {}. ", describe_fields(&command.args));
    }
    if command.result.is_empty() {
        text.push_str("Returns nothing.");
    } else {
        let _ = write!(text, "Returns {}.", describe_fields(&command.result));
    }
    text
}

impl Writer<'_> {
    fn commands(&self) -> impl Iterator<Item = (&String, &Command, &String)> {
        let commands = self.machine.commands.iter().zip(&self.methods);
        commands.map(|((name, command), method)| (name, command, method))
    }

    fn rust(&self) -> Parts {
        let machine = self.machine;
        let mut parts = Parts::default();
        let setup = machine.has_setup();
        let (takes, given) = if setup {
            ("setup: &Json", "setup")
        } else {
            ("", "()")
        };
        let made = if setup {
            format!("\n    /// Setup: {}.", describe_fields(&machine.setup))
        } else {
            String::new()
        };
        parts.adapter = format!(
            "/// Calls your code. Each sequence of commands gets a new `Adapter`.\nstruct Adapter;\n\nimpl Adapter {{\n    /// Creates everything that the commands change, so that nothing is left of earlier sequences.{made}\n    fn start({takes}) -> Self {{\n        not_connected({given})\n    }}\n"
        );
        parts.start = format!(
            "    let mut adapter = Adapter::start({});\n",
            if setup { "input.get(\"setup\")" } else { "" }
        );
        for (name, command, method) in self.commands() {
            let args = !command.args.is_empty();
            let (takes, given) = if args {
                (", args: &Json", "args")
            } else {
                ("", "()")
            };
            // Nothing else tells Rust the type of a value that no one uses.
            let (returns, unused) = if command.result.is_empty() {
                ("", "::<_, ()>")
            } else {
                (" -> Json", "")
            };
            let _ = write!(
                parts.adapter,
                "\n    /// {}\n    fn {method}(&mut self{takes}){returns} {{\n        not_connected{unused}({given}){}\n    }}\n",
                contract(command),
                if command.result.is_empty() { ";" } else { "" }
            );
            let call = format!("adapter.{method}({})", if args { "args" } else { "" });
            let _ = if command.result.is_empty() {
                writeln!(
                    parts.commands,
                    "            {name:?} => {{\n                {call};\n                Json::object([])\n            }}"
                )
            } else {
                writeln!(parts.commands, "            {name:?} => {call},")
            };
        }
        if machine
            .commands
            .values()
            .any(|command| !command.args.is_empty())
        {
            parts.args = "        let args = command.get(\"args\");\n".into();
        }
        parts.step = "Json::object([(\"result\", result)])".into();
        if let Some(state) = &machine.state {
            let _ = write!(
                parts.adapter,
                "\n    /// The state after a command: {}.\n    fn observe(&self) -> Json {{\n        not_connected(())\n    }}\n",
                describe_fields(state)
            );
            parts.step =
                "Json::object([(\"result\", result), (\"state\", adapter.observe())])".into();
        }
        parts.adapter.push_str("}\n");
        parts
    }

    fn python(&self) -> Parts {
        let machine = self.machine;
        let mut parts = Parts::default();
        let setup = machine.has_setup();
        let made = if setup {
            format!(" Setup: {}.", describe_fields(&machine.setup))
        } else {
            String::new()
        };
        parts.adapter = format!(
            "class Adapter:\n    \"\"\"Calls your code. Each sequence of commands gets a new Adapter.\"\"\"\n\n    def __init__(self{}):\n        # Create here everything that the commands change, so that nothing is left of earlier\n        # sequences.{made}\n        not_connected()\n",
            if setup { ", setup" } else { "" }
        );
        parts.start = format!("Adapter({})", if setup { "value[\"setup\"]" } else { "" });
        for (index, (name, command, method)) in self.commands().enumerate() {
            let args = !command.args.is_empty();
            let _ = write!(
                parts.adapter,
                "\n    def {method}(self{}):\n        # {}\n        return not_connected()\n",
                if args { ", args" } else { "" },
                contract(command),
            );
            let test = if index == 0 { "if" } else { "elif" };
            let call = format!("adapter.{method}({})", if args { "args" } else { "" });
            let _ = writeln!(parts.commands, "        {test} name == {name:?}:");
            let _ = if command.result.is_empty() {
                writeln!(
                    parts.commands,
                    "            {call}\n            result = {{}}"
                )
            } else {
                writeln!(parts.commands, "            result = {call}")
            };
        }
        parts.step = r#"f'{{"result": {result}}}'"#.into();
        if let Some(state) = &machine.state {
            let _ = write!(
                parts.adapter,
                "\n    def observe(self):\n        # The state after a command: {}.\n        return not_connected()\n",
                describe_fields(state)
            );
            parts.step =
                r#"f'{{"result": {result}, "state": {as_json(adapter.observe())}}}'"#.into();
        }
        parts
    }

    fn typescript(&self) -> Parts {
        let machine = self.machine;
        let mut parts = Parts::default();
        for (name, fields) in machine.groups() {
            if !fields.is_empty() {
                let _ = writeln!(parts.types, "type {name} = {};", typescript_object(fields));
            }
        }
        let setup = machine.has_setup();
        parts.adapter = format!(
            "/** Calls your code. Each sequence of commands gets a new Adapter. A method can be async. */\nclass Adapter {{\n  /** Creates everything that the commands change, so that nothing is left of earlier sequences. */\n  constructor({}) {{\n    notConnected({});\n  }}\n",
            if setup { "setup: Setup" } else { "" },
            if setup { "setup" } else { "" },
        );
        parts.start = format!(
            "new Adapter({})",
            if setup { "input.setup as Setup" } else { "" }
        );
        for (name, command, method) in self.commands() {
            let args = !command.args.is_empty();
            let ty = args_type(name);
            let returns = if command.result.is_empty() {
                "void".to_owned()
            } else {
                result_type(name)
            };
            let _ = write!(
                parts.adapter,
                "\n  {method}({}): {returns} {{\n    return notConnected({});\n  }}\n",
                if args {
                    format!("args: {ty}")
                } else {
                    String::new()
                },
                if args { "args" } else { "" },
            );
            let call = format!(
                "await adapter.{method}({})",
                if args {
                    format!("args as {ty}")
                } else {
                    String::new()
                }
            );
            let _ = writeln!(parts.commands, "      case '{name}':");
            let _ = if command.result.is_empty() {
                writeln!(
                    parts.commands,
                    "        {call};\n        result = {{}};\n        break;"
                )
            } else {
                writeln!(parts.commands, "        result = {call};\n        break;")
            };
        }
        parts.step = "{ result: kept(result) }".into();
        if machine.state.is_some() {
            parts.adapter.push_str(
                "\n  /** The state after a command. */\n  observe(): Observed {\n    return notConnected();\n  }\n",
            );
            parts.step = "{ result: kept(result), state: kept(await adapter.observe()) }".into();
        }
        parts.adapter.push_str("}\n");
        parts
    }
}

fn typescript_object(fields: &Fields) -> String {
    let fields: Vec<_> = (fields.iter())
        .map(|(key, ty)| format!("{key}: {}", typescript_type(ty)))
        .collect();
    if fields.is_empty() {
        return "Record<string, never>".into();
    }
    format!("{{ {} }}", fields.join("; "))
}

fn typescript_type(ty: &KnownWireType) -> String {
    match ty {
        KnownWireType::Nat | KnownWireType::Int | KnownWireType::Ranged { .. } => "number".into(),
        KnownWireType::Bool => "boolean".into(),
        KnownWireType::String => "string".into(),
        KnownWireType::Enum { variants, .. } => {
            let variants: Vec<_> = variants.iter().map(|name| format!("'{name}'")).collect();
            variants.join(" | ")
        }
        KnownWireType::Object { fields, .. } => typescript_object(fields),
        KnownWireType::Array(item) => format!("({})[]", typescript_type(item)),
        KnownWireType::Option(inner) => format!("{} | null", typescript_type(inner)),
    }
}
