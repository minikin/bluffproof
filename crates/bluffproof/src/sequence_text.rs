//! Shows a failing sequence of commands step by step.

use std::fmt::Write as _;

use serde_json::Value;

use crate::diagnostics::Counterexample;

/// How a generated adapter names the command that panicked.
const PANICKED: &str = "panicked: command ";
/// Why the answer to a sequence depends on the sequences before it.
pub(crate) const LEAKED: &str = "This sequence gave the expected answers at another time in this run. So state from other sequences is still there, or the code uses something besides its commands, such as the clock or a random number. Create everything that a sequence changes in the start of the adapter, without a global variable, a file or a database that keeps its contents. Pass the time and random numbers in as values.";
/// The steps shown before the one that differs.
const SHOWN: usize = 12;

/// The first step on which the implementation and the model differ.
pub(crate) struct Difference<'a> {
    index: usize,
    commands: &'a [Value],
    expected: &'a [Value],
    /// Why the model has no expected steps: a number that JSON cannot hold.
    error: Option<&'a str>,
    actual: &'a Value,
}

fn parts(value: &Value) -> Vec<(&'static str, &Value)> {
    ["result", "state"]
        .into_iter()
        .filter_map(|key| Some((key, value.get(key)?)))
        .collect()
}

/// `granted: true` for each field of an object.
fn fields(value: &Value) -> String {
    let list = value.as_object().into_iter().flatten();
    let list: Vec<_> = list.map(|(key, value)| format!("{key}: {value}")).collect();
    list.join(", ")
}

/// The result and the state of a step in words.
fn step_text(step: &Value) -> String {
    let texts = parts(step).into_iter().filter_map(|(key, value)| {
        let text = fields(value);
        let text = if key == "state" {
            format!("state {text}")
        } else {
            text
        };
        (!value.as_object()?.is_empty()).then_some(text)
    });
    texts.collect::<Vec<_>>().join("; ")
}

/// Cuts a long text in the middle of nothing: the start says most.
fn short(text: &str) -> String {
    const LIMIT: usize = 400;
    match text.char_indices().nth(LIMIT) {
        Some((end, _)) => format!("{}...", &text[..end]),
        None => text.replace('\n', " "),
    }
}

impl<'a> Difference<'a> {
    /// `None` when the counterexample is not of a stateful feature.
    pub(crate) fn of(found: &'a Counterexample) -> Option<Self> {
        let commands = found.input.get("commands")?.as_array()?;
        let error = found.expected["error"].as_str();
        let expected = match found.expected["steps"].as_array() {
            Some(steps) => steps,
            None if error.is_some() => &[][..],
            None => return None,
        };
        found.input.get("setup")?;
        if commands.is_empty() || !commands.iter().all(|command| command["name"].is_string()) {
            return None;
        }
        let actual = &found.actual;
        let panicked = actual.as_str().and_then(|text| {
            let number = text.strip_prefix(PANICKED)?.split(' ').next()?;
            number.parse::<usize>().ok()?.checked_sub(1)
        });
        let same = || {
            let steps = actual["steps"].as_array().map_or(&[][..], Vec::as_slice);
            let pairs = expected.iter().zip(steps);
            pairs
                .take_while(|(expected, actual)| expected == actual)
                .count()
        };
        Some(Self {
            // The sequence is as short as it can be, so its last command makes the number.
            index: match error {
                Some(_) => commands.len() - 1,
                None => panicked.unwrap_or_else(same),
            },
            commands,
            expected,
            error,
            actual,
        })
    }

    fn command(&self, index: usize) -> String {
        let command = &self.commands[index];
        let name = command["name"].as_str().unwrap_or_default();
        match command["args"].as_object() {
            Some(args) if !args.is_empty() => short(&format!("{name} {}", command["args"])),
            _ => name.to_owned(),
        }
    }

    /// What the model and the code say about the step that differs.
    fn values(&self) -> (String, String) {
        let expected = self.expected.get(self.index);
        if let Some(error) = self.error {
            let actual = self.actual.pointer(&format!("/steps/{}", self.index));
            let actual = actual.unwrap_or(self.actual).to_string();
            return (short(&format!("error: {error}")), short(&actual));
        }
        let Some(actual) = self.actual.pointer(&format!("/steps/{}", self.index)) else {
            let actual = match (self.actual.as_str(), self.actual["steps"].as_array()) {
                (Some(text), _) => text.to_owned(),
                (None, Some(steps)) => format!("only {} answers", steps.len()),
                (None, None) => self.actual.to_string(),
            };
            let expected = expected.map_or_else(|| "nothing more".into(), step_text);
            return (short(&expected), short(&actual));
        };
        let Some(expected) = expected else {
            return ("nothing more".into(), short(&actual.to_string()));
        };
        let differs = parts(expected)
            .into_iter()
            .find(|(key, value)| actual.get(key) != Some(value));
        let Some((key, expected)) = differs else {
            return (short(&expected.to_string()), short(&actual.to_string()));
        };
        let prefix = if key == "state" { "state " } else { "" };
        let shown = |value: Option<&Value>| {
            value.map_or_else(
                || "nothing".into(),
                |value| short(&format!("{prefix}{value}")),
            )
        };
        (shown(Some(expected)), shown(actual.get(key)))
    }

    /// One line that names the command that differs.
    pub(crate) fn summary(&self) -> (String, String, String) {
        let (expected, actual) = self.values();
        let place = if self.index < self.commands.len() {
            format!(
                "command {} of {}, {}",
                self.index + 1,
                self.commands.len(),
                self.command(self.index)
            )
        } else {
            format!("the end of {}", self.length())
        };
        (place, expected, actual)
    }

    /// The sequence up to the step that differs, one line for each command.
    fn steps(&self, setup: &Value) -> String {
        let mut out = String::new();
        if setup.as_object().is_some_and(|setup| !setup.is_empty()) {
            let _ = writeln!(out, "  Setup: {}", short(&setup.to_string()));
        }
        let end = self.index.min(self.commands.len());
        let first = end.saturating_sub(SHOWN);
        if first > 0 {
            let _ = writeln!(out, "  ... {first} earlier commands left out");
        }
        let last = (end + 1).min(self.commands.len());
        let names: Vec<_> = (first..last).map(|index| self.command(index)).collect();
        let width = names.iter().map(|name| name.chars().count()).max();
        let width = width.unwrap_or(0).min(60);
        for (index, name) in (first..end).zip(&names) {
            let step = self.expected.get(index).map(step_text).unwrap_or_default();
            let line = format!("  {}. {name:width$}   {}", index + 1, short(&step));
            let _ = writeln!(out, "{}", line.trim_end());
        }
        let (expected, actual) = self.values();
        let name = names.get(end - first).map_or("", String::as_str);
        let _ = writeln!(
            out,
            "  {}. {name:width$}   expected {expected}   actual {actual}",
            end + 1
        );
        out
    }

    /// The length and the steps, as they follow the title of a counterexample.
    pub(crate) fn shown(&self, setup: &Value) -> String {
        format!(", {}\n{}", self.length(), self.steps(setup).trim_end())
    }

    fn length(&self) -> String {
        match self.commands.len() {
            1 => "1 command".into(),
            count => format!("{count} commands"),
        }
    }
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    fn found(expected: Value, actual: Value) -> Counterexample {
        Counterexample {
            input: json!({"setup": {"ttl": 30}, "commands": [
                {"name": "acquire", "args": {"client": "a", "now": 0}},
                {"name": "reset", "args": {}},
            ]}),
            expected,
            actual,
            suite: None,
            seed: None,
            steps: None,
        }
    }

    fn steps(first: bool, held: bool) -> Value {
        json!({"steps": [
            {"result": {"granted": first}, "state": {"held": true}},
            {"result": {}, "state": {"held": held}},
        ]})
    }

    fn text(expected: Value, actual: Value) -> String {
        let found = found(expected, actual);
        Difference::of(&found).unwrap().steps(&found.input["setup"])
    }

    #[test]
    fn a_sequence_shows_each_step_up_to_the_one_that_differs() {
        assert_eq!(
            text(steps(true, false), steps(true, true)),
            "  Setup: {\"ttl\":30}\n  \
             1. acquire {\"client\":\"a\",\"now\":0}   granted: true; state held: true\n  \
             2. reset                            expected state {\"held\":false}   actual state {\"held\":true}\n"
        );
        assert_eq!(
            text(steps(true, false), steps(false, false)),
            "  Setup: {\"ttl\":30}\n  \
             1. acquire {\"client\":\"a\",\"now\":0}   expected {\"granted\":true}   actual {\"granted\":false}\n"
        );
    }

    #[test]
    fn a_panic_and_a_missing_step_name_their_command() {
        let shown = text(
            steps(true, false),
            json!("panicked: command 2 (reset): boom"),
        );
        assert!(shown.contains("2. reset "), "{shown}");
        assert!(
            shown.contains("actual panicked: command 2 (reset): boom"),
            "{shown}"
        );
        let mut one = steps(true, false);
        one["steps"].as_array_mut().unwrap().pop();
        assert!(text(steps(true, false), one).contains("actual only 1 answers"));
        let mut three = steps(true, false);
        let extra = three["steps"][0].clone();
        three["steps"].as_array_mut().unwrap().push(extra);
        assert!(text(steps(true, false), three).contains("3. "));
    }

    #[test]
    fn a_long_sequence_shows_its_last_steps() {
        let command = json!({"name": "acquire", "args": {"client": "a", "now": 0}});
        let step = |granted: bool| json!({"result": {"granted": granted}});
        let mut actual = vec![step(true); 30];
        actual[29] = step(false);
        let mut long = found(
            json!({"steps": vec![step(true); 30]}),
            json!({"steps": actual}),
        );
        long.input["commands"] = json!(vec![command; 30]);
        let shown = Difference::of(&long).unwrap().shown(&long.input["setup"]);
        assert!(shown.starts_with(", 30 commands\n"), "{shown}");
        assert!(
            shown.contains("\n  ... 17 earlier commands left out\n  18. acquire"),
            "{shown}"
        );
        assert!(
            shown.ends_with("expected {\"granted\":true}   actual {\"granted\":false}"),
            "{shown}"
        );
        assert_eq!(shown.lines().count(), 16, "{shown}");
    }

    #[test]
    fn a_number_that_the_model_cannot_write_has_steps_too() {
        let error = "field 'state.count' exceeds MAX_SAFE_INT (9007199254740991)";
        let shown = text(json!({"error": error}), steps(true, true));
        assert!(shown.contains("2. reset "), "{shown}");
        assert!(
            shown.contains(&format!("expected error: {error}")),
            "{shown}"
        );
    }

    #[test]
    fn other_counterexamples_have_no_steps() {
        let mut other = found(json!({"fee": 1}), json!({"fee": 2}));
        assert!(Difference::of(&other).is_none());
        other.input = json!({"total": 1});
        assert!(Difference::of(&other).is_none());
    }
}
