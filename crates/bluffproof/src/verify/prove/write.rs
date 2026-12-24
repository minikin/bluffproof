//! Puts proofs in the place of `sorry`. Nothing else in a file changes.

use std::fs;
use std::path::{Path, PathBuf};

use serde::Deserialize;
use serde_json::{Map, Value};

use super::super::lean_tools::{LeanTools, failure_text};
use super::super::{TempDirGuard, suite_process};
use super::Target;
use super::program::{Help, Standing, Theorem};
use crate::gherkin::compiler::replace_files;

/// Whether the program found a proof that may take the place of a `sorry`.
pub(super) fn is_new(theorem: &Theorem) -> bool {
    theorem.standing == Standing::Sorry && theorem.help == Help::Found
}

/// The byte of `source` that stands at `at` when each line end is one byte.
fn place_in(source: &str, at: usize) -> Option<usize> {
    let bytes = source.as_bytes();
    (0..bytes.len())
        .filter(|&here| bytes[here..].get(..2) != Some(b"\r\n"))
        .nth(at)
}

/// The source of `target` with the proofs of `theorems` in it.
fn with_proofs<'t>(
    target: &Target,
    theorems: impl Iterator<Item = &'t Theorem>,
) -> Result<String, String> {
    let mut edits = theorems
        .map(|theorem| {
            edit(target, theorem)
                .ok_or_else(|| format!("the place of the proof of {} is not known", theorem.name))
        })
        .collect::<Result<Vec<_>, _>>()?;
    edits.sort_unstable();
    let mut text = target.source.clone();
    for (start, proof) in edits.iter().rev() {
        text.replace_range(*start..start + OPEN.len(), proof);
    }
    Ok(text)
}

const OPEN: &str = "sorry";

/// Where the `sorry` of `theorem` starts, and what takes its place.
fn edit(target: &Target, theorem: &Theorem) -> Option<(usize, String)> {
    let start = place_in(&target.source, theorem.start?)?;
    let proof = theorem.proof.as_ref()?;
    let line = target.source.get(..start)?.matches('\n').count() + 1;
    let generated = (target.blocks.iter()).any(|blocks| blocks.contains(line));
    let is_open = target.source.get(start..)?.starts_with(OPEN)
        && theorem.stop? == theorem.start? + OPEN.len();
    // A line break would move the lines that messages name.
    if !is_open || theorem.proof_line != Some(line) || generated || proof.contains('\n') {
        return None;
    }
    let by = if theorem.by { "" } else { "by " };
    Some((start, format!("{by}{proof}")))
}

#[derive(Deserialize)]
struct Said {
    severity: String,
    pos: Position,
    data: Value,
    /// `hasSorry` for the warning about a theorem without a proof. A found proof holds none.
    #[serde(default)]
    kind: String,
}

#[derive(Deserialize)]
struct Position {
    line: usize,
}

impl Said {
    fn is_complaint(&self) -> bool {
        self.severity != "information" && self.kind != "hasSorry"
    }

    fn is_among(&self, others: &[Self]) -> bool {
        (others.iter()).any(|other| other.pos.line == self.pos.line && other.data == self.data)
    }

    fn is_about(&self, theorem: &Theorem) -> bool {
        (theorem.at..=theorem.proof_line.unwrap_or(theorem.at)).contains(&self.pos.line)
    }
}

/// The proofs that `lean` accepts without an error or a warning when it reads the whole file with
/// them, and that file. The program found them one by one.
pub(super) fn confirmed(
    tools: &LeanTools,
    options: &Map<String, Value>,
    target: &Target,
    theorems: &[&Theorem],
    warn: &dyn Fn(&str),
) -> Result<(String, Vec<String>), String> {
    let options: Vec<String> = (options.iter())
        .map(|(name, value)| format!("-D{name}={value}"))
        .collect();
    let mut kept = theorems.to_vec();
    // Each round leaves out at least one proof, and a proof may have used another one.
    while !kept.is_empty() {
        let text = with_proofs(target, kept.iter().copied())?;
        let said = read(tools, &options, &text)?;
        let before = kept.len();
        kept.retain(|theorem| {
            let complaint =
                (said.iter()).find(|said| said.is_complaint() && said.is_about(theorem));
            if let Some(said) = complaint {
                let text = said.data.as_str().unwrap_or_default();
                warn(&format!("{} is not kept: {text}", theorem.name));
            }
            complaint.is_none()
        });
        if kept.len() == before {
            let earlier = if said.iter().any(Said::is_complaint) {
                read(tools, &options, &target.source)?
            } else {
                Vec::new()
            };
            if let Some(said) =
                (said.iter()).find(|said| said.is_complaint() && !said.is_among(&earlier))
            {
                let text = said.data.as_str().unwrap_or_default();
                return Err(format!("line {} fails with them: {text}", said.pos.line));
            }
            let names = kept.iter().map(|theorem| theorem.name.clone()).collect();
            return Ok((text, names));
        }
    }
    Ok((target.source.clone(), Vec::new()))
}

/// What `lean` says about a file with this text.
fn read(tools: &LeanTools, options: &[String], text: &str) -> Result<Vec<Said>, String> {
    let dir = TempDirGuard::new("bluffproof-confirm")?;
    let file = dir.path().join("Spec.lean");
    fs::write(&file, text).map_err(|err| format!("failed writing {}: {err}", file.display()))?;
    let output = tools.read_file(&file, options)?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let said: Vec<Said> = (stdout.lines())
        .filter_map(|line| serde_json::from_str(line).ok())
        .collect();
    let failed = said.iter().any(|said| said.severity == "error");
    if output.status.success() || failed {
        Ok(said)
    } else {
        Err(failure_text(&output))
    }
}

/// Writes the files, if none changed since it was read.
pub(super) fn write(root: &Path, files: Vec<(&Target, String)>) -> Result<Vec<String>, String> {
    let mut written = Vec::new();
    let mut planned: Vec<(PathBuf, String)> = Vec::new();
    for (target, text) in files {
        let now = fs::read_to_string(&target.path)
            .map_err(|err| format!("reading {}: {err}", target.path.display()))?;
        if now != target.source {
            return Err(format!(
                "{} changed while `prove` ran, so it wrote nothing. Run it again.",
                target.path.display()
            ));
        }
        written.push(target.file.clone());
        planned.push((target.path.clone(), text));
    }
    if !planned.is_empty() {
        // Half of it would leave staged files beside the specs.
        suite_process::uninterrupted(|| replace_files(root, planned))?;
    }
    Ok(written)
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    fn theorem(source: &str, proof: &str, by: bool) -> Theorem {
        let start = source.find("sorry").expect("a sorry");
        let line = source[..start].matches('\n').count() + 1;
        serde_json::from_value(json!({
            "module": "Specs.A", "theorem": "Specs.A.t", "at": line, "standing": "sorry",
            "help": "found", "proof": proof, "proofLine": line, "start": start, "stop": start + 5,
            "by": by,
        }))
        .expect("a theorem")
    }

    fn target(source: &str) -> Target {
        Target {
            source: source.into(),
            ..Target::default()
        }
    }

    #[test]
    fn a_proof_takes_the_place_of_sorry_and_of_nothing_else() {
        let source = "theorem t : p := by\n  sorry -- later\n\ntheorem u : q := sorry\n";
        let first = theorem(source, "simp [f]", true);
        let start = source.rfind("sorry");
        let second = Theorem {
            start,
            stop: start.map(|at| at + 5),
            proof_line: Some(4),
            ..theorem(source, "rfl", false)
        };
        let text = with_proofs(&target(source), [&first, &second].into_iter()).expect("text");
        assert_eq!(
            text,
            "theorem t : p := by\n  simp [f] -- later\n\ntheorem u : q := by rfl\n"
        );
    }

    #[test]
    fn a_line_end_of_two_bytes_moves_no_proof() {
        let source = "-- a\ntheorem t : p := by\n  sorry\n";
        let found = theorem(source, "rfl", true);
        // Not every line of a file has to end in the same way.
        for source in [
            source.replace('\n', "\r\n"),
            source.replacen('\n', "\r\n", 2),
            source.replacen('\n', "\r\n", 1),
        ] {
            let text = with_proofs(&target(&source), std::iter::once(&found)).expect("text");
            assert_eq!(text, source.replace("sorry", "rfl"));
        }
    }

    #[test]
    fn a_place_that_holds_something_else_is_refused() {
        let source = "theorem t : p := by\n  sorry\n";
        let good = theorem(source, "rfl", true);
        let shifted = Theorem {
            start: good.start.map(|at| at - 1),
            ..good.clone()
        };
        let long = Theorem {
            proof: Some("rfl\naxiom x : False".into()),
            ..good.clone()
        };
        let elsewhere = Theorem {
            proof_line: Some(1),
            ..good.clone()
        };
        for bad in [shifted, long, elsewhere] {
            assert!(with_proofs(&target(source), std::iter::once(&bad)).is_err());
        }
        assert!(with_proofs(&target(source), std::iter::once(&good)).is_ok());
    }
}
