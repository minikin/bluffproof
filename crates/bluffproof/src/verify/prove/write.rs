//! Puts proofs in the place of `sorry`. Nothing else in a file changes.

use std::fs;
use std::path::{Path, PathBuf};

use serde::Deserialize;
use serde_json::{Map, Value};

use super::super::TempDirGuard;
use super::super::lean_tools::{LeanTools, failure_text};
use super::Target;
use super::program::{Help, Standing, Theorem};
use crate::gherkin::compiler::replace_files;

/// Whether the program found a proof that may take the place of a `sorry`.
pub(super) fn is_new(theorem: &Theorem) -> bool {
    theorem.standing == Standing::Sorry && theorem.help == Help::Found
}

/// The source of `target` with the proofs of `theorems` in it. The offsets of each count from the
/// text that already holds the proofs before it.
fn with_proofs<'t>(
    target: &Target,
    theorems: impl Iterator<Item = &'t Theorem>,
) -> Result<String, String> {
    let mut text = target.source.clone();
    for theorem in theorems {
        let unexpected = || format!("the place of the proof of {} is not known", theorem.name);
        let (Some(start), Some(stop), Some(proof), Some(line)) = (
            theorem.start,
            theorem.stop,
            &theorem.proof,
            theorem.proof_line,
        ) else {
            return Err(unexpected());
        };
        let generated = (target.blocks.iter()).any(|blocks| blocks.contains(line));
        let written = text
            .get(..start)
            .map(|before| before.matches('\n').count() + 1);
        if text.get(start..stop) != Some("sorry") || written != Some(line) || generated {
            return Err(unexpected());
        }
        // A line break would move the lines that messages name.
        if proof.contains('\n') {
            return Err(unexpected());
        }
        let by = if theorem.by { "" } else { "by " };
        text.replace_range(start..stop, &format!("{by}{proof}"));
    }
    Ok(text)
}

#[derive(Deserialize)]
struct Said {
    severity: String,
    pos: Position,
    data: Value,
}

#[derive(Deserialize)]
struct Position {
    line: usize,
}

/// The proofs that `lean` accepts without an error or a warning when it reads the whole file with
/// them, and that file. The program found them one by one.
pub(super) fn confirmed(
    tools: &LeanTools,
    options: &Map<String, Value>,
    target: &Target,
    theorems: &[&Theorem],
) -> Result<(String, Vec<String>), String> {
    let text = with_proofs(target, theorems.iter().copied())?;
    let dir = TempDirGuard::new("bluffproof-confirm")?;
    let file = dir.path().join("Spec.lean");
    fs::write(&file, &text).map_err(|err| format!("failed writing {}: {err}", file.display()))?;
    let options: Vec<String> = (options.iter())
        .map(|(name, value)| format!("-D{name}={value}"))
        .collect();
    let output = tools.read_file(&file, &options)?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let said: Vec<Said> = (stdout.lines())
        .filter_map(|line| serde_json::from_str(line).ok())
        .collect();
    let failed = said.iter().any(|said| said.severity == "error");
    if !output.status.success() && !failed {
        return Err(failure_text(&output));
    }
    let refused = |theorem: &&&Theorem| {
        let lines = theorem.at..=theorem.proof_line.unwrap_or(theorem.at);
        said.iter()
            .any(|said| said.severity != "information" && lines.contains(&said.pos.line))
    };
    let kept: Vec<&Theorem> = (theorems.iter())
        .filter(|theorem| !refused(theorem))
        .copied()
        .collect();
    let names = kept.iter().map(|theorem| theorem.name.clone()).collect();
    if kept.len() == theorems.len() {
        return Ok((text, names));
    }
    if let Some(said) = said.iter().find(|said| said.severity != "information") {
        eprintln!(
            "warning: {}: {}",
            target.file,
            said.data.as_str().unwrap_or_default()
        );
    }
    // Leaving one out moves the bytes of those behind it, so none of this file is written.
    Ok((target.source.clone(), Vec::new()))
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
        replace_files(root, planned)?;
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
        let next = "theorem t : p := by\n  simp [f] -- later\n\ntheorem u : q := sorry\n";
        let second = theorem(next, "rfl", false);
        let text = with_proofs(&target(source), [&first, &second].into_iter()).expect("text");
        assert_eq!(
            text,
            "theorem t : p := by\n  simp [f] -- later\n\ntheorem u : q := by rfl\n"
        );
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
