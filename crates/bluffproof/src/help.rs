//! Help texts and suggestions for mistyped arguments. The flags `suggest_flag` knows are read from
//! the help text of the command, so the two cannot drift apart.

const EXIT_CODES: &str = "\
EXIT CODES
  0   Success
  1   Unexpected error, such as a file that cannot be written
  2   Invalid arguments, config or feature, or missing Lean tools
  10  Generated files are out of date, or edited code no longer fits the feature
  11  A Lean file does not build, or a rule is not proved
  12  The model disagrees with a scenario
  13  Parity failed: the implementation differs, or a suite did not check it
  14  diff --fail-on-weakening found something removed, changed or loosened
  15  check-approved found a protected file that differs";

pub(crate) const COMMANDS: [&str; 12] = [
    "guide",
    "prove",
    "verify",
    "doctor",
    "toolchain",
    "init",
    "compile",
    "diff",
    "check-approved",
    "plan",
    "agents",
    "hook",
];

pub(crate) fn overview() -> String {
    format!(
        "\
bluffproof {}

USAGE
  bluffproof <command> [options]

COMMANDS
  guide           Explain to a coding agent how to set up and use Bluffproof
  prove           Find proofs for rules, or an input on which a rule is false
  verify          Check Lean proofs and run oracle parity suites
  doctor          Check this project's Lean toolchain, config, oracle, and suites
  toolchain       Install the pinned Lean toolchain (--local uses .elan/)
  init            Scaffold a Lean spec and a parity test
  compile         Generate Lean models and tests from Gherkin or OpenSpec
  diff            List spec, theorem and settings changes since a base commit
  check-approved  Compare specs, proofs and oracle tests with an approved commit
  plan            Say which packages a change needs verification for
  agents          Install or check agent rules, skills, and hooks
  hook            Handle an agent lifecycle event
  help            Print help for a command

OPTIONS
  -h, --help     Print help
  -V, --version  Print version

EXAMPLES
  bluffproof init 01-rate-limit --bdd --lang rust
  bluffproof toolchain --local
  bluffproof prove --spec RateLimit                 # find proofs, or an input that breaks a rule
  bluffproof verify --proof-only --spec RateLimit   # fast check while you edit one spec
  bluffproof verify --require-suites                # full check before you finish

Run `bluffproof help <command>` for the options of a command.
Coding agents: run `bluffproof guide` first.

{EXIT_CODES}",
        env!("CARGO_PKG_VERSION")
    )
}

const TEXTS: [(&str, &str); 12] = [
    ("prove", PROVE),
    ("verify", VERIFY),
    ("doctor", DOCTOR),
    ("toolchain", TOOLCHAIN),
    ("init", INIT),
    ("compile", COMPILE),
    ("diff", DIFF),
    ("check-approved", CHECK_APPROVED),
    ("plan", PLAN),
    ("agents", AGENTS),
    ("guide", GUIDE),
    ("hook", HOOK),
];

/// The help text of a command, or `None` when there is no such command.
pub(crate) fn command(name: &str) -> Option<String> {
    let (_, text) = TEXTS.iter().find(|(command, _)| *command == name)?;
    Some(if name == "verify" {
        format!("{text}\n\n{EXIT_CODES}")
    } else {
        (*text).to_owned()
    })
}

const VERIFY: &str = "\
Check the Lean proofs and run the oracle parity suites.

USAGE
  bluffproof verify [options]

OPTIONS
  --config <path>          Load a config file (default: .bluffproof.toml at repo root)
  --suite <name>           Run a configured suite by name (repeatable)
  --spec <filter>          Match Lean module names by substring
  --require-suites         Fail if no oracle parity suites are selected
  --proof-only             Verify Lean proofs and skip oracle parity
  --build-only             Check the sources and build the proofs, but verify nothing
  --fresh                  Build in a new directory and trust no existing formal/.lake
  --no-cache               Check the proofs even when they passed before for the same files
  --proof-cache <dir>      Accept saved proofs from this trusted directory, also in CI
  --save-proofs <dir>      Save the proofs of a passing --fresh run for --proof-cache
  --format <format>        Render human, json, markdown, or pr-comment (default: human)
  --pr-comment             Alias for --format pr-comment
  --comment-marker <text>  Set the sticky PR comment marker
  --output <path>          Write the rendered report to a file
  --json-output <path>     Also write the JSON report to a file
  --github-output <path>   Append verification outputs for GitHub Actions
  --github-annotations     Also mark the failing lines in a GitHub Actions run
  -h, --help               Print help

FAST CHECKS
  While you edit one spec, --proof-only --spec <Name> skips the suites and audits
  that spec alone. It does not replace a full run: finish with --require-suites.

EXAMPLES
  bluffproof verify --proof-only --spec RateLimit
  bluffproof verify --require-suites
  bluffproof verify --suite rust --suite python --require-suites
  bluffproof verify --format markdown --output verification.md";

const DOCTOR: &str = "\
Check that this project can be verified, and name the first problem.

USAGE
  bluffproof doctor [options]

OPTIONS
  --config <path>    Load a config file (default: .bluffproof.toml at repo root)
  --suite <name>     Check a configured suite by name (repeatable)
  --require-suites   Fail if no oracle parity suites are selected
  --format <format>  Render human or json (default: human)
  -h, --help         Print help";

const TOOLCHAIN: &str = "\
Install the Lean toolchain pinned in formal/lean-toolchain.

USAGE
  bluffproof toolchain [--local]

OPTIONS
  --local     Install into .elan/ in the project instead of your home directory
  -h, --help  Print help";

const INIT: &str = "\
Scaffold a spec, its Lean module, and a parity test.

USAGE
  bluffproof init <slug> [options]
  bluffproof init --from <feature> [options]

OPTIONS
  --name <slug>     Name the spec, like the <slug> argument
  --bdd             Start from a Gherkin feature in specs/<slug>.feature.md
  --from <feature>  Copy an existing Gherkin feature into specs/ and compile it
  --lang <lang>     Write the parity test in rust, ts, python, or go (default: rust).
                    go needs --bdd or --from
  --no-agents       Skip the agent rules, skills, and hooks
  -h, --help        Print help

EXAMPLES
  bluffproof init 01-rate-limit --bdd --lang ts
  bluffproof init --from docs/rate-limit.feature";

const COMPILE: &str = "\
Generate Lean types, examples, rule stubs, and parity tests from Gherkin features and the
OpenSpec capabilities listed in .bluffproof.toml.

USAGE
  bluffproof compile [<feature>...] [options]

ARGUMENTS
  <feature>...  Compile only these features (default: every feature in specs/ and listed capability)

OPTIONS
  --check            Write nothing and exit 10 when a generated file is out of date
  --lang <lang>      Also write a parity test in rust, ts, python, or go
  --force-tests      Replace whole parity tests, including the evaluate you connected
  --no-agents        Skip the agent rules, skills, and hooks
  --format <format>  Render human or json (default: human)
  -h, --help         Print help

Models and proofs you wrote are kept. When one no longer fits the feature, compile
exits 10 and names the lines to change.";

const DIFF: &str = "\
List how specs, theorems and settings changed since the merge base of a branch.

USAGE
  bluffproof diff --base <ref> [options]

Changed text is flagged for a human to review. Its meaning is not judged. Changes that only
<ref> has are listed apart, because this version lacks them.

OPTIONS
  --base <ref>         Branch, tag or commit the change will merge into
  --head <ref>         Compare this commit instead of the working tree
  --config <path>      Also compare this config file, next to .bluffproof.toml
  --format <format>    Render human, json, or github (default: human)
  --fail-on-weakening  Exit 14 when something was removed, changed or loosened
  -h, --help           Print help

EXIT CODES
  0   The comparison was made
  2   Invalid arguments, or the comparison could not be made
  14  A possible weakening was found, with --fail-on-weakening";

const CHECK_APPROVED: &str = "\
Check that specs, proofs, oracle tests and build settings are those of an approved commit.

USAGE
  bluffproof check-approved --commit <hash> [options]

The commit decides which files are protected. They are compared byte for byte. Changed,
deleted and new files, symlinks and changed modes all fail. The report tells specs, proofs,
settings and tests (rules) from build and test configuration (buildConfig). Who approved the
commit is for the caller to check.

OPTIONS
  --commit <hash>    The approved commit, as a full hash
  --all              Check every package of the repository, not only the current one
  --format <format>  Render human or json (default: human)
  -h, --help         Print help

EXIT CODES
  0   The protected files are identical
  2   Invalid arguments, or the comparison could not be made
  15  A protected file differs";

const PLAN: &str = "\
Say which packages a change needs a proof or a comparison for, without starting Lean.

USAGE
  bluffproof plan --base <ref> [options]

The working tree is compared with the commit <ref> itself, for every package of the
repository. The decision is needs_proof, needs_comparison, not_needed or error.

OPTIONS
  --base <ref>         Branch, tag or commit that was verified
  --proof-cache <dir>  Look for saved proofs in this trusted directory
  --format <format>    Render human or json (default: human)
  -h, --help           Print help

EXIT CODES
  0  A decision was made
  2  Invalid arguments, or no decision could be made";

const PROVE: &str = "\
Help with the proofs: say which rules hold, look for an input on which a rule is false, and
write simple proofs in place of `sorry`.

USAGE
  bluffproof prove [options]

OPTIONS
  --spec <filter>    Match Lean module names by substring (default: every spec)
  --check            Write nothing, and only report
  --config <path>    Load a config file (default: .bluffproof.toml at repo root)
  --format <format>  Render human or json (default: human)
  -h, --help         Print help

Only a `sorry` that is the whole proof of a theorem is replaced, and only by a proof that Lean
accepts. Statements, models, features and other proofs stay as they are. This is not a
verification: finish with `bluffproof verify --require-suites`.

EXIT CODES
  0   Every theorem is proved, the model matches every scenario, and the proof stages of
      `verify` pass
  1   Unexpected error, such as a file that changed meanwhile or cannot be written
  2   Invalid arguments, config or feature, or missing Lean tools
  10  Generated files are out of date
  11  A theorem is false, not proved or says nothing, `verify` lacks something else, or a Lean
      file does not build
  12  The model disagrees with a scenario";

const AGENTS: &str = "\
Install or check the rules, skills, and hooks for Claude Code, Codex, and Antigravity.

USAGE
  bluffproof agents [options]

OPTIONS
  --check            Write nothing and exit 10 when a file is missing or out of date
  --format <format>  Render human or json (default: human)
  -h, --help         Print help";

const GUIDE: &str = "\
Print the guide for coding agents: when to use Bluffproof, each step with a worked example,
proofs that work, common failures, and what a human has to approve.

USAGE
  bluffproof guide

OPTIONS
  -h, --help  Print help

The guide is part of this binary, so it fits this version and needs no network.";

const HOOK: &str = "\
Answer one agent lifecycle event. The installed hooks run this command.

USAGE
  bluffproof hook --agent <agent> [--event <event>]

OPTIONS
  --agent <agent>  Reply in the format of claude, codex, or antigravity
  --event <event>  Handle SessionStart, PreToolUse, PostToolUse, or Stop
                   (default: the event named in the payload)
  -h, --help       Print help

The JSON payload is read from stdin and the reply is written to stdout.";

/// The error for an argument `command` does not take.
pub(crate) fn unknown_argument(name: &str, argument: &str) -> String {
    let help = command(name).unwrap_or_default();
    let flags: Vec<_> = help
        .split(|ch: char| !(ch.is_ascii_alphanumeric() || ch == '-'))
        .filter(|word| word.len() > 2 && word.starts_with("--"))
        .collect();
    if flags.contains(&argument) {
        return format!("{argument} can be given only once for {name}");
    }
    let hint = match argument.split_once('=') {
        Some((flag, value)) if flags.contains(&flag) => {
            format!(" Write it as `{flag} {value}`.")
        }
        _ => suggestion(argument, &flags),
    };
    format!(
        "unknown argument '{argument}' for {name}.{hint}\nRun `bluffproof {name} --help` for its options."
    )
}

/// The error for a command that does not exist.
pub(crate) fn unknown_command(name: &str) -> String {
    let known: Vec<_> = COMMANDS.into_iter().chain(["help"]).collect();
    format!(
        "unknown subcommand '{name}'.{}\nRun `bluffproof --help` for the list of commands.",
        suggestion(name, &known)
    )
}

fn suggestion(word: &str, known: &[&str]) -> String {
    known
        .iter()
        .map(|candidate| (distance(word, candidate), candidate))
        // A third of the letters may differ, so short words need a close match.
        .filter(|(edits, candidate)| *edits <= candidate.trim_start_matches('-').len().div_ceil(3))
        .min_by_key(|(edits, _)| *edits)
        .map_or_else(String::new, |(_, candidate)| {
            format!(" Did you mean '{candidate}'?")
        })
}

/// The number of letters to insert, delete, replace, or swap with a neighbor.
fn distance(left: &str, right: &str) -> usize {
    let (left, right): (Vec<_>, Vec<_>) = (left.chars().collect(), right.chars().collect());
    let mut rows = vec![vec![0; right.len() + 1]; left.len() + 1];
    for (at, row) in rows.iter_mut().enumerate() {
        row[0] = at;
    }
    for (at, cell) in rows[0].iter_mut().enumerate() {
        *cell = at;
    }
    for i in 1..=left.len() {
        for j in 1..=right.len() {
            let replace = usize::from(left[i - 1] != right[j - 1]);
            let mut best = (rows[i - 1][j] + 1)
                .min(rows[i][j - 1] + 1)
                .min(rows[i - 1][j - 1] + replace);
            if i > 1 && j > 1 && left[i - 1] == right[j - 2] && left[i - 2] == right[j - 1] {
                best = best.min(rows[i - 2][j - 2] + 1);
            }
            rows[i][j] = best;
        }
    }
    rows[left.len()][right.len()]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn suggestions_need_a_close_match() {
        assert!(unknown_command("verfiy").contains("Did you mean 'verify'?"));
        assert!(unknown_command("complie").contains("Did you mean 'compile'?"));
        assert!(!unknown_command("deploy").contains("Did you mean"));
        assert!(unknown_argument("verify", "--proofonly").contains("'--proof-only'"));
        assert!(unknown_argument("compile", "--chek").contains("'--check'"));
        assert!(!unknown_argument("compile", "--verbose").contains("Did you mean"));
        assert_eq!(
            unknown_argument("hook", "--agent"),
            "--agent can be given only once for hook"
        );
        assert!(unknown_argument("init", "--lang=ts").contains("Write it as `--lang ts`."));
    }

    #[test]
    fn every_command_describes_each_of_its_options() {
        for name in COMMANDS {
            let help = command(name).expect("help for a listed command");
            let options = help
                .lines()
                .skip_while(|line| *line != "OPTIONS")
                .skip(1)
                .take_while(|line| !line.is_empty());
            for line in options {
                assert!(
                    line.trim().contains("  ") || line.starts_with("     "),
                    "{line}"
                );
            }
            assert!(overview().contains(&format!("\n  {name} ")), "{name}");
        }
        assert!(command("bogus").is_none());
    }
}
