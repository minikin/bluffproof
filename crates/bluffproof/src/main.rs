mod agents;
mod config;
mod gherkin;
mod lean_audit;
mod report;
mod spec_diff;
mod verify;

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

use gherkin::compiler::{CompileOptions, init_bdd, run_compile};
use report::{DEFAULT_MARKER, OutputFormat, validate_comment_marker};
use spec_diff::{DiffOptions, run_diff};
use verify::{
    InitLanguage, InstallScope, SuiteOptions, VerifyOptions, find_init_root, find_repo_root,
    run_doctor, run_init, run_toolchain, run_verify,
};

const EXIT_CODES: &str = "\
EXIT CODES
  0  Success
  1  Verification, setup, or output failed
  2  Invalid arguments, invalid config, or missing Lean tools";

fn usage_text() -> String {
    format!(
        "\
bluffproof {}

USAGE
  bluffproof <command> [options]

COMMANDS
  verify     Check Lean proofs and run oracle parity suites
  doctor     Check this project's Lean toolchain, config, oracle, and suites
  toolchain  Install the pinned Lean toolchain (--local uses .elan/)
  init       Scaffold a Lean spec and a parity test
  compile    Generate Lean models and tests from Gherkin or OpenSpec
  diff       List spec, theorem and settings changes since a base commit
  agents     Install or check agent rules, skills, and hooks
  hook       Handle an agent lifecycle event

OPTIONS
  -h, --help     Print help
  -V, --version  Print version

EXAMPLES
  bluffproof init --name 01-rate-limit --lang rust
  bluffproof toolchain --local
  bluffproof verify --proof-only

{EXIT_CODES}",
        env!("CARGO_PKG_VERSION")
    )
}

fn print_usage() {
    println!("{}", usage_text());
}

fn print_verify_usage() {
    println!(
        "\
USAGE
  bluffproof verify [options]

OPTIONS
  --config <path>          Load a config file (default: .bluffproof.toml at repo root)
  --suite <name>           Run a configured suite by name (repeatable)
  --spec <filter>          Match Lean module names by substring
  --require-suites         Fail if no oracle parity suites are selected
  --proof-only             Verify Lean proofs and skip oracle parity
  --format <format>        Render human, json, markdown, or pr-comment (default: human)
  --pr-comment             Alias for --format pr-comment
  --comment-marker <text>  Set the sticky PR comment marker
  --output <path>          Write the rendered report to a file
  --json-output <path>     Also write the JSON report to a file
  --github-output <path>   Append verification outputs for GitHub Actions
  -h, --help               Print help

EXAMPLES
  bluffproof verify --proof-only
  bluffproof verify --suite rust --suite python --require-suites
  bluffproof verify --format markdown --output verification.md

{EXIT_CODES}"
    );
}

enum ParseOutcome<T> {
    Ready(T),
    Help,
}

type Args<'a, 'b> = std::iter::Copied<std::slice::Iter<'a, &'b str>>;

fn next_value<'a>(args: &mut Args<'_, 'a>, flag: &str) -> Result<&'a str, String> {
    args.next()
        .filter(|value| !value.starts_with("--") && !value.is_empty())
        .ok_or_else(|| format!("{flag} requires a value"))
}

fn parse_suite_flag(
    options: &mut SuiteOptions,
    flag: &str,
    args: &mut Args<'_, '_>,
) -> Result<(), String> {
    match flag {
        "--config" => options.config_path = Some(next_value(args, flag)?.into()),
        "--suite" => options.names.push(next_value(args, flag)?.into()),
        "--require-suites" => options.require_suites = true,
        other => return Err(format!("unknown argument '{other}'")),
    }
    Ok(())
}

fn parse_verify_args(args: &[&str]) -> Result<ParseOutcome<VerifyOptions>, String> {
    let mut opts = VerifyOptions {
        format: OutputFormat::Human,
        output_path: None,
        json_output_path: None,
        github_output_path: None,
        comment_marker: DEFAULT_MARKER.into(),
        spec_filter: None,
        proof_only: false,
        suites: SuiteOptions::default(),
    };

    let mut args = args.iter().copied();
    while let Some(flag) = args.next() {
        match flag {
            "--format" => opts.format = next_value(&mut args, flag)?.parse()?,
            "--pr-comment" => opts.format = OutputFormat::PrComment,
            "--output" => opts.output_path = Some(next_value(&mut args, flag)?.into()),
            "--json-output" => opts.json_output_path = Some(next_value(&mut args, flag)?.into()),
            "--github-output" => {
                opts.github_output_path = Some(next_value(&mut args, flag)?.into());
            }
            "--comment-marker" => {
                opts.comment_marker = validate_comment_marker(next_value(&mut args, flag)?)?;
            }
            "--spec" => opts.spec_filter = Some(next_value(&mut args, flag)?.into()),
            "--proof-only" => opts.proof_only = true,
            "-h" | "--help" => return Ok(ParseOutcome::Help),
            _ => parse_suite_flag(&mut opts.suites, flag, &mut args)?,
        }
    }

    if opts.proof_only && opts.suites.require_suites {
        return Err("--proof-only conflicts with --require-suites".into());
    }
    Ok(ParseOutcome::Ready(opts))
}

fn parse_doctor_args(args: &[&str]) -> Result<ParseOutcome<SuiteOptions>, String> {
    let mut options = SuiteOptions::default();
    let mut args = args.iter().copied();
    while let Some(flag) = args.next() {
        if matches!(flag, "-h" | "--help") {
            return Ok(ParseOutcome::Help);
        }
        parse_suite_flag(&mut options, flag, &mut args)?;
    }
    Ok(ParseOutcome::Ready(options))
}

fn parse_toolchain_args(args: &[&str]) -> Result<ParseOutcome<InstallScope>, String> {
    match args {
        [] => Ok(ParseOutcome::Ready(InstallScope::Global)),
        ["--local"] => Ok(ParseOutcome::Ready(InstallScope::Local)),
        ["-h" | "--help"] => Ok(ParseOutcome::Help),
        [other, ..] => Err(format!(
            "unexpected argument '{other}' for toolchain; usage: bluffproof toolchain [--local]"
        )),
    }
}

#[derive(Default)]
struct InitOptions<'a> {
    slug: Option<&'a str>,
    from: Option<PathBuf>,
    bdd: bool,
    compile: CompileOptions,
}

fn parse_init_args<'a>(args: &[&'a str]) -> Result<ParseOutcome<InitOptions<'a>>, String> {
    let mut options = InitOptions::default();
    let mut args = args.iter().copied();
    while let Some(arg) = args.next() {
        let name = match arg {
            "--name" => next_value(&mut args, arg)?,
            "--lang" => {
                options.compile.language = Some(next_value(&mut args, arg)?.parse()?);
                continue;
            }
            "--bdd" => {
                options.bdd = true;
                continue;
            }
            "--from" => {
                if options
                    .from
                    .replace(next_value(&mut args, arg)?.into())
                    .is_some()
                {
                    return Err("init accepts one --from path".into());
                }
                continue;
            }
            "--no-agents" => {
                options.compile.no_agents = true;
                continue;
            }
            "-h" | "--help" => return Ok(ParseOutcome::Help),
            name if !name.starts_with('-') => name,
            other => return Err(format!("unknown argument '{other}' for init")),
        };
        if options.slug.replace(name).is_some() {
            return Err("init accepts one spec name".into());
        }
    }
    if options.slug.is_none() && options.from.is_none() {
        return Err("init requires a slug, --name <slug>, or --from <feature>".into());
    }
    Ok(ParseOutcome::Ready(options))
}

fn parse_compile_args(args: &[&str]) -> Result<ParseOutcome<CompileOptions>, String> {
    let mut options = CompileOptions::default();
    let mut args = args.iter().copied();
    while let Some(arg) = args.next() {
        match arg {
            "--lang" => options.language = Some(next_value(&mut args, arg)?.parse()?),
            "--check" => options.check = true,
            "--no-agents" => options.no_agents = true,
            "--force-tests" => options.force_tests = true,
            "-h" | "--help" => return Ok(ParseOutcome::Help),
            feature if !feature.starts_with('-') => options.features.push(feature.into()),
            other => return Err(format!("unknown argument '{other}' for compile")),
        }
    }
    Ok(ParseOutcome::Ready(options))
}

fn print_diff_usage() {
    println!(
        "\
USAGE
  bluffproof diff --base <ref> [options]

Compares the working tree with its merge base with <ref>. It flags changed text for a human to
review and does not judge meaning.

OPTIONS
  --base <ref>         Branch, tag or commit the change will merge into
  --head <ref>         Compare this commit instead of the working tree
  --config <path>      Also compare this config file, next to .bluffproof.toml
  --format <format>    Render human, json, or github (default: human)
  --fail-on-weakening  Exit 1 when something was removed, changed or loosened
  -h, --help           Print help

EXIT CODES
  0  The comparison was made
  1  A possible weakening was found, with --fail-on-weakening
  2  Invalid arguments, or the comparison could not be made"
    );
}

fn parse_diff_args(args: &[&str]) -> Result<ParseOutcome<DiffOptions>, String> {
    let mut options = DiffOptions::default();
    let mut args = args.iter().copied();
    while let Some(flag) = args.next() {
        match flag {
            "--base" => options.base = next_value(&mut args, flag)?.into(),
            "--head" => options.head = Some(next_value(&mut args, flag)?.into()),
            "--config" => options.config = Some(next_value(&mut args, flag)?.into()),
            "--format" => options.format = next_value(&mut args, flag)?.parse()?,
            "--fail-on-weakening" => options.fail_on_weakening = true,
            "-h" | "--help" => return Ok(ParseOutcome::Help),
            other => return Err(format!("unknown argument '{other}' for diff")),
        }
    }
    if options.base.is_empty() {
        return Err("diff requires --base <ref>".into());
    }
    Ok(ParseOutcome::Ready(options))
}

fn parse_agents_args(args: &[&str]) -> Result<ParseOutcome<bool>, String> {
    match args {
        [] => Ok(ParseOutcome::Ready(false)),
        ["--check"] => Ok(ParseOutcome::Ready(true)),
        ["-h" | "--help"] => Ok(ParseOutcome::Help),
        [other, ..] => Err(format!("unexpected argument {other:?} for agents")),
    }
}

fn parse_hook_args(
    args: &[&str],
) -> Result<ParseOutcome<(agents::Agent, Option<agents::Event>)>, String> {
    let mut agent = None;
    let mut event = None;
    let mut args = args.iter().copied();
    while let Some(arg) = args.next() {
        match arg {
            "--agent" if agent.is_none() => agent = Some(next_value(&mut args, arg)?.parse()?),
            "--event" if event.is_none() => event = Some(next_value(&mut args, arg)?.parse()?),
            "-h" | "--help" => return Ok(ParseOutcome::Help),
            other => return Err(format!("unexpected argument {other:?} for hook")),
        }
    }
    Ok(ParseOutcome::Ready((
        agent.ok_or("hook requires --agent")?,
        event,
    )))
}

fn init(root: &std::path::Path, options: &InitOptions<'_>) -> i32 {
    if !options.compile.no_agents
        && ["AGENTS.md", "CLAUDE.md", "GEMINI.md"]
            .iter()
            .any(|name| root.join(name).exists())
    {
        eprintln!(
            "warning: init can update Bluffproof-managed sections in existing agent files. Use --no-agents to skip agent installation."
        );
    }
    if options.bdd || options.from.is_some() {
        if let Err(message) = init_bdd(
            root,
            options.slug,
            options.from.as_deref(),
            &options.compile,
        ) {
            eprintln!("error: {message}");
            return 1;
        }
        return 0;
    }
    let Some(slug) = options.slug else {
        eprintln!("error: init requires a specification slug");
        return 2;
    };
    let code = run_init(
        root,
        slug,
        options.compile.language.unwrap_or(InitLanguage::Rust),
    );
    if code == 0 && !options.compile.no_agents {
        return agents::run_agents(root, false);
    }
    code
}
fn dispatch<T>(
    parsed: Result<ParseOutcome<T>, String>,
    help: impl FnOnce(),
    run: impl FnOnce(T) -> i32,
) -> i32 {
    match parsed {
        Ok(ParseOutcome::Ready(options)) => run(options),
        Ok(ParseOutcome::Help) => {
            help();
            0
        }
        Err(msg) => {
            eprintln!("error: {msg}");
            2
        }
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let repo_root = find_repo_root(&cwd);

    let code = match args.as_slice() {
        [] => {
            eprintln!("{}", usage_text());
            2
        }
        ["help", "verify"] => {
            print_verify_usage();
            0
        }
        ["-h" | "--help" | "help"] => {
            print_usage();
            0
        }
        ["-V" | "--version"] => {
            println!("bluffproof {}", env!("CARGO_PKG_VERSION"));
            0
        }
        ["doctor", args @ ..] => dispatch(
            parse_doctor_args(args),
            || {
                println!(
                    "USAGE\n  bluffproof doctor [--config <path>] [--suite <name>] [--require-suites]"
                );
            },
            |opts| run_doctor(&repo_root, &opts),
        ),
        ["toolchain", args @ ..] => dispatch(
            parse_toolchain_args(args),
            || println!("USAGE\n  bluffproof toolchain [--local]"),
            |scope| run_toolchain(&repo_root, scope),
        ),
        ["init", args @ ..] => dispatch(
            parse_init_args(args),
            || {
                println!(
                    "USAGE\n  bluffproof init <slug> [--lang rust|ts|python] [--bdd] [--no-agents]\n  bluffproof init --name <slug> [--lang rust|ts|python] [--bdd] [--no-agents]\n  bluffproof init --from <feature> [--lang rust|ts|python] [--no-agents]"
                );
            },
            |opts| init(&find_init_root(&cwd), &opts),
        ),
        ["compile", args @ ..] => dispatch(
            parse_compile_args(args),
            || {
                println!(
                    "USAGE\n  bluffproof compile [--check] [<feature>...] [--lang rust|ts|python] [--no-agents] [--force-tests]"
                );
            },
            |opts| run_compile(&find_init_root(&cwd), &opts),
        ),
        ["diff", args @ ..] => dispatch(parse_diff_args(args), print_diff_usage, |opts| {
            run_diff(&cwd, &repo_root, &opts)
        }),
        ["agents", args @ ..] => dispatch(
            parse_agents_args(args),
            || println!("USAGE\n  bluffproof agents [--check]"),
            |check| agents::run_agents(&find_init_root(&cwd), check),
        ),
        ["hook", args @ ..] => dispatch(
            parse_hook_args(args),
            || {
                println!(
                    "USAGE\n  bluffproof hook --agent <claude|codex|antigravity> [--event <SessionStart|PreToolUse|PostToolUse|Stop>]"
                );
            },
            |(agent, event)| agents::run_hook(&cwd, agent, event),
        ),
        ["verify", args @ ..] => dispatch(parse_verify_args(args), print_verify_usage, |opts| {
            run_verify(&repo_root, &opts)
        }),
        [other, ..] => {
            eprintln!("error: unknown subcommand '{other}'\n{}", usage_text());
            2
        }
    };

    ExitCode::from(u8::try_from(code).unwrap_or(1))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn toolchain_parser_rejects_typos_and_accepts_empty_or_local() {
        assert!(matches!(
            parse_toolchain_args(&[]),
            Ok(ParseOutcome::Ready(InstallScope::Global))
        ));
        assert!(matches!(
            parse_toolchain_args(&["--local"]),
            Ok(ParseOutcome::Ready(InstallScope::Local))
        ));
        assert!(parse_toolchain_args(&["--locl"]).is_err());
        assert!(parse_toolchain_args(&["--local", "extra"]).is_err());
    }

    #[test]
    fn init_parser_requires_name_and_rejects_unknown_flags() {
        assert!(parse_init_args(&[]).is_err());
        assert!(parse_init_args(&["--bogus"]).is_err());
        assert!(matches!(
            parse_init_args(&["--name", "37-rate-limit"]),
            Ok(ParseOutcome::Ready(opts)) if opts.slug == Some("37-rate-limit") && opts.compile.language.is_none()
        ));
    }

    #[test]
    fn proof_only_conflicts_with_an_explicit_requirement() {
        assert!(
            matches!(parse_verify_args(&["--proof-only"]), Ok(ParseOutcome::Ready(opts)) if opts.proof_only)
        );
        assert!(
            matches!(parse_verify_args(&["--proof-only", "--require-suites"]), Err(message) if message.contains("conflicts"))
        );
        assert!(
            matches!(parse_verify_args(&["--pr-comment"]), Ok(ParseOutcome::Ready(opts)) if opts.format == OutputFormat::PrComment)
        );
    }

    #[test]
    fn verify_parser_validates_format_and_comment_marker() {
        let ok = parse_verify_args(&[
            "--format",
            "pr-comment",
            "--comment-marker",
            "  <!-- team-marker --> ",
            "--require-suites",
        ]);
        let Ok(ParseOutcome::Ready(opts)) = ok else {
            panic!("expected valid verify options");
        };
        assert_eq!(opts.format, OutputFormat::PrComment);
        assert_eq!(opts.comment_marker, "<!-- team-marker -->");
        assert!(opts.suites.require_suites);

        for bad in [
            "",
            "not-html",
            "<!-- -->",
            "<!-- a -->\n<!-- b -->",
            "<!-- x --> -->",
        ] {
            assert!(
                parse_verify_args(&["--comment-marker", bad]).is_err(),
                "marker should fail validation: {bad:?}"
            );
        }
        assert!(parse_verify_args(&["--format", "xml"]).is_err());
    }
}
