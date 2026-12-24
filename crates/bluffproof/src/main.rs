// First, because its macros apply to the modules after it.
#[macro_use]
mod output;

mod agents;
mod approved;
mod build_config;
mod config;
mod diagnostics;
mod digest;
mod gherkin;
mod help;
mod history;
mod lake_policy;
mod lean_audit;
mod plan;
mod project_fs;
mod proof_cache;
mod proof_key;
mod report;
mod repository;
mod sequence_text;
mod spec_diff;
mod strength;
mod verify;

use std::env;
use std::io::Write;
use std::path::PathBuf;
use std::process::ExitCode;

use agents::AgentsOptions;
use approved::{ApprovedOptions, Format, run_check_approved};
use gherkin::compiler::{CompileOptions, init_bdd, run_compile};
use plan::{PlanOptions, plan_error, run_plan};
use proof_cache::CacheOptions;
use report::{DEFAULT_MARKER, OutputFormat, validate_comment_marker};
use spec_diff::{DiffOptions, run_diff};
use verify::{
    InitLanguage, InstallScope, ProveOptions, SuiteOptions, Until, VerifyOptions, find_init_root,
    find_repo_root, run_doctor, run_init, run_prove, run_toolchain, run_verify,
};

/// What `bluffproof guide` prints. The README sends coding agents to this file on GitHub.
const AGENT_GUIDE: &str = include_str!("agent_guide.md");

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
    command: &str,
    options: &mut SuiteOptions,
    flag: &str,
    args: &mut Args<'_, '_>,
) -> Result<(), String> {
    match flag {
        "--config" => options.config_path = Some(next_value(args, flag)?.into()),
        "--suite" => options.names.push(next_value(args, flag)?.into()),
        "--require-suites" => options.require_suites = true,
        other => return Err(help::unknown_argument(command, other)),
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
        until: Until::End,
        github_annotations: false,
        fresh: false,
        cache: CacheOptions::default(),
        save_proofs: None,
        suites: SuiteOptions::default(),
    };

    let mut args = args.iter().copied();
    while let Some(flag) = args.next() {
        if matches!(flag, "-h" | "--help") {
            return Ok(ParseOutcome::Help);
        }
        if !verify_report_flag(&mut opts, flag, &mut args)?
            && !verify_proof_flag(&mut opts, flag, &mut args)?
        {
            parse_suite_flag("verify", &mut opts.suites, flag, &mut args)?;
        }
    }
    check_verify_options(&opts)?;
    Ok(ParseOutcome::Ready(opts))
}

/// Applies `flag` if it says where the report goes and how it looks.
fn verify_report_flag(
    opts: &mut VerifyOptions,
    flag: &str,
    args: &mut Args<'_, '_>,
) -> Result<bool, String> {
    match flag {
        "--format" => opts.format = next_value(args, flag)?.parse()?,
        "--pr-comment" => opts.format = OutputFormat::PrComment,
        "--output" | "--json-output" | "--github-output" => {
            *report_path(opts, flag) = Some(next_value(args, flag)?.into());
        }
        "--comment-marker" => {
            opts.comment_marker = validate_comment_marker(next_value(args, flag)?)?;
        }
        "--github-annotations" => opts.github_annotations = true,
        _ => return Ok(false),
    }
    Ok(true)
}

/// The path that `--output`, `--json-output` or `--github-output` sets.
fn report_path<'o>(opts: &'o mut VerifyOptions, flag: &str) -> &'o mut Option<PathBuf> {
    match flag {
        "--output" => &mut opts.output_path,
        "--json-output" => &mut opts.json_output_path,
        _ => &mut opts.github_output_path,
    }
}

/// Applies `flag` if it says which proofs are checked and how.
fn verify_proof_flag(
    opts: &mut VerifyOptions,
    flag: &str,
    args: &mut Args<'_, '_>,
) -> Result<bool, String> {
    match flag {
        "--spec" => opts.spec_filter = Some(next_value(args, flag)?.into()),
        "--proof-only" => opts.proof_only = true,
        "--build-only" => (opts.until, opts.proof_only) = (Until::Build, true),
        "--fresh" => opts.fresh = true,
        "--no-cache" => opts.cache.disabled = true,
        "--proof-cache" => opts.cache.trusted = Some(next_value(args, flag)?.into()),
        "--save-proofs" => opts.save_proofs = Some(next_value(args, flag)?.into()),
        _ => return Ok(false),
    }
    Ok(true)
}

/// Refuses flags that contradict each other.
fn check_verify_options(opts: &VerifyOptions) -> Result<(), String> {
    if opts.until == Until::Build
        && (opts.fresh || opts.suites.require_suites || opts.wants_report())
    {
        return Err("--build-only verifies nothing and writes no report. Remove --fresh, --require-suites and the options for the report".into());
    }
    if opts.proof_only && opts.suites.require_suites {
        return Err("--proof-only conflicts with --require-suites".into());
    }
    if opts.cache.disabled && opts.cache.trusted.is_some() {
        return Err("--no-cache conflicts with --proof-cache".into());
    }
    if opts.save_proofs.is_some() {
        if !opts.fresh {
            return Err("--save-proofs requires --fresh, because an existing formal/.lake is not to be trusted elsewhere".into());
        }
        if opts.spec_filter.is_some() || opts.cache.trusted.is_some() {
            return Err(
                "--save-proofs checks every proof itself. Remove --spec and --proof-cache".into(),
            );
        }
    }
    Ok(())
}

/// `--format` of the commands that print either text or JSON.
fn wants_json(command: &str, value: &str) -> Result<bool, String> {
    match value {
        "human" => Ok(false),
        "json" => Ok(true),
        other => Err(format!(
            "unsupported --format '{other}' for {command}. Use human or json."
        )),
    }
}

fn parse_doctor_args(args: &[&str]) -> Result<ParseOutcome<(SuiteOptions, bool)>, String> {
    let mut options = SuiteOptions::default();
    let mut json = false;
    let mut args = args.iter().copied();
    while let Some(flag) = args.next() {
        if matches!(flag, "-h" | "--help") {
            return Ok(ParseOutcome::Help);
        }
        if flag == "--format" {
            json = wants_json("doctor", next_value(&mut args, flag)?)?;
            continue;
        }
        parse_suite_flag("doctor", &mut options, flag, &mut args)?;
    }
    Ok(ParseOutcome::Ready((options, json)))
}

fn parse_toolchain_args(args: &[&str]) -> Result<ParseOutcome<InstallScope>, String> {
    match args {
        [] => Ok(ParseOutcome::Ready(InstallScope::Global)),
        ["--local"] => Ok(ParseOutcome::Ready(InstallScope::Local)),
        ["-h" | "--help"] => Ok(ParseOutcome::Help),
        ["--local", other, ..] | [other, ..] => Err(help::unknown_argument("toolchain", other)),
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
            "--lang" | "--bdd" | "--from" | "--no-agents" => {
                init_flag(&mut options, arg, &mut args)?;
                continue;
            }
            "-h" | "--help" => return Ok(ParseOutcome::Help),
            name if !name.starts_with('-') => name,
            other => return Err(help::unknown_argument("init", other)),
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

/// Applies one of the flags of `init` that do not name the spec.
fn init_flag(
    options: &mut InitOptions<'_>,
    flag: &str,
    args: &mut Args<'_, '_>,
) -> Result<(), String> {
    match flag {
        "--lang" => options.compile.language = Some(next_value(args, flag)?.parse()?),
        "--bdd" => options.bdd = true,
        "--from" => {
            if options
                .from
                .replace(next_value(args, flag)?.into())
                .is_some()
            {
                return Err("init accepts one --from path".into());
            }
        }
        "--no-agents" => options.compile.no_agents = true,
        other => return Err(help::unknown_argument("init", other)),
    }
    Ok(())
}

fn parse_compile_args(args: &[&str]) -> Result<ParseOutcome<(CompileOptions, bool)>, String> {
    let mut options = CompileOptions::default();
    let mut json = false;
    let mut args = args.iter().copied();
    while let Some(arg) = args.next() {
        match arg {
            "--lang" => options.language = Some(next_value(&mut args, arg)?.parse()?),
            "--check" => options.check = true,
            "--no-agents" => options.no_agents = true,
            "--force-tests" => options.force_tests = true,
            "--format" => json = wants_json("compile", next_value(&mut args, arg)?)?,
            "-h" | "--help" => return Ok(ParseOutcome::Help),
            feature if !feature.starts_with('-') => options.features.push(feature.into()),
            other => return Err(help::unknown_argument("compile", other)),
        }
    }
    Ok(ParseOutcome::Ready((options, json)))
}

/// Reads the value of a `diff` flag that takes one, and refuses any other argument.
fn set_diff_value(
    options: &mut DiffOptions,
    flag: &str,
    args: &mut Args<'_, '_>,
) -> Result<(), String> {
    match flag {
        "--base" => options.base = next_value(args, flag)?.into(),
        "--head" => options.head = Some(next_value(args, flag)?.into()),
        "--config" => options.config = Some(next_value(args, flag)?.into()),
        "--format" => options.format = next_value(args, flag)?.parse()?,
        other => return Err(help::unknown_argument("diff", other)),
    }
    Ok(())
}

fn parse_diff_args(args: &[&str]) -> Result<ParseOutcome<DiffOptions>, String> {
    let mut options = DiffOptions::default();
    let mut args = args.iter().copied();
    while let Some(flag) = args.next() {
        match flag {
            "--fail-on-weakening" => options.fail_on_weakening = true,
            "-h" | "--help" => return Ok(ParseOutcome::Help),
            other => set_diff_value(&mut options, other, &mut args)?,
        }
    }
    if options.base.is_empty() {
        return Err("diff requires --base <ref>".into());
    }
    Ok(ParseOutcome::Ready(options))
}

fn parse_check_approved_args(args: &[&str]) -> Result<ParseOutcome<ApprovedOptions>, String> {
    let mut options = ApprovedOptions::default();
    let mut args = args.iter().copied();
    while let Some(flag) = args.next() {
        match flag {
            "--commit" => options.commit = next_value(&mut args, flag)?.into(),
            "--all" => options.all = true,
            "--format" => options.format = next_value(&mut args, flag)?.parse()?,
            "-h" | "--help" => return Ok(ParseOutcome::Help),
            other => return Err(help::unknown_argument("check-approved", other)),
        }
    }
    if options.commit.is_empty() {
        return Err("check-approved requires --commit <full hash>".into());
    }
    Ok(ParseOutcome::Ready(options))
}

fn parse_plan_args(args: &[&str]) -> Result<ParseOutcome<PlanOptions>, String> {
    let mut options = PlanOptions::default();
    let mut args = args.iter().copied();
    while let Some(flag) = args.next() {
        match flag {
            "--base" => options.base = next_value(&mut args, flag)?.into(),
            "--proof-cache" => options.cache.trusted = Some(next_value(&mut args, flag)?.into()),
            "--format" => options.format = next_value(&mut args, flag)?.parse()?,
            "-h" | "--help" => return Ok(ParseOutcome::Help),
            other => return Err(help::unknown_argument("plan", other)),
        }
    }
    if options.base.is_empty() {
        return Err("plan requires --base <ref>".into());
    }
    Ok(ParseOutcome::Ready(options))
}

/// `plan` answers in JSON even when its other arguments are wrong, so that a script never has to
/// read an empty answer as a decision.
fn plan(cwd: &std::path::Path, args: &[&str]) -> i32 {
    match parse_plan_args(args) {
        Err(message) if args.windows(2).any(|pair| pair == ["--format", "json"]) => {
            plan_error(&message, Format::Json)
        }
        parsed => dispatch("plan", parsed, |options| run_plan(cwd, &options)),
    }
}

fn parse_agents_args(args: &[&str]) -> Result<ParseOutcome<AgentsOptions>, String> {
    let mut options = AgentsOptions::default();
    let mut args = args.iter().copied();
    while let Some(arg) = args.next() {
        match arg {
            "--check" => options.check = true,
            "--format" => options.json = wants_json("agents", next_value(&mut args, arg)?)?,
            "-h" | "--help" => return Ok(ParseOutcome::Help),
            other => return Err(help::unknown_argument("agents", other)),
        }
    }
    Ok(ParseOutcome::Ready(options))
}

fn parse_prove_args(args: &[&str]) -> Result<ParseOutcome<ProveOptions>, String> {
    let mut options = ProveOptions::default();
    let mut args = args.iter().copied();
    while let Some(arg) = args.next() {
        match arg {
            "--spec" => options.spec_filter = Some(next_value(&mut args, arg)?.into()),
            "--config" => options.config_path = Some(next_value(&mut args, arg)?.into()),
            "--check" => options.check = true,
            "--format" => options.json = wants_json("prove", next_value(&mut args, arg)?)?,
            "-h" | "--help" => return Ok(ParseOutcome::Help),
            other => return Err(help::unknown_argument("prove", other)),
        }
    }
    Ok(ParseOutcome::Ready(options))
}

fn parse_guide_args(args: &[&str]) -> Result<ParseOutcome<()>, String> {
    match args {
        [] => Ok(ParseOutcome::Ready(())),
        ["-h" | "--help"] => Ok(ParseOutcome::Help),
        [other, ..] => Err(help::unknown_argument("guide", other)),
    }
}

/// Prints the guide. A reader that stops early, such as `head`, is not an error.
#[allow(
    clippy::disallowed_methods,
    reason = "the guide is text of this program, and a closed pipe is not an error here"
)]
fn guide() -> i32 {
    match std::io::stdout().write_all(AGENT_GUIDE.as_bytes()) {
        Err(error) if error.kind() != std::io::ErrorKind::BrokenPipe => {
            eprintln!("error: writing the guide: {error}");
            1
        }
        _ => 0,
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
            other => return Err(help::unknown_argument("hook", other)),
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
        return match init_bdd(
            root,
            options.slug,
            options.from.as_deref(),
            &options.compile,
        ) {
            Ok(outcome) => outcome.print(root),
            Err(failure) => {
                eprintln!("error: {failure}");
                failure.code.exit_code()
            }
        };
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
        return agents::run_agents(root, AgentsOptions::default());
    }
    code
}
fn dispatch<T>(
    command: &str,
    parsed: Result<ParseOutcome<T>, String>,
    run: impl FnOnce(T) -> i32,
) -> i32 {
    match parsed {
        Ok(ParseOutcome::Ready(options)) => run(options),
        Ok(ParseOutcome::Help) => print_help(command),
        Err(message) => usage_error(&message),
    }
}

fn usage_error(message: &str) -> i32 {
    eprintln!("error: {message}");
    2
}

fn print_help(command: &str) -> i32 {
    match help::command(command) {
        Some(text) => {
            println!("{text}");
            0
        }
        None => usage_error(&help::unknown_command(command)),
    }
}

/// The arguments as text, or the error for the first one that is not UTF-8.
fn arguments() -> Result<Vec<String>, String> {
    env::args_os()
        .skip(1)
        .enumerate()
        .map(|(at, argument)| {
            argument.into_string().map_err(|argument| {
                format!(
                    "argument {} is not valid UTF-8: {}",
                    at + 1,
                    argument.to_string_lossy()
                )
            })
        })
        .collect()
}

fn main() -> ExitCode {
    let code = match arguments() {
        Ok(args) => run(&args.iter().map(String::as_str).collect::<Vec<_>>()),
        Err(message) => usage_error(&message),
    };
    ExitCode::from(u8::try_from(output::exit_code(code)).unwrap_or(1))
}

fn run(args: &[&str]) -> i32 {
    let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let repo_root = find_repo_root(&cwd);
    match args {
        ["doctor", args @ ..] => dispatch("doctor", parse_doctor_args(args), |(opts, json)| {
            run_doctor(&repo_root, &opts, json)
        }),
        ["toolchain", args @ ..] => dispatch("toolchain", parse_toolchain_args(args), |scope| {
            run_toolchain(&repo_root, scope)
        }),
        ["init", args @ ..] => dispatch("init", parse_init_args(args), |opts| {
            init(&find_init_root(&cwd), &opts)
        }),
        ["compile", args @ ..] => dispatch("compile", parse_compile_args(args), |(opts, json)| {
            run_compile(&find_init_root(&cwd), &opts, json)
        }),
        ["diff", args @ ..] => dispatch("diff", parse_diff_args(args), |opts| {
            run_diff(&cwd, &repo_root, &opts)
        }),
        ["check-approved", args @ ..] => dispatch(
            "check-approved",
            parse_check_approved_args(args),
            |options| run_check_approved(&cwd, &options),
        ),
        ["plan", args @ ..] => plan(&cwd, args),
        ["agents", args @ ..] => dispatch("agents", parse_agents_args(args), |opts| {
            agents::run_agents(&find_init_root(&cwd), opts)
        }),
        ["guide", args @ ..] => dispatch("guide", parse_guide_args(args), |()| guide()),
        ["hook", args @ ..] => dispatch("hook", parse_hook_args(args), |(agent, event)| {
            agents::run_hook(&cwd, agent, event)
        }),
        ["prove", args @ ..] => dispatch("prove", parse_prove_args(args), |opts| {
            run_prove(&repo_root, &opts)
        }),
        ["verify", args @ ..] => dispatch("verify", parse_verify_args(args), |opts| {
            run_verify(&repo_root, &opts)
        }),
        other => run_information(other),
    }
}

/// Help, the version, and what to say when there is no such command.
fn run_information(args: &[&str]) -> i32 {
    match args {
        [] => {
            eprintln!("{}", help::overview());
            2
        }
        ["-h" | "--help" | "help"] | ["help", "-h" | "--help" | "help"] => {
            println!("{}", help::overview());
            0
        }
        ["help", command] => print_help(command),
        ["help", _, other, ..] => usage_error(&format!(
            "help takes one command, and got an extra argument '{other}'"
        )),
        ["-V" | "--version"] => {
            println!("bluffproof {}", env!("CARGO_PKG_VERSION"));
            0
        }
        [other, ..] => usage_error(&help::unknown_command(other)),
    }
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
