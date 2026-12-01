//! `bluffproof`: local and CI verification runner for formally proven Lean 4 specifications and differential fuzzing suites.

mod lean_audit;
mod report;
mod verify;

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

use report::{DEFAULT_MARKER, OutputFormat, validate_comment_marker};
use verify::{
    InstallScope, VerifyOptions, find_repo_root, run_doctor, run_init, run_toolchain, run_verify,
};

fn print_usage() {
    println!(
        "bluffproof {}\n\nUsage:\n  bluffproof verify [--format human|json|markdown|pr-comment] [--output PATH] [--json-output PATH] [--comment-marker STR] [--spec FILTER] [--require-suites]\n  bluffproof doctor\n  bluffproof toolchain [--local]\n  bluffproof init --name SLUG",
        env!("CARGO_PKG_VERSION")
    );
}

enum ParseOutcome<T> {
    Ready(T),
    Help,
}

fn parse_verify_args(args: &[String]) -> Result<ParseOutcome<VerifyOptions>, String> {
    let mut opts = VerifyOptions {
        format: OutputFormat::Human,
        output_path: None,
        json_output_path: None,
        comment_marker: String::from(DEFAULT_MARKER),
        spec_filter: None,
        require_suites: false,
    };

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--format" => {
                let val = args.get(i + 1).ok_or("--format requires a value")?;
                opts.format = val.parse()?;
                i += 2;
            }
            "--output" => {
                let val = args.get(i + 1).ok_or("--output requires a path")?;
                opts.output_path = Some(PathBuf::from(val));
                i += 2;
            }
            "--json-output" => {
                let val = args.get(i + 1).ok_or("--json-output requires a path")?;
                opts.json_output_path = Some(PathBuf::from(val));
                i += 2;
            }
            "--comment-marker" => {
                let val = args
                    .get(i + 1)
                    .ok_or("--comment-marker requires a string")?;
                opts.comment_marker = validate_comment_marker(val)?;
                i += 2;
            }
            "--spec" => {
                let val = args.get(i + 1).ok_or("--spec requires a filter")?;
                opts.spec_filter = Some(val.clone());
                i += 2;
            }
            "--require-suites" => {
                opts.require_suites = true;
                i += 1;
            }
            "-h" | "--help" => return Ok(ParseOutcome::Help),
            other => return Err(format!("unknown argument '{other}'")),
        }
    }

    Ok(ParseOutcome::Ready(opts))
}

fn parse_toolchain_args(args: &[String]) -> Result<ParseOutcome<InstallScope>, String> {
    match args {
        [] => Ok(ParseOutcome::Ready(InstallScope::Global)),
        [flag] if flag == "--local" => Ok(ParseOutcome::Ready(InstallScope::Local)),
        [flag] if flag == "-h" || flag == "--help" => Ok(ParseOutcome::Help),
        [other, ..] => Err(format!("unknown argument '{other}' for toolchain")),
    }
}

fn parse_init_slug(args: &[String]) -> Result<ParseOutcome<&str>, String> {
    let mut slug: Option<&str> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--name" => {
                let val = args.get(i + 1).ok_or("--name requires a slug")?;
                slug = Some(val.as_str());
                i += 2;
            }
            "-h" | "--help" => return Ok(ParseOutcome::Help),
            other => return Err(format!("unknown argument '{other}' for init")),
        }
    }
    slug.map(ParseOutcome::Ready)
        .ok_or_else(|| String::from("--name SLUG is required"))
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let repo_root = find_repo_root(&cwd);

    let Some(cmd) = args.first().map(String::as_str) else {
        print_usage();
        return ExitCode::from(2);
    };

    let code = match cmd {
        "-h" | "--help" | "help" => {
            print_usage();
            0
        }
        "-V" | "--version" => {
            println!("bluffproof {}", env!("CARGO_PKG_VERSION"));
            0
        }
        "doctor" => run_doctor(&repo_root),
        "toolchain" => match parse_toolchain_args(&args[1..]) {
            Ok(ParseOutcome::Help) => {
                print_usage();
                0
            }
            Ok(ParseOutcome::Ready(scope)) => run_toolchain(&repo_root, scope),
            Err(msg) => {
                eprintln!("error: {msg}");
                2
            }
        },
        "init" => match parse_init_slug(&args[1..]) {
            Ok(ParseOutcome::Help) => {
                print_usage();
                0
            }
            Ok(ParseOutcome::Ready(slug)) => run_init(&repo_root, slug),
            Err(msg) => {
                eprintln!("error: {msg}");
                2
            }
        },
        "verify" => match parse_verify_args(&args[1..]) {
            Ok(ParseOutcome::Help) => {
                print_usage();
                0
            }
            Ok(ParseOutcome::Ready(opts)) => run_verify(&repo_root, &opts),
            Err(msg) => {
                eprintln!("error: {msg}");
                2
            }
        },
        other => {
            eprintln!("error: unknown subcommand '{other}'");
            print_usage();
            2
        }
    };

    ExitCode::from(u8::try_from(code).unwrap_or(1))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn vec_args(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| (*s).to_owned()).collect()
    }

    #[test]
    fn toolchain_parser_rejects_typos_and_accepts_empty_or_local() {
        assert!(matches!(
            parse_toolchain_args(&vec_args(&[])),
            Ok(ParseOutcome::Ready(InstallScope::Global))
        ));
        assert!(matches!(
            parse_toolchain_args(&vec_args(&["--local"])),
            Ok(ParseOutcome::Ready(InstallScope::Local))
        ));
        assert!(parse_toolchain_args(&vec_args(&["--locl"])).is_err());
        assert!(parse_toolchain_args(&vec_args(&["--local", "extra"])).is_err());
    }

    #[test]
    fn init_parser_requires_name_and_rejects_unknown_flags() {
        assert!(parse_init_slug(&vec_args(&[])).is_err());
        assert!(parse_init_slug(&vec_args(&["--bogus"])).is_err());
        assert!(matches!(
            parse_init_slug(&vec_args(&["--name", "37-rate-limit"])),
            Ok(ParseOutcome::Ready("37-rate-limit"))
        ));
    }

    #[test]
    fn verify_parser_validates_format_and_comment_marker() {
        let ok = parse_verify_args(&vec_args(&[
            "--format",
            "pr-comment",
            "--comment-marker",
            "  <!-- team-marker --> ",
            "--require-suites",
        ]));
        let Ok(ParseOutcome::Ready(opts)) = ok else {
            panic!("expected valid verify options");
        };
        assert_eq!(opts.format, OutputFormat::PrComment);
        assert_eq!(opts.comment_marker, "<!-- team-marker -->");
        assert!(opts.require_suites);

        for bad in [
            "",
            "not-html",
            "<!-- -->",
            "<!-- a -->\n<!-- b -->",
            "<!-- x --> -->",
        ] {
            assert!(
                parse_verify_args(&vec_args(&["--comment-marker", bad])).is_err(),
                "marker should fail validation: {bad:?}"
            );
        }
        assert!(parse_verify_args(&vec_args(&["--format", "xml"])).is_err());
    }
}
