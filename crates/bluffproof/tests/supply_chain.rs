//! What CI and `bluffproof toolchain` download and run must be pinned: actions by commit SHA,
//! elan by release and SHA-256.

#![cfg(unix)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const ELAN_INSTALL: &str = include_str!("../src/elan-install.sh");

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// Another process writes the file. A child that another test starts would inherit a file open for
/// writing here, and Linux does not run such a file.
fn executable(path: &Path, source: &str) {
    let written = std::process::Command::new("sh")
        .args(["-c", "printf %s \"$2\" > \"$1\" && chmod 755 \"$1\"", "sh"])
        .arg(path)
        .arg(source)
        .status();
    assert!(written.expect("write script").success());
}

/// A `curl` that writes `$FAKE_DOWNLOAD` to the `-o` destination and never uses the network.
fn fake_curl(bin: &Path) {
    fs::create_dir_all(bin).expect("create bin");
    executable(
        &bin.join("curl"),
        "#!/bin/sh\nwhile [ $# -gt 0 ]; do [ \"$1\" = -o ] && out=$2; shift; done\ncp \"$FAKE_DOWNLOAD\" \"$out\"\n",
    );
}

fn path_with(bin: &Path) -> std::ffi::OsString {
    let existing = std::env::var_os("PATH").unwrap_or_default();
    std::env::join_paths(std::iter::once(bin.to_owned()).chain(std::env::split_paths(&existing)))
        .expect("PATH")
}

/// An archive holding an `elan-init` that records its arguments in `ran`.
fn fake_elan_archive(dir: &Path) -> PathBuf {
    executable(
        &dir.join("elan-init"),
        "#!/bin/sh\necho \"$@\" > \"$RAN\"\n",
    );
    let archive = dir.join("elan.tar.gz");
    let status = Command::new("tar")
        .args(["czf"])
        .arg(&archive)
        .arg("-C")
        .arg(dir)
        .arg("elan-init")
        .status()
        .expect("tar");
    assert!(status.success());
    archive
}

fn sha256(file: &Path) -> String {
    let output = Command::new("sh")
        .args(["-c", "sha256sum < \"$1\" || shasum -a 256 < \"$1\"", "sh"])
        .arg(file)
        .output()
        .expect("sha256");
    String::from_utf8_lossy(&output.stdout)[..64].to_owned()
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

#[test]
fn toolchain_does_not_run_an_elan_download_with_the_wrong_checksum() {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    fs::create_dir_all(root.join("formal")).expect("formal");
    fs::write(
        root.join("formal/lean-toolchain"),
        "leanprover/lean4:v4.36.0\n",
    )
    .expect("pin");
    let ran = root.join("ran");
    // The download is a shell script, so running it unchecked, as a script or an archive
    // member, would leave a trace.
    let download = root.join("download");
    executable(&download, "#!/bin/sh\ntouch \"$RAN\"\n");
    fake_curl(&root.join("bin"));

    let output = Command::new(env!("CARGO_BIN_EXE_bluffproof"))
        .args(["toolchain", "--local"])
        .current_dir(root)
        .env("PATH", path_with(&root.join("bin")))
        .env("HOME", root.join("home"))
        .env("FAKE_DOWNLOAD", &download)
        .env("RAN", &ran)
        .env_remove("ELAN_HOME")
        .env_remove("BLUFFPROOF_ELAN_HOME")
        .output()
        .expect("bluffproof");

    assert!(!output.status.success(), "{}", stderr(&output));
    assert!(
        stderr(&output).contains("checksum mismatch"),
        "{}",
        stderr(&output)
    );
    assert!(!ran.exists(), "the unverified download ran");
}

#[test]
fn elan_install_script_runs_only_the_archive_that_matches() {
    let temp = tempfile::tempdir().expect("temp");
    let root = temp.path();
    let archive = fake_elan_archive(root);
    fake_curl(&root.join("bin"));
    let hash = sha256(&archive);
    let pinned: String = ELAN_INSTALL
        .lines()
        .map(|line| match line.split_once("expected=") {
            Some((indent, _)) if indent.trim().is_empty() => {
                format!("{indent}expected={hash} ;;\n")
            }
            _ => format!("{line}\n"),
        })
        .collect();
    assert_ne!(pinned, ELAN_INSTALL);
    let script = root.join("install.sh");
    fs::write(&script, pinned).expect("script");
    let ran = root.join("ran");

    let output = Command::new("sh")
        .arg(&script)
        .arg("leanprover/lean4:v4.36.0")
        .env("PATH", path_with(&root.join("bin")))
        .env("FAKE_DOWNLOAD", &archive)
        .env("RAN", &ran)
        .output()
        .expect("sh");

    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        fs::read_to_string(ran).expect("elan-init ran").trim(),
        "-y --no-modify-path --default-toolchain leanprover/lean4:v4.36.0"
    );
}

#[test]
fn elan_is_pinned_to_a_release_with_a_checksum_per_target() {
    assert!(ELAN_INSTALL.contains("\nELAN_VERSION=v"));
    let hashes: Vec<&str> = ELAN_INSTALL
        .lines()
        .filter_map(|line| line.trim().strip_prefix("expected="))
        .map(|rest| rest.trim_end_matches(" ;;"))
        .collect();
    assert_eq!(hashes.len(), 4);
    for hash in hashes {
        assert_eq!(hash.len(), 64, "{hash}");
        assert!(hash.bytes().all(|b| b.is_ascii_hexdigit()), "{hash}");
    }
    let action = fs::read_to_string(repository().join("action.yml")).expect("action.yml");
    assert!(action.contains("crates/bluffproof/src/elan-install.sh"));
    assert!(!action.contains("elan-init.sh"));
    // A Lean file can run code during a build that no source check came before.
    let builds = |line: &str| !line.trim().starts_with('#') && line.contains("lake build");
    assert!(
        !action.lines().any(builds),
        "the Action builds unchecked files"
    );
    // A build output that `verify` refused must not come back from the cache.
    let checked = action
        .find("if \"$CLI\" \"${args[@]}\"")
        .expect("the build");
    let marked = action.find("built=true").expect("the mark");
    assert!(checked < marked && action.contains("steps.build.outputs.built == 'true'"));
}

#[test]
fn every_third_party_action_is_pinned_to_a_commit() {
    let root = repository();
    let mut files = vec![root.join("action.yml")];
    for entry in fs::read_dir(root.join(".github/workflows")).expect("workflows") {
        files.push(entry.expect("workflow").path());
    }
    let mut unpinned = Vec::new();
    for file in files {
        let source = fs::read_to_string(&file).expect("read workflow");
        for line in source.lines() {
            let line = line.trim().trim_start_matches("- ");
            let Some(action) = line.strip_prefix("uses:").map(str::trim) else {
                continue;
            };
            if action.starts_with("./") {
                continue;
            }
            let pinned = action.split_once('@').is_some_and(|(_, rest)| {
                let (sha, comment) = rest.split_once(' ').unwrap_or((rest, ""));
                sha.len() == 40
                    && sha.bytes().all(|b| b.is_ascii_hexdigit())
                    && comment.trim().starts_with("# ")
            });
            if !pinned {
                unpinned.push(format!("{}: {action}", file.display()));
            }
        }
    }
    assert!(unpinned.is_empty(), "{unpinned:#?}");
}

/// Runs `scripts/action/lean-toolchain.sh` for a project with this toolchain, and returns whether
/// it passed, what it printed and what it wrote to `GITHUB_OUTPUT`.
fn read_toolchain(toolchain: &str) -> (bool, String, String) {
    let project = tempfile::tempdir().expect("project");
    let root = project.path();
    fs::create_dir_all(root.join("formal")).expect("formal");
    fs::write(root.join("formal/lean-toolchain"), toolchain).expect("pin");
    let outputs = root.join("outputs");
    let output = Command::new("bash")
        .arg(repository().join("scripts/action/lean-toolchain.sh"))
        .current_dir(root)
        .env("GITHUB_OUTPUT", &outputs)
        .env("WORKING_DIRECTORY", "a,b")
        .env("HOME", "/home/runner")
        .env_remove("ELAN_HOME")
        .env_remove("BLUFFPROOF_ELAN_HOME")
        .output()
        .expect("run the script");
    (
        output.status.success(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        fs::read_to_string(outputs).unwrap_or_default(),
    )
}

#[test]
fn the_action_accepts_only_official_lean_releases() {
    for toolchain in [
        "leanprover/lean4:v4.36.0\n",
        "leanprover/lean4:v4.37.0-rc1\r\n",
        "  leanprover/lean4:v4.36.0  \r\n\r\n",
        "leanprover/lean4:4.36.0",
        "v4.36.0",
        "stable",
        "leanprover/lean4:nightly-2026-01-31",
    ] {
        let (passed, printed, outputs) = read_toolchain(toolchain);
        assert!(passed, "{toolchain:?}: {printed}");
        let version = format!("version={}\n", toolchain.trim());
        assert!(outputs.starts_with(&version), "{outputs}");
        assert!(outputs.contains("\nelan-version=v"), "{outputs}");
        assert!(outputs.ends_with("\ndirectory-key=a_b\n"), "{outputs}");
    }
    for toolchain in [
        "",
        "attacker/lean4:v4.36.0",
        "https://example.com/lean.tar.gz",
        "/tmp/lean",
        "../lean",
        "-v",
        "v4.36.0-evil",
        "v4.36",
        "leanprover/lean4:v4.36.0 extra",
        "leanprover/lean4:v4.36.0\nversion=evil",
        "::warning::text",
    ] {
        let (passed, printed, outputs) = read_toolchain(toolchain);
        assert!(!passed, "{toolchain:?} was accepted");
        assert!(printed.starts_with("::error::"), "{printed}");
        assert_eq!(printed.lines().count(), 1, "{printed}");
        assert!(!printed.contains("evil"), "{printed}");
        assert_eq!(outputs, "", "{toolchain:?}");
    }
}

/// Runs the installer of the Action for `version` with a release made of a fake archive. `gh` is a
/// script. Returns whether it passed, its stdout and its stderr.
fn install_release(version: &str, gh: &str) -> (bool, String, String) {
    let dir = tempfile::tempdir().expect("release");
    let release = dir.path().join("release");
    let bin = dir.path().join("bin");
    fs::create_dir_all(&release).expect("release directory");
    fs::create_dir_all(&bin).expect("bin directory");
    executable(&release.join("bluffproof"), "#!/bin/sh\necho installed\n");
    let archive = release.join(format!(
        "bluffproof-v{version}-x86_64-unknown-linux-gnu.tar.gz"
    ));
    let status = Command::new("tar")
        .arg("czf")
        .arg(&archive)
        .arg("-C")
        .arg(&release)
        .arg("bluffproof")
        .status()
        .expect("tar");
    assert!(status.success());
    let name = archive.file_name().expect("name").to_string_lossy();
    let sums = format!("{}  {name}\n", sha256(&archive));
    fs::write(release.join("SHA256SUMS"), sums).expect("checksums");
    // Copies the file the URL names, and prints the status that `-w` asks for.
    executable(
        &bin.join("curl"),
        "#!/bin/sh\nfor url; do :; done\nwhile [ $# -gt 0 ]; do case $1 in -o) out=$2;; -w) printf 200;; esac; shift; done\ncp \"$RELEASE/${url##*/}\" \"$out\"\n",
    );
    executable(&bin.join("getconf"), "#!/bin/sh\necho glibc\n");
    executable(&bin.join("gh"), gh);
    let output = Command::new("bash")
        .arg(repository().join("scripts/action/install.sh"))
        .args(["--version", version])
        .env("PATH", path_with(&bin))
        .env("RELEASE", &release)
        .env("RUNNER_TEMP", dir.path())
        .env("RUNNER_OS", "Linux")
        .env("RUNNER_ARCH", "X64")
        .env_remove("GITHUB_OUTPUT")
        .env_remove("BLUFFPROOF_VERSION")
        .env_remove("BLUFFPROOF_BINARY")
        .output()
        .expect("run the installer");
    (
        output.status.success(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr(&output),
    )
}

#[test]
fn the_installer_checks_the_attestation_when_gh_can() {
    let attests = "#!/bin/sh\ncase \"$*\" in\n  'attestation verify --help'|'auth status '*) exit 0;;\n  'attestation verify bluffproof-v9.9.9-x86_64-unknown-linux-gnu.tar.gz --repo minikin/bluffproof --signer-workflow minikin/bluffproof/.github/workflows/release.yml') echo verified >&2; exit 0;;\nesac\nexit 1\n";
    let (passed, path, log) = install_release("9.9.9", attests);
    assert!(passed && log.contains("verified"), "{log}");
    assert!(path.trim_end().ends_with("/bluffproof"), "{path}");

    let refuses =
        "#!/bin/sh\ncase \"$*\" in *--help|'auth status '*) exit 0;; esac\necho no >&2\nexit 1\n";
    let (passed, path, log) = install_release("9.9.9", refuses);
    assert!(!passed, "an archive without an attestation was installed");
    assert_eq!(path, "");
    assert!(log.contains("No valid attestation"), "{log}");
    // Archives of 0.1.0 have no attestation.
    let (passed, _, log) = install_release("0.1.0", refuses);
    assert!(passed, "{log}");

    let logged_out = "#!/bin/sh\ncase \"$*\" in *--help) exit 0;; esac\nexit 1\n";
    for (gh, note) in [
        ("#!/bin/sh\nexit 1\n", "GitHub CLI 2.49 or later"),
        (logged_out, "not logged in"),
    ] {
        let (passed, _, log) = install_release("9.9.9", gh);
        assert!(passed && log.contains(note), "{log}");
    }
}

/// The lines of one job in a workflow.
fn job(workflow: &str, name: &str) -> String {
    let source =
        fs::read_to_string(repository().join(".github/workflows").join(workflow)).expect(workflow);
    let start = format!("  {name}:");
    let lines: Vec<&str> = source
        .lines()
        .skip_while(|line| *line != start)
        .enumerate()
        .take_while(|(index, line)| {
            *index == 0 || !line.starts_with("  ") || line[2..].starts_with([' ', '#'])
        })
        .map(|(_, line)| line)
        // The comment above the next job is not part of this one.
        .filter(|line| !line.starts_with("  #"))
        .collect();
    assert!(!lines.is_empty(), "{workflow} has no job {name}");
    lines.join("\n")
}

#[test]
fn nothing_runs_in_the_release_build_before_the_archive_is_uploaded() {
    let build = job("release.yml", "build");
    assert!(!build.contains("uses: ./"), "{build}");
    assert!(!build.contains("cache"), "{build}");
    let upload = build.find("actions/upload-artifact").expect("upload");
    let run = build.find("--version").expect("the archived binary runs");
    assert!(upload < run, "{build}");
    let smoke = job("release.yml", "smoke");
    assert!(smoke.contains("uses: ./"), "{smoke}");
    assert!(!smoke.contains("upload-artifact"), "{smoke}");
    assert!(job("release.yml", "attest").contains("needs: [build, smoke]"));
}

#[test]
fn only_the_publish_step_sees_the_registry_token() {
    let release =
        fs::read_to_string(repository().join(".github/workflows/release.yml")).expect("release");
    assert_eq!(release.matches("secrets.CARGO_REGISTRY_TOKEN").count(), 1);
    let publish = job("release.yml", "publish-crate");
    assert!(
        publish.contains("\n    environment: crates-io"),
        "{publish}"
    );
    let (before, step) = publish
        .split_once("      - name: Publish bluffproof to crates.io\n")
        .expect("publish step");
    assert!(!before.contains("secrets."), "{before}");
    assert!(step.contains("secrets.CARGO_REGISTRY_TOKEN"), "{step}");
    // Without it, `cargo publish` would run build scripts with the token.
    assert!(
        step.contains("cargo publish --locked --no-verify"),
        "{step}"
    );
}
