//! Names everything a proof result depends on, so that a cache can keep it.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ffi::OsStr;
use std::fs;
use std::io::Read as _;
#[cfg(unix)]
use std::os::unix::fs::{MetadataExt as _, PermissionsExt as _};
use std::path::{Path, PathBuf};

use crate::agents::LakeOutputs;
use crate::digest::{Algorithm, Digest};
use crate::repository::{
    Layout, NodeKind, Repository, Visit, is_saved_inputs, join, shown, within,
};

const INCLUDE: &[u8] = b"include_str";

/// What the key covers besides the files.
#[derive(Clone, Copy)]
pub(crate) struct ProofVersions<'a> {
    /// Names the Lean that checks the proofs. The pinned toolchain is enough where the installed
    /// one is known to match it. `lean --version` also covers the platform.
    pub(crate) lean: &'a str,
    pub(crate) bluffproof: &'a str,
}

/// The key `verify` and `plan` use for the package on disk. The Lean version in it is the pinned
/// one: a cache entry names the Lean that ran, because only `verify` can start it to ask.
pub(crate) fn package_key(repository: &Repository, package: &[u8]) -> Result<String, String> {
    let toolchain = join(package, b"formal/lean-toolchain");
    let lean = repository.read_file(&toolchain)?.unwrap_or_default();
    let lean = String::from_utf8_lossy(&lean);
    let versions = ProofVersions {
        lean: lean.trim(),
        bluffproof: env!("CARGO_PKG_VERSION"),
    };
    proof_cache_key(repository, package, versions)
}

/// The key of a package's proofs: a hash of the specs, every file in `formal/` and in the Lake
/// packages it requires (Lean sources, lakefiles, manifest and toolchain), the `[openspec]` table
/// with the `OpenSpec` directory, and `versions`. Suites, the saved inputs in
/// `specs/corpus/<slug>.jsonl` and build output are left out, because no Lean stage reads them.
///
/// The key says nothing about the implementation: a cached proof never replaces Oracle Parity.
/// A link or special file is an error, because its content is not known. So is a Lean file that
/// uses `include_str`, which reads a file from anywhere.
pub(crate) fn proof_cache_key(
    repository: &Repository,
    package: &[u8],
    versions: ProofVersions<'_>,
) -> Result<String, String> {
    let layout = Layout::load(package, &|path| repository.read_file(path))?;
    let is_lake_dir = |path: &[u8]| {
        layout
            .lake
            .iter()
            .any(|dir| within(path, &join(dir, b".lake")))
    };
    let mut files = BTreeMap::new();
    let mut refused = None;
    let roots = layout
        .lake
        .iter()
        .chain([&layout.specs])
        .chain(&layout.openspec);
    for root in roots {
        let start = repository.walk(root, &mut |path, node| {
            if is_lake_dir(path) {
                return Visit::Skip;
            }
            if matches!(node.kind, NodeKind::File { .. }) && is_saved_inputs(&layout.specs, path) {
                return Visit::Skip;
            }
            // `buildDir` can name a directory that also holds sources, and Lake reads those.
            if layout.is_build_output(path)
                && matches!(node.kind, NodeKind::File { .. })
                && !path.ends_with(b".lean")
            {
                return Visit::Skip;
            }
            match node.kind {
                NodeKind::File { .. } => {
                    files.insert(path.to_vec(), *node);
                }
                NodeKind::Dir => {}
                NodeKind::Link { .. } | NodeKind::Special => refused = Some(path.to_vec()),
            }
            Visit::Enter
        })?;
        if let crate::repository::Start::Blocked(path) = start {
            refused = Some(path);
        }
    }
    if let Some(path) = refused {
        return Err(format!(
            "{} is not a regular file, so the proofs have no cache key",
            shown(&path)
        ));
    }

    let mut digest = Digest::new(Algorithm::Sha256);
    // Each value carries its length, so no two different lists of values hash alike.
    let mut feed = |value: &[u8]| {
        digest.update(&(value.len() as u64).to_be_bytes());
        digest.update(value);
    };
    feed(b"bluffproof proof key 2");
    feed(versions.bluffproof.as_bytes());
    feed(versions.lean.as_bytes());
    let openspec = serde_json::to_vec(&layout.config.openspec).map_err(|err| err.to_string())?;
    feed(&openspec);
    for (path, node) in &files {
        // From the package, so that moving the package keeps the key.
        let relative = path
            .strip_prefix(package)
            .map_or(&path[..], |rest| rest.strip_prefix(b"/").unwrap_or(rest));
        let content = repository.read(path, node)?;
        if path.ends_with(b".lean")
            && content
                .windows(INCLUDE.len())
                .any(|window| window == INCLUDE)
        {
            return Err(format!(
                "{} uses include_str, and the file it reads may be outside the proof inputs, so the proofs have no cache key",
                shown(path)
            ));
        }
        feed(relative);
        feed(&content);
    }
    Ok(format!("sha256:{}", digest.hex()))
}

const PARITY_MAX_ENTRIES: usize = 200_000;
const PARITY_MAX_BYTES: u64 = 512 << 20;

#[derive(Clone)]
struct ParityEntry {
    label: String,
    disk_path: PathBuf,
    link_target: Option<Vec<u8>>,
}

struct ParityWalker<'a> {
    root: &'a Path,
    excluded: Vec<PathBuf>,
    lake_outputs: Option<&'a LakeOutputs>,
    visited_dirs: BTreeSet<(u64, u64)>,
    pending_roots: VecDeque<(PathBuf, String)>,
    queued_roots: BTreeSet<PathBuf>,
    entries: Vec<ParityEntry>,
    seen_labels: BTreeSet<String>,
    bytes_left: u64,
}

/// Computes a deterministic SHA-256 digest of all workspace files relevant to parity suites:
/// including `docs/`, `README.md`, `CONTRIBUTING.md`, lockfiles, manifests, declared external
/// path dependencies, and symlinked target contents. Fails (disabling caching) if any symlink
/// or external dependency cannot be hashed deterministically.
pub(crate) fn workspace_parity_digest(
    root: &Path,
    excluded: &[PathBuf],
    lake_outputs: Option<&LakeOutputs>,
    extra_roots: &[PathBuf],
) -> Result<String, String> {
    let canonical_root =
        fs::canonicalize(root).map_err(|err| format!("resolving {}: {err}", root.display()))?;
    let excluded = excluded
        .iter()
        .map(|path| resolve_for_exclusion(path))
        .collect::<Result<Vec<_>, _>>()?;
    let mut walker = ParityWalker {
        root: &canonical_root,
        excluded,
        lake_outputs,
        visited_dirs: BTreeSet::new(),
        pending_roots: VecDeque::new(),
        queued_roots: BTreeSet::new(),
        entries: Vec::new(),
        seen_labels: BTreeSet::new(),
        bytes_left: PARITY_MAX_BYTES,
    };
    walker.enqueue_root(canonical_root.clone(), String::new())?;
    for extra in extra_roots {
        let resolved = fs::canonicalize(extra)
            .map_err(|err| format!("resolving {}: {err}", extra.display()))?;
        let label = root_label(&canonical_root, &resolved);
        walker.enqueue_root(resolved, label)?;
    }
    while let Some((dir, prefix)) = walker.pending_roots.pop_front() {
        walker.walk_root(&dir, &prefix)?;
    }
    walker.finish_digest()
}

fn resolve_for_exclusion(path: &Path) -> Result<PathBuf, String> {
    let abs = std::path::absolute(path).map_err(|err| err.to_string())?;
    Ok(abs
        .ancestors()
        .find_map(|ancestor| {
            let target = fs::canonicalize(ancestor).ok()?;
            let suffix = abs.strip_prefix(ancestor).ok()?;
            Some(if suffix.as_os_str().is_empty() {
                target
            } else {
                target.join(suffix)
            })
        })
        .unwrap_or(abs))
}

fn root_label(root: &Path, target: &Path) -> String {
    if let Ok(rel) = target.strip_prefix(root) {
        return rel.to_string_lossy().into_owned();
    }
    format!("@ext/{}", target.to_string_lossy())
}

fn is_parity_ignored(name: &OsStr) -> bool {
    matches!(
        name.to_str(),
        Some(
            ".lake"
                | "target"
                | ".git"
                | ".jj"
                | "__pycache__"
                | ".pytest_cache"
                | ".hypothesis"
                | "node_modules"
                | ".venv"
                | ".elan"
        )
    )
}

fn lake_outputs_walks(outputs: &LakeOutputs, relative: &Path) -> bool {
    [
        &outputs.build_dir,
        &outputs.lean_lib_dir,
        &outputs.ir_dir,
        &outputs.bin_dir,
        &outputs.native_lib_dir,
    ]
    .into_iter()
    .any(|dir| dir.starts_with(relative))
}

fn lake_outputs_accounts(outputs: &LakeOutputs, root: &Path, relative: &Path) -> bool {
    const LEAN_LIB_ARTIFACTS: &[(&str, &[&str])] = &[
        (".olean", &[".hash"]),
        (".olean.server", &[".hash"]),
        (".olean.private", &[".hash"]),
        (".ilean", &[".hash"]),
        (".ir", &[".hash"]),
        (".ir.sig", &[".hash"]),
        (".trace", &[]),
        (".ir.trace", &[]),
    ];
    const IR_ARTIFACTS: &[(&str, &[&str])] = &[
        (".c", &[".hash"]),
        (".bc", &[".hash"]),
        (".ltar", &[".hash"]),
        (".c.o.export", &[".hash", ".trace"]),
        (".c.o.noexport", &[".hash", ".trace"]),
        (".bc.o", &[".hash", ".trace"]),
        (".setup.json", &[]),
        (".irsetup.json", &[]),
    ];
    const LINKED_RECORDS: &[&str] = &[".hash", ".trace", ".rsp"];

    let Some(name) = relative.to_str() else {
        return false;
    };
    let records = LINKED_RECORDS.iter().filter_map(|record| {
        name.strip_suffix(record)
            .map(|artifact| (artifact, Some(*record)))
    });
    std::iter::once((name, None))
        .chain(records)
        .any(|(artifact, record)| {
            let artifact_path = Path::new(artifact);
            outputs.files.iter().any(|file| file == artifact_path)
                || [
                    (&outputs.lean_lib_dir, LEAN_LIB_ARTIFACTS),
                    (&outputs.ir_dir, IR_ARTIFACTS),
                ]
                .into_iter()
                .any(|(dir, kinds)| {
                    artifact_path
                        .strip_prefix(dir)
                        .ok()
                        .and_then(Path::to_str)
                        .is_some_and(|module| {
                            kinds.iter().any(|(kind, records)| {
                                record.is_none_or(|rec| records.contains(&rec))
                                    && module
                                        .strip_suffix(kind)
                                        .is_some_and(|stem| has_lean_source(outputs, root, stem))
                            })
                        })
                })
        })
}

fn has_lean_source(outputs: &LakeOutputs, root: &Path, stem: &str) -> bool {
    let stem = Path::new(stem);
    stem.components().next().is_some()
        && stem
            .components()
            .all(|part| matches!(part, std::path::Component::Normal(_)))
        && outputs.source_roots.iter().any(|dir| {
            let mut source = root.join(dir).join(stem).into_os_string();
            source.push(".lean");
            Path::new(&source).is_file()
        })
}

impl ParityWalker<'_> {
    fn enqueue_root(&mut self, path: PathBuf, label: String) -> Result<(), String> {
        let meta =
            fs::metadata(&path).map_err(|err| format!("reading {}: {err}", path.display()))?;
        if !meta.is_file() && !meta.is_dir() {
            return Err(format!(
                "{} is not a regular file or directory",
                path.display()
            ));
        }
        if self.queued_roots.insert(path.clone()) {
            self.pending_roots.push_back((path, label));
        }
        Ok(())
    }

    fn is_excluded(&self, disk_path: &Path, rel_in_root: Option<&Path>) -> bool {
        if self.excluded.iter().any(|ex| disk_path.starts_with(ex)) {
            return true;
        }
        let Some(rel) = rel_in_root else {
            return false;
        };
        self.lake_outputs
            .is_some_and(|outputs| lake_outputs_accounts(outputs, self.root, rel))
    }

    fn should_skip_dir(&self, name: &OsStr, rel_in_root: Option<&Path>) -> bool {
        if !is_parity_ignored(name) {
            return false;
        }
        let Some(rel) = rel_in_root else {
            return true;
        };
        !self
            .lake_outputs
            .is_some_and(|outputs| lake_outputs_walks(outputs, rel))
    }

    fn push_entry(&mut self, entry: ParityEntry) -> Result<(), String> {
        if self.entries.len() >= PARITY_MAX_ENTRIES {
            return Err("too many parity inputs to fingerprint".into());
        }
        if self.seen_labels.insert(entry.label.clone()) {
            self.entries.push(entry);
        }
        Ok(())
    }

    fn walk_root(&mut self, start: &Path, prefix: &str) -> Result<(), String> {
        let meta = fs::symlink_metadata(start)
            .map_err(|err| format!("reading {}: {err}", start.display()))?;
        if meta.is_symlink() {
            let label = if prefix.is_empty() {
                start.to_string_lossy().into_owned()
            } else {
                prefix.to_owned()
            };
            return self.visit_symlink(start, &label);
        }
        if meta.is_file() {
            let label = if prefix.is_empty() {
                root_label(self.root, start)
            } else {
                prefix.to_owned()
            };
            return self.visit_file(start, &label, None);
        }
        if meta.is_dir() {
            return self.walk_dir(start, prefix);
        }
        Err(format!(
            "{} is not a regular file or directory",
            start.display()
        ))
    }

    fn walk_dir(&mut self, dir: &Path, prefix: &str) -> Result<(), String> {
        #[cfg(unix)]
        {
            let meta =
                fs::metadata(dir).map_err(|err| format!("reading {}: {err}", dir.display()))?;
            if !self.visited_dirs.insert((meta.dev(), meta.ino())) {
                return Ok(());
            }
        }
        let mut children = Vec::new();
        for entry in fs::read_dir(dir).map_err(|err| format!("reading {}: {err}", dir.display()))? {
            let entry = entry.map_err(|err| err.to_string())?;
            children.push(entry.path());
        }
        children.sort();
        for child in children {
            self.visit_child(&child, prefix)?;
        }
        Ok(())
    }

    fn visit_child(&mut self, child: &Path, prefix: &str) -> Result<(), String> {
        let name = child.file_name().unwrap_or_default();
        let label = if prefix.is_empty() {
            name.to_string_lossy().into_owned()
        } else {
            format!("{prefix}/{}", name.to_string_lossy())
        };
        let rel_in_root = child.strip_prefix(self.root).ok();
        if self.is_excluded(child, rel_in_root) {
            return Ok(());
        }
        let meta = fs::symlink_metadata(child)
            .map_err(|err| format!("reading {}: {err}", child.display()))?;
        if meta.is_symlink() {
            if !self.should_skip_dir(name, rel_in_root) {
                return self.visit_symlink(child, &label);
            }
        } else if meta.is_dir() {
            if !self.should_skip_dir(name, rel_in_root) {
                return self.walk_dir(child, &label);
            }
        } else if meta.is_file() {
            return self.visit_file(child, &label, None);
        } else {
            return Err(format!("{} is not a regular file", child.display()));
        }
        Ok(())
    }

    fn visit_symlink(&mut self, link: &Path, label: &str) -> Result<(), String> {
        let raw_target = fs::read_link(link)
            .map_err(|err| format!("reading symlink {}: {err}", link.display()))?;
        let resolved = fs::canonicalize(link)
            .map_err(|err| format!("unresolved symlink {}: {err}", link.display()))?;
        if self.is_excluded(&resolved, resolved.strip_prefix(self.root).ok()) {
            return Ok(());
        }
        let meta = fs::metadata(&resolved)
            .map_err(|err| format!("reading symlink target {}: {err}", resolved.display()))?;
        if meta.is_file() {
            let target_bytes = raw_target.as_os_str().as_encoded_bytes().to_vec();
            return self.visit_file(&resolved, label, Some(target_bytes));
        }
        if meta.is_dir() {
            return self.walk_dir(&resolved, label);
        }
        Err(format!(
            "symlink {} leads to a non-regular target {}",
            link.display(),
            resolved.display()
        ))
    }

    fn visit_file(
        &mut self,
        path: &Path,
        label: &str,
        link_target: Option<Vec<u8>>,
    ) -> Result<(), String> {
        let meta =
            fs::metadata(path).map_err(|err| format!("reading {}: {err}", path.display()))?;
        self.bytes_left = self
            .bytes_left
            .checked_sub(meta.len())
            .ok_or_else(|| "parity inputs exceed size limit".to_owned())?;
        self.inspect_manifest(path)?;
        self.push_entry(ParityEntry {
            label: label.to_owned(),
            disk_path: path.to_path_buf(),
            link_target,
        })
    }

    fn inspect_manifest(&mut self, path: &Path) -> Result<(), String> {
        let Some(name) = path.file_name().and_then(OsStr::to_str) else {
            return Ok(());
        };
        for dep in manifest_path_deps(name, path) {
            let resolved = fs::canonicalize(&dep).map_err(|err| {
                format!(
                    "declared external dependency {} in {}: {err}",
                    dep.display(),
                    path.display()
                )
            })?;
            if !resolved.starts_with(self.root) {
                let label = root_label(self.root, &resolved);
                self.enqueue_root(resolved, label)?;
            }
        }
        Ok(())
    }

    fn finish_digest(mut self) -> Result<String, String> {
        self.entries.sort_by(|a, b| a.label.cmp(&b.label));
        let mut digest = Digest::new(Algorithm::Sha256);
        let mut buffer = vec![0_u8; 64 * 1024];
        feed_chunk(&mut digest, b"bluffproof parity workspace 1");
        for entry in self.entries {
            feed_chunk(&mut digest, entry.label.as_bytes());
            let mut file = fs::File::open(&entry.disk_path)
                .map_err(|err| format!("reading {}: {err}", entry.disk_path.display()))?;
            #[cfg(unix)]
            let exec = {
                let meta = file
                    .metadata()
                    .map_err(|err| format!("stating {}: {err}", entry.disk_path.display()))?;
                u8::from(meta.permissions().mode() & 0o111 != 0)
            };
            #[cfg(not(unix))]
            let exec = 0_u8;
            feed_chunk(&mut digest, &[exec]);
            if let Some(target) = entry.link_target {
                feed_chunk(&mut digest, &[1]);
                feed_chunk(&mut digest, &target);
            } else {
                feed_chunk(&mut digest, &[0]);
            }
            hash_file(&mut digest, &mut file, &mut buffer)
                .map_err(|err| format!("reading {}: {err}", entry.disk_path.display()))?;
        }
        Ok(format!("sha256:{}", digest.hex()))
    }
}

fn feed_chunk(digest: &mut Digest, bytes: &[u8]) {
    digest.update(&(bytes.len() as u64).to_be_bytes());
    digest.update(bytes);
}

fn hash_file(digest: &mut Digest, file: &mut fs::File, buffer: &mut [u8]) -> std::io::Result<()> {
    let mut total = 0_u64;
    loop {
        let count = file.read(buffer)?;
        if count == 0 {
            break;
        }
        total += count as u64;
        digest.update(&buffer[..count]);
    }
    digest.update(&total.to_be_bytes());
    Ok(())
}

fn manifest_path_deps(name: &str, path: &Path) -> Vec<PathBuf> {
    match name {
        "Cargo.toml" => cargo_path_deps(path),
        "package.json" => package_json_path_deps(path),
        "pyproject.toml" => pyproject_path_deps(path),
        "go.mod" => gomod_path_deps(path),
        "lakefile.toml" => lakefile_path_deps(path),
        _ if name.starts_with("requirements")
            && Path::new(name)
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("txt")) =>
        {
            requirements_path_deps(path)
        }
        _ => Vec::new(),
    }
}

fn cargo_path_deps(manifest: &Path) -> Vec<PathBuf> {
    let Ok(text) = fs::read_to_string(manifest) else {
        return Vec::new();
    };
    let Ok(table) = text.parse::<toml::Value>() else {
        return Vec::new();
    };
    let dir = manifest.parent().unwrap_or_else(|| Path::new("."));
    let mut paths = Vec::new();
    collect_toml_path_keys(&table, dir, &mut paths);
    paths
}

fn collect_toml_path_keys(value: &toml::Value, dir: &Path, out: &mut Vec<PathBuf>) {
    let Some(table) = value.as_table() else {
        if let Some(items) = value.as_array() {
            for item in items {
                collect_toml_path_keys(item, dir, out);
            }
        }
        return;
    };
    if let Some(path) = table.get("path").and_then(toml::Value::as_str) {
        out.push(dir.join(path));
    }
    for (key, child) in table {
        if key != "package" && key != "lib" && key != "bin" && key != "test" {
            collect_toml_path_keys(child, dir, out);
        }
    }
}

fn package_json_path_deps(manifest: &Path) -> Vec<PathBuf> {
    let Ok(text) = fs::read_to_string(manifest) else {
        return Vec::new();
    };
    let Ok(json) = serde_json::from_str::<serde_json::Value>(&text) else {
        return Vec::new();
    };
    let dir = manifest.parent().unwrap_or_else(|| Path::new("."));
    let mut paths = Vec::new();
    for section in [
        "dependencies",
        "devDependencies",
        "optionalDependencies",
        "peerDependencies",
        "overrides",
        "resolutions",
    ] {
        let Some(obj) = json.get(section).and_then(serde_json::Value::as_object) else {
            continue;
        };
        for val in obj.values() {
            if let Some(spec) = val.as_str()
                && let Some(local) = strip_js_local_prefix(spec)
            {
                paths.push(dir.join(local));
            }
        }
    }
    paths
}

fn strip_js_local_prefix(spec: &str) -> Option<&str> {
    ["file:", "link:", "portal:"]
        .into_iter()
        .find_map(|prefix| spec.strip_prefix(prefix))
}

fn pyproject_path_deps(manifest: &Path) -> Vec<PathBuf> {
    let Ok(text) = fs::read_to_string(manifest) else {
        return Vec::new();
    };
    let Ok(table) = text.parse::<toml::Value>() else {
        return Vec::new();
    };
    let dir = manifest.parent().unwrap_or_else(|| Path::new("."));
    let mut paths = Vec::new();
    for section in [
        table
            .get("tool")
            .and_then(|t| t.get("uv"))
            .and_then(|u| u.get("sources")),
        table
            .get("tool")
            .and_then(|t| t.get("poetry"))
            .and_then(|p| p.get("dependencies")),
        table
            .get("tool")
            .and_then(|t| t.get("poetry"))
            .and_then(|p| p.get("group")),
    ]
    .into_iter()
    .flatten()
    {
        collect_toml_path_keys(section, dir, &mut paths);
    }
    paths
}

fn requirements_path_deps(req: &Path) -> Vec<PathBuf> {
    let Ok(text) = fs::read_to_string(req) else {
        return Vec::new();
    };
    let dir = req.parent().unwrap_or_else(|| Path::new("."));
    let mut paths = Vec::new();
    for raw in text.lines() {
        let line = raw.split('#').next().unwrap_or_default().trim();
        let candidate = line
            .strip_prefix("-e")
            .or_else(|| line.strip_prefix("--editable"))
            .map_or(line, str::trim);
        if candidate.starts_with("./") || candidate.starts_with("../") || candidate.starts_with('/')
        {
            paths.push(dir.join(candidate));
        } else if let Some(file_path) = candidate.strip_prefix("file://") {
            paths.push(PathBuf::from(file_path));
        }
    }
    paths
}

fn gomod_path_deps(gomod: &Path) -> Vec<PathBuf> {
    let Ok(text) = fs::read_to_string(gomod) else {
        return Vec::new();
    };
    let dir = gomod.parent().unwrap_or_else(|| Path::new("."));
    let mut paths = Vec::new();
    for raw in text.lines() {
        let line = raw.split("//").next().unwrap_or_default();
        let Some((_, rhs)) = line.split_once("=>") else {
            continue;
        };
        let target = rhs.split_whitespace().next().unwrap_or_default();
        if target.starts_with("./") || target.starts_with("../") || target.starts_with('/') {
            paths.push(dir.join(target));
        }
    }
    paths
}

fn lakefile_path_deps(lakefile: &Path) -> Vec<PathBuf> {
    let Ok(text) = fs::read_to_string(lakefile) else {
        return Vec::new();
    };
    let Ok(table) = text.parse::<toml::Table>() else {
        return Vec::new();
    };
    let dir = lakefile.parent().unwrap_or_else(|| Path::new("."));
    let mut paths = Vec::new();
    for req in table
        .get("require")
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
    {
        if let Some(path) = req.get("path").and_then(toml::Value::as_str) {
            paths.push(dir.join(path));
        }
    }
    paths
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::Path;

    use super::*;

    const VERSIONS: ProofVersions<'static> = ProofVersions {
        lean: "4.36.0",
        bluffproof: "0.1.0",
    };

    fn write(root: &Path, path: &str, text: &str) {
        let path = root.join(path);
        fs::create_dir_all(path.parent().expect("parent")).expect("create parent");
        fs::write(path, text).expect("write file");
    }

    fn project() -> (tempfile::TempDir, Repository) {
        let dir = tempfile::tempdir().expect("temp dir");
        for (path, text) in [
            (".git/HEAD", ""),
            (
                "p/formal/lakefile.toml",
                "[[require]]\nname = \"d\"\npath = \"../dep\"\n",
            ),
            ("p/formal/lake-manifest.json", "{}"),
            ("p/formal/lean-toolchain", "leanprover/lean4:v4.36.0\n"),
            ("p/formal/Specs/A.lean", "def a := 1\n"),
            ("p/dep/lakefile.toml", "name = \"d\"\n"),
            ("p/dep/D.lean", "def d := 1\n"),
            ("p/specs/a.feature.md", "# Feature: A\n"),
            ("p/openspec/specs/a/spec.md", "# A\n"),
            ("p/.bluffproof.toml", "[openspec]\ncapabilities = \"all\"\n"),
        ] {
            write(dir.path(), path, text);
        }
        let (repository, _) = Repository::find(dir.path()).expect("repository");
        (dir, repository)
    }

    fn key(repository: &Repository) -> String {
        proof_cache_key(repository, b"p", VERSIONS).expect("key")
    }

    #[test]
    fn every_proof_input_changes_the_key() {
        let (dir, repository) = project();
        let original = key(&repository);
        assert!(original.starts_with("sha256:"));
        for path in [
            "p/formal/lakefile.toml",
            "p/formal/lake-manifest.json",
            "p/formal/lean-toolchain",
            "p/formal/Specs/A.lean",
            "p/dep/lakefile.toml",
            "p/dep/D.lean",
            "p/specs/a.feature.md",
            "p/openspec/specs/a/spec.md",
        ] {
            let before = fs::read_to_string(dir.path().join(path)).expect("read");
            write(dir.path(), path, &format!("{before}\n"));
            assert_ne!(key(&repository), original, "{path}");
            write(dir.path(), path, &before);
            assert_eq!(key(&repository), original, "{path}");
        }
        for path in [
            "p/formal/New.lean",
            "p/specs/b.md",
            "p/dep/data.txt",
            "p/specs/corpus/lakefile.toml",
            "p/specs/corpus/A.lean",
            "p/specs/corpus/Bad Name.jsonl",
            "p/specs/corpus/helper/a.jsonl",
            "p/specs/corpus/x.jsonl/A.lean",
        ] {
            write(dir.path(), path, "");
            assert_ne!(key(&repository), original, "{path}");
            fs::remove_file(dir.path().join(path)).expect("remove");
            assert_eq!(key(&repository), original, "{path}");
        }
        fs::rename(
            dir.path().join("p/formal/Specs/A.lean"),
            dir.path().join("p/formal/Specs/B.lean"),
        )
        .expect("rename");
        assert_ne!(key(&repository), original, "a renamed file");
        fs::rename(
            dir.path().join("p/formal/Specs/B.lean"),
            dir.path().join("p/formal/Specs/A.lean"),
        )
        .expect("rename back");
        write(
            dir.path(),
            "p/.bluffproof.toml",
            "[openspec]\ncapabilities = [\"a\"]\n",
        );
        assert_ne!(key(&repository), original, "[openspec]");
    }

    #[test]
    fn versions_change_the_key_and_other_files_do_not() {
        let (dir, repository) = project();
        let original = key(&repository);
        for versions in [
            ProofVersions {
                lean: "4.37.0",
                ..VERSIONS
            },
            ProofVersions {
                bluffproof: "0.2.0",
                ..VERSIONS
            },
        ] {
            let other = proof_cache_key(&repository, b"p", versions).expect("key");
            assert_ne!(other, original);
        }
        write(dir.path(), "p/src/lib.rs", "");
        write(dir.path(), "p/specs/corpus/a.jsonl", "{}\n");
        write(dir.path(), "p/formal/.lake/build/A.olean", "");
        write(
            dir.path(),
            "p/.bluffproof.toml",
            "require_suites = true\n[openspec]\ncapabilities = \"all\"\n",
        );
        assert_eq!(key(&repository), original);
    }

    #[test]
    fn sources_in_a_custom_build_directory_count() {
        let (dir, repository) = project();
        write(
            dir.path(),
            "p/formal/lakefile.toml",
            "buildDir = \"Specs\"\n",
        );
        let original = key(&repository);
        write(dir.path(), "p/formal/Specs/A.olean", "built");
        assert_eq!(key(&repository), original);
        write(dir.path(), "p/formal/Specs/A.lean", "def a := 2\n");
        assert_ne!(key(&repository), original);
    }

    #[test]
    fn a_lake_package_that_other_checks_leave_out_has_no_key() {
        for (dep, expected) in [
            ("../specs/corpus/helper", "in `specs/`"),
            ("../SPECS/helper", "in `specs/`"),
            ("out/dep", "in a build directory"),
            (".lake/packages/dep", "in a build directory"),
        ] {
            let (dir, repository) = project();
            write(
                dir.path(),
                "p/formal/lakefile.toml",
                &format!("buildDir = \"out\"\n[[require]]\nname = \"d\"\npath = \"{dep}\"\n"),
            );
            let err = proof_cache_key(&repository, b"p", VERSIONS).expect_err(dep);
            assert!(err.contains(expected), "{dep}: {err}");
        }
    }

    #[test]
    fn a_source_that_reads_another_file_has_no_key() {
        let (dir, repository) = project();
        write(
            dir.path(),
            "p/formal/Specs/A.lean",
            "def a := include_str \"../../../elsewhere\"\n",
        );
        let err = proof_cache_key(&repository, b"p", VERSIONS).expect_err("include_str");
        assert!(
            err.contains("p/formal/Specs/A.lean uses include_str"),
            "{err}"
        );
    }

    #[test]
    fn a_link_among_the_inputs_has_no_key() {
        let (dir, repository) = project();
        std::os::unix::fs::symlink("/etc/hosts", dir.path().join("p/formal/Specs/L.lean"))
            .expect("link");
        let err = proof_cache_key(&repository, b"p", VERSIONS).expect_err("a link");
        assert!(err.contains("p/formal/Specs/L.lean"), "{err}");
    }

    #[cfg(unix)]
    #[test]
    fn workspace_parity_digest_covers_docs_external_deps_and_symlinks() {
        let dir = tempfile::tempdir().expect("temp dir");
        let ext = dir.path().join("ext-dep");
        let root = dir.path().join("repo");
        write(&ext, "Cargo.toml", "[package]\nname = \"ext\"\n");
        write(&ext, "src/lib.rs", "pub fn k() -> u64 { 1 }\n");
        write(
            &root,
            "Cargo.toml",
            "[package]\nname = \"app\"\n[dependencies]\next = { path = \"../ext-dep\" }\n",
        );
        write(&root, "Cargo.lock", "version = 4\n");
        write(&root, "README.md", "# App\n");
        write(&root, "CONTRIBUTING.md", "Guide\n");
        write(&root, "docs/guide.md", "Docs\n");
        write(&root, "src/lib.rs", "pub fn f() -> u64 { 1 }\n");
        write(&root, "target/debug/junk", "ignored");
        write(&root, ".lake/build/junk", "ignored");

        let linked_target = dir.path().join("shared.txt");
        fs::write(&linked_target, "v1").expect("write target");
        std::os::unix::fs::symlink(&linked_target, root.join("src/linked.txt")).expect("symlink");

        let base = workspace_parity_digest(&root, &[], None, &[]).expect("digest");
        assert!(base.starts_with("sha256:"));

        // Ignored build dirs do not change the digest.
        write(&root, "target/debug/junk", "changed");
        write(&root, ".lake/build/junk", "changed");
        assert_eq!(
            workspace_parity_digest(&root, &[], None, &[]).expect("digest"),
            base
        );

        // Excluded report output does not change the digest.
        let out_file = root.join("report.json");
        fs::write(&out_file, "{}").expect("write report");
        let with_out =
            workspace_parity_digest(&root, std::slice::from_ref(&out_file), None, &[]).expect("d");
        assert_eq!(with_out, base);

        // Editing docs, README, CONTRIBUTING, lockfile, external dep, or symlink target invalidates.
        for (file_root, rel, new_text) in [
            (&root, "docs/guide.md", "Docs v2\n"),
            (&root, "README.md", "# App v2\n"),
            (&root, "CONTRIBUTING.md", "Guide v2\n"),
            (&root, "Cargo.lock", "version = 4\n# edit\n"),
            (&ext, "src/lib.rs", "pub fn k() -> u64 { 2 }\n"),
        ] {
            let old = fs::read_to_string(file_root.join(rel)).expect("read");
            write(file_root, rel, new_text);
            assert_ne!(
                workspace_parity_digest(&root, &[], None, &[]).expect("digest"),
                base,
                "{rel}"
            );
            write(file_root, rel, &old);
        }

        fs::write(&linked_target, "v2").expect("update symlink target");
        assert_ne!(
            workspace_parity_digest(&root, &[], None, &[]).expect("digest"),
            base
        );
        fs::write(&linked_target, "v1").expect("restore");

        // A dangling symlink bails out of caching.
        std::os::unix::fs::symlink(dir.path().join("missing"), root.join("src/broken"))
            .expect("dangling");
        assert!(workspace_parity_digest(&root, &[], None, &[]).is_err());
    }

    #[test]
    fn package_json_and_requirements_path_deps_extract_local_entries() {
        let dir = tempfile::tempdir().expect("tempdir");
        let pkg = dir.path().join("package.json");
        fs::write(
            &pkg,
            r#"{
              "dependencies": { "a": "file:../a", "remote": "^1.0.0" },
              "devDependencies": { "b": "link:./b" },
              "overrides": { "c": "portal:../c" }
            }"#,
        )
        .expect("write package.json");
        let js_deps = package_json_path_deps(&pkg);
        assert_eq!(js_deps.len(), 3);
        assert_eq!(
            package_json_path_deps(&dir.path().join("missing.json")),
            Vec::<PathBuf>::new()
        );

        let bad_pkg = dir.path().join("bad.json");
        fs::write(&bad_pkg, "{not json").expect("write bad.json");
        assert_eq!(package_json_path_deps(&bad_pkg), Vec::<PathBuf>::new());

        let req = dir.path().join("requirements.txt");
        fs::write(
            &req,
            "# comment\n-e ./local_a\n--editable ../local_b # inline\n/abs/pkg\nfile:///tmp/pkg_c\nrequests==2.32.0\n",
        )
        .expect("write requirements.txt");
        let py_deps = requirements_path_deps(&req);
        assert_eq!(py_deps.len(), 4);
        assert_eq!(
            requirements_path_deps(&dir.path().join("missing.txt")),
            Vec::<PathBuf>::new()
        );
    }

    #[cfg(unix)]
    #[test]
    fn parity_walker_walk_root_covers_files_symlinks_dirs_and_missing() {
        let dir = tempfile::tempdir().expect("tempdir");
        let root = dir.path().join("proj");
        fs::create_dir_all(&root).expect("mkdir");
        let file = root.join("lib.rs");
        fs::write(&file, "fn main() {}\n").expect("write");
        let link = root.join("alias.rs");
        std::os::unix::fs::symlink(&file, &link).expect("symlink");

        let mut walker = ParityWalker {
            root: &root,
            excluded: Vec::new(),
            lake_outputs: None,
            visited_dirs: BTreeSet::new(),
            pending_roots: VecDeque::new(),
            queued_roots: BTreeSet::new(),
            entries: Vec::new(),
            seen_labels: BTreeSet::new(),
            bytes_left: PARITY_MAX_BYTES,
        };
        walker.walk_root(&file, "").expect("file empty prefix");
        walker.walk_root(&file, "ext:0").expect("file named prefix");
        walker.walk_root(&link, "").expect("link empty prefix");
        walker.walk_root(&link, "ext:1").expect("link named prefix");
        walker.walk_root(&root, "").expect("dir");
        assert!(walker.walk_root(&root.join("missing"), "").is_err());
    }
}
