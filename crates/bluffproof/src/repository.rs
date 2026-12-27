//! Reads a commit and the files on disk for `check-approved` and `plan`, so that nothing a
//! coding agent can write next to them changes the answer. Every object is hashed again and must
//! have the name it was asked for by, and disk files are opened one directory at a time without
//! following a link. The index, filters and attributes are never consulted.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::ffi::OsStr;
use std::fs::File;
use std::io::Read as _;
use std::os::fd::OwnedFd;
use std::os::unix::ffi::{OsStrExt as _, OsStringExt as _};
use std::path::{Component, Path, PathBuf};
use std::process::Command;

use rustix::fs::{AtFlags, FileType, Mode, OFlags};
use rustix::io::Errno;

use crate::config::Config;
use crate::digest::{Algorithm, hex, object_id};
use crate::history::does_not_match;
use crate::spec_diff::{git_command, is_oid, path_text, read_objects, sanitize};
use crate::verify::is_valid_slug;

/// Deeper directories are refused, so a hostile tree cannot exhaust the stack.
const MAX_DEPTH: usize = 200;

/// The content one request to Git may return. A few bytes in a repository can name gigabytes.
pub(crate) const MAX_CONTENT_BYTES: usize = 256 << 20;

/// What the directories of one commit may hold together. A tree can name the same tree many
/// times, so a commit of 2 KB can hold more paths than any disk.
#[derive(Clone, Copy, Debug)]
struct Limits {
    /// Files and directories.
    entries: usize,
    /// The length of all their paths.
    path_bytes: usize,
}

const LIMITS: Limits = Limits {
    entries: 1_000_000,
    path_bytes: 128 << 20,
};

/// A path from the top of the repository, as bytes, because Git does not require UTF-8.
pub(crate) type RepoPath = Vec<u8>;

pub(crate) fn shown(path: &[u8]) -> String {
    sanitize(&path_text(path))
}

/// `dir` and `name` joined, where the top of the repository is the empty path.
pub(crate) fn join(dir: &[u8], name: &[u8]) -> RepoPath {
    if dir.is_empty() {
        name.to_vec()
    } else {
        [dir, b"/", name].concat()
    }
}

/// Whether `path` is `dir` or below it.
pub(crate) fn within(path: &[u8], dir: &[u8]) -> bool {
    dir.is_empty()
        || path
            .strip_prefix(dir)
            .is_some_and(|rest| rest.is_empty() || rest[0] == b'/')
}

/// `within`, for file systems on which letter case makes no difference.
pub(crate) fn within_any_case(path: &[u8], dir: &[u8]) -> bool {
    within(&path.to_ascii_lowercase(), &dir.to_ascii_lowercase())
}

pub(crate) fn parent(path: &[u8]) -> &[u8] {
    let slash = path.iter().rposition(|&byte| byte == b'/');
    &path[..slash.unwrap_or(0)]
}

pub(crate) fn file_name(path: &[u8]) -> &[u8] {
    path.rsplit(|&byte| byte == b'/').next().unwrap_or(path)
}

/// Resolves `path` from `dir` without looking at the disk. `None` when it leaves the repository.
pub(crate) fn resolve(dir: &[u8], path: &Path) -> Option<RepoPath> {
    let mut parts: Vec<&[u8]> = dir
        .split(|&byte| byte == b'/')
        .filter(|part| !part.is_empty())
        .collect();
    for part in path.components() {
        match part {
            Component::CurDir => {}
            Component::Normal(name) => parts.push(name.as_bytes()),
            Component::ParentDir => {
                parts.pop()?;
            }
            Component::RootDir | Component::Prefix(_) => return None,
        }
    }
    Some(parts.join(&b'/'))
}

// ---------------------------------------------------------------------------------------------
// Commits

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TreeKind {
    File { executable: bool },
    Link,
    Submodule,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct TreeEntry {
    pub(crate) kind: TreeKind,
    pub(crate) oid: String,
}

/// Every file of a commit by its path.
pub(crate) type TreeFiles = BTreeMap<RepoPath, TreeEntry>;

pub(crate) struct Repository {
    pub(crate) top: PathBuf,
}

impl Repository {
    /// The repository that holds `dir`, and the path of `dir` in it. This looks for `.git` itself,
    /// because `core.worktree` in the repository's own configuration could send Git elsewhere.
    pub(crate) fn find(dir: &Path) -> Result<(Self, RepoPath), String> {
        let dir = dir
            .canonicalize()
            .map_err(|err| format!("cannot resolve {}: {err}", dir.display()))?;
        for top in dir.ancestors() {
            if top.join(".git").symlink_metadata().is_ok() {
                let prefix = dir.strip_prefix(top).map_err(|err| err.to_string())?;
                let prefix = prefix.as_os_str().as_bytes().to_vec();
                let top = top.to_path_buf();
                return Ok((Self { top }, prefix));
            }
        }
        Err(format!(
            "{} is not inside a Git repository",
            sanitize(&dir.display().to_string())
        ))
    }

    /// `git` on this repository without any `GIT_*` variable of the caller.
    pub(crate) fn git(&self) -> Command {
        const KEPT: [&str; 5] = [
            "GIT_OPTIONAL_LOCKS",
            "GIT_TERMINAL_PROMPT",
            "GIT_NO_LAZY_FETCH",
            "GIT_ALLOW_PROTOCOL",
            "GIT_GRAFT_FILE",
        ];
        let mut git = git_command(&self.top);
        for (name, _) in env::vars_os() {
            if name.as_bytes().starts_with(b"GIT_") && !KEPT.iter().any(|kept| name == *kept) {
                git.env_remove(name);
            }
        }
        git.arg("--git-dir").arg(self.top.join(".git"));
        git.arg("--work-tree").arg(&self.top);
        git
    }

    /// The content of each object, which must be of type `kind` and hash to its name.
    pub(crate) fn objects(&self, kind: &str, oids: &[&str]) -> Result<Vec<Vec<u8>>, String> {
        if oids.is_empty() {
            return Ok(Vec::new());
        }
        let objects = read_objects(self.git(), oids)?;
        oids.iter()
            .zip(objects)
            .map(|(oid, (found, content))| {
                if found != kind {
                    return Err(format!("object {oid} is a {found}, not a {kind}"));
                }
                let algorithm = algorithm(oid)?;
                if object_id(algorithm, kind, &content) != *oid {
                    return Err(does_not_match(kind, oid));
                }
                Ok(content)
            })
            .collect()
    }

    /// Every file of `commit`, whose name must be a full hash.
    pub(crate) fn tree_files(&self, commit: &str) -> Result<TreeFiles, String> {
        self.tree_files_within(commit, LIMITS)
    }

    fn tree_files_within(&self, commit: &str, limits: Limits) -> Result<TreeFiles, String> {
        let content = self.objects("commit", &[commit])?.remove(0);
        let mut expansion = Expansion {
            commit,
            algorithm: algorithm(commit)?,
            left: limits,
            files: TreeFiles::new(),
        };
        let mut level = vec![(RepoPath::new(), root_tree(commit, &content)?)];
        for _ in 0..MAX_DEPTH {
            if level.is_empty() {
                return Ok(expansion.files);
            }
            level = self.expand(&level, &mut expansion)?;
        }
        Err(format!("commit {commit} has directories that are too deep"))
    }

    /// Adds what is in the directories of `level`, and returns the directories in them.
    fn expand(
        &self,
        level: &[(RepoPath, String)],
        expansion: &mut Expansion<'_>,
    ) -> Result<Vec<(RepoPath, String)>, String> {
        // One tree can stand at many paths, so each is read once.
        let oids: BTreeSet<&str> = level.iter().map(|(_, oid)| oid.as_str()).collect();
        let oids: Vec<&str> = oids.into_iter().collect();
        let contents = self.objects("tree", &oids)?;
        let trees: BTreeMap<&str, Vec<u8>> = oids.into_iter().zip(contents).collect();
        let mut below = Vec::new();
        for (dir, oid) in level {
            let entries = parse_tree(expansion.algorithm, &trees[oid.as_str()])
                .ok_or_else(|| format!("tree {oid} is not well formed"))?;
            for entry in entries {
                below.extend(expansion.add(dir, entry)?);
            }
        }
        Ok(below)
    }

    pub(crate) fn blob(&self, oid: &str) -> Result<Vec<u8>, String> {
        Ok(self.objects("blob", &[oid])?.remove(0))
    }
}

/// The name of the tree in the content of `commit`.
fn root_tree(commit: &str, content: &[u8]) -> Result<String, String> {
    content
        .strip_prefix(b"tree ")
        .and_then(|rest| rest.split(|&byte| byte == b'\n').next())
        .and_then(|oid| std::str::from_utf8(oid).ok())
        .filter(|oid| is_oid(oid) && oid.len() == commit.len())
        .map(str::to_owned)
        .ok_or_else(|| format!("commit {commit} does not name a tree"))
}

/// The files of a commit while its directories are read.
struct Expansion<'a> {
    commit: &'a str,
    algorithm: Algorithm,
    /// How much more the commit may hold.
    left: Limits,
    files: TreeFiles,
}

impl Expansion<'_> {
    /// Adds an entry of the directory `dir`, or returns its path and tree when it is one itself.
    fn add(
        &mut self,
        dir: &[u8],
        (mode, name, oid): RawEntry<'_>,
    ) -> Result<Option<(RepoPath, String)>, String> {
        let length = dir.len() + 1 + name.len();
        let (Some(entries), Some(path_bytes)) = (
            self.left.entries.checked_sub(1),
            self.left.path_bytes.checked_sub(length),
        ) else {
            return Err(format!(
                "commit {} has too many files to read: at most {} files and directories, with paths of {} MiB together. A small commit can reach this only when it repeats directories, which no ordinary project does",
                self.commit,
                LIMITS.entries,
                LIMITS.path_bytes >> 20
            ));
        };
        self.left = Limits {
            entries,
            path_bytes,
        };
        let path = join(dir, name);
        if mode == b"40000" {
            return Ok(Some((path, oid)));
        }
        let kind = file_kind(mode)
            .ok_or_else(|| format!("{} has an unknown mode in Git", shown(&path)))?;
        if self.files.contains_key(&path) {
            return Err(format!("the commit holds {} twice", shown(&path)));
        }
        self.files.insert(path, TreeEntry { kind, oid });
        Ok(None)
    }
}

fn file_kind(mode: &[u8]) -> Option<TreeKind> {
    match mode {
        b"100755" => Some(TreeKind::File { executable: true }),
        b"100644" | b"100664" => Some(TreeKind::File { executable: false }),
        b"120000" => Some(TreeKind::Link),
        b"160000" => Some(TreeKind::Submodule),
        _ => None,
    }
}

pub(crate) fn algorithm(oid: &str) -> Result<Algorithm, String> {
    Algorithm::of_hex_len(oid.len())
        .filter(|_| is_oid(oid))
        .ok_or_else(|| format!("{:?} is not a full object name", sanitize(oid)))
}

/// The mode, name and object name of one entry of a tree.
type RawEntry<'a> = (&'a [u8], &'a [u8], String);

fn parse_tree(algorithm: Algorithm, mut rest: &[u8]) -> Option<Vec<RawEntry<'_>>> {
    let mut entries = Vec::new();
    while !rest.is_empty() {
        let space = rest.iter().position(|&byte| byte == b' ')?;
        let nul = rest.iter().position(|&byte| byte == 0)?;
        let name = rest.get(space + 1..nul)?;
        let oid = rest.get(nul + 1..nul + 1 + algorithm.byte_len())?;
        if name.contains(&b'/')
            || matches!(name, b"" | b"." | b"..")
            || name.eq_ignore_ascii_case(b".git")
        {
            return None;
        }
        let child = hex(oid.iter().copied());
        entries.push((&rest[..space], name, child));
        rest = &rest[nul + 1 + algorithm.byte_len()..];
    }
    Some(entries)
}

// ---------------------------------------------------------------------------------------------
// Files on disk

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NodeKind {
    File {
        executable: bool,
    },
    Dir,
    Link {
        to_dir: bool,
    },
    /// A socket, pipe or device.
    Special,
}

/// What one directory entry is, with the values that change when it is written or replaced.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Node {
    pub(crate) kind: NodeKind,
    pub(crate) size: i128,
    stamp: [i128; 7],
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Visit {
    Enter,
    Skip,
}

/// Where a walk could begin.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Start {
    Found,
    Missing,
    /// This path is a link or a file where a directory should be.
    Blocked(RepoPath),
}

enum Opened {
    Dir(OwnedFd),
    Missing,
    Blocked(RepoPath),
}

/// `None` when the entry no longer exists.
fn node(dir: &OwnedFd, name: &OsStr) -> Result<Option<Node>, Errno> {
    let stat = match rustix::fs::statat(dir, name, AtFlags::SYMLINK_NOFOLLOW) {
        Ok(stat) => stat,
        Err(Errno::NOENT) => return Ok(None),
        Err(err) => return Err(err),
    };
    let kind = match FileType::from_raw_mode(stat.st_mode) {
        FileType::RegularFile => {
            let mode = Mode::from_raw_mode(stat.st_mode);
            let any = Mode::XUSR | Mode::XGRP | Mode::XOTH;
            NodeKind::File {
                executable: mode.intersects(any),
            }
        }
        FileType::Directory => NodeKind::Dir,
        FileType::Symlink => NodeKind::Link {
            to_dir: rustix::fs::statat(dir, name, AtFlags::empty())
                .is_ok_and(|stat| FileType::from_raw_mode(stat.st_mode) == FileType::Directory),
        },
        _ => NodeKind::Special,
    };
    // Reading a directory's entries is not a change to it, and its own times and size say
    // nothing that its entries do not.
    let volatile = kind != NodeKind::Dir;
    let when = |value: i128| if volatile { value } else { 0 };
    Ok(Some(Node {
        kind,
        size: when(i128::from(stat.st_size)),
        stamp: [
            i128::from(stat.st_dev),
            i128::from(stat.st_ino),
            i128::from(stat.st_mode),
            when(i128::from(stat.st_mtime)),
            when(i128::from(stat.st_mtime_nsec)),
            when(i128::from(stat.st_ctime)),
            when(i128::from(stat.st_ctime_nsec)),
        ],
    }))
}

impl Repository {
    fn open_dir(&self, dir: &[u8]) -> Result<Opened, String> {
        let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        let mut fd = rustix::fs::open(&self.top, flags, Mode::empty())
            .map_err(|err| format!("cannot open {}: {err}", self.top.display()))?;
        let mut path = RepoPath::new();
        for part in dir
            .split(|&byte| byte == b'/')
            .filter(|part| !part.is_empty())
        {
            path = join(&path, part);
            fd = match rustix::fs::openat(&fd, OsStr::from_bytes(part), flags, Mode::empty()) {
                Ok(fd) => fd,
                Err(Errno::NOENT) => return Ok(Opened::Missing),
                Err(Errno::LOOP | Errno::NOTDIR | Errno::MLINK) => {
                    return Ok(Opened::Blocked(path));
                }
                Err(err) => return Err(format!("cannot open {}: {err}", shown(&path))),
            };
        }
        Ok(Opened::Dir(fd))
    }

    /// Calls `visit` for `start` and for everything below it, never through a link. The top of
    /// the repository itself is not visited. Anything that cannot be read is an error.
    pub(crate) fn walk(
        &self,
        start: &[u8],
        visit: &mut dyn FnMut(&[u8], &Node) -> Visit,
    ) -> Result<Start, String> {
        let dir = match self.open_dir(parent(start))? {
            Opened::Dir(fd) => fd,
            Opened::Missing => return Ok(Start::Missing),
            Opened::Blocked(path) => return Ok(Start::Blocked(path)),
        };
        if start.is_empty() {
            walk_entries(&dir, start, 0, visit)?;
            return Ok(Start::Found);
        }
        let name = OsStr::from_bytes(file_name(start));
        if walk_entry(&dir, name, start, 0, visit)? {
            Ok(Start::Found)
        } else {
            Ok(Start::Missing)
        }
    }

    /// The entry at `path`, or `None` when there is none or a link stands in the way.
    pub(crate) fn node(&self, path: &[u8]) -> Result<Option<Node>, String> {
        match self.open_dir(parent(path))? {
            Opened::Dir(fd) => node(&fd, OsStr::from_bytes(file_name(path)))
                .map_err(|err| format!("cannot read {}: {err}", shown(path))),
            Opened::Missing | Opened::Blocked(_) => Ok(None),
        }
    }

    /// The bytes of the regular file `expected` describes. A file that is replaced or written
    /// while it is read is an error.
    pub(crate) fn read(&self, path: &[u8], expected: &Node) -> Result<Vec<u8>, String> {
        let failed = |err: &dyn std::fmt::Display| format!("cannot read {}: {err}", shown(path));
        let name = OsStr::from_bytes(file_name(path));
        let Opened::Dir(dir) = self.open_dir(parent(path))? else {
            return Err(changed(path));
        };
        let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC;
        let mut file = File::from(
            rustix::fs::openat(&dir, name, flags, Mode::empty()).map_err(|err| failed(&err))?,
        );
        let mut content = Vec::with_capacity(usize::try_from(expected.size).unwrap_or(0));
        // A file that grows is cut off here and fails the comparison below.
        let limit = u64::try_from(expected.size).unwrap_or(0) + 1;
        (&mut file)
            .take(limit)
            .read_to_end(&mut content)
            .map_err(|err| failed(&err))?;
        let opened = rustix::fs::fstat(&file).map_err(|err| failed(&err))?;
        let now = node(&dir, name).map_err(|err| failed(&err))?;
        let same_file = i128::from(opened.st_ino) == expected.stamp[1]
            && i128::from(opened.st_dev) == expected.stamp[0];
        let same_size = i128::try_from(content.len()) == Ok(expected.size);
        if now.as_ref() == Some(expected) && same_file && same_size {
            Ok(content)
        } else {
            Err(changed(path))
        }
    }

    /// The regular file at `path`, or `None` when there is no regular file.
    pub(crate) fn read_file(&self, path: &[u8]) -> Result<Option<Vec<u8>>, String> {
        match self.node(path)? {
            Some(node) if matches!(node.kind, NodeKind::File { .. }) => {
                self.read(path, &node).map(Some)
            }
            _ => Ok(None),
        }
    }

    pub(crate) fn read_link(&self, path: &[u8]) -> Result<Vec<u8>, String> {
        let Opened::Dir(dir) = self.open_dir(parent(path))? else {
            return Err(changed(path));
        };
        rustix::fs::readlinkat(&dir, OsStr::from_bytes(file_name(path)), Vec::new())
            .map(std::ffi::CString::into_bytes)
            .map_err(|err| format!("cannot read the link {}: {err}", shown(path)))
    }
}

fn changed(path: &[u8]) -> String {
    format!(
        "{} changed while it was read. Stop everything that writes to the project and run the command again",
        shown(path)
    )
}

fn walk_entry(
    dir: &OwnedFd,
    name: &OsStr,
    path: &[u8],
    depth: usize,
    visit: &mut dyn FnMut(&[u8], &Node) -> Visit,
) -> Result<bool, String> {
    let failed = |err: Errno| format!("cannot read {}: {err}", shown(path));
    let Some(found) = node(dir, name).map_err(failed)? else {
        return Ok(false);
    };
    if visit(path, &found) == Visit::Enter && found.kind == NodeKind::Dir {
        if depth >= MAX_DEPTH {
            return Err(format!("{} is nested too deeply", shown(path)));
        }
        let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        let fd = rustix::fs::openat(dir, name, flags, Mode::empty()).map_err(failed)?;
        walk_entries(&fd, path, depth + 1, visit)?;
    }
    Ok(true)
}

fn walk_entries(
    dir: &OwnedFd,
    path: &[u8],
    depth: usize,
    visit: &mut dyn FnMut(&[u8], &Node) -> Visit,
) -> Result<(), String> {
    let failed = |err: Errno| format!("cannot read {}: {err}", shown(path));
    let mut names = Vec::new();
    for entry in rustix::fs::Dir::read_from(dir).map_err(failed)? {
        let name = entry.map_err(failed)?.file_name().to_bytes().to_vec();
        if !matches!(&name[..], b"." | b"..") {
            names.push(name);
        }
    }
    names.sort_unstable();
    for name in names {
        let child = join(path, &name);
        // An entry that vanished since the listing is noticed by the second walk.
        walk_entry(
            dir,
            &std::ffi::OsString::from_vec(name),
            &child,
            depth,
            visit,
        )?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Packages

/// The package a path makes, when it is a file only a Bluffproof package has.
pub(crate) fn package_of_marker(path: &[u8]) -> Option<&[u8]> {
    let inside = |rest: &[u8]| {
        let package = path.strip_suffix(rest)?;
        if package.is_empty() {
            Some(package)
        } else {
            package.strip_suffix(b"/")
        }
    };
    [
        &b".bluffproof.toml"[..],
        b"formal/lakefile.toml",
        b"formal/lakefile.lean",
    ]
    .into_iter()
    .find_map(inside)
}

pub(crate) fn packages<'a>(paths: impl Iterator<Item = &'a RepoPath>) -> BTreeSet<RepoPath> {
    paths
        .filter_map(|path| package_of_marker(path))
        .map(<[u8]>::to_vec)
        .collect()
}

/// The innermost of `packages` that holds `path`.
pub(crate) fn owner<'a>(packages: &'a BTreeSet<RepoPath>, path: &[u8]) -> Option<&'a RepoPath> {
    packages
        .iter()
        .filter(|package| within(path, package))
        .max_by_key(|package| package.len())
}

/// Returns the content of the file at a path, or `None` when there is no regular file.
pub(crate) type ReadFile<'a> = dyn Fn(&[u8]) -> Result<Option<Vec<u8>>, String> + 'a;

/// Where one version of a package keeps what its proofs are built from.
#[derive(Debug, Default)]
pub(crate) struct Layout {
    pub(crate) config: Config,
    /// `formal/` and the packages Lake builds with it.
    pub(crate) lake: Vec<RepoPath>,
    /// Directories Lake writes to.
    pub(crate) builds: Vec<RepoPath>,
    pub(crate) specs: RepoPath,
    /// The `OpenSpec` directory, when the configuration has an `[openspec]` table.
    pub(crate) openspec: Option<RepoPath>,
}

fn read_text(path: &[u8], read: &ReadFile<'_>) -> Result<Option<String>, String> {
    read(path)?
        .map(|bytes| String::from_utf8(bytes).map_err(|_| format!("{} is not UTF-8", shown(path))))
        .transpose()
}

/// Whether `path` can be a file of saved parity inputs, `specs/corpus/<slug>.jsonl`. No Lean stage
/// reads those. Anything else in that directory is a proof input like the rest of `specs/`.
pub(crate) fn is_saved_inputs(specs: &[u8], path: &[u8]) -> bool {
    parent(path) == join(specs, b"corpus")
        && file_name(path)
            .strip_suffix(b".jsonl")
            .and_then(|slug| std::str::from_utf8(slug).ok())
            .is_some_and(is_valid_slug)
}

impl Layout {
    /// The layout without the Lake configuration: `formal/` alone, and an error only when the
    /// configuration file is invalid.
    pub(crate) fn basic(package: &[u8], read: &ReadFile<'_>) -> Result<Self, String> {
        let path = join(package, b".bluffproof.toml");
        let config = match read_text(&path, read)? {
            Some(source) => Config::parse(&source)
                .map_err(|err| format!("invalid config {}: {err}", shown(&path)))?,
            None => Config::default(),
        };
        let openspec = config
            .openspec
            .as_ref()
            .map(|openspec| join(package, openspec.root().as_os_str().as_bytes()));
        let formal = join(package, b"formal");
        Ok(Self {
            config,
            builds: vec![join(&formal, b".lake")],
            lake: vec![formal],
            specs: join(package, b"specs"),
            openspec,
        })
    }

    /// Reads the layout of `package` with `read`, which returns the content of a file or `None`.
    pub(crate) fn load(package: &[u8], read: &ReadFile<'_>) -> Result<Self, String> {
        match Self::explore(package, read)? {
            (layout, None) => Ok(layout),
            (_, Some(problem)) => Err(problem),
        }
    }

    /// `load`, except that a Lake configuration `verify` refuses only ends the search for more
    /// packages. Returns what was found until then, and the first problem.
    pub(crate) fn explore(
        package: &[u8],
        read: &ReadFile<'_>,
    ) -> Result<(Self, Option<String>), String> {
        let mut layout = Self::basic(package, read)?;
        layout.builds.clear();
        let mut problem = None;
        let mut next = 0;
        while let Some(dir) = layout.lake.get(next).cloned() {
            next += 1;
            layout.builds.push(join(&dir, b".lake"));
            if let Err(err) = layout.add_lake_package(package, &dir, read) {
                problem.get_or_insert(err);
            }
        }
        // Lake writes there, so what is there is not compared as a source.
        let hidden = layout
            .lake
            .iter()
            .find(|dir| layout.builds.iter().any(|build| within(dir, build)));
        if let Some(dir) = hidden {
            problem.get_or_insert(format!(
                "the Lake package {} is in a build directory",
                shown(dir)
            ));
        }
        Ok((layout, problem))
    }

    /// Adds what the `lakefile.toml` in `dir` names.
    fn add_lake_package(
        &mut self,
        package: &[u8],
        dir: &[u8],
        read: &ReadFile<'_>,
    ) -> Result<(), String> {
        let path = join(dir, b"lakefile.toml");
        let Some(source) = read_text(&path, read)? else {
            return Ok(());
        };
        let invalid = |problem: &str| format!("{}: {problem}", shown(&path));
        let lakefile: toml::Table = source
            .parse()
            .map_err(|err: toml::de::Error| invalid(err.message()))?;
        let mut problem = self.add_lake_outputs(dir, &lakefile).err();
        let requires = lakefile.get("require").and_then(toml::Value::as_array);
        for require in requires.into_iter().flatten() {
            let target = require
                .get("path")
                .and_then(toml::Value::as_str)
                .and_then(|path| resolve(dir, Path::new(path)))
                .filter(|target| target != package && within(target, package));
            let Some(target) = target else {
                problem = Some("a dependency is not a `path` to a directory in the package");
                continue;
            };
            if within_any_case(&target, &self.specs) {
                problem = Some("a dependency is in `specs/`, which holds no Lake packages");
            }
            if !self.lake.contains(&target) {
                self.lake.push(target);
            }
        }
        problem.map_or(Ok(()), |problem| Err(invalid(problem)))
    }

    fn add_build_dir(&mut self, dir: RepoPath) {
        if !self.is_build_output(&dir) {
            self.builds.retain(|existing| !within(existing, &dir));
            self.builds.push(dir);
        }
    }

    fn add_lake_outputs(&mut self, dir: &[u8], lakefile: &toml::Table) -> Result<(), &'static str> {
        const OUTPUTS: [(&str, &str, &str); 4] = [
            (
                "leanLibDir",
                "lib/lean",
                "`leanLibDir` must be a subdirectory of the package",
            ),
            (
                "nativeLibDir",
                "lib",
                "`nativeLibDir` must be a subdirectory of the package",
            ),
            (
                "binDir",
                "bin",
                "`binDir` must be a subdirectory of the package",
            ),
            (
                "irDir",
                "ir",
                "`irDir` must be a subdirectory of the package",
            ),
        ];
        let build = match lakefile.get("buildDir") {
            None => join(dir, b".lake/build"),
            Some(setting) => setting
                .as_str()
                .and_then(|raw| relative_dir(dir, raw))
                .ok_or("`buildDir` must stay within the Lake package")?,
        };
        let mut outputs = Vec::with_capacity(OUTPUTS.len());
        for (key, default, err) in OUTPUTS {
            let raw = match lakefile.get(key) {
                None => default,
                Some(setting) => setting.as_str().ok_or(err)?,
            };
            let out = relative_dir(&build, raw)
                .filter(|out| out != dir)
                .ok_or(err)?;
            outputs.push(out);
        }
        if build == dir {
            for out in outputs {
                self.add_build_dir(out);
            }
        } else {
            self.add_build_dir(build);
        }
        Ok(())
    }

    pub(crate) fn is_build_output(&self, path: &[u8]) -> bool {
        self.builds.iter().any(|dir| within(path, dir))
    }
}

fn relative_dir(base: &[u8], raw: &str) -> Option<RepoPath> {
    let mut parts: Vec<&[u8]> = base
        .split(|&byte| byte == b'/')
        .filter(|part| !part.is_empty())
        .collect();
    for part in Path::new(raw).components() {
        match part {
            Component::CurDir => {}
            Component::Normal(name) => parts.push(name.as_bytes()),
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => return None,
        }
    }
    Some(parts.join(&b'/'))
}

#[cfg(test)]
mod tests {
    use std::io::Write as _;
    use std::process::Stdio;

    use super::*;

    /// Runs `git args` in `dir` with `input` and returns the object name it prints.
    fn git(dir: &Path, args: &[&str], input: &[u8]) -> String {
        let mut child = Command::new("git")
            .current_dir(dir)
            .args(["-c", "user.name=Test", "-c", "user.email=test@example.com"])
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("run git");
        let mut stdin = child.stdin.take().expect("stdin");
        stdin.write_all(input).expect("write to git");
        drop(stdin);
        let output = child.wait_with_output().expect("wait for git");
        assert!(output.status.success(), "git {args:?}: {output:?}");
        String::from_utf8(output.stdout)
            .expect("UTF-8")
            .trim()
            .to_owned()
    }

    #[test]
    fn a_commit_that_repeats_its_directories_is_refused() {
        let dir = tempfile::tempdir().expect("temp dir");
        git(dir.path(), &["init", "-q"], b"");
        let blob = git(dir.path(), &["hash-object", "-w", "--stdin"], b"x");
        let mut entry = format!("100644 blob {blob}");
        // Ten names for one tree on each of three levels: 10 + 100 directories and 1,000 files.
        for _ in 0..3 {
            let lines: Vec<String> = (0..10).map(|n| format!("{entry}\t{n}\n")).collect();
            let tree = lines.concat();
            let tree = git(dir.path(), &["mktree"], tree.as_bytes());
            entry = format!("040000 tree {tree}");
        }
        let tree = entry.rsplit(' ').next().expect("tree");
        let commit = git(dir.path(), &["commit-tree", tree, "-m", "x"], b"");
        let (repository, _) = Repository::find(dir.path()).expect("repository");
        let read = |entries, path_bytes| {
            let limits = Limits {
                entries,
                path_bytes,
            };
            repository.tree_files_within(&commit, limits)
        };
        // The paths have 10 * 2 + 100 * 3 + 1,000 * 5 bytes.
        assert_eq!(read(1_110, 10_000).expect("within").len(), 1_000);
        for (entries, path_bytes) in [(1_109, 10_000), (50, 10_000), (1_110, 5_000)] {
            let err = read(entries, path_bytes).expect_err("over the limit");
            assert!(err.contains("too many files to read"), "{err}");
        }
    }

    #[test]
    fn file_modes_are_known_or_refused() {
        assert_eq!(
            file_kind(b"100755"),
            Some(TreeKind::File { executable: true })
        );
        assert_eq!(
            file_kind(b"100664"),
            Some(TreeKind::File { executable: false })
        );
        assert_eq!(file_kind(b"120000"), Some(TreeKind::Link));
        assert_eq!(file_kind(b"160000"), Some(TreeKind::Submodule));
        assert_eq!(file_kind(b"100000"), None);
    }

    #[test]
    fn a_commit_without_a_tree_is_refused() {
        let commit = "a".repeat(40);
        let tree = "b".repeat(40);
        let content = format!("tree {tree}\nauthor x");
        assert_eq!(root_tree(&commit, content.as_bytes()), Ok(tree));
        for bad in ["", "tree b\n", "parent x\n"] {
            assert!(root_tree(&commit, bad.as_bytes()).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn build_dir_at_the_package_root_marks_only_lake_output_directories() {
        let load = |lakefile: &str| {
            Layout::load(b"pkg", &|path| match path {
                b"pkg/formal/lakefile.toml" => Ok(Some(lakefile.as_bytes().to_vec())),
                _ => Ok(None),
            })
        };

        let root_build = load("name = \"formal\"\nbuildDir = \".\"\n").expect("buildDir = .");
        for source in [
            &b"pkg/formal"[..],
            b"pkg/formal/lakefile.toml",
            b"pkg/formal/lean-toolchain",
            b"pkg/formal/Main.lean",
            b"pkg/formal/Specs/A.lean",
        ] {
            assert!(
                !root_build.is_build_output(source),
                "{} must remain a source",
                shown(source)
            );
        }
        for output in [
            &b"pkg/formal/.lake/build"[..],
            b"pkg/formal/lib/lean/Specs/A.olean",
            b"pkg/formal/lib/libformal_Specs.a",
            b"pkg/formal/bin/bluffproof-oracle",
            b"pkg/formal/ir/Specs/A.c",
        ] {
            assert!(
                root_build.is_build_output(output),
                "{} must be marked as build output",
                shown(output)
            );
        }

        let custom = load(
            "buildDir = \"./\"\nleanLibDir = \"out/lean\"\nnativeLibDir = \"out/native\"\nbinDir = \"exe\"\nirDir = \"c\"\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n",
        )
        .expect("custom output directories under buildDir = .");
        assert_eq!(
            custom.lake,
            vec![b"pkg/formal".to_vec(), b"pkg/dep".to_vec()]
        );
        assert!(!custom.is_build_output(b"pkg/formal/lib/A.lean"));
        for output in [
            &b"pkg/formal/out/lean/A.olean"[..],
            b"pkg/formal/out/native/libA.a",
            b"pkg/formal/exe/bluffproof-oracle",
            b"pkg/formal/c/A.c",
        ] {
            assert!(custom.is_build_output(output), "{}", shown(output));
        }

        for (bad, expected) in [
            ("buildDir = \"..\"\n", "buildDir"),
            ("buildDir = \"/tmp\"\n", "buildDir"),
            ("buildDir = 1\n", "buildDir"),
            ("buildDir = \".\"\nbinDir = \".\"\n", "binDir"),
            ("buildDir = \".\"\nleanLibDir = \"..\"\n", "leanLibDir"),
            ("buildDir = \"out\"\nirDir = \"../c\"\n", "irDir"),
            (
                "buildDir = \".\"\n[[require]]\nname = \"dep\"\npath = \"lib/dep\"\n",
                "in a build directory",
            ),
        ] {
            let err = load(bad).expect_err(bad);
            assert!(err.contains(expected), "{bad}: {err}");
        }
    }
}
