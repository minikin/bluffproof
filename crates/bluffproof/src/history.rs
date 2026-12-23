//! Names commits and walks their history for `diff` and `plan`. `git merge-base` believes what is
//! stored under a commit's name, so a changed ancestor could move the merge base to another
//! commit. Every object read here is hashed again and must have the name it was asked for by.

use std::collections::{BTreeMap, BTreeSet, BinaryHeap};
use std::io::{BufRead as _, BufReader, Read as _, Write as _};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use crate::digest::object_id;
use crate::repository::{Repository, algorithm};
use crate::spec_diff::{git_failure, is_oid, sanitize};

/// Objects from one `git cat-file --batch` process, each checked against its name.
struct Objects {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl Drop for Objects {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Objects {
    fn open(mut git: Command) -> Result<Self, String> {
        let mut child = git
            .args(["cat-file", "--batch"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|err| format!("cannot run git: {err}"))?;
        let stdin = child.stdin.take().ok_or("cannot write to git cat-file")?;
        let stdout = child.stdout.take().ok_or("cannot read git cat-file")?;
        Ok(Self {
            child,
            stdin,
            stdout: BufReader::new(stdout),
        })
    }

    /// The type and content of an object, or `None` when the repository does not hold it.
    fn read(&mut self, oid: &str) -> Result<Option<(String, Vec<u8>)>, String> {
        let algorithm = algorithm(oid)?;
        let failed = |err: std::io::Error| format!("cannot read object {oid} from git: {err}");
        writeln!(self.stdin, "{oid}")
            .and_then(|()| self.stdin.flush())
            .map_err(failed)?;
        let mut header = String::new();
        self.stdout.read_line(&mut header).map_err(failed)?;
        let answer = header.trim_end().strip_prefix(oid).unwrap_or_default();
        if answer == " missing" {
            return Ok(None);
        }
        let (kind, size) = answer
            .strip_prefix(' ')
            .and_then(|rest| rest.split_once(' '))
            .and_then(|(kind, size)| Some((kind.to_owned(), size.parse::<u64>().ok()?)))
            .ok_or_else(|| format!("git cannot read object {oid}"))?;
        // The content is followed by a line break.
        let mut content = Vec::new();
        (&mut self.stdout)
            .take(size + 1)
            .read_to_end(&mut content)
            .map_err(failed)?;
        if content.pop() != Some(b'\n') || content.len() as u64 != size {
            return Err(format!("git cannot read object {oid}"));
        }
        if object_id(algorithm, &kind, &content) != oid {
            return Err(does_not_match(&kind, oid));
        }
        Ok(Some((kind, content)))
    }

    fn commit(&mut self, oid: &str) -> Result<Option<Commit>, String> {
        match self.read(oid)? {
            None => Ok(None),
            Some((kind, content)) if kind == "commit" => Commit::parse(oid, &content).map(Some),
            Some((kind, _)) => Err(format!("object {oid} is a {kind}, not a commit")),
        }
    }

    /// The object behind an annotated tag, which is an object that names another one.
    fn peel_tags(&mut self, mut oid: String) -> Result<String, String> {
        while let Some((kind, content)) = self.read(&oid)? {
            if kind != "tag" {
                break;
            }
            let target = String::from_utf8_lossy(&content)
                .lines()
                .next()
                .and_then(|line| line.strip_prefix("object "))
                .filter(|target| is_oid(target))
                .map(str::to_owned);
            oid = target.ok_or_else(|| format!("tag {oid} is not well formed"))?;
        }
        Ok(oid)
    }

    /// Goes from the commit `oid` to its ancestor along `steps`.
    fn follow(&mut self, mut oid: String, steps: &[(char, usize)]) -> Result<Step, String> {
        let Some(mut commit) = self.commit(&oid)? else {
            return Ok(Step::Missing);
        };
        for &(kind, count) in steps {
            let (times, nth) = if kind == '~' { (count, 1) } else { (1, count) };
            // `^0` is the commit itself.
            let Some(index) = nth.checked_sub(1) else {
                continue;
            };
            for _ in 0..times {
                let Some(parent) = commit.parents.get(index) else {
                    return Ok(Step::NoParent);
                };
                oid.clone_from(parent);
                let Some(next) = self.commit(&oid)? else {
                    return Ok(Step::Missing);
                };
                commit = next;
            }
        }
        Ok(Step::Found(oid))
    }
}

/// Where the steps after a commit's name lead.
enum Step {
    Found(String),
    /// A commit on the way has no such parent.
    NoParent,
    /// The repository lacks a commit on the way.
    Missing,
}

pub(crate) fn does_not_match(kind: &str, oid: &str) -> String {
    format!(
        "the content of {kind} {oid} does not match its name. The object database is damaged or was changed"
    )
}

struct Commit {
    /// Seconds. It only orders the walk, because whoever makes a commit chooses its date.
    date: i64,
    parents: Vec<String>,
}

impl Commit {
    fn parse(oid: &str, content: &[u8]) -> Result<Self, String> {
        let text = String::from_utf8_lossy(content);
        let header = || text.lines().take_while(|line| !line.is_empty());
        let parents: Vec<String> = header()
            .skip(1)
            .map_while(|line| line.strip_prefix("parent "))
            .map(str::to_owned)
            .collect();
        let named = |parent: &String| is_oid(parent) && parent.len() == oid.len();
        if !text.starts_with("tree ") || !parents.iter().all(named) {
            return Err(format!("commit {oid} is not well formed"));
        }
        let date = header()
            .find_map(|line| line.strip_prefix("committer "))
            .and_then(|line| line.rsplit(' ').nth(1)?.parse().ok())
            .unwrap_or(0);
        Ok(Self { date, parents })
    }
}

/// The walk that finds the common ancestors of two commits.
struct Walk {
    objects: Objects,
    marks: BTreeMap<String, u8>,
    known: BTreeMap<String, Commit>,
    queue: BinaryHeap<(i64, String)>,
    queued: BTreeSet<String>,
    /// How many queued commits are not below a common ancestor yet.
    open: usize,
    /// Whether the repository lacks a commit the walk needed.
    missing: bool,
}

const BASE: u8 = 1;
const HEAD: u8 = 2;
const BOTH: u8 = BASE | HEAD;
/// Below a common ancestor.
const BELOW: u8 = 4;

impl Walk {
    fn mark(&mut self, oid: &str, marks: u8) -> Result<(), String> {
        let old = self.marks.get(oid).copied().unwrap_or(0);
        let new = old | marks;
        if new == old {
            return Ok(());
        }
        self.marks.insert(oid.to_owned(), new);
        if self.queued.contains(oid) {
            if old & BELOW == 0 && new & BELOW != 0 {
                self.open -= 1;
            }
            return Ok(());
        }
        if !self.known.contains_key(oid) {
            let Some(commit) = self.objects.commit(oid)? else {
                self.missing = true;
                return Ok(());
            };
            self.known.insert(oid.to_owned(), commit);
        }
        self.queue.push((self.known[oid].date, oid.to_owned()));
        self.queued.insert(oid.to_owned());
        self.open += usize::from(new & BELOW == 0);
        Ok(())
    }

    /// Every common ancestor that is not below another one. A commit is looked at again when it
    /// gets a new mark, so wrong dates cost time and hide nothing.
    fn run(&mut self) -> Result<Vec<String>, String> {
        let mut found = BTreeSet::new();
        while self.open > 0 || found.len() > 1 {
            let Some((_, oid)) = self.queue.pop() else {
                break;
            };
            self.queued.remove(&oid);
            let mut marks = self.marks[&oid];
            self.open -= usize::from(marks & BELOW == 0);
            if marks == BOTH {
                found.insert(oid.clone());
                marks |= BELOW;
            }
            for parent in self.known[&oid].parents.clone() {
                self.mark(&parent, marks)?;
            }
        }
        found.retain(|oid| self.marks[oid] & BELOW == 0);
        Ok(found.into_iter().collect())
    }
}

/// The steps after the name in `main~2^1`.
fn steps(mut text: &str) -> Option<Vec<(char, usize)>> {
    let mut steps = Vec::new();
    while let Some(kind) = text.chars().next() {
        text = text.get(1..)?;
        if kind == '^'
            && let Some(rest) = text
                .strip_prefix("{commit}")
                .or_else(|| text.strip_prefix("{}"))
        {
            text = rest;
            continue;
        }
        let digits = text.len() - text.trim_start_matches(|c: char| c.is_ascii_digit()).len();
        let count = match &text[..digits] {
            "" => 1,
            digits => digits.parse().ok()?,
        };
        text = &text[digits..];
        steps.push(match kind {
            '^' | '~' => (kind, count),
            _ => return None,
        });
    }
    Some(steps)
}

/// Refuses a name that Git could read as an option, or that does not print.
fn check_revision_name(flag: &str, name: &str) -> Result<(), String> {
    if name.is_empty() || name.starts_with('-') || name.chars().any(char::is_control) {
        return Err(format!(
            "{flag} must name a branch, tag or commit, not {:?}",
            sanitize(name)
        ));
    }
    Ok(())
}

impl Repository {
    /// The commit `name` stands for. Where a branch or tag points is taken from the repository.
    /// A full hash names its commit whatever the repository says.
    pub(crate) fn commit(&self, flag: &str, name: &str) -> Result<String, String> {
        check_revision_name(flag, name)?;
        let missing = |shallow| {
            format!(
                "cannot find the commit of {flag} {:?}. Fetch it with:\n  {}",
                sanitize(name),
                fetch_command(name, shallow)
            )
        };
        let (start, path) = name.split_at(name.find(['~', '^']).unwrap_or(name.len()));
        let steps = steps(path).ok_or_else(|| {
            format!(
                "{flag} {:?} may use only `~<n>` and `^<n>` after a name",
                sanitize(name)
            )
        })?;
        let Some(oid) = self.object_named(start)? else {
            return Err(missing(self.is_shallow()?));
        };
        let mut objects = Objects::open(self.git())?;
        let start = objects.peel_tags(oid)?;
        match objects.follow(start, &steps)? {
            Step::Found(commit) => Ok(commit),
            Step::NoParent => Err(missing(false)),
            Step::Missing => Err(missing(self.is_shallow()?)),
        }
    }

    /// The name of the object that `name`, a branch, tag or hash, stands for.
    fn object_named(&self, name: &str) -> Result<Option<String>, String> {
        let output = self
            .git()
            .args(["rev-parse", "--verify", "--quiet", name])
            .output()
            .map_err(|err| format!("cannot run git: {err}"))?;
        let oid = String::from_utf8_lossy(&output.stdout).trim().to_owned();
        Ok((output.status.success() && is_oid(&oid)).then_some(oid))
    }

    /// The best common ancestors. The commits themselves name their parents, so neither a graft
    /// nor the list of cut-off commits of a shallow clone changes them. Where history is missing,
    /// only an answer that more history cannot change is accepted: one commit being an ancestor
    /// of the other. The merge commit GitHub checks out for a pull request is such a commit.
    pub(crate) fn merge_bases(
        &self,
        name: &str,
        base: &str,
        head: &str,
    ) -> Result<Vec<String>, String> {
        if base == head {
            return Ok(vec![base.to_owned()]);
        }
        let mut walk = Walk {
            objects: Objects::open(self.git())?,
            marks: BTreeMap::new(),
            known: BTreeMap::new(),
            queue: BinaryHeap::new(),
            queued: BTreeSet::new(),
            open: 0,
            missing: false,
        };
        walk.mark(base, BASE)?;
        walk.mark(head, HEAD)?;
        let found = walk.run()?;
        let certain = matches!(&found[..], [only] if only == base || only == head);
        if walk.missing && !certain {
            return Err(if self.is_shallow()? {
                format!(
                    "this shallow clone does not hold the history between {:?} and the compared commit. Fetch it with:\n  {}\nWith actions/checkout, set `fetch-depth: 0`.",
                    sanitize(name),
                    fetch_command(name, true)
                )
            } else {
                format!(
                    "the repository lacks a commit between {:?} and the compared commit. Fetch it with:\n  {}",
                    sanitize(name),
                    fetch_command(name, false)
                )
            });
        }
        if found.is_empty() {
            return Err(format!(
                "{:?} and the compared commit have no merge base. If history is missing, fetch it with:\n  {}",
                sanitize(name),
                fetch_command(name, false)
            ));
        }
        Ok(found)
    }

    fn is_shallow(&self) -> Result<bool, String> {
        let output = self
            .git()
            .args(["rev-parse", "--is-shallow-repository"])
            .output()
            .map_err(|err| format!("cannot run git: {err}"))?;
        if !output.status.success() {
            return Err(git_failure("rev-parse", &output));
        }
        Ok(output.stdout.trim_ascii() != b"false")
    }
}

fn fetch_command(name: &str, shallow: bool) -> String {
    let unshallow = if shallow { " --unshallow" } else { "" };
    let name = name.strip_prefix("origin/").unwrap_or(name);
    // Only a plain name is safe to paste into a shell.
    let plain = name
        .bytes()
        .all(|byte| byte.is_ascii_alphanumeric() || b"/._-".contains(&byte))
        && !name.starts_with("HEAD");
    if plain {
        format!("git fetch{unshallow} origin {name}")
    } else {
        format!("git fetch{unshallow} origin")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn steps_after_a_name_are_read_or_refused() {
        assert_eq!(steps(""), Some(vec![]));
        assert_eq!(steps("^{commit}~"), Some(vec![('~', 1)]));
        assert_eq!(steps("~12^2^0"), Some(vec![('~', 12), ('^', 2), ('^', 0)]));
        for bad in [
            "^{tree}",
            "^{/text}",
            "~x",
            "^!",
            "~99999999999999999999999",
        ] {
            assert_eq!(steps(bad), None, "{bad}");
        }
    }
}
