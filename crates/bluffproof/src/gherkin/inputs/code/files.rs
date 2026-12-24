//! Finds the project files that a parity adapter reaches through its imports. An import that
//! leads nowhere in the project, such as one of an installed package, is left out.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::Read as _;
use std::path::{Component, Path, PathBuf};
use std::rc::Rc;

use super::crates::Crates;
use super::tokens::{Token, tokens};
use crate::project_fs::{Entry, ProjectRoot};
use crate::verify::InitLanguage;

/// Generated code and data can be large. The files closest to the adapter count most.
pub(super) const MAX_FILES: usize = 64;
const MAX_BYTES: u64 = 512 * 1024;
/// Names of files to look at for one adapter, whether they exist or not.
const MAX_LOOKUPS: usize = 5_000;
/// The source text to read for one adapter, and in one run.
const MAX_ADAPTER_BYTES: usize = 2 * 1024 * 1024;
const MAX_RUN_BYTES: usize = 64 * 1024 * 1024;
/// The source text whose tokens are kept for the next feature.
const MAX_KEPT_BYTES: usize = 2 * 1024 * 1024;
/// The names in the path of a module. The rest of a longer one is ignored.
const MAX_DEPTH: usize = 32;

/// The project, with the files that were read before.
pub(super) struct Sources {
    project: ProjectRoot,
    kept: BTreeMap<PathBuf, Option<Rc<Source>>>,
    kept_bytes: usize,
    run_bytes: usize,
    crates: Option<Rc<Crates>>,
}

struct Source {
    tokens: Vec<Token>,
    bytes: usize,
}

/// How many files an adapter reaches, and how many were not read: links, files that are too large
/// or not text, and those past a limit.
#[derive(Default)]
pub(super) struct Reached {
    pub(super) files: usize,
    pub(super) skipped: usize,
}

/// `path` without `.` and `..`, or `None` when it leaves the project. The project itself is empty.
pub(super) fn normal(path: &Path) -> Option<PathBuf> {
    let mut found = PathBuf::new();
    for part in path.components() {
        match part {
            Component::Normal(name) => found.push(name),
            Component::CurDir => {}
            Component::ParentDir if found.pop() => {}
            _ => return None,
        }
    }
    Some(found)
}

/// The same for a file.
pub(super) fn inside(path: &Path) -> Option<PathBuf> {
    normal(path).filter(|path| path.file_name().is_some())
}

impl Sources {
    pub(super) fn new(root: &Path) -> Self {
        Self {
            project: ProjectRoot::new(root),
            kept: BTreeMap::new(),
            kept_bytes: 0,
            run_bytes: 0,
            crates: None,
        }
    }

    /// The text of a regular file. Links are never followed.
    pub(super) fn text(&self, path: &Path) -> Option<String> {
        let mut text = String::new();
        let file = self.project.open(path).ok()?;
        file.take(MAX_BYTES + 1).read_to_string(&mut text).ok()?;
        (text.len() as u64 <= MAX_BYTES).then_some(text)
    }

    /// The tokens of a file, unless it has more than `left` bytes or this run has read enough.
    fn source(&mut self, path: &Path, language: InitLanguage, left: usize) -> Option<Rc<Source>> {
        if let Some(known) = self.kept.get(path) {
            return known.clone();
        }
        if self.run_bytes >= MAX_RUN_BYTES {
            return None;
        }
        let text = self.text(path);
        if text.as_ref().is_some_and(|text| text.len() > left) {
            return None;
        }
        let found = text.map(|text| {
            Rc::new(Source {
                tokens: tokens(&text, language),
                bytes: text.len(),
            })
        });
        let bytes = found.as_ref().map_or(0, |found| found.bytes);
        self.run_bytes += bytes;
        if self.kept_bytes + bytes > MAX_KEPT_BYTES {
            self.kept.clear();
            self.kept_bytes = 0;
        }
        self.kept_bytes += bytes;
        self.kept.insert(path.to_path_buf(), found.clone());
        found
    }

    /// Follows the imports of `adapter`, the source text of the test at `test`, and gives the
    /// tokens of each file to `each`, the closest first.
    pub(super) fn reach(
        &mut self,
        test: &Path,
        adapter: &str,
        language: InitLanguage,
        each: &mut dyn FnMut(&[Token]),
    ) -> Reached {
        let adapter = tokens(adapter, language);
        let crates = if language == InitLanguage::Rust {
            self.crates()
        } else {
            Rc::default()
        };
        let start = Place {
            path: test.to_path_buf(),
            module: None,
        };
        let mut search = Search {
            sources: self,
            language,
            crates,
            looked: BTreeSet::new(),
            seen: BTreeSet::from([start.path.clone()]),
            queue: VecDeque::new(),
            skipped: 0,
        };
        search.follow(&start, &adapter);
        each(&adapter);
        let mut files = 1;
        let mut left = MAX_ADAPTER_BYTES;
        for _ in 0..MAX_FILES {
            let Some(place) = search.queue.pop_front() else {
                break;
            };
            let source = search.sources.source(&place.path, language, left);
            let Some(source) = source.filter(|source| source.bytes <= left) else {
                search.skipped += 1;
                continue;
            };
            left -= source.bytes;
            files += 1;
            search.follow(&place, &source.tokens);
            each(&source.tokens);
        }
        let more = search.queue.len() + usize::from(search.is_full());
        Reached {
            files,
            skipped: search.skipped + more,
        }
    }

    fn crates(&mut self) -> Rc<Crates> {
        if let Some(known) = &self.crates {
            return Rc::clone(known);
        }
        let found = Rc::new(Crates::read(self));
        self.crates = Some(Rc::clone(&found));
        found
    }
}

/// A file, and for Rust its crate root with the module path that leads to it.
struct Place {
    path: PathBuf,
    module: Option<(PathBuf, Vec<String>)>,
}

struct Search<'a> {
    sources: &'a mut Sources,
    language: InitLanguage,
    crates: Rc<Crates>,
    looked: BTreeSet<PathBuf>,
    seen: BTreeSet<PathBuf>,
    queue: VecDeque<Place>,
    skipped: usize,
}

impl Search<'_> {
    /// Whether no other name is looked up, so that some files may be missing.
    fn is_full(&self) -> bool {
        self.looked.len() >= MAX_LOOKUPS
    }

    /// Queues the first of `candidates` that exists, and returns whether one does.
    fn visit(
        &mut self,
        candidates: impl IntoIterator<Item = PathBuf>,
        module: Option<&(PathBuf, Vec<String>)>,
    ) -> bool {
        for path in candidates {
            if self.seen.contains(&path) {
                return true;
            }
            if self.is_full() || !self.looked.insert(path.clone()) {
                continue;
            }
            match self.sources.project.entry(&path) {
                Ok(Entry::File { .. }) => {
                    self.seen.insert(path.clone());
                    self.queue.push_back(Place {
                        path,
                        module: module.cloned(),
                    });
                    return true;
                }
                Ok(Entry::Link | Entry::Special) | Err(_) => self.skipped += 1,
                Ok(Entry::Missing | Entry::Dir) => {}
            }
        }
        false
    }

    fn follow(&mut self, from: &Place, tokens: &[Token]) {
        let dir = from.path.parent().unwrap_or(Path::new("")).to_path_buf();
        match self.language {
            InitLanguage::Rust => self.follow_rust(from, tokens),
            InitLanguage::TypeScript => {
                for text in script_imports(tokens) {
                    if self.is_full() {
                        return;
                    }
                    self.visit(script_files(&dir.join(text)), None);
                }
            }
            InitLanguage::Python => {
                for (dots, names) in python_imports(tokens) {
                    if self.is_full() {
                        return;
                    }
                    self.visit_python(&dir, dots, &names);
                }
            }
            InitLanguage::Go => {}
        }
    }

    fn visit_python(&mut self, dir: &Path, dots: usize, names: &[&str]) {
        let bases = if dots == 0 {
            vec![PathBuf::from("src"), PathBuf::new(), dir.to_path_buf()]
        } else {
            let above = dir.ancestors().nth(dots - 1);
            above.map(Path::to_path_buf).into_iter().collect()
        };
        let relative: PathBuf = names.iter().collect();
        let candidates = bases.into_iter().flat_map(|base| {
            let module = base.join(&relative);
            let file = (!names.is_empty()).then(|| module.with_extension("py"));
            file.into_iter().chain([module.join("__init__.py")])
        });
        self.visit(candidates, None);
    }

    fn follow_rust(&mut self, from: &Place, tokens: &[Token]) {
        let children: BTreeSet<&str> = tokens
            .windows(2)
            .filter(|pair| pair[0].is_word("mod"))
            .filter_map(|pair| word(&pair[1]))
            .collect();
        let paths: BTreeSet<Vec<&str>> = rust_paths(tokens).into_iter().collect();
        for path in paths {
            if self.is_full() {
                return;
            }
            if let Some((root, module)) = self.rust_module(from, &children, &path) {
                self.visit_rust(&root, module);
            }
        }
    }

    /// The crate root and the module path that `path` names in the file `from`.
    fn rust_module(
        &self,
        from: &Place,
        children: &BTreeSet<&str>,
        path: &[&str],
    ) -> Option<(PathBuf, Vec<String>)> {
        let (&first, rest) = path.split_first()?;
        let owned = |names: &[&str]| -> Vec<String> {
            let names = names.iter().take(MAX_DEPTH);
            names.map(|name| (*name).to_owned()).collect()
        };
        let own = from.module.as_ref().map(|(root, _)| root.as_path());
        if let Some(root) = self.crates.named(own, first) {
            return Some((root.to_path_buf(), owned(rest)));
        }
        let (root, module) = from.module.as_ref()?;
        let mut module = module.clone();
        let names = match first {
            "crate" => {
                module.clear();
                rest
            }
            "self" => rest,
            "super" => {
                let ups = path.iter().take_while(|name| **name == "super").count();
                module.truncate(module.len().saturating_sub(ups));
                &path[ups..]
            }
            _ if children.contains(first) => path,
            _ => return None,
        };
        module.extend(owned(names));
        module.truncate(MAX_DEPTH);
        Some((root.clone(), module))
    }

    /// Visits the file of the longest start of `module` that has one. What follows is an item in
    /// that file, or one that it exports from another file.
    fn visit_rust(&mut self, root: &Path, mut module: Vec<String>) {
        let dir = root.parent().unwrap_or(Path::new("")).to_path_buf();
        loop {
            let path: PathBuf = dir.join(module.iter().collect::<PathBuf>());
            let candidates = if module.is_empty() {
                vec![root.to_path_buf()]
            } else {
                vec![path.with_extension("rs"), path.join("mod.rs")]
            };
            let place = (root.to_path_buf(), module.clone());
            if self.visit(candidates, Some(&place)) || module.pop().is_none() {
                return;
            }
        }
    }
}

fn word(token: &Token) -> Option<&str> {
    match token {
        Token::Word(word) => Some(word),
        _ => None,
    }
}

/// The paths that a JavaScript or TypeScript file imports from its own project.
fn script_imports(tokens: &[Token]) -> Vec<&str> {
    let after_import = |index: usize| {
        let before = |steps: usize| index.checked_sub(steps).map(|at| &tokens[at]);
        let named = |steps, words: [&str; 2]| {
            before(steps).is_some_and(|token| words.iter().any(|word| token.is_word(word)))
        };
        let called = before(1).is_some_and(|token| token.is_mark('('));
        named(1, ["from", "import"]) || called && named(2, ["import", "require"])
    };
    tokens
        .iter()
        .enumerate()
        .filter_map(|(index, token)| match token {
            Token::Text(text) if text.starts_with('.') && after_import(index) => Some(&**text),
            _ => None,
        })
        .collect()
}

/// The files an import of `path` can mean. TypeScript may name the JavaScript file that it
/// compiles to.
fn script_files(path: &Path) -> Vec<PathBuf> {
    let Some(path) = inside(path) else {
        return Vec::new();
    };
    let name = path.to_string_lossy().into_owned();
    let mut found = vec![path.clone()];
    for (compiled, sources) in [
        (".js", &[".ts", ".tsx"][..]),
        (".mjs", &[".mts"]),
        (".cjs", &[".cts"]),
    ] {
        if let Some(stem) = name.strip_suffix(compiled) {
            found.extend(sources.iter().map(|end| format!("{stem}{end}").into()));
        }
    }
    let ends = ["ts", "tsx", "mts", "cts", "js", "jsx", "mjs", "cjs"];
    found.extend(ends.iter().map(|end| format!("{name}.{end}").into()));
    found.extend(ends.iter().map(|end| path.join(format!("index.{end}"))));
    found
}

/// The dots and names of each module that a Python file imports, up to as many as are looked up.
/// A name that is imported from a module can be a module too.
fn python_imports(tokens: &[Token]) -> Vec<(usize, Vec<&str>)> {
    let mut found = Vec::new();
    for (index, token) in tokens.iter().enumerate() {
        if found.len() > MAX_LOOKUPS {
            break;
        }
        let rest = &tokens[index + 1..];
        if token.is_word("from") {
            let dots = rest.iter().take_while(|token| token.is_mark('.')).count();
            let (module, length) = dotted(&rest[dots..]);
            let after = &rest[dots + length..];
            if after.first().is_some_and(|token| token.is_word("import")) {
                found.push((dots, module.clone()));
                for name in listed(&after[1..]) {
                    let names = module.iter().chain(&name).take(MAX_DEPTH);
                    found.push((dots, names.copied().collect()));
                }
            }
        } else if token.is_word("import") {
            found.extend(listed(rest).into_iter().map(|module| (0, module)));
        }
    }
    found
}

/// The first names in `a.b.c`, and the number of its tokens.
fn dotted(tokens: &[Token]) -> (Vec<&str>, usize) {
    let mut names = Vec::new();
    let mut at = 0;
    while let Some(name) = tokens
        .get(at)
        .and_then(word)
        .filter(|name| !["from", "import", "as"].contains(name))
    {
        if names.len() < MAX_DEPTH {
            names.push(name);
        }
        at += 1;
        if !tokens.get(at).is_some_and(|token| token.is_mark('.')) {
            break;
        }
        at += 1;
    }
    (names, at)
}

/// The dotted names in `a.b as c, d` or `(a, b)`.
fn listed(tokens: &[Token]) -> Vec<Vec<&str>> {
    let mut at = usize::from(tokens.first().is_some_and(|token| token.is_mark('(')));
    let mut found = Vec::new();
    loop {
        let (names, length) = dotted(&tokens[at..]);
        if names.is_empty() || found.len() > MAX_LOOKUPS {
            return found;
        }
        found.push(names);
        at += length;
        if tokens.get(at).is_some_and(|token| token.is_word("as")) {
            at += 1 + dotted(&tokens[at + 1..]).1;
        }
        if !tokens.get(at).is_some_and(|token| token.is_mark(',')) {
            return found;
        }
        at += 1;
    }
}

/// Every path with `::` in a Rust file, with each branch of a `{...}` group on its own.
fn rust_paths(tokens: &[Token]) -> Vec<Vec<&str>> {
    let mut found = Vec::new();
    let mut at = 0;
    while at < tokens.len() {
        if word(&tokens[at]).is_some() && is_path_mark(tokens, at + 1) {
            at = rust_tree(tokens, at, &[], &mut found).max(at + 1);
        } else {
            at += 1;
        }
    }
    found
}

fn is_path_mark(tokens: &[Token], at: usize) -> bool {
    (tokens.get(at..at + 2)).is_some_and(|marks| marks.iter().all(|mark| mark.is_mark(':')))
}

/// Reads the path at `at` below `above`, and returns where it ends.
fn rust_tree<'t>(
    tokens: &'t [Token],
    mut at: usize,
    above: &[&'t str],
    found: &mut Vec<Vec<&'t str>>,
) -> usize {
    let mut path = above.to_vec();
    while let Some(name) = tokens.get(at).and_then(word) {
        path.push(name);
        at += 1;
        if !is_path_mark(tokens, at) {
            found.push(path);
            return at;
        }
        at += 2;
    }
    // A group nests as deeply as the source says, so a limit keeps the stack small.
    let group = tokens.get(at).is_some_and(|token| token.is_mark('{')) && path.len() < 16;
    if group && path.len() > above.len() {
        loop {
            at = rust_tree(tokens, at + 1, &path, found);
            if !tokens.get(at).is_some_and(|token| token.is_mark(',')) {
                break;
            }
        }
        at += 1;
    }
    found.push(path);
    at
}
