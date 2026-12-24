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
/// The names in the path of a module. The rest of a longer one is ignored, and counted.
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

/// How many files an adapter reaches, and how many were not read or not looked for: links, files
/// that are too large or not text, those outside the project and those past a limit.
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

    /// Whether there is nothing at `path`, not even something that cannot be read.
    pub(super) fn is_missing(&self, path: &Path) -> bool {
        matches!(self.project.entry(path), Ok(Entry::Missing))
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
    /// tokens of each file to `each`, the closest first. The other files of the Rust crates come
    /// last, and `each` gets `true` with them.
    pub(super) fn reach(
        &mut self,
        test: &Path,
        adapter: &str,
        language: InitLanguage,
        each: &mut dyn FnMut(&[Token], bool),
    ) -> Reached {
        let adapter = tokens(adapter, language);
        let crates = if language == InitLanguage::Rust {
            self.crates()
        } else {
            Rc::default()
        };
        let skipped = crates.skipped();
        let start = Place {
            path: test.to_path_buf(),
            root: test.to_path_buf(),
            module: Vec::new(),
        };
        let mut search = Search {
            sources: self,
            language,
            crates,
            looked: BTreeSet::new(),
            seen: BTreeSet::from([start.path.clone()]),
            queue: VecDeque::new(),
            others: VecDeque::new(),
            outside: BTreeSet::new(),
            skipped,
        };
        search.follow(&start, &adapter);
        each(&adapter, false);
        let mut files = 1;
        let mut left = MAX_ADAPTER_BYTES;
        let mut other = false;
        for _ in 0..MAX_FILES {
            if search.queue.is_empty() {
                other = true;
                // The rest of the crates leaves enough to read for the features after this one.
                if search.sources.run_bytes < MAX_RUN_BYTES / 2 {
                    search.visit_other();
                }
            }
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
            each(&source.tokens, other);
        }
        Reached {
            files,
            skipped: search.left_out(),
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

/// A file, and for Rust its crate root with the module path that leads to it. The generated test
/// is a crate root too.
struct Place {
    path: PathBuf,
    root: PathBuf,
    module: Vec<String>,
}

/// A module of a Rust crate that no path names.
struct Other {
    root: PathBuf,
    module: Vec<String>,
    /// Whether a file has `mod name;` for it, so that it has a file of its own.
    declared: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Visit {
    Found,
    Missing,
    /// It was counted as skipped.
    Skipped,
}

struct Search<'a> {
    sources: &'a mut Sources,
    language: InitLanguage,
    crates: Rc<Crates>,
    looked: BTreeSet<PathBuf>,
    seen: BTreeSet<PathBuf>,
    queue: VecDeque<Place>,
    others: VecDeque<Other>,
    /// What imports name outside the project.
    outside: BTreeSet<PathBuf>,
    skipped: usize,
}

impl Search<'_> {
    /// Whether no other name is looked up, so that some files may be missing.
    fn is_full(&self) -> bool {
        self.looked.len() >= MAX_LOOKUPS
    }

    /// Queues the first of `candidates` that exists.
    fn visit(
        &mut self,
        candidates: impl IntoIterator<Item = PathBuf>,
        root: &Path,
        module: &[String],
    ) -> Visit {
        let mut result = Visit::Missing;
        for path in candidates {
            if self.seen.contains(&path) {
                return Visit::Found;
            }
            if self.looked.contains(&path) {
                continue;
            }
            if self.is_full() {
                self.skipped += 1;
                return Visit::Skipped;
            }
            self.looked.insert(path.clone());
            match self.sources.project.entry(&path) {
                Ok(Entry::File { .. }) => {
                    self.seen.insert(path.clone());
                    self.queue.push_back(Place {
                        path,
                        root: root.to_path_buf(),
                        module: module.to_vec(),
                    });
                    return Visit::Found;
                }
                Ok(Entry::Link | Entry::Special) | Err(_) => {
                    self.skipped += 1;
                    result = Visit::Skipped;
                }
                Ok(Entry::Missing | Entry::Dir) => {}
            }
        }
        result
    }

    /// Queues files of the Rust crates that no path names, until there is one to read.
    fn visit_other(&mut self) {
        while self.queue.is_empty()
            && let Some(other) = self.others.pop_front()
        {
            let files = module_files(&other.root, &other.module);
            let result = self.visit(files, &other.root, &other.module);
            // Its file has another name, for example because of `#[path]`.
            self.skipped += usize::from(other.declared && result == Visit::Missing);
        }
    }

    /// How many files were not read, with those that are still waiting.
    fn left_out(&self) -> usize {
        let others: BTreeSet<_> = (self.others.iter())
            .map(|other| (module_files(&other.root, &other.module), other.declared))
            .filter(|(files, _)| files.iter().all(|file| !self.seen.contains(file)))
            .filter(|(files, declared)| {
                *declared || files.iter().any(|file| !self.sources.is_missing(file))
            })
            .map(|(files, _)| files)
            .collect();
        self.skipped + self.queue.len() + self.outside.len() + others.len()
    }

    fn follow(&mut self, from: &Place, tokens: &[Token]) {
        let dir = from.path.parent().unwrap_or(Path::new("")).to_path_buf();
        match self.language {
            InitLanguage::Rust => self.follow_rust(from, tokens),
            InitLanguage::TypeScript => self.follow_script(&dir, tokens),
            InitLanguage::Go => {}
            InitLanguage::Python => {
                let imports = python_imports(tokens);
                self.skipped += imports.cut;
                let count = imports.found.len();
                for (index, (dots, names)) in imports.found.iter().enumerate() {
                    if self.is_full() {
                        self.skipped += count - index;
                        return;
                    }
                    self.visit_python(&dir, *dots, names);
                }
            }
        }
    }

    fn follow_script(&mut self, dir: &Path, tokens: &[Token]) {
        let imports = script_imports(tokens);
        for (index, text) in imports.iter().enumerate() {
            if self.is_full() {
                self.skipped += imports.len() - index;
                return;
            }
            let path = dir.join(text);
            if let Some(path) = inside(&path) {
                let result = self.visit(script_files(&path), Path::new(""), &[]);
                // Something resolves it in a way that is not known here.
                self.skipped += usize::from(result == Visit::Missing);
            } else {
                self.outside.insert(path);
            }
        }
    }

    fn visit_python(&mut self, dir: &Path, dots: usize, names: &[&str]) {
        let bases = if dots == 0 {
            vec![PathBuf::from("src"), PathBuf::new(), dir.to_path_buf()]
        } else if let Some(above) = dir.ancestors().nth(dots - 1) {
            vec![above.to_path_buf()]
        } else {
            self.outside.insert(dir.join(".".repeat(dots)));
            return;
        };
        let relative: PathBuf = names.iter().collect();
        let candidates = bases.into_iter().flat_map(|base| {
            let module = base.join(&relative);
            let file = (!names.is_empty()).then(|| module.with_extension("py"));
            file.into_iter().chain([module.join("__init__.py")])
        });
        self.visit(candidates, Path::new(""), &[]);
    }

    fn follow_rust(&mut self, from: &Place, tokens: &[Token]) {
        let children: BTreeSet<&str> = tokens
            .windows(2)
            .filter(|pair| pair[0].is_word("mod"))
            .filter_map(|pair| word(&pair[1]))
            .collect();
        let paths = rust_paths(tokens);
        self.skipped += paths.cut;
        let paths: BTreeSet<Vec<&str>> = paths.found.into_iter().collect();
        let count = paths.len();
        for (index, path) in paths.iter().enumerate() {
            if self.is_full() {
                self.skipped += count - index;
                break;
            }
            if let Some((root, module)) = self.rust_module(from, &children, path) {
                self.visit_rust(&root, module);
            }
        }
        // An `impl` can be in any module of the crate, and no path has to lead there.
        let declared = declared_modules(tokens);
        self.skipped += declared.cut;
        for names in declared.found {
            let mut module = from.module.clone();
            module.extend(names.into_iter().map(str::to_owned));
            if module.len() > MAX_DEPTH || self.others.len() >= MAX_LOOKUPS {
                self.skipped += 1;
            } else {
                self.add_other(&from.root, module, true);
            }
        }
        if let Some((_, above)) = from.module.split_last() {
            self.add_other(&from.root, above.to_vec(), false);
        }
        let includes = tokens
            .windows(2)
            .filter(|pair| pair[0].is_word("include") && pair[1].is_mark('!'));
        self.skipped += includes.count();
    }

    fn add_other(&mut self, root: &Path, module: Vec<String>, declared: bool) {
        self.others.push_back(Other {
            root: root.to_path_buf(),
            module,
            declared,
        });
    }

    /// The crate root and the module path that `path` names in the file `from`.
    fn rust_module(
        &self,
        from: &Place,
        children: &BTreeSet<&str>,
        path: &[&str],
    ) -> Option<(PathBuf, Vec<String>)> {
        let (&first, rest) = path.split_first()?;
        let owned = |names: &[&str]| names.iter().map(|name| (*name).to_owned()).collect();
        if let Some(root) = self.crates.named(&from.root, first) {
            return Some((root.to_path_buf(), owned(rest)));
        }
        let mut module = from.module.clone();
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
        let names: Vec<String> = owned(names);
        module.extend(names);
        Some((from.root.clone(), module))
    }

    /// Visits the file of the longest start of `module` that has one. What follows is an item in
    /// that file, or one that it exports from another file.
    fn visit_rust(&mut self, root: &Path, mut module: Vec<String>) {
        if module.len() > MAX_DEPTH {
            self.skipped += 1;
            module.truncate(MAX_DEPTH);
        }
        while self.visit(module_files(root, &module), root, &module) == Visit::Missing
            && module.pop().is_some()
        {}
    }
}

/// The files that can hold a module of the Rust crate with the root file `root`.
fn module_files(root: &Path, module: &[String]) -> Vec<PathBuf> {
    if module.is_empty() {
        return vec![root.to_path_buf()];
    }
    let mut path = root.parent().unwrap_or(Path::new("")).to_path_buf();
    path.extend(module);
    vec![path.with_extension("rs"), path.join("mod.rs")]
}

/// The path of each module that a Rust file declares without its content, from that file on, up to
/// as many as are looked up.
fn declared_modules(tokens: &[Token]) -> Imports<Vec<&str>> {
    let mut found = Imports {
        found: Vec::new(),
        cut: 0,
    };
    let mut depth = 0_usize;
    // The open modules, each with the depth of its content. Other braces are not looked at again.
    let mut open: Vec<(&str, usize)> = Vec::new();
    for (index, token) in tokens.iter().enumerate() {
        let name = index.checked_sub(2).and_then(|at| {
            let named = tokens[at].is_word("mod");
            named.then(|| word(&tokens[at + 1])).flatten()
        });
        match (token, name) {
            (Token::Mark('{'), _) => {
                depth += 1;
                open.extend(name.map(|name| (name, depth)));
            }
            (Token::Mark('}'), _) => {
                open.pop_if(|(_, inside)| *inside == depth);
                depth = depth.saturating_sub(1);
            }
            (Token::Mark(';'), Some(name)) => {
                if open.len() < MAX_DEPTH && found.found.len() < MAX_LOOKUPS {
                    let above = open.iter().map(|(name, _)| *name);
                    found.found.push(above.chain([name]).collect());
                } else {
                    found.cut += 1;
                }
            }
            _ => {}
        }
    }
    found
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
    let name = path.to_string_lossy().into_owned();
    let mut found = vec![path.to_path_buf()];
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

/// What a file imports, and how many more imports were left out or cut short because of a limit.
struct Imports<T> {
    found: Vec<T>,
    cut: usize,
}

/// The dots and names of each module that a Python file imports, up to as many as are looked up.
/// A name that is imported from a module can be a module too.
fn python_imports<'t>(tokens: &'t [Token]) -> Imports<(usize, Vec<&'t str>)> {
    let mut seen = BTreeSet::new();
    let mut imports = Imports {
        found: Vec::new(),
        cut: 0,
    };
    let mut add = |dots: usize, mut names: Vec<&'t str>| {
        let long = names.len() > MAX_DEPTH;
        names.truncate(MAX_DEPTH);
        let import = (dots, names);
        if seen.contains(&import) {
            return;
        }
        if seen.len() < MAX_LOOKUPS {
            imports.cut += usize::from(long);
            seen.insert(import.clone());
            imports.found.push(import);
        } else {
            imports.cut += 1;
        }
    };
    for (index, token) in tokens.iter().enumerate() {
        let rest = &tokens[index + 1..];
        if token.is_word("from") {
            let dots = rest.iter().take_while(|token| token.is_mark('.')).count();
            let (module, length) = dotted(&rest[dots..]);
            let after = &rest[dots + length..];
            if after.first().is_some_and(|token| token.is_word("import")) {
                add(dots, module.clone());
                // A name below a module that is cut short is not looked for on its own.
                if module.len() <= MAX_DEPTH {
                    listed(&after[1..], |name| add(dots, [&module[..], &name].concat()));
                }
            }
        } else if token.is_word("import") {
            listed(rest, |module| add(0, module));
        }
    }
    imports
}

/// The first names in `a.b.c`, one more than a path may have, and the number of its tokens.
fn dotted(tokens: &[Token]) -> (Vec<&str>, usize) {
    let mut names = Vec::new();
    let mut at = 0;
    while let Some(name) = tokens
        .get(at)
        .and_then(word)
        .filter(|name| !["from", "import", "as"].contains(name))
    {
        if names.len() <= MAX_DEPTH {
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

/// Gives the dotted names in `a.b as c, d` or `(a, b)` to `each`.
fn listed<'t>(tokens: &'t [Token], mut each: impl FnMut(Vec<&'t str>)) {
    let mut at = usize::from(tokens.first().is_some_and(|token| token.is_mark('(')));
    loop {
        let (names, length) = dotted(&tokens[at..]);
        if names.is_empty() {
            return;
        }
        each(names);
        at += length;
        if tokens.get(at).is_some_and(|token| token.is_word("as")) {
            at += 1 + dotted(&tokens[at + 1..]).1;
        }
        if !tokens.get(at).is_some_and(|token| token.is_mark(',')) {
            return;
        }
        at += 1;
    }
}

/// Every path with `::` in a Rust file, with each branch of a `{...}` group on its own, and the
/// names that `use` and `extern crate` have without a path.
fn rust_paths(tokens: &[Token]) -> Imports<Vec<&str>> {
    let mut found = Imports {
        found: Vec::new(),
        cut: 0,
    };
    let mut at = 0;
    while at < tokens.len() {
        let after_use = tokens[at].is_word("use");
        let after_extern =
            at > 0 && tokens[at - 1].is_word("extern") && tokens[at].is_word("crate");
        if after_use || after_extern {
            at += 1;
            at += if is_path_mark(tokens, at) { 2 } else { 0 };
            if tokens.get(at).is_some_and(|token| token.is_mark('{')) {
                at = rust_group(tokens, at, &[], &mut found);
            } else if tokens.get(at).is_some_and(|token| word(token).is_some()) {
                at = rust_tree(tokens, at, &[], &mut found);
            }
        } else if word(&tokens[at]).is_some() && is_path_mark(tokens, at + 1) {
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
    found: &mut Imports<Vec<&'t str>>,
) -> usize {
    let mut path = above.to_vec();
    while let Some(name) = tokens.get(at).and_then(word) {
        path.push(name);
        at += 1;
        if !is_path_mark(tokens, at) {
            found.found.push(path);
            return at;
        }
        at += 2;
    }
    if tokens.get(at).is_some_and(|token| token.is_mark('{')) && path.len() > above.len() {
        // A group nests as deeply as the source says, so a limit keeps the stack small.
        if path.len() < 16 {
            at = rust_group(tokens, at, &path, found);
        } else {
            found.cut += 1;
        }
    }
    found.found.push(path);
    at
}

/// Reads the paths in the braces that open at `at`, and returns where they end.
fn rust_group<'t>(
    tokens: &'t [Token],
    mut at: usize,
    above: &[&'t str],
    found: &mut Imports<Vec<&'t str>>,
) -> usize {
    loop {
        at = rust_tree(tokens, at + 1, above, found);
        if !tokens.get(at).is_some_and(|token| token.is_mark(',')) {
            return at + 1;
        }
    }
}
