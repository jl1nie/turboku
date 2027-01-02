//! `ku new`, `build`, `run` and `test`: a folder with a small settings file.
//!
//!   name = "hello"
//!   target = "multicomp"
//!
//!   [deps]
//!   gfx = "../gfx"          a folder that is a project too; only folders, nothing is fetched
use crate::codegen::Options;
use crate::link::{self, Image, Start};
use crate::machine::{self, Machine};
use crate::modules::{self, Module, Places};
use crate::{ast, fuzix, m68k};
use std::fs;
use std::path::{Path, PathBuf};

type R<T> = Result<T, String>;
/// What differs from machine to machine: where programs go, what runs first, and files
/// like con.ku that programs reach with `use`.
pub struct Target {
    pub name: &'static str,
    pub org: u16,
    /// Where program and variables must end, with some room for the stack.
    pub top: u16,
    /// The smallest file that can be loaded.
    pub least: usize,
    /// What the name of a finished program ends with.
    pub ending: &'static str,
    pub kind: Kind,
    pub start: &'static str,
    pub panic: &'static str,
    pub files: &'static [(&'static str, &'static str)],
}
/// How a program is tried out here.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// On rs6809's Multicomp machine.
    Board,
    /// On a 6809 with 64 KB, its system calls answered by `fuzix.rs`.
    Fuzix,
    /// On an m68k that QEMU imitates, its system calls answered by `m68k/run.rs`.
    Netbsd,
}
impl Target {
    /// What stands before the `.s` of a text for it.
    pub fn asm(&self) -> &'static str {
        if self.kind == Kind::Netbsd { "m68k" } else { "" }
    }
    pub fn machine(&self) -> &'static Machine {
        if self.kind == Kind::Netbsd { &machine::M68K } else { &machine::M6809 }
    }
}
pub const TARGETS: &[Target] = &[Target {
    name: "multicomp",
    org: 0x1000,
    top: 0xfe00,
    least: 0,
    ending: ".bin",
    kind: Kind::Board,
    start: include_str!("../targets/multicomp/start.s"),
    panic: include_str!("../targets/multicomp/panic.s"),
    files: &[
        ("con", include_str!("../targets/multicomp/con.ku")),
        ("heap", include_str!("../targets/multicomp/heap.ku")),
        ("heap.s", include_str!("../targets/multicomp/heap.s")),
    ],
}, Target {
    // FUZIX as set up for the Multicomp board: programs have $0100-$dfff, and it wants
    // to see 1 KB left for the stack.
    name: "fuzix",
    org: 0x0100,
    top: 0xdc00,
    least: 64,
    ending: "",
    kind: Kind::Fuzix,
    start: include_str!("../targets/fuzix/start.s"),
    panic: include_str!("../targets/fuzix/panic.s"),
    files: &[
        ("con", include_str!("../targets/fuzix/con.ku")),
        ("os", include_str!("../targets/fuzix/os.ku")),
        ("heap", include_str!("../targets/fuzix/heap.ku")),
        ("proc", include_str!("../targets/fuzix/proc.ku")),
        ("tty", include_str!("../targets/fuzix/tty.ku")),
        ("term", include_str!("../targets/fuzix/term.ku")),
        ("os.s", include_str!("../targets/fuzix/os.s")),
    ],
}, Target {
    // What has to do with addresses is in `m68k/elf.rs`.
    name: "netbsd",
    org: 0,
    top: 0,
    least: 0,
    ending: "",
    kind: Kind::Netbsd,
    start: include_str!("../targets/netbsd/start.s"),
    panic: include_str!("../targets/netbsd/panic.s"),
    files: &[
        ("con", include_str!("../targets/netbsd/con.ku")),
        ("os", include_str!("../targets/netbsd/os.ku")),
        ("heap", include_str!("../targets/netbsd/heap.ku")),
        ("proc", include_str!("../targets/netbsd/proc.ku")),
        ("tty", include_str!("../targets/netbsd/tty.ku")),
        ("term", include_str!("../targets/fuzix/term.ku")),
        ("os.s", include_str!("../targets/netbsd/os.s")),
    ],
}];
/// Where a panic ends when nothing was started.
pub const STOP: &str = "halt.: bra halt.\n";
/// Files for every machine.
pub const LIB: &[(&str, &str)] = &[
    ("str", include_str!("../lib/str.ku")),
    ("mem", include_str!("../lib/mem.ku")),
    ("arena", include_str!("../lib/arena.ku")),
    ("fmt", include_str!("../lib/fmt.ku")),
    ("names", include_str!("../lib/names.ku")),
];
pub fn target(name: &str) -> R<&'static Target> {
    TARGETS.iter().find(|t| t.name == name).ok_or_else(|| {
        format!("there is no target '{name}' (there is: {})", TARGETS.iter().map(|t| t.name).collect::<Vec<_>>().join(", "))
    })
}
#[derive(Debug, Clone, PartialEq)]
pub struct Settings {
    pub name: String,
    pub target: String,
    pub deps: Vec<(String, String)>,
}
/// The settings file: `key = "text"` lines, and one [deps] part.
pub fn settings(text: &str) -> R<Settings> {
    let mut s = Settings { name: String::new(), target: TARGETS[0].name.into(), deps: vec![] };
    let mut deps = false;
    for (n, l) in text.lines().enumerate() {
        let n = n + 1;
        let l = l.trim();
        if l.is_empty() || l.starts_with('#') {
            continue;
        }
        if l.starts_with('[') {
            if l != "[deps]" {
                return Err(format!("line {n}: only [deps] is known here"));
            }
            deps = true;
            continue;
        }
        let (k, v) = l.split_once('=').ok_or(format!("line {n}: expected name = \"text\""))?;
        let v = v.trim();
        let v = v.strip_prefix('"').and_then(|v| v.split_once('"')).filter(|v| v.1.trim().is_empty() || v.1.trim().starts_with('#')).ok_or(format!("line {n}: the value goes in \" \""))?.0;
        match (deps, k.trim()) {
            (true, k) => s.deps.push((k.into(), v.into())),
            (_, "name") => s.name = v.into(),
            (_, "target") => s.target = v.into(),
            (_, k) => return Err(format!("line {n}: '{k}' is not a setting; there are name, target and [deps]")),
        }
    }
    if s.name.is_empty() || !s.name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-') {
        return Err("name = \"...\" is missing, or has more than letters, digits, - and _".into());
    }
    Ok(s)
}
pub struct Project {
    pub dir: PathBuf,
    pub set: Settings,
    pub target: &'static Target,
    places: Places,
}
const FILE: &str = "ku.toml";
fn text(p: &Path) -> R<String> {
    fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))
}
impl Project {
    /// The project that `dir` is in: the nearest folder upwards with a settings file.
    pub fn find(dir: &Path, other: Option<&'static Target>) -> R<Project> {
        let full = fs::canonicalize(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        match full.ancestors().find(|d| d.join(FILE).is_file()) {
            Some(d) => Project::open_for(d, other),
            None => Err(format!("there is no {FILE} here; 'ku new NAME' makes a project")),
        }
    }
    pub fn open(dir: &Path) -> R<Project> {
        Project::open_for(dir, None)
    }
    /// For another target than the one that the project says: its files have the same names, so a
    /// program that wants no more than these can be for either.
    pub fn open_for(dir: &Path, other: Option<&'static Target>) -> R<Project> {
        let set = settings(&text(&dir.join(FILE))?).map_err(|e| format!("{}: {e}", dir.join(FILE).display()))?;
        let target = match other { Some(t) => t, None => target(&set.target)? };
        let mut dirs = vec![];
        add(dir, &set, &mut dirs, &mut vec![])?;
        Ok(Project { dir: dir.into(), set, target, places: Places { dirs, target: target.files, root: dir.into(), asm: target.asm() } })
    }
    fn load(&self, file: &Path) -> R<Vec<Module>> {
        let src = text(file)?;
        let short = file.strip_prefix(&self.dir).unwrap_or(file).display().to_string();
        modules::load(&short, &src, &self.places).map_err(|e| e.to_string())
    }
    /// Looks for mistakes in all functions, whether they are used or not.
    pub fn check(&self, o: &Options) -> R<Checked> {
        checked(&self.load(&self.dir.join("src/main.ku"))?, o, self.target)
    }
    /// For the target that the project says.
    pub fn made(&self, o: &Options) -> R<Built> {
        make(&self.check(o)?, o, self.target)
    }
    pub fn build(&self, o: &Options) -> R<Image> {
        let p = self.check(o)?.0;
        let main = p.funcs.iter().any(|f| f.name == "main");
        if !main {
            return Err("src/main.ku has no fn main()".into());
        }
        link::build_for(&p, o, &Start { target: self.target, code: self.target.start, roots: &["main".into()] }).map_err(|e| e.to_string())
    }
    /// Every `fn test_...() -> bool` of the project's own files, each on a fresh machine.
    /// Gives name, passed, what it printed.
    pub fn test(&self, o: &Options) -> R<Vec<(String, bool, String)>> {
        let mut roots = vec![self.dir.join("src/main.ku")];
        if let Ok(d) = fs::read_dir(self.dir.join("tests")) {
            let mut v: Vec<PathBuf> = d.filter_map(|e| e.ok().map(|e| e.path())).filter(|p| p.extension().is_some_and(|e| e == "ku")).collect();
            v.sort();
            roots.extend(v)
        }
        let mut out: Vec<(String, bool, String)> = Vec::new();
        let (mut seen, mut said) = (Vec::new(), Vec::new());
        for r in roots {
            let m = self.load(&r)?;
            let mut names = Vec::new();
            for m in &m {
                // Files of the project itself, each once.
                let mine = m.name.is_empty() || self.dir.join("src").join(format!("{}.ku", m.name)).is_file();
                if !mine || !m.name.is_empty() && seen.contains(&m.name) {
                    continue;
                }
                seen.push(m.name.clone());
                for t in &m.items {
                    let ast::Item::Func(f) = &t.item else { continue };
                    if !f.name.starts_with("test_") {
                        continue;
                    }
                    if !f.params.is_empty() || !matches!(&f.ret, Some(ast::TyE { k: ast::TK::Name(n), .. }) if n == "bool") {
                        return Err(format!("{}:{}: a test is written fn {}() -> bool", m.file, f.line, f.name));
                    }
                    names.push(if m.name.is_empty() { f.name.clone() } else { format!("{}.{}", m.name, f.name) })
                }
            }
            if names.is_empty() {
                continue;
            }
            let (p, code) = crate::check_for(&m, o.range, self.target.machine()).map_err(|e| e.to_string())?;
            show_notes(&p, &mut said);
            let file = r.strip_prefix(self.dir.join("tests")).ok().map(|f| format!("{}: ", f.display())).unwrap_or_default();
            if self.target.kind == Kind::Netbsd {
                for n in names {
                    let i = m68k::build::build(&p, &code, self.target, &n).map_err(|e| e.to_string())?;
                    let mut w = m68k::run::World::new(m68k::run::Disk::Memory(Default::default()), b"");
                    let end = w.run(&i.elf, &[&n], &[])?;
                    let said = String::from_utf8_lossy(&[w.out, w.err].concat()).into_owned();
                    out.push((format!("{file}{n}"), end == m68k::run::End::Exit(1), said))
                }
                continue;
            }
            let i = link::build_for(&p, o, &Start { target: self.target, code: STOP, roots: &names }).map_err(|e| e.to_string())?;
            for n in names {
                let end = match self.target.kind {
                    Kind::Board => crate::run::machine_at(&i, Some(&n), 50_000_000),
                    // Each with a disk of its own, empty and only in memory.
                    _ => fuzix::World::default().run(&i, Some(&n), &[], 50_000_000),
                };
                let (ok, said) = match end {
                    Ok(e) => (e.b != 0 && !e.halted, String::from_utf8_lossy(&e.said).into_owned()),
                    Err(e) => (false, e),
                };
                out.push((format!("{file}{n}"), ok, said))
            }
        }
        Ok(out)
    }
}
/// What the compiler knows of a program without mistakes: see `sema::check`.
pub type Checked = (crate::ir::Program, Vec<m68k::code::Func>);
pub fn checked(m: &[Module], o: &Options, t: &Target) -> R<Checked> {
    let p = crate::check_for(m, o.range, t.machine()).map_err(|e| e.to_string())?;
    show_notes(&p.0, &mut vec![]);
    Ok(p)
}
/// A finished program, or only its functions where there is no main and the target can show them.
pub enum Built {
    Flat(Image),
    Elf(m68k::build::Image),
}
pub fn make(p: &Checked, o: &Options, t: &'static Target) -> R<Built> {
    match t.kind {
        Kind::Netbsd => m68k::build::build(&p.0, &p.1, t, "main").map(Built::Elf),
        _ => link::build(&p.0, o, t).map(Built::Flat),
    }.map_err(|e| e.to_string())
}
impl Built {
    /// The file.
    pub fn bytes(&self) -> &[u8] {
        match self { Built::Flat(i) => &i.code, Built::Elf(i) => &i.elf }
    }
    pub fn list(&self) -> String {
        match self { Built::Flat(i) => i.list(), Built::Elf(i) => i.listing.clone() }
    }
    /// Bytes of each function.
    pub fn sizes(&self) -> &[(String, usize)] {
        match self { Built::Flat(i) => &i.sizes, Built::Elf(i) => &i.sizes }
    }
}
impl std::fmt::Display for Built {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Built::Flat(i) => write!(f, "{} bytes at ${:04x}, then {} bytes of variables", i.code.len(), i.org, i.bss.1),
            Built::Elf(i) => {
                let [c, d, b] = i.data;
                write!(f, "{} bytes of code, {} of constants and variables, then {b} bytes of variables", i.sizes.iter().map(|s| s.1).sum::<usize>(), c + d)
            }
        }
    }
}
/// Notes about the program, each once.
pub fn show_notes(p: &crate::ir::Program, said: &mut Vec<String>) {
    for n in &p.notes {
        let n = n.to_string();
        if !said.contains(&n) {
            eprintln!("note: {n}");
            said.push(n)
        }
    }
}
/// The source folders of a project and of what it depends on.
fn add(dir: &Path, s: &Settings, dirs: &mut Vec<PathBuf>, open: &mut Vec<PathBuf>) -> R<()> {
    let src = dir.join("src");
    if open.contains(&src) {
        return Err(format!("projects cannot depend on each other in a circle ({})", dir.display()));
    }
    if dirs.contains(&src) {
        return Ok(());
    }
    dirs.push(src.clone());
    open.push(src);
    for (n, p) in &s.deps {
        let d = fs::canonicalize(dir.join(p)).map_err(|e| format!("{}: [deps] {n}: {p}: {e}", dir.join(FILE).display()))?;
        let t = settings(&text(&d.join(FILE))?).map_err(|e| format!("{}: {e}", d.join(FILE).display()))?;
        if t.name != *n {
            return Err(format!("{}: [deps] {n}: the project there is called '{}'", dir.join(FILE).display(), t.name));
        }
        if t.target != s.target {
            return Err(format!("{}: [deps] {n} is for the target '{}', not '{}'", dir.join(FILE).display(), t.target, s.target));
        }
        add(&d, &t, dirs, open)?
    }
    open.pop();
    Ok(())
}
/// Make a new project folder.
pub fn new(dir: &Path, t: &Target) -> R<()> {
    let name = dir.file_name().and_then(|n| n.to_str()).ok_or("a project needs a name")?;
    let conf = format!("name = \"{name}\"\ntarget = \"{}\"\n\n[deps]\n", t.name);
    settings(&conf)?;
    if dir.exists() {
        return Err(format!("{} is there already", dir.display()));
    }
    let put = |p: &str, t: &str| fs::write(dir.join(p), t).map_err(|e| format!("{p}: {e}"));
    fs::create_dir_all(dir.join("src")).map_err(|e| format!("{}: {e}", dir.display()))?;
    put(FILE, &conf)?;
    put("src/main.ku", "use con\n\nfn double(n: u16) -> u16 { return n * 2 }\n\nfn main() {\n    con.write(\"Hello from ku: \")\n    con.putn(double(21))\n    con.putc('\\n')\n}\n\nfn test_double() -> bool { return double(21) == 42 }\n")
}
