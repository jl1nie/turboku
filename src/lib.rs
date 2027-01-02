//! ku (working name): a small, type-inferred language compiled to native 6809 code.
pub mod asm;
pub mod ast;
mod bounds;
mod chain;
pub mod codegen;
pub mod fuzix;
pub mod inline;
pub mod interp;
pub mod ir;
pub mod irfile;
pub mod lexer;
pub mod link;
pub mod m68k;
pub mod machine;
pub mod modules;
pub mod project;
mod fill;
mod moves;
mod prepare;
mod whole;
pub mod opt;
pub mod parts;
pub mod os9;
pub mod parser;
pub mod peephole;
pub mod run;
pub mod screen;
pub mod runtime;
pub mod safe;
pub mod sema;
pub mod text;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error {
    pub line: u32,
    pub msg: String,
    pub file: Option<std::rc::Rc<str>>,
    /// Mistakes in other functions.
    pub more: Vec<Error>,
    /// Which of the eight rules it is against, if it is against one; 0: whether it is cannot be told.
    pub rule: Option<u8>,
}
impl Error {
    /// Say where, unless that is known already.
    pub fn in_file(mut self, f: &str) -> Error {
        self.file.get_or_insert_with(|| f.into());
        self.more = self.more.into_iter().map(|e| e.in_file(f)).collect();
        self
    }
    /// The first ten, those of one file by their lines; nothing to say without any.
    pub fn all(mut l: Vec<Error>) -> Res<()> {
        if !safe::asked::on() {
            l.truncate(10)
        }
        let files: Vec<_> = l.iter().map(|e| e.file.clone()).collect();
        l.sort_by_key(|e| (files.iter().position(|f| *f == e.file), e.line));
        l.dedup();
        if l.is_empty() {
            return Ok(());
        }
        let mut e = l.remove(0);
        e.more = l;
        Err(e)
    }
}
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.file {
            Some(n) if !n.is_empty() && self.line != 0 => write!(f, "{n}:{}: {}", self.line, self.msg),
            Some(n) if !n.is_empty() => write!(f, "{n}: {}", self.msg),
            _ if self.line == 0 => write!(f, "{}", self.msg),
            _ => write!(f, "line {}: {}", self.line, self.msg),
        }?;
        self.more.iter().try_for_each(|e| write!(f, "\n{e}"))
    }
}
impl std::error::Error for Error {}
pub type Res<T> = Result<T, Error>;
pub fn err<T>(line: u32, msg: impl Into<String>) -> Res<T> {
    Err(Error { line, msg: msg.into(), file: None, more: vec![], rule: None })
}

const PRELUDE: &str = "enum Option<T> { None, Some(T) }\nenum Result<T, E> { Ok(T), Err(E) }\n\
    struct Error { text: []u8, code: u16 }\n\
    struct T2<A, B> { a: A, b: B }\nstruct T3<A, B, C> { a: A, b: B, c: C }\nstruct T4<A, B, C, D> { a: A, b: B, c: C, d: D }\n";

/// The struct behind (a, b).
pub fn tuple(n: usize) -> String {
    format!("({n})")
}
/// Check the files of a program, already in order.
pub fn check(mods: &[modules::Module]) -> Res<ir::Program> {
    check_with(mods, codegen::Range::Open)
}
/// What the rules of safety saw in each function, as text (src/safe/shown.rs), and the program or its first mistake:
/// for the tests.
pub fn shown(mods: &[modules::Module]) -> (Res<ir::Program>, String) {
    safe::shown::show(|| check(mods))
}
/// The typed trees of a program, as text (src/safe/trees.rs), and its first mistake, if that is against the eight rules:
/// for the tests.
pub fn trees(mods: &[modules::Module]) -> (Res<ir::Program>, String) {
    safe::trees::show(|| check(mods))
}
/// What the eight rules say of a program (src/safe/asked.rs).
pub fn judged(mods: &[modules::Module]) -> safe::asked::Judged {
    judged_for(mods, &machine::M6809)
}
/// They say the same for every processor, but for what is wrong with a size.
pub fn judged_for(mods: &[modules::Module], machine: &'static machine::Machine) -> safe::asked::Judged {
    safe::asked::judged(|| check_for(mods, codegen::Range::Open, machine))
}
pub fn check_with(mods: &[modules::Module], range: codegen::Range) -> Res<ir::Program> {
    Ok(check_for(mods, range, &machine::M6809)?.0)
}
/// For one of the processors: see `sema::check`.
pub fn check_for(mods: &[modules::Module], range: codegen::Range, machine: &'static machine::Machine) -> Res<(ir::Program, Vec<m68k::code::Func>)> {
    let mut prog = modules::join(mods)?;
    let own: Vec<&str> = prog.iter().filter_map(|t| match &t.item {
        ast::Item::Enum { name, .. } | ast::Item::Struct { name, .. } => Some(name.as_str()),
        _ => None,
    }).collect();
    // The standard types, unless the program has its own.
    let mut std = parser::parse(lexer::lex(PRELUDE)?)?.1;
    for t in &mut std {
        t.module = usize::MAX;
        // Tuples are structs with names that nobody else can write.
        if let ast::Item::Struct { name, fields, .. } = &mut t.item
            && name != "Error"
        {
            *name = tuple(fields.len());
            for (i, f) in fields.iter_mut().enumerate() {
                f.0 = i.to_string()
            }
        }
    }
    std.retain(|t| !matches!(&t.item, ast::Item::Enum { name, .. } | ast::Item::Struct { name, .. } if own.contains(&name.as_str())));
    prog.append(&mut std);
    sema::check(&prog, range, machine).or_else(|e| {
        // Not when it is only in what comes with ku and is not used: the ku version does not read that.
        let n = prog.len();
        prog.retain(|t| !t.idle);
        if prog.len() == n { Err(e) } else { sema::check(&prog, range, machine) }
    })
}
/// Parse and check a source text of one file, with the files of the board.
pub fn front(src: &str) -> Res<ir::Program> {
    front_for(src, &project::TARGETS[0])
}
pub fn front_for(src: &str, t: &'static project::Target) -> Res<ir::Program> {
    front_with(src, codegen::Range::Open, t)
}
pub fn front_with(src: &str, range: codegen::Range, t: &'static project::Target) -> Res<ir::Program> {
    check_with(&modules::load("", src, &modules::Places { target: t.files, ..Default::default() })?, range)
}
/// Compile a source text to a linked image.
pub fn compile(src: &str, opt: &codegen::Options) -> Res<link::Image> {
    compile_for(src, opt, &project::TARGETS[0])
}
pub fn compile_for(src: &str, opt: &codegen::Options, t: &'static project::Target) -> Res<link::Image> {
    link::build(&front_with(src, opt.range, t)?, opt, t)
}

/// What runs a program for the debugger of tku.
pub fn debug() -> Result<Vec<u8>, String> {
    Ok(text::assemble(&text::parse(include_str!("../targets/fuzix/debug.s"), "debug")?, 0, &Default::default())?.code)
}
/// The compiler written in ku for NetBSD/m68k: the same, with the stages that make its programs.
pub fn kit68(to: &std::path::Path) -> Result<(), String> {
    let home = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let bad = |e: std::io::Error| e.to_string();
    std::fs::create_dir_all(to.join("lib")).map_err(bad)?;
    let t = project::target("netbsd")?;
    // They make themselves of these.
    m68k::own::write(home, &to.join("self"))?;
    for (d, n) in [("ku", "ku"), ("lex", "ku-lex"), ("decl", "ku-decl"), ("parse", "ku-parse"), ("tree", "ku-tree"), ("borrow", "ku-borrow"), ("code", "ku-code"), ("elf", "ku-elf"), ("list", "ku-list")] {
        let p = project::Project::open_for(&to.join("self").join(d), Some(t))?;
        std::fs::write(to.join(n), p.made(&codegen::Options::default())?.bytes()).map_err(bad)?
    }
    for (n, text) in t.files.iter().filter(|f| !f.0.ends_with(".s")) {
        std::fs::write(to.join("lib").join(format!("{n}.ku")), text).map_err(bad)?
    }
    for d in ["self/lib", "lib"] {
        for e in std::fs::read_dir(home.join(d)).map_err(bad)? {
            let p = e.map_err(bad)?.path();
            if p.extension().is_some_and(|e| e == "ku") {
                std::fs::copy(&p, to.join("lib").join(p.file_name().unwrap())).map_err(bad)?;
            }
        }
    }
    std::fs::write(to.join("parts"), m68k::parts::file()).map_err(bad)
}
/// The compiler written in ku for FUZIX: `ku`, its stages, the routines in assembly and the
/// files that every program can use, in one folder.
pub fn kit(to: &std::path::Path) -> Result<(), String> {
    let home = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let bad = |e: std::io::Error| e.to_string();
    std::fs::create_dir_all(to.join("lib")).map_err(bad)?;
    let o = codegen::Options { inline: codegen::Inline::Small, size: 30.0, ..Default::default() };
    for (d, n) in [("ku", "ku"), ("lex", "ku-lex"), ("decl", "ku-decl"), ("parse", "ku-parse"), ("tree", "ku-tree"), ("borrow", "ku-borrow"), ("lower", "ku-lower"), ("opt", "ku-opt"), ("gen", "ku-gen"), ("gen2", "ku-gen2"), ("cache", "ku-cache"), ("link", "ku-link"), ("list", "ku-list"), ("pack", "ku-pack")] {
        std::fs::write(to.join(n), project::Project::open(&home.join("self").join(d))?.build(&o)?.code).map_err(bad)?
    }
    for d in ["self/lib", "targets/fuzix", "lib"] {
        for e in std::fs::read_dir(home.join(d)).map_err(bad)? {
            let p = e.map_err(bad)?.path();
            if p.extension().is_some_and(|e| e == "ku") {
                std::fs::copy(&p, to.join("lib").join(p.file_name().unwrap())).map_err(bad)?;
            }
        }
    }
    std::fs::write(to.join("parts"), parts::file(&parts::ours())).map_err(bad)?;
    std::fs::write(to.join("ku-debug"), debug()?).map_err(bad)?;
    // The library made ahead, by the compiler that is there now.
    let ku = link::Image::fuzix(std::fs::read(to.join("ku")).map_err(bad)?);
    let mut w = fuzix::World::new(fuzix::Disk::Folder(to.into()), b"");
    let e = w.run(&ku, None, &["ku", "-l", "-L", "."], 8_000_000_000)?;
    if e.b != 0 { Err(format!("the library: {}", String::from_utf8_lossy(&e.said))) } else { Ok(()) }
}
