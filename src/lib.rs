//! ku (working name): a small, type-inferred language compiled to native 6809 code.
pub mod asm;
pub mod ast;
mod chain;
pub mod codegen;
pub mod fuzix;
pub mod inline;
pub mod interp;
pub mod ir;
pub mod irfile;
pub mod lexer;
pub mod link;
pub mod modules;
pub mod project;
mod moves;
pub mod opt;
pub mod parts;
pub mod parser;
pub mod peephole;
pub mod run;
pub mod runtime;
pub mod sema;
pub mod text;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error {
    pub line: u32,
    pub msg: String,
    pub file: Option<std::rc::Rc<str>>,
}
impl Error {
    /// Say where, unless that is known already.
    pub fn in_file(mut self, f: &str) -> Error {
        self.file.get_or_insert_with(|| f.into());
        self
    }
}
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.file {
            Some(n) if !n.is_empty() && self.line != 0 => write!(f, "{n}:{}: {}", self.line, self.msg),
            Some(n) if !n.is_empty() => write!(f, "{n}: {}", self.msg),
            _ if self.line == 0 => write!(f, "{}", self.msg),
            _ => write!(f, "line {}: {}", self.line, self.msg),
        }
    }
}
impl std::error::Error for Error {}
pub type Res<T> = Result<T, Error>;
pub fn err<T>(line: u32, msg: impl Into<String>) -> Res<T> {
    Err(Error { line, msg: msg.into(), file: None })
}

const PRELUDE: &str = "enum Option<T> { None, Some(T) }\nenum Result<T, E> { Ok(T), Err(E) }\n\
    struct Error { text: *u8 }\nvar errno: u16\n\
    struct T2<A, B> { a: A, b: B }\nstruct T3<A, B, C> { a: A, b: B, c: C }\nstruct T4<A, B, C, D> { a: A, b: B, c: C, d: D }\n";

/// The struct behind (a, b).
pub fn tuple(n: usize) -> String {
    format!("({n})")
}
/// Check the files of a program, already in order.
pub fn check(mods: &[modules::Module]) -> Res<ir::Program> {
    let mut prog = modules::join(mods)?;
    let own: Vec<&str> = prog.iter().filter_map(|t| match &t.item {
        ast::Item::Enum { name, .. } | ast::Item::Struct { name, .. } => Some(name.as_str()),
        _ => None,
    }).collect();
    // The standard types, unless the program has its own.
    let mut std = parser::parse(lexer::lex(PRELUDE)?)?.1;
    std.retain(|t| !matches!(&t.item, ast::Item::Enum { name, .. } | ast::Item::Struct { name, .. } if own.contains(&name.as_str())));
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
    prog.append(&mut std);
    sema::check(&prog)
}
/// Parse and check a source text of one file, with the files of the board.
pub fn front(src: &str) -> Res<ir::Program> {
    front_for(src, &project::TARGETS[0])
}
pub fn front_for(src: &str, t: &'static project::Target) -> Res<ir::Program> {
    check(&modules::load("", src, &modules::Places { target: t.files, ..Default::default() })?)
}
/// Compile a source text to a linked image.
pub fn compile(src: &str, opt: &codegen::Options) -> Res<link::Image> {
    compile_for(src, opt, &project::TARGETS[0])
}
pub fn compile_for(src: &str, opt: &codegen::Options, t: &'static project::Target) -> Res<link::Image> {
    link::build(&front_for(src, t)?, opt, t)
}

/// The compiler written in ku for FUZIX: `ku`, its stages, the routines in assembly and the
/// files that every program can use, in one folder.
pub fn kit(to: &std::path::Path) -> Result<(), String> {
    let home = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let bad = |e: std::io::Error| e.to_string();
    std::fs::create_dir_all(to.join("lib")).map_err(bad)?;
    let o = codegen::Options { inline: codegen::Inline::Off, size: 30.0, ..Default::default() };
    for (d, n) in [("ku", "ku"), ("scan", "ku0"), ("front", "ku1"), ("low", "ku6"), ("middle", "ku3"), ("back", "ku2"), ("best", "ku4"), ("link", "ku5")] {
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
    let sys = include_str!("../targets/fuzix/os.s").split_once("sys:").unwrap().1;
    std::fs::write(to.join("parts"), parts::file(&[("os.sys".into(), sys.into())])).map_err(bad)
}
