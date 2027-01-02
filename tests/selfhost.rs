//! The compiler written in ku (self/), running on the imitated FUZIX, stage by stage: its
//! programs do what those of the compiler written in Rust do.
use ku::codegen::{Inline, Options};
use ku::fuzix::{Disk, World};
use ku::link::Image;
use ku::project::{self, Project};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::OnceLock;
#[path = "common/device.rs"]
mod device;
#[path = "common/rules.rs"]
mod rules;
#[path = "common/programs.rs"]
mod programs;
#[path = "common/long.rs"]
mod long;
#[path = "common/limits.rs"]
mod limits;
#[path = "common/stack.rs"]
mod stack;
#[path = "common/closures.rs"]
mod closures;
#[path = "common/owned.rs"]
mod owned;
#[path = "common/collections.rs"]
mod collections;
#[path = "common/chains.rs"]
mod chains;
#[path = "common/options.rs"]
mod options;
#[path = "common/lives.rs"]
mod lives;
#[path = "common/ranges.rs"]
mod ranges;
#[path = "common/touch.rs"]
mod touch;
#[path = "common/views.rs"]
mod views;
#[path = "common/nodes.rs"]
mod nodes;
#[path = "common/interrupts.rs"]
mod interrupts;
#[path = "common/marks.rs"]
mod marks;

fn home() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}
fn small() -> Options {
    Options { inline: Inline::Small, size: 30.0, ..Options::default() }
}
/// What is written in assembly.
fn texts() -> std::collections::HashMap<String, std::rc::Rc<str>> {
    ku::parts::ours().into_iter().collect()
}
/// From source files to the file between the stages, and from there to a program.
/// `opt` makes programs level and may be left out.
struct Stages {
    cache: Image,
    lex: Image,
    decl: Image,
    parse: Image,
    tree: Image,
    borrow: Image,
    lower: Image,
    opt: Image,
    gen1: Image,
    /// In place of `gen` at -O2.
    gen2: Image,
    link: Image,
    list: Image,
}
/// The compiler, and the files it needs.
fn compiler() -> &'static (Stages, BTreeMap<String, Vec<u8>>) {
    static C: OnceLock<(Stages, BTreeMap<String, Vec<u8>>)> = OnceLock::new();
    C.get_or_init(|| {
        let stage = |n: &str| Image::fuzix(Project::open(&home().join("self").join(n)).unwrap().build(&small()).unwrap().code);
        let mut d = BTreeMap::new();
        for f in ["self/lib", "targets/fuzix", "lib"] {
            for e in std::fs::read_dir(home().join(f)).unwrap() {
                let p = e.unwrap().path();
                if p.extension().is_some_and(|e| e == "ku") {
                    d.insert(format!("lib/{}", p.file_name().unwrap().to_str().unwrap()), std::fs::read(&p).unwrap());
                }
            }
        }
        d.insert("lib/parts".into(), ku::parts::file(&texts().into_iter().collect::<Vec<_>>()));
        (Stages { lex: stage("lex"), decl: stage("decl"), parse: stage("parse"), tree: stage("tree"), borrow: stage("borrow"), lower: stage("lower"), opt: stage("opt"), gen1: stage("gen"), gen2: stage("gen2"), link: stage("link"), cache: stage("cache"), list: stage("list") }, d)
    })
}
fn step(i: &Image, d: BTreeMap<String, Vec<u8>>, args: &[&str]) -> Result<BTreeMap<String, Vec<u8>>, String> {
    step_said(i, d, args).map(|r| r.0)
}
fn step_said(i: &Image, d: BTreeMap<String, Vec<u8>>, args: &[&str]) -> Result<(BTreeMap<String, Vec<u8>>, String), String> {
    let mut w = World::new(Disk::Memory(d), b"");
    // Only stages that say where are watched.
    w.fences = true;
    let e = w.run(i, None, args, 8_000_000_000).map_err(|e| format!("{}: {e}", args[0]))?;
    let Disk::Memory(d) = w.disk else { unreachable!() };
    let said = String::from_utf8_lossy(&e.said).into_owned();
    if e.b != 0 { Err(said) } else { Ok((d, said)) }
}
/// What the stages look for on the way: ku-list shows the mistakes, and ku-decl looks how large ku-parse
/// and ku-tree are, whose memory lies behind them.
fn beside(c: &Stages, d: &mut BTreeMap<String, Vec<u8>>, folder: &str) {
    for (n, i) in [("ku-list", &c.list), ("ku-parse", &c.parse), ("ku-tree", &c.tree)] { d.insert(format!("{folder}{n}"), i.code.clone()); }
}
/// Compile files with a compiler for FUZIX: the program, or what it says.
fn with(c: &Stages, files: &[(&str, &str)], level: u8) -> Result<Image, String> {
    with_tree(c, files, level).map(|r| r.0)
}
fn with_tree(c: &Stages, files: &[(&str, &str)], level: u8) -> Result<(Image, Vec<u8>), String> {
    with_free(c, files, level).map(|r| (r.0, r.1))
}
/// Also how many bytes each stage had left when it was shortest.
fn with_free(c: &Stages, files: &[(&str, &str)], level: u8) -> Result<(Image, Vec<u8>, Vec<(&'static str, usize)>), String> {
    let mut d = compiler().1.clone();
    let mut parts = texts();
    for (n, t) in files {
        let Some(m) = n.strip_suffix(".s") else {
            d.insert(format!("src/{n}.ku"), t.as_bytes().to_vec());
            continue;
        };
        for l in t.lines().filter_map(|l| l.split_once(':')).filter(|l| l.0.starts_with(|c: char| c.is_ascii_alphabetic())) {
            parts.insert(format!("{m}.{}", l.0), ku::modules::part(t, l.0).unwrap().into());
        }
    }
    if parts.len() > texts().len() { d.insert("lib/parts".into(), ku::parts::file(&parts.into_iter().collect::<Vec<_>>())); }
    let mut free = vec![];
    let mut stage = |i: &Image, d, args: &[&'static str]| {
        let (d, said) = step_said(i, d, args)?;
        free.push((args[0], said.split(' ').next().unwrap().parse().map_err(|_| said.clone())?));
        Ok::<_, String>(d)
    };
    beside(c, &mut d, "");
    let (d, said) = step_said(&c.lex, d, &["ku-lex", "out.j", files[0].0, "src", "lib"])?;
    let first = said.split(' ').next().unwrap().parse().map_err(|_| said.clone())?;
    let d = stage(&c.decl, d, &["ku-decl", "out.j", "out.k0", "out.k"])?;
    let d = stage(&c.parse, d, &["ku-parse", "out.k0", "out.j", "out.kr", "out.k"])?;
    let d = stage(&c.tree, d, &["ku-tree", "out.kr", "out.j", "out.k0", "out.k"])?;
    let d = stage(&c.borrow, d, &["ku-borrow", "out.kr", "out.j", "out.k0", "out.k"])?;
    let d = stage(&c.lower, d, &["ku-lower", "out.k0", "out.k"])?;
    let (d, k) = if level > 0 { (stage(&c.opt, d, &["ku-opt", "out.k", "out.k3"])?, "out.k3") } else { (d, "out.k") };
    let d = if level > 1 { stage(&c.gen2, d, &["ku-gen2", k, "out"])? } else { stage(&c.gen1, d, &["ku-gen", k, "out"])? };
    free.push(("ku-lex", first));
    let mut d = step(&c.link, d, &["ku-link", "out", "lib/parts"])?;
    assert!(!d.contains_key("out.t") && !d.contains_key("out.r") && !d.contains_key("out.s"));
    Ok((Image::fuzix(d.remove("out").unwrap()), d.remove("out.k").unwrap(), free))
}
/// Looks at everything in `main` and what it uses, as with -c, and makes no program.
fn all_of_it(c: &Stages, files: &[(&str, &str)]) -> Result<(), String> {
    let mut d = compiler().1.clone();
    for (n, t) in files { d.insert(format!("src/{n}.ku"), t.as_bytes().to_vec()); }
    beside(c, &mut d, "");
    let d = step(&c.lex, d, &["ku-lex", "out.j", "main", "src", "lib"])?;
    let d = step(&c.decl, d, &["ku-decl", "out.j", "out.k0", "out.k"])?;
    let d = step(&c.parse, d, &["ku-parse", "out.k0", "out.j", "out.kr", "out.k", "-c"])?;
    let d = step(&c.tree, d, &["ku-tree", "out.kr", "out.j", "out.k0", "out.k"])?;
    let d = step(&c.borrow, d, &["ku-borrow", "out.kr", "out.j", "out.k0", "out.k"])?;
    step(&c.lower, d, &["ku-lower", "out.k0", "out.k"]).map(|_| ())
}
fn run(i: &Image, args: &[&str]) -> Result<(u8, String), String> {
    World::default().run(i, None, args, 60_000_000).map(|e| (e.b, String::from_utf8_lossy(&e.said).into_owned()))
}
fn same(name: &str, src: &str, args: &[&str]) {
    let r = ku::compile_for(src, &small(), project::target("fuzix").unwrap()).unwrap();
    for level in [0, 1, 2] {
        let i = with(&compiler().0, &[(name, src)], level).unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(run(&i, args), run(&r, args), "{name}")
    }
}
#[test]
fn examples() {
    for f in ["hello", "files", "copy"] {
        same(f, &std::fs::read_to_string(home().join(format!("examples/{f}.ku"))).unwrap(), &["x"])
    }
    let slope = std::fs::read_to_string(home().join("examples/slope/src/main.ku")).unwrap();
    let files = [("slope", &*slope)];
    for level in [0, 1, 2] {
        let i = with(&compiler().0, &files, level).unwrap();
        assert!(run(&i, &["x"]).unwrap().1.starts_with("3*x+4 -> 3\n"))
    }
}
/// What is left of a division is in X already when it goes there, and right wherever it goes.
#[test]
fn what_is_left_stays_in_x() {
    let gcd = "fn gcd(a: u16, b: u16) -> u16 {
    if b == 0 { return a }
    return gcd(b, a % b)
}
";
    let hello = std::fs::read_to_string(home().join("examples/hello.ku")).unwrap();
    assert!(hello.contains(gcd));
    let l = listing("hello", &[("hello", &hello)], 2);
    let of = &l[l.find("\ngcd:").unwrap()..];
    let of = &of[..of.find("puls").unwrap()];
    assert!(of.contains("__div16") && !of.contains("x,d") && !of.contains("d,x"), "{of}");
    let src = format!("use con
var g: u16
{gcd}fn left(a: i16, b: i16) -> i16 {{ return a % b }}
fn pair(a: u16, b: u16) -> u16 {{ return a * 3 + b }}
fn signed(a: i16, b: i16) -> i16 {{ return b - a }}
fn all(mut a: u16, b: u16, p: []u16) -> u16 {{
    var r = pair(a % b, a % b) + pair(b, a % b) + pair(a % b, b)
    g = a % b
    r += g + p[a % b & 7]
    if a % b > 5 {{ r += a % b }}
    a = a % b
    return r + pair(b, a) + pair(a / b, a % b)
}}
let t: [8]u16 = [3, 1, 4, 1, 5, 9, 2, 6]
fn main() {{
    con.putn(gcd(1071, 462))
    for i in 1..40 {{
        let a = i * 1777
        let b = i * 37 % 700 + 1
        con.putn(all(a, b, &t))
        con.putn(all(b, a, &t))
        con.putn(left(a as i16, 7 - i as i16 * 50) as u16)
        con.putn(signed(i as i16, a as i16 % (b as i16)) as u16)
    }}
}}
");
    same("left", &src, &["x"])
}
/// `n / k` and then `n % k` is one division, as long as nothing in between changes them.
#[test]
fn one_division_gives_both() {
    let src = "use con
var g: u16 = 7
fn once(n: u16, k: u16) -> u16 {
    let q = n / k
    return (n % k) * 5 + q
}
fn signed(n: i16, k: i16) -> i16 {
    let q = n / k
    return (n % k) * 5 + q
}
fn changed(mut n: u16, mut k: u16) -> u16 {
    var q = n / k
    n += 3
    q += n % k
    q += n / k
    k += 1
    return q * 3 + n % k
}
fn other() -> u16 {
    g += 5
    return g
}
fn in_memory(k: u16) -> u16 {
    var q = g / k
    g = q + 1000
    q += g % k
    q += g / k
    q += other()
    return q + g % k
}
fn joined(n: u16, k: u16, b: bool) -> u16 {
    var q = 0
    if b { q = n / k } else { q = k / (n + 1) }
    return q + n % k
}
fn main() {
    for i in 1..40 {
        let n = i * 1777
        let k = i * 37 % 700 + 1
        con.putn(once(n, k))
        con.putn(signed(n as i16, 7 - i as i16 * 50) as u16)
        con.putn(changed(n, k))
        con.putn(once(k, i) + signed(k as i16, i as i16) as u16)
        con.putn(in_memory(k))
        con.putn(joined(n, k, i & 1 == 0))
        print(\"{n / 10}.{n % 10}\\n\")
    }
}
";
    let l = listing("own", &[("own", src)], 2);
    let of = &l[l.find("\ncon.putn:").unwrap()..];
    let of = &of[..of.find("\n\n").unwrap()];
    assert_eq!(of.matches("__div16").count(), 1, "{of}");
    // `signed` stands in both places where it is called.
    assert_eq!(l.matches("jsr   __divs16").count(), 2, "{l}");
    same("own", src, &["x"])
}
/// A byte by a number that is known is a product: every number, with every byte.
#[test]
fn bytes_by_every_number() {
    const PARTS: usize = 8;
    std::thread::scope(|t| {
        for part in 0..PARTS {
            t.spawn(move || {
                let (mut src, mut want) = ("use con\nvar g: [2]u8\nfn two(k: u8) -> u8 { return k ^ 0x5a }\n".to_string(), String::new());
                let mut main = "fn main() {\n".to_string();
                for d in (2..256u16).filter(|d| *d as usize % PARTS == part) {
                    // From a register or the stack, from memory, and from something worked out.
                    main += &format!("    by{d}()\n");
                    src += &format!("fn by{d}() {{\n    var h: u16 = 0\n    for i in 0..256 {{\n        let a = u8(i)\n        g[1] = a\n        h = h * 3 + u16(a / {d}) * 7 + u16(a % {d})\n        h = h * 3 + u16(g[1] % {d})\n        h = h * 3 + u16((a ^ 0x5a) % {d}) + u16(two(a) / {d})\n    }}\n    con.putn(h)\n    con.putc(' ')\n}}\n");
                    let mut h: u16 = 0;
                    for a in 0..256u16 {
                        h = h.wrapping_mul(3).wrapping_add(a / d * 7 + a % d);
                        h = h.wrapping_mul(3).wrapping_add(a % d);
                        h = h.wrapping_mul(3).wrapping_add((a ^ 0x5a) % d + (a ^ 0x5a) / d);
                    }
                    want += &format!("{h} ");
                }
                src += &(main + "}\n");
                let of = |i: Image| World::default().run(&i, None, &["x"], 400_000_000).map(|e| String::from_utf8_lossy(&e.said).into_owned()).unwrap();
                let made = with(&compiler().0, &[("own", &src)], 2).unwrap();
                assert_eq!(of(made), want, "ku, part {part}");
                assert_eq!(of(ku::compile_for(&src, &small(), project::target("fuzix").unwrap()).unwrap()), want, "Rust, part {part}");
            });
        }
    });
}
/// What a call was given on the stack goes away together with the frame.
#[test]
fn a_return_gives_back_all_at_once() {
    let src = "use con
var g: u16
fn far(a: u16, b: u16, c: u16, d: u16) -> u16 {
    g = g * 3 + a
    g = g * 3 + b
    g = g * 3 + c
    g = g * 3 + d
    if g & 1 == 0 && d > 1 { g += far(b, c, a, d >> 1) }
    return g
}
fn none(a: u16) { far(a, 1, 2, 3) }
fn one(a: u16, b: u8) -> u16 { return far(a, u16(b), 5, a) }
fn kept(a: u16, b: u16) -> u16 {
    let x = far(b, a, 1, 1)
    let y = far(x, b, 2, a)
    return far(x, y, b, a)
}
fn early(a: u16, p: &mut u16) -> u16 {
    if a & 3 == 0 { return 9 }
    p.* += far(a, p.*, 7, 8)
    return far(p.*, a, p.*, 1)
}
fn main() {
    var z: u16 = 1
    for i in 1..30 {
        none(i)
        con.putn(one(i, u8(i)))
        con.putn(kept(i, g))
        con.putn(early(i, &mut z))
        none(z)
        con.putn(one(z, 3) + kept(z, i) + early(z, &mut z))
    }
}
";
    let l = listing("own", &[("own", src)], 2);
    let mut before = "";
    for i in l.lines().filter(|l| !l.starts_with(';')) {
        let op = i.split_whitespace().nth(3).unwrap_or("");
        assert!(op != "leas" || before != "leas", "{l}");
        before = op;
    }
    assert!(l.contains("leas"));
    same("own", src, &["x"])
}
/// How many cycles the processor takes for these bytes; nothing for data.
fn cycles(bytes: &str) -> String {
    let b: Vec<u8> = (0..bytes.len()).step_by(2).map(|k| u8::from_str_radix(&bytes[k..k + 2], 16).unwrap_or(0x70)).collect();
    if b.is_empty() { return String::new() }
    // Once with all flags clear and once with all set, for the jumps.
    let took = [0, 15].map(|cc| {
        let (mut m, mut cpu) = (ku::run::Ram::default(), rs6809::Cpu::default());
        m.0[0x200..0x200 + b.len()].copy_from_slice(&b);
        (cpu.pc, cpu.x, cpu.y, cpu.u, cpu.s) = (0x200, 0x4000, 0x5000, 0x6000, 0x7000);
        cpu.cc = cc.into();
        cpu.step(&mut m).unwrap();
        cpu.cycles
    });
    if took[0] == took[1] { took[0].to_string() } else { format!("{}/{}", took[0].min(took[1]), took[0].max(took[1])) }
}
/// All that is there after the stages up to ku-list: the listing is out.lst.
fn listed(name: &str, files: &[(&str, &str)], level: u8) -> BTreeMap<String, Vec<u8>> {
    let c = &compiler().0;
    let mut d = compiler().1.clone();
    for (n, t) in files {
        d.insert(format!("src/{n}.ku"), t.as_bytes().to_vec());
    }
    beside(c, &mut d, "");
    let d = step(&c.lex, d, &["ku-lex", "out.j", files[0].0, "src", "lib"]).unwrap();
    let d = step(&c.decl, d, &["ku-decl", "out.j", "out.k0", "out.k"]).unwrap();
    let d = step(&c.parse, d, &["ku-parse", "out.k0", "out.j", "out.kr", "out.k"]).unwrap();
    let d = step(&c.tree, d, &["ku-tree", "out.kr", "out.j", "out.k0", "out.k"]).unwrap();
    let d = step(&c.borrow, d, &["ku-borrow", "out.kr", "out.j", "out.k0", "out.k"]).unwrap();
    let d = step(&c.lower, d, &["ku-lower", "out.k0", "out.k", "-S"]).unwrap();
    let (d, k) = if level > 0 { (step(&c.opt, d, &["ku-opt", "out.k", "out.k3"]).unwrap(), "out.k3") } else { (d, "out.k") };
    let d = step(if level > 1 { &c.gen2 } else { &c.gen1 }, d, &["ku-gen", k, "out"]).unwrap();
    step(&c.list, d, &["ku-list", k, "out", "lib/parts", files[0].0]).unwrap_or_else(|e| panic!("{name} -O{level}: {e}"))
}
/// What ku-list writes, read by an assembler that knows nothing of it, gives the bytes of the program.
/// Only the addresses that it does not know, "....", are not compared.
fn listing(name: &str, files: &[(&str, &str)], level: u8) -> String {
    let c = &compiler().0;
    let d = listed(name, files, level);
    let text = String::from_utf8(d["out.lst"].clone()).unwrap();
    let d = step(&c.link, d, &["ku-link", "out", "lib/parts"]).unwrap();
    let code = &d["out"];
    assert!(*code == with(c, files, level).unwrap().code, "{name} -O{level}: another program with -S");
    // The columns with the address and the bytes, and the rest as a source.
    let (mut source, mut known, mut first, mut lines) = (String::new(), vec![], None, 0);
    let mut given = std::collections::HashMap::new();
    for l in text.lines() {
        if let Some((n, _)) = l.split_once(':').filter(|r| r.1.contains(" rmb ")) {
            given.insert(n.to_string(), 0);
        } else if let Some(l) = l.strip_prefix("; ") {
            // A line of a source that has something in it.
            let (f, n) = l.split_once(".ku:").unwrap();
            if let Some((_, t)) = files.iter().find(|x| x.0 == f) {
                let t = t.lines().nth(n.trim_end_matches(" -").parse::<usize>().unwrap() - 1).unwrap().trim();
                assert!(!t.is_empty() && !t.starts_with("//") && !t.starts_with("}\n"), "{name} -O{level}: {l}");
                lines += 1
            }
        } else if l.is_empty() || l.ends_with(':') && !l.contains(' ') {
            source += &format!("{l}\n")
        } else {
            let at = usize::from_str_radix(&l[..4], 16).unwrap();
            assert_eq!(at, *first.get_or_insert(at) + source_size(&known), "{name} -O{level}: {l}");
            known.push((l.to_string(), l[5..16].trim().to_string(), l[20..].to_string()));
            assert_eq!(l[16..20].trim(), if l[20..].starts_with("fdb") { String::new() } else { cycles(l[5..16].trim()) }, "{name} -O{level}: {l}");
            // The assembler would make a short `bra` of a `jmp`; `jsr` is as long as that is.
            // A long branch may just about be a short one there: that is looked at here.
            let (op, to) = (&l[20..], l.get(26..).unwrap_or("").trim());
            if op.starts_with("lb") {
                let end = at + l[5..16].trim().len() / 2;
                let far = u16::from_str_radix(&l[5..16].trim()[l[5..16].trim().len() - 4..], 16).unwrap();
                assert!(!to.starts_with('l') || to.len() != 5 || to == format!("l{:04x}", (end as u16).wrapping_add(far)), "{l}");
                for k in (0..l[5..16].trim().len()).step_by(2) {
                    source += &format!("  fcb ${}\n", &l[5 + k..7 + k])
                }
                continue;
            }
            source += &format!("  {}\n", if op.starts_with("jmp   [") { op.to_string() } else { op.replace("jmp   ", "jsr   ") });
        }
    }
    let items = ku::text::parse(&source, "x").unwrap();
    // Names that nobody says a place for are of the library in assembly.
    let made = loop {
        match ku::text::assemble(&items, first.unwrap() as u16, &given) {
            Ok(o) => break o,
            Err(e) => {
                let n = e.strip_prefix("undefined symbol ").unwrap_or_else(|| panic!("{name} -O{level}: {e}"));
                assert!(given.insert(n.split('+').next().unwrap().to_string(), 0).is_none(), "{name}: {e}");
            }
        }
    };
    // The first one that is longer or shorter there.
    let mut at = first.unwrap();
    let there: Vec<usize> = made.lines.iter().filter(|l| !l.1.is_empty()).map(|l| l.0 as usize).collect();
    for k in &known {
        assert!(there.contains(&at), "{name} -O{level}: the one before {} has another length", k.0);
        at += source_size(std::slice::from_ref(k))
    }
    let mut at = first.unwrap();
    for (line, bytes, op) in &known {
        let n = source_size(&[(String::new(), bytes.clone(), op.clone())]);
        for i in 0..n {
            let shown = bytes.get(i * 2..i * 2 + 2);
            if shown != Some("..") {
                let have = code[at - 0x100 + i];
                if !(i == 0 && op.starts_with("jmp   ") && have == 0x7e && made.code[at - first.unwrap()] == 0xbd) {
                    assert_eq!(made.code[at - first.unwrap() + i], have, "{name} -O{level}: {line}")
                }
                if let Some(s) = shown {
                    assert_eq!(u8::from_str_radix(s, 16).unwrap(), have, "{name} -O{level}: {line}")
                }
            }
        }
        at += n
    }
    assert_eq!(made.code.len(), at - first.unwrap());
    assert!(lines > 5, "{name} -O{level}: {lines} lines");
    text
}
/// Data has no bytes in front, but as many numbers as it has bytes.
fn source_size(l: &[(String, String, String)]) -> usize {
    l.iter().map(|(_, bytes, op)| if !bytes.is_empty() { bytes.len() / 2 } else if op.starts_with("fdb") { 2 } else { op.split(';').next().unwrap().split(',').count() }).sum()
}
#[test]
fn listings_are_the_program() {
    let stages: Vec<(String, Vec<(String, String)>)> = ["list", "link", "opt"].map(|n| (n.to_string(), sources(n))).into();
    let read = |f: &str| std::fs::read_to_string(home().join(f)).unwrap();
    let own = "use con\nstruct P { x: u8, name: []u8 }\nlet two: [2]P = [P(1, \"one\"), P(2, \"a;b\\n\")]\nvar grid: [300]u8\nvar n: u32\nfn pick(k: u8) -> u16 {\n    return match k { 0 => 10, 1 => 21, 2 => 35, 3 => 41, 4 => 59, 5 => 60, 6 => 71, _ => 8 }\n}\nfn down(k: u8) -> u8 {\n    if k == 0 { return 0 }\n    return down(k - 1) + 1\n}\nfn main(args: [][]u8) {\n    for p in &two { con.write(p.name) }\n    grid[u16(args.len) + 7] = 3\n    n += 70000\n    con.putn(pick(u8(args.len)) + u16(grid[8]) + u16(down(9)))\n}\n";
    let all = [("own", own.to_string()), ("hello", read("examples/hello.ku")), ("files", read("examples/files.ku")), ("chip8", read("examples/chip8.ku")), ("reversi", read("examples/reversi.ku"))];
    std::thread::scope(|s| {
        for (n, f) in &stages {
            for level in [0, 1, 2] {
                s.spawn(move || listing(n, &f.iter().map(|(n, t)| (n.as_str(), t.as_str())).collect::<Vec<_>>(), level));
            }
        }
        for (n, t) in &all {
            for level in [0, 1, 2] {
                s.spawn(move || {
                    let l = listing(n, &[(n, t)], level);
                    assert!(l.contains("\nmain:\n"));
                    // The table of a match.
                    assert!(*n != "chip8" || level != 2 || l.contains(" fdb   l"));
                    if *n == "own" {
                        for k in [7, 10, 11, 14, 15, 16, 17] {
                            assert!(l.contains(&format!("; own.ku:{k}\n")) || level > 0 && k < 14, "{k} -O{level}\n{l}")
                        }
                        assert!(l.contains("grid:            rmb  300\n"), "{l}");
                    }
                });
            }
        }
    });
}
/// A program under the debugger does what it does without, and stops where statements begin.
#[test]
fn programs_under_the_debugger() {
    let kit = std::env::temp_dir().join(format!("ku-stop-{}", std::process::id()));
    ku::kit(&kit).unwrap();
    let ku = Image::fuzix(std::fs::read(kit.join("ku")).unwrap());
    let debug = Image::fuzix(std::fs::read(kit.join("ku-debug")).unwrap());
    let src = "use con
use str
var seen: u16
fn many(n: u16, to: []mut u8) -> u16 {
    if n == 0 { return 0 }
    to[n] = u8(n)
    seen += 1
    return n + many(n - 1, to)
}
fn wide(a: i32, b: u32) -> i32 { return a * 3 - (b / 7) as i32 }
fn pick(s: []u8) -> Option<u8> {
    for c in s { if c > 'm' { return Some(c) } }
    return None
}
fn twice(n: u16) -> u16 { return n + n }
fn less(n: u16) -> u16 { return n - 1 }
fn with(f: fn(u16) -> u16, n: u16) -> u16 { return f(n) }
fn name(n: u8) -> u8 {
    match n {
        0 => return 'a'
        1 => return 'b'
        2 => return 'c'
        3 => return 'd'
        4 => return 'e'
        _ => return '?'
    }
}
fn main() -> u8 {
    var b: [20]u8
    con.putn(many(19, &mut b))
    for i in 0..6 { con.putc(name(i)) }
    if let Some(c) = pick(\"abcxyz\") { con.putc(c) }
    if wide(-5, 70000) < 0 { con.write(\" less\") }
    var f = twice
    if seen > 3 { f = less }
    con.putn(with(f, seen))
    print(\" {seen} {b[3]}\\n\")
    return b[7]
}
";
    std::fs::write(kit.join("s.ku"), src).unwrap();
    let mut w = World::new(Disk::Folder(kit.clone()), b"");
    let order = |what: u8, at: &[u16]| {
        let mut v = vec![b'k', b'u', what, 0];
        (0..8).for_each(|i| v.extend(at.get(i).copied().unwrap_or(0).to_be_bytes()));
        v
    };
    for level in ["-O0", "-O1", "-O2"] {
        let e = w.run(&ku, None, &["ku", level, "-S", "-L", ".", "s.ku"], 8_000_000_000).unwrap();
        assert_eq!(e.b, 0, "{}", String::from_utf8_lossy(&e.said));
        let p = Image::fuzix(std::fs::read(kit.join("s")).unwrap());
        let alone = w.run(&p, None, &["s"], 100_000_000).unwrap();
        assert_eq!((String::from_utf8_lossy(&alone.said).as_ref(), alone.b), ("190abcde?x less18 19 3\n", 7));
        let dbg: Vec<u16> = std::fs::read(kit.join("s.dbg")).unwrap().chunks(2).map(|c| u16::from_be_bytes([c[0], c[1]])).collect();
        let places: Vec<u16> = dbg.windows(2).filter(|w| w[0] != 0 && w[1] != 0).map(|w| w[1]).collect();
        assert!(places.len() > 15, "{level} {dbg:x?}");
        // Where it stopped, and the stack there.
        let mut under = |orders: Vec<u8>| {
            w.guide = orders;
            let e = w.run(&debug, None, &["ku-debug", "s.dbg", "s"], 400_000_000).unwrap();
            // What the debugger is told comes between what the program writes.
            let (mut said, mut notes, mut k) = (vec![], vec![], 0);
            while k < e.said.len() {
                if e.said[k..].starts_with(&[27, 0, b'D']) {
                    notes.extend(&e.said[k..k + 17]);
                    k += 17
                } else {
                    said.push(e.said[k]);
                    k += 1
                }
            }
            assert_eq!((String::from_utf8_lossy(&said).as_ref(), e.b), ("190abcde?x less18 19 3\n", 7), "{level}");
            notes.chunks(17).map(|c| (u16::from_be_bytes([c[13], c[14]]), u16::from_be_bytes([c[15], c[16]]))).collect::<Vec<_>>()
        };
        // On to the end.
        assert!(under(order(0, &[])).is_empty());
        // Into everything: only statements, also inside of `many`, which calls itself.
        let all = under(order(2, &[]).repeat(5000));
        assert!(all.iter().all(|a| places.contains(&a.0)), "{level}");
        assert!(all.len() > 60, "{level}: {}", all.len());
        // Over calls it is always the same function: the stack stays where it is.
        let over = under(order(1, &[]).repeat(5000));
        assert!(over.len() >= 8 && over.len() < all.len() && over.iter().all(|a| a.1 == over[0].1), "{level} {over:x?}");
        // One place, as often as the steps came there; and all of them.
        let lst = std::fs::read_to_string(kit.join("s.lst")).unwrap();
        let mut no = vec![];
        let mut one = false;
        for l in lst.lines() {
            if l.starts_with("; ") { one = l.ends_with(" -") } else if one && l.as_bytes().get(4) == Some(&b' ') {
                no.push(u16::from_str_radix(&l[..4], 16).unwrap());
                one = false
            }
        }
        let places: Vec<u16> = places.into_iter().filter(|p| !no.contains(p)).collect();
        for p in &places {
            let n = all.iter().filter(|a| a.0 == *p).count();
            assert_eq!(under(order(0, &[*p]).repeat(5000)).len(), n, "{level} {p:x}");
        }
        for some in places.chunks(8) {
            let n = all.iter().filter(|a| some.contains(&a.0)).count();
            assert_eq!(under(order(0, some).repeat(5000)).len(), n, "{level} {some:x?}");
        }
    }
    std::fs::remove_dir_all(&kit).unwrap();
}
/// The end of an array with a fixed address is a number in the program: a loop compares with
/// that, and not with a word on the stack. There is a first turn, so it is not asked before that.
#[test]
fn ends_of_arrays_are_known() {
    let src = "use con
struct P { a: u8, b: u16 }
let ways: [8]i8 = [-11, -10, -9, -1, 1, 9, 10, 11]
var b: [30]u8
var w: [7]u16
var p: [3]P
var m: [2][3]u8
fn sum(k: u8) -> u8 {
    var n: u8 = 0
    for x in ways { if u8(x) == k { continue }
        if x == 10 { break }
        n += u8(x) }
    return n
}
fn main() {
    for x in &mut b { x.* = 3 }
    for x in &mut w { x.* += 500 }
    for x in &mut p { x.b += u16(x.a) + 7 }
    for r in &mut m { for x in &mut r.* { x.* += 2 } }
    for i in 0..2 { for x in m[i] { con.putn(u16(x)) } }
    var here: [5]u8
    for x in &mut here { x.* = 9 }
    for x in here { con.putn(u16(x)) }
    for x in b[4..9] { con.putn(u16(x)) }
    for (x, y) in b.zip(ways) { con.putn(u16(x) + u16(u8(y))) }
    for x in w { con.putn(x) }
    for x in w.rev() { con.putn(x) }
    con.putn(u16(sum(9)) + u16(sum(3)) + p[2].b)
}
";
    same("main", src, &["x"]);
    let i = with(&compiler().0, &[("main", "use con\nvar b: [30]u8\nfn main() {\n    for x in &mut b { x.* = 3 }\n    con.putn(u16(b[7]))\n}\n")], 2).unwrap();
    // cmpu #
    assert!(i.code.windows(2).any(|w| w == [0x11, 0x83]));
}
fn one(seed: u64) -> Result<bool, String> {
    let (src, params) = programs::program(seed);
    let Ok(ir) = ku::front(&format!("use con\n{src}{}", programs::REST)) else { return Ok(false) };
    let img = ku::link::build(&ir, &small(), &project::TARGETS[0]).unwrap();
    let mut r = programs::Rng(seed ^ 0xabcdef | 1);
    let mut calls = String::new();
    for k in 0..3u16 {
        let args: Vec<u16> = params.iter().map(|t| if t.ends_with('8') { r.n(256) as u16 } else if r.yes(50) { r.n(65536) as u16 } else { r.n(40) as u16 }).collect();
        // Only what has a meaning: no division by zero, and an end.
        let mut m = ku::run::load(&img);
        ku::run::call(&img, &mut m, "setup", &[k])?;
        let mut it = ku::interp::Interp::new(&ir, m.0.to_vec(), &img.syms);
        let f = ir.funcs.iter().position(|f| f.name == "test").unwrap();
        if it.call(f, &args.iter().map(|a| *a as i32).collect::<Vec<_>>()).is_err() {
            continue;
        }
        let a: Vec<String> = args.iter().zip(&params).map(|(a, t)| format!("{t}({a})")).collect();
        calls += &format!("    setup({k})\n    show(u16(test({})))\n    all()\n", a.join(", "));
    }
    if calls.is_empty() {
        return Ok(false);
    }
    let src = format!("use con\n{src}{}fn main() {{\n{calls}}}\n", programs::REST);
    let want = ku::compile_for(&src, &small(), project::target("fuzix").unwrap()).map_err(|e| format!("{e}\n{src}"))?;
    let want = run(&want, &["x"])?;
    let (i, tree) = match with_tree(&compiler().0, &[("main", &src)], (seed % 3) as u8) {
        Ok(i) => i,
        // These functions are longer than any a person writes.
        Err(e) if e.contains("out of memory") || e.contains("too deep") => return Ok(false),
        Err(e) => return Err(format!("{e}\n{src}")),
    };
    let got = run(&i, &["x"]).map_err(|e| format!("{e}\n{src}"))?;
    if got != want {
        let d = got.1.split(' ').zip(want.1.split(' ')).enumerate().filter(|(_, (a, b))| a != b).map(|(i, (a, b))| format!("{}.{}: {a:?} not {b:?}", got.1.split(' ').take(i).filter(|a| a.contains('\n')).count(), i)).take(6).collect::<Vec<_>>();
        let ours = ku::irfile::read(&tree, &texts());
        let ours = ku::link::build(&ours, &small(), project::target("fuzix").unwrap()).map(|i| run(&i, &["x"]) == Ok(want.clone()));
        return Err(format!("{} {d:?} first stage: {ours:?} main.ku:{}\n{src}", got.0, src.lines().position(|l| l.starts_with("fn test")).unwrap()));
    }
    Ok(true)
}
#[test]
fn random_programs() {
    let env = |n: &str, d: u64| std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let (n, first) = (env("KU_SELF", 40), env("KU_SEED", 1));
    let next = std::sync::atomic::AtomicU64::new(first);
    let ran = std::sync::atomic::AtomicU64::new(0);
    let bad = std::sync::Mutex::new(Vec::<(usize, u64, String)>::new());
    use std::sync::atomic::Ordering::Relaxed;
    compiler();
    std::thread::scope(|s| {
        for _ in 0..std::thread::available_parallelism().map_or(2, |n| n.get()) {
            s.spawn(|| loop {
                let k = next.fetch_add(1, Relaxed);
                if k >= first + n || bad.lock().unwrap().len() > 8 {
                    break;
                }
                match one(k) {
                    Ok(r) => {
                        ran.fetch_add(r as u64, Relaxed);
                    }
                    Err(e) => bad.lock().unwrap().push((e.len(), k, e)),
                }
            });
        }
    });
    let mut b = bad.into_inner().unwrap();
    b.sort();
    for x in &b { let l = x.2.split(".ku:").nth(1).and_then(|l| l.split(":").next()?.parse::<usize>().ok()).and_then(|l| x.2.lines().nth(l + 1)); eprintln!("seed {}: {} | {}", x.1, x.2.lines().next().unwrap(), l.unwrap_or("")) }
    eprintln!("{} programs compared", ran.load(Relaxed));
    if let Some((_, k, e)) = b.first() {
        std::fs::write(std::env::temp_dir().join("bad.txt"), e).unwrap();
        for x in &b { std::fs::write(std::env::temp_dir().join(format!("bad{}.txt", x.1)), &x.2).unwrap() }
        panic!("{} bad; seed {k}: {}", b.len(), &e[..e.len().min(300)])
    }
}

/// The command, and a disk with what it needs in "usr".
fn whole_kit() -> (Image, BTreeMap<String, Vec<u8>>) {
    use std::sync::atomic::{AtomicU32, Ordering};
    static N: AtomicU32 = AtomicU32::new(0);
    let to = std::env::temp_dir().join(format!("ku-kit-{}-{}", std::process::id(), N.fetch_add(1, Ordering::Relaxed)));
    ku::kit(&to).unwrap();
    let mut d = BTreeMap::new();
    for f in ["ku-lex", "ku-asm", "ku-decl", "ku-parse", "ku-gen", "ku-opt", "ku-gen2", "ku-link", "ku-lower", "ku-cache", "ku-tree", "ku-borrow", "ku-pack", "ku-list"] {
        d.insert(format!("usr/{f}"), std::fs::read(to.join(f)).unwrap());
    }
    for n in ["parts", "code", "facts", "multicomp/parts", "multicomp/code", "multicomp/facts"] { d.insert(format!("usr/{n}"), std::fs::read(to.join(n)).unwrap()); }
    for n in ["lib", "heads", "multicomp/lib", "multicomp/heads"] {
        for f in std::fs::read_dir(to.join(n)).unwrap() {
            let f = f.unwrap();
            d.insert(format!("usr/{n}/{}", f.file_name().to_str().unwrap()), std::fs::read(f.path()).unwrap());
        }
    }
    let ku = Image::fuzix(std::fs::read(to.join("ku")).unwrap());
    std::fs::remove_dir_all(&to).unwrap();
    (ku, d)
}
/// A folder with a ku.toml, and others that it needs.
#[test]
fn a_project_as_one_command() {
    let (ku, mut d) = whole_kit();
    let (main, part, ring, deep) = ("use con\nuse part\nuse ring\nfn main() {\n    con.putn(part.a() + ring.b())\n}\n", "pub fn a() -> u16 { return 1 }\n", "use deep\npub fn b() -> u16 { return deep.c() + 1 }\n", "pub fn c() -> u16 { return 40 }\n");
    for (n, t) in [
        ("w/app/ku.toml", "# it\n\nname = \"app\"\ntarget = \"fuzix\"   # here\n[deps]\nring = \"../ring\"\ndeep = \"../ring/../deep/\"\n"),
        ("w/app/src/main.ku", main),
        ("w/app/src/part.ku", part),
        ("w/ring/ku.toml", "name = \"ring\"\ntarget = \"fuzix\"\n[deps]\ndeep = \"../deep\"\n"),
        ("w/ring/src/ring.ku", ring),
        ("w/deep/ku.toml", "name = \"deep\"\ntarget = \"fuzix\"\n"),
        ("w/deep/src/deep.ku", deep),
    ] {
        d.insert(n.into(), t.into());
    }
    let mut after = step(&ku, d.clone(), &["ku", "-O1", "-L", "usr", "w/app"]).unwrap();
    assert_eq!(after.len(), d.len() + 1);
    let b = after.remove("w/app/build/app").unwrap();
    assert_eq!(b, with(&compiler().0, &[("main", main), ("part", part), ("ring", ring), ("deep", deep)], 1).unwrap().code);
    assert_eq!(run(&Image::fuzix(b), &["app"]).unwrap(), (0, "42".into()));
    // What is wrong with it, and where.
    let wrong = |name: &str, from: &str, to: &str| {
        let mut d = d.clone();
        let t = String::from_utf8(d[name].clone()).unwrap();
        assert!(t.contains(from));
        d.insert(name.into(), t.replace(from, to).into());
        step(&ku, d, &["ku", "-L", "usr", "w/app"]).unwrap_err()
    };
    assert!(wrong("w/app/ku.toml", "\"app\"", "app").starts_with("w/app/ku.toml:3: "));
    assert!(wrong("w/ring/ku.toml", "fuzix", "multicomp").starts_with("w/ring/ku.toml: this is not for"));
    assert!(wrong("w/app/ku.toml", "../ring\"", "../king\"").contains("king"));
    assert!(wrong("w/ring/src/ring.ku", "c() + 1", "c() + true").starts_with("ring.ku:2: "));
    assert!(step(&ku, d.clone(), &["ku", "-L", "usr", "w"]).unwrap_err().contains("ku.toml"));
    let circle = "projects cannot need each other in a circle\n";
    assert_eq!(wrong("w/deep/ku.toml", "\"fuzix\"\n", "\"fuzix\"\n[deps]\nring = \"../ring\"\n"), format!("w/deep/ku.toml: {circle}"));
    assert_eq!(wrong("w/app/ku.toml", "../ring/../deep/\"", "../deep\"\napp = \".\""), format!("w/app/ku.toml: {circle}"));
    // A name in two of the folders; one of those that come with ku may be there too.
    let twice = |n: &str| {
        let mut d = d.clone();
        d.insert(n.into(), part.into());
        step(&ku, d, &["ku", "-L", "usr", "w/app"])
    };
    assert_eq!(twice("w/deep/src/part.ku").unwrap_err(), "'part' is in more than one of the folders\n");
    assert!(twice("usr/lib/part.ku").is_ok());
    assert!(twice("w/deep/src/other.ku").is_ok());
    // Folders with long names: the system takes only so many bytes of arguments.
    for (n, works) in [(10, true), (50, true), (61, false), (200, false)] {
        let long = "x".repeat(n);
        let far: BTreeMap<_, _> = d.iter().map(|(k, v)| (if k.starts_with("w/") { format!("{long}/{k}") } else { k.clone() }, v.clone())).collect();
        let r = step(&ku, far, &["ku", "-O2", "-L", "usr", &format!("{long}/w/app")]);
        if works {
            let r = r.unwrap();
            assert!(r.contains_key(&format!("{long}/w/app/build/app")) && r.contains_key(&format!("{long}/w/app/build/app.o")), "{n}");
            assert_eq!(r.len(), d.len() + 2)
        } else { assert!(r.err().is_some_and(|e| e.contains("too long")), "{n}") }
    }
    // More files than can be open at once.
    let mut many = d.clone();
    let mut all = String::new();
    for i in 0..24 {
        many.insert(format!("w/app/src/f{i}.ku"), format!("pub fn a() -> u16 {{ return {i} }}\n").into());
        all += &format!("use f{i}\n")
    }
    many.insert("w/app/src/main.ku".into(), format!("{all}{main}").into());
    assert_eq!(step(&ku, many, &["ku", "-L", "usr", "w/app"]).map(|d| d.contains_key("w/app/build/app")), Ok(true));
}
/// What the command says with these arguments, and the disk behind it.
fn commanded(ku: &Image, d: &BTreeMap<String, Vec<u8>>, args: &[&str]) -> Result<BTreeMap<String, Vec<u8>>, (String, BTreeMap<String, Vec<u8>>)> {
    let mut w = World::new(Disk::Memory(d.clone()), b"");
    let e = w.run(ku, None, &[&["ku", "-L", "usr"], args].concat(), 8_000_000_000).unwrap();
    let Disk::Memory(d) = w.disk else { unreachable!() };
    if e.b == 0 { Ok(d) } else { Err((String::from_utf8_lossy(&e.said).into_owned(), d)) }
}
/// Functions in assembly of a program's own, in more than one file, for both targets and at all levels.
#[test]
fn functions_in_assembly() {
    let (ku, mut d) = whole_kit();
    for (n, t) in [
        ("a/main.ku", "use con\nuse low\nunsafe extern safe fn copy(n: u16) -> u16\nunsafe extern safe fn nobody()\nvar v: [5]u8\nlet three: [3]u8 = [1, 2, 3]\nfn twice(f: fn(u16) -> u16, n: u16) -> u16 { return f(f(n)) }\nfn main() {\n    v[0] = 7\n    print(\"{copy(5)} {low.sum(&three)} {low.places(&v)} {twice(low.add, 1)}\\n\")\n}\n"),
        ("a/main.s", "; of the first file\ncopy:   addd #step.\nstep. equ 3\n rts\nnobody: this is no instruction\n"),
        ("a/low.ku", "pub unsafe extern safe fn sum(s: []u8) -> u16\npub unsafe extern safe fn add(n: u16) -> u16\npub unsafe extern safe fn places(s: &[5]u8) -> u16\n"),
        ("a/low.s", "sum:    pshs u\n        tfr d,u\n        pshs x          ; where the end is\n        tfr u,d\n        addd ,s\n        std ,s\n        leau ,x\n        ldd ,s\n        subd #0\n        leas 2,s\n        clra\n        clrb\n        puls u,pc\nadd:    addd 1f,pcr\n        jsr one.\n        rts\none.    addd #1\n        rts\n1:      fdb 1000\nplaces: ldd #end.\n        subd #bss.\n        rts\n"),
    ] { d.insert(n.into(), t.into()); }
    // With the text as it is the Rust version says what comes out.
    let text = |d: &BTreeMap<String, Vec<u8>>, n: &str| String::from_utf8(d[n].clone()).unwrap();
    let folder = std::env::temp_dir().join(format!("ku-asm-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    for n in ["main.ku", "main.s", "low.ku", "low.s"] { std::fs::write(folder.join(n), text(&d, &format!("a/{n}"))).unwrap(); }
    let ours = |t: &str| {
        let t = project::target(t).unwrap();
        let f = folder.join("main.ku");
        let places = ku::modules::Places { dirs: vec![folder.clone()], target: t.files, ..Default::default() };
        let m = ku::modules::load(f.to_str().unwrap(), &std::fs::read_to_string(&f).unwrap(), &places).unwrap();
        ku::link::build(&ku::check(&m).unwrap(), &small(), t).unwrap()
    };
    let (f, b) = (ours("fuzix"), ours("multicomp"));
    std::fs::remove_dir_all(&folder).unwrap();
    let said = |s: &str| s.split(' ').enumerate().filter(|w| w.0 != 2).map(|w| w.1.to_string()).collect::<Vec<_>>();
    // How many bytes the variables have is up to each compiler.
    let want = said(&run(&f, &["x"]).unwrap().1);
    assert_eq!(said(&String::from_utf8(ku::run::machine(&b, 1_000_000).unwrap().0).unwrap()), want);
    for level in ["-O0", "-O1", "-O2"] {
        let after = commanded(&ku, &d, &[level, "-o", "b", "a/main.ku"]).unwrap_or_else(|e| panic!("{}", e.0));
        assert_eq!(said(&run(&Image::fuzix(after["b"].clone()), &["b"]).unwrap().1), want, "{level}");
        assert_eq!(after.len(), d.len() + 1 + (level == "-O2") as usize, "{level}: a file is left");
        let after = commanded(&ku, &d, &[level, "-t", "multicomp", "-o", "b", "a/main.ku"]).unwrap_or_else(|e| panic!("{}", e.0));
        assert_eq!(said(&String::from_utf8(ku::run::machine(&Image::board(after["b"].clone()), 1_000_000).unwrap().0).unwrap()), want, "{level}");
    }
    // What nobody uses may be wrong, and -c makes none of it.
    let wrong = |file: &str, from: &str, to: &str, args: &[&str], why: &str| {
        let mut d = d.clone();
        let t = text(&d, file);
        assert!(t.contains(from), "{from}");
        d.insert(file.into(), t.replace(from, to).into());
        let e = commanded(&ku, &d, &[args, &["-o", "b", "a/main.ku"]].concat()).err().unwrap_or_else(|| panic!("accepted: {to}"));
        assert_eq!(e.0, why);
        e.1.len() - d.len()
    };
    assert_eq!(wrong("a/main.ku", "v[0] = 7", "nobody()", &[], "main.s:5: 'this' is no instruction\n"), 0);
    assert_eq!(wrong("a/low.s", "jsr one.", "jsr two.", &[], "low.s:15: 'two.' is not known there\n"), 0);
    assert_eq!(wrong("a/low.s", "addd #1\n", "addd #1,x\n", &["-O1"], "low.s:17: ',x' is not known there\n"), 0);
    assert_eq!(wrong("a/low.s", "places:", "place:", &["-c"], "low.ku:3: there is no 'places:' at the start of a line in the .s file\n"), 0);
    assert!(commanded(&ku, &d, &["-c", "a/main.ku"]).unwrap() == d);
    let mut none = d.clone();
    none.remove("a/low.s");
    assert_eq!(commanded(&ku, &none, &["a/main.ku"]).unwrap_err(), ("low.ku:1: 'sum' is in assembly, so there has to be a .s file of the same name\n".into(), none));
}
/// Programs without a system: the same as what the Rust version makes of them says.
#[test]
fn programs_for_the_bare_board() {
    let (ku, mut d) = whole_kit();
    let t = project::target("multicomp").unwrap();
    let nodes = "use arena\nuse con\nvar a: arena.Arena\nstruct N { v: u16, next: Option<Shared<N>> } new a\nvar big: [3000]u8\nfn main(args: [][]u8) -> Result<u8, Error> {\n    arena.start(&mut a, 500)\n    var l: Option<Shared<N>> = None\n    for i in 0..10 { l = Some(new N(i * i, l)) }\n    var s: u16 = 0\n    for n in l.follow(|n| n.next) { s += n.v }\n    for b in big { s += u16(b) }\n    print(\"{s} {args.len}\\n\")\n    if s != 0 { return Err(Error(\"that is all\", s)) }\n    return Ok(0)\n}\n";
    let outside = "use con\nvar a: [4]u8\nfn at(i: u16) -> u8 { return a[i] }\nfn main() {\n    con.write(\"first\\n\")\n    con.putc(at(4))\n}\n";
    let says = "fn main() { panic(\"enough\") }\n";
    let programs: Vec<(&str, String)> = ["hello", "closures"].map(|f| (f, std::fs::read_to_string(home().join(format!("examples/{f}.ku"))).unwrap())).into_iter().chain([("nodes", nodes.to_string()), ("outside", outside.into()), ("says", says.into())]).collect();
    for (n, s) in &programs { d.insert(format!("{n}.ku"), s.clone().into()); }
    let output = |i: &Image| String::from_utf8(ku::run::machine(i, 5_000_000).unwrap().0).unwrap();
    for (n, s) in &programs {
        let want = output(&ku::compile_for(s, &small(), t).unwrap());
        for level in ["-O0", "-O1", "-O2"] {
            let after = commanded(&ku, &d, &[level, "-t", "multicomp", &format!("{n}.ku")]).unwrap_or_else(|e| panic!("{n}: {}", e.0));
            let got = output(&Image::board(after[&format!("{n}.bin")].clone()));
            // An index outside says where that was, which is another place here.
            if *n == "outside" { assert_eq!(got[..16], want[..16], "{level}") } else { assert_eq!(got, want, "{n} {level}") }
        }
    }
    // As a project, and with one that it needs.
    let of = |n: &str, t: &str, more: &str| format!("name = \"{n}\"\n{t}{more}");
    let here = "target = \"multicomp\"\n";
    for (n, t) in [("w/app/ku.toml", of("app", here, "[deps]\nring = \"../ring\"\n")), ("w/ring/ku.toml", of("ring", "", "")), ("w/app/src/main.ku", "use ring\nuse con\nfn main() { con.putn(ring.a()) }\n".into()), ("w/ring/src/ring.ku", "pub fn a() -> u16 { return 42 }\n".into())] { d.insert(n.into(), t.into()); }
    let after = commanded(&ku, &d, &["w/app"]).unwrap_or_else(|e| panic!("{}", e.0));
    assert_eq!(output(&Image::board(after["w/app/build/app.bin"].clone())), "42");
    assert_eq!(after.len(), d.len() + 1);
    let with = |n: &str, t: &str| {
        let mut d = d.clone();
        d.insert(n.into(), t.into());
        commanded(&ku, &d, &["w/app"]).unwrap_err().0
    };
    assert_eq!(with("w/ring/ku.toml", &of("ring", "target = \"fuzix\"\n", "")), "w/ring/ku.toml: this is not for the target multicomp\n");
    assert_eq!(with("w/app/ku.toml", &of("app", "target = \"toaster\"\n", "")), "there is no target toaster\n");
    // What only FUZIX has is not there, and there is room up to $fe00.
    assert!(with("w/app/src/main.ku", "use os\nfn main() { os.exit(1) }\n").contains("'os' is not in any of the folders"));
    assert!(with("w/app/src/main.ku", "var a: [61000]u8\nfn main() { a[1] = 1 }\n").contains("too much memory"));
    d.insert("w/app/src/main.ku".into(), "var a: [60000]u8\nfn main() { a[1] = 1 }\n".into());
    assert!(commanded(&ku, &d, &["w/app"]).is_ok());
}
/// What LANGUAGE 29 says of programs with a function that an interrupt calls, for the bare board.
#[test]
fn interrupts() {
    let (ku, d) = whole_kit();
    let all: Vec<_> = rules::all().into_iter().filter(|r| rules::bare(&r.files)).collect();
    assert!(all.len() > 9);
    let one = |r: &rules::Case, level: &str| {
        let mut d = d.clone();
        for (n, t) in &r.files { d.insert(format!("{n}.ku"), t.clone().into()); }
        let wrong = matches!(r.want, rules::Want::Wrong(..));
        let after = commanded(&ku, &d, &[if wrong { "-c" } else { level }, "-t", "multicomp", "main.ku"]).map_err(|e| e.0)?;
        if wrong { return Ok((0, "no mistakes".into())) }
        ku::run::machine(&Image::board(after["main.bin"].clone()), 5_000_000).map(|e| (0, String::from_utf8_lossy(&e.0).into_owned()))
    };
    let bad: Vec<String> = all.iter().flat_map(|r| ["-O0", "-O1", "-O2"].map(|l| rules::judge(r, &one(r, l)).map(|b| format!("[{l}] {b}")))).flatten().collect();
    assert!(bad.is_empty(), "{} of {}\n{}", bad.len(), all.len(), bad.join("\n"))
}
/// An interrupt at every place where one can come, and again and again, as tests/interrupts.rs has it for our own compiler.
#[test]
fn interrupts_anywhere() {
    use interrupts::{SHARED, When, busy, run};
    let (ku, d) = whole_kit();
    let made = |src: &str, level: usize| {
        let mut d = d.clone();
        d.insert("main.ku".into(), src.into());
        d.insert("main.s".into(), b"bump: addd #1\n rts\n".to_vec());
        d.insert("clock.ku".into(), b"pub atomic var n: u16\npub interrupt fn firq() { n += 1 }\n".to_vec());
        let after = commanded(&ku, &d, &[["-O0", "-O1", "-O2"][level], "-t", "multicomp", "main.ku"]).map_err(|e| e.0)?;
        let mut i = Image::board(after["main.bin"].clone());
        for n in ["irq", "firq"] { if src.contains(&format!("interrupt fn {n}(")) || n == "firq" && src.contains("use clock") { i.syms.insert(n.into(), 0); } }
        Ok::<_, String>(i)
    };
    // One with a function in assembly, and one that has what the interrupt calls in another file.
    let more = [
        ("assembly", "unsafe extern safe interrupt fn bump(n: u16) -> u16\natomic var n: u16\natomic var m: u16\ninterrupt fn irq() { n = bump(n)\n m += 1 }\nfn main() { for i in 0..5 { atomic { n = bump(n) } }\n if atomic { n == m + 5 } { print(\"well\") } }", "well"),
        ("clock", "use clock\nfn main() { let a = atomic { clock.n }\n for i in 0..9 { atomic { clock.n += 1 } }\n if atomic { clock.n } >= a + 9 { print(\"well\") } }", "well"),
    ];
    for (name, src, wanted) in SHARED.into_iter().chain(more) {
        for level in 0..3 {
            let i = made(src, level).unwrap_or_else(|e| panic!("{name}: {e}"));
            let all = run(&i, When::Never, false).unwrap().2;
            for when in (0..all).map(When::At).chain([2, 3, 7].map(When::Each)) {
                let (said, came, _) = run(&i, when, false).unwrap_or_else(|e| panic!("{name} -O{level} {when:?}: {e}"));
                assert!(came > 0 && said == wanted, "{name} -O{level} {when:?}: {came} came: {said}")
            }
        }
    }
    // Programs that know nothing of them.
    let all: Vec<_> = rules::all().into_iter().filter(|c| matches!(c.want, rules::Want::Says(..)) && c.files.len() == 1 && !c.files[0].1.contains("irq")).collect();
    let (next, ran, bad) = (std::sync::atomic::AtomicUsize::new(0), std::sync::atomic::AtomicUsize::new(0), std::sync::Mutex::new(vec![]));
    std::thread::scope(|s| for _ in 0..4 {
        s.spawn(|| while let Some(c) = all.get(next.fetch_add(7, std::sync::atomic::Ordering::Relaxed)) {
            let k = next.load(std::sync::atomic::Ordering::Relaxed) / 7;
            let src = &c.files[0].1;
            // Some are for a system only.
            let Ok(plain) = made(&format!("{src}\ninterrupt fn irq() {{ }}"), k % 3) else { continue };
            let Ok((said, _, n)) = run(&plain, When::Never, false) else { continue };
            let i = made(&busy(src, k), k % 3).unwrap_or_else(|e| panic!("{}: {e}", c.place));
            for each in [3, 17].map(|e| (n / 5_000).max(e).min(n.max(1))) {
                match run(&i, When::Each(each), k % 2 == 0) {
                    Ok((s, came, _)) if s == said && came > 0 => (),
                    r => bad.lock().unwrap().push(format!("{}, -O{} each {each}: {said:?}, but {r:?}", c.place, k % 3)),
                }
            }
            ran.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        });
    });
    let (bad, ran) = (bad.into_inner().unwrap(), ran.into_inner());
    eprintln!("{ran} programs");
    assert!(bad.is_empty() && ran > 50, "{ran}\n{}", bad.join("\n"))
}
/// Where kur is with the compiler, a program is in one file with it: a module of OS-9.
#[test]
fn one_file_with_kur() {
    let (ku, mut d) = whole_kit();
    // More than 8 KB with kur, less, and too much.
    let lots = std::fs::read_to_string(home().join("examples/reversi.ku")).unwrap();
    let big = "var a: [55000]u8\nfn main(w: [][]u8) { a[w.len * 1000] = 1 }\n";
    let sources = [("w/hello.ku", LOTS), ("w/x.ku", "fn main() {}\n"), ("w/yy.ku", "fn main() -> u8 { return 3 }\n"), ("w/a-long_name.of.it.ku", &lots), ("w/big.ku", big)];
    for (n, s) in sources { d.insert(n.into(), s.into()); }
    let make = |d: &BTreeMap<String, Vec<u8>>, args: &[&str]| {
        let mut w = World::new(Disk::Memory(d.clone()), b"");
        let e = w.run(&ku, None, args, 8_000_000_000).unwrap();
        let said = String::from_utf8_lossy(&e.said).into_owned();
        assert_eq!(e.b, 0, "{said}");
        let Disk::Memory(d) = w.disk else { unreachable!() };
        (d, said)
    };
    let kur = ku::os9::module("kur").unwrap();
    for (n, _) in sources {
        let name = n.strip_prefix("w/").unwrap().strip_suffix(".ku").unwrap();
        for level in ["-O0", "-O2"] {
            let out = format!("w/{name}");
            let args = ["ku", level, "-L", "usr", "-o", &out, n];
            let plain = make(&d, &args).0[&out].clone();
            let mut with = d.clone();
            with.insert("usr/kur".into(), kur.clone());
            let (after, said) = make(&with, &args);
            match ku::os9::with(name, &plain).unwrap() {
                Some(m) => {
                    assert!(after[&out] == m, "{name} {level}");
                    assert!(said.contains(&format!("; with kur {}\n", m.len())), "{said}")
                }
                None => {
                    assert!(name == "big" && after[&out] == plain);
                    assert!(said.contains("too big for one file"), "{said}")
                }
            }
            let mut args = args.to_vec();
            args.insert(1, "-k");
            assert!(make(&with, &args).0[&out] == plain, "{name} {level}")
        }
    }
}
/// What was made of a function is used again as long as it stays the same: the program is
/// always the one that comes out when nothing is there from before.
#[test]
fn functions_from_before() {
    let (ku, d) = whole_kit();
    let build = |mut d: BTreeMap<String, Vec<u8>>, src: &str| {
        d.insert("m.ku".into(), src.into());
        let mut w = World::new(Disk::Memory(d), b"");
        let e = w.run(&ku, None, &["ku", "-O2", "-L", "usr", "m.ku"], 8_000_000_000).unwrap();
        let said = String::from_utf8_lossy(&e.said).into_owned();
        let Disk::Memory(d) = w.disk else { unreachable!() };
        if e.b != 0 { return Err(said) }
        // How many of them, "9 of 10 functions": none when nothing is said.
        let n = |k: usize| if said.contains(" of ") { said.split(' ').nth(k).unwrap().parse::<u32>().unwrap() } else { 0 };
        Ok((d, n(0), n(2)))
    };
    let first = "use con
var a: [10]u16
var b: [20]u8
let names: [3][]u8 = [\"x\", \"y\", \"x\"]
fn small(x: u16) -> u16 { return x + 3 }
fn uses(x: u16) -> u16 { return small(x) * x / 7 }
fn text(k: u8) -> []u8 { match k { 0 => return \"zero\", 1 => return \"x\", 2 => return \"two\", 3 => return \"zero\", 4 => return \"four\", 5 => return \"five\", 6 => return \"six\", _ => return names[k % 3] } }
fn long(x: u32) -> u32 { return x * 70000 + u32(a[1]) }
fn fill() { for i in 0..10 { a[i] = i * 3
 b[i] = 1 } }
fn main() {
    fill()
    con.putn(uses(a[4]))
    for k in 0..9 { con.write(text(k)) }
    con.puthex(u16(long(9) >> 8))
    more()
    more()
}
fn more() {
    fill()
    con.putn(uses(3) + uses(a[2]))
    con.write(text(2))
    con.write(text(5))
    con.puthex(u16(long(u32(a[3])) >> 4))
}
";
    let (one, n, _) = build(d.clone(), first).unwrap();
    assert_eq!(n, 0);
    let (two, all, of) = build(one.clone(), first).unwrap();
    assert!(all > 5 && all == of && one == two, "{all} of {of} {}", one == two);
    // What is changed, and how many functions that touches: a small one is a part of others.
    for (from, to, touched) in [
        ("return x + 3", "return x + 4", 1..=2),
        ("x * 70000", "x * 70001", 1..=2),
        ("var a:", "var c: [3]u8\nvar a:", 0..=0),
        ("var b: [20]u8", "var b: [21]u8", 0..=0),
        ("fn small", "fn other(x: u16) -> u16 { return x * 5 }\nfn small", 0..=0),
        ("con.putn(uses(a[4]))", "con.putn(uses(a[5]))", 1..=1),
        ("\"four\"", "\"vier\"", 0..=1),
        ("\"x\", \"y\", \"x\"", "\"y\", \"x\", \"x\"", 0..=1),
        ("fn fill()", "fn full()", 0..=0),
        ("a[i] = i * 3", "a[i] = i * 5", 1..=2),
    ] {
        assert_eq!(first.matches(from).count(), 1, "{from}");
        let mut src = first.replace(from, to);
        if to == "fn full()" {
            src = src.replace("    fill()", "    full()")
        }
        let (x, n, _) = build(two.clone(), &src).unwrap();
        let (y, ..) = build(d.clone(), &src).unwrap();
        assert!(x == y, "{to}");
        if to != "fn full()" { assert!(touched.contains(&(all.saturating_sub(n))), "{to}: {n} of {all}") }
        // And back.
        assert!(build(x, first).unwrap().0 == two, "{to}")
    }
    // Another ku-gen2, a file that is not complete, one of something else, and a mistake between.
    let mut other = two.clone();
    let k4 = other.get_mut("usr/ku-gen2").unwrap();
    let at = k4.windows(10).position(|w| w == b"is damaged").unwrap();
    k4[at] = b'I';
    let (x, n, _) = build(other, first).unwrap();
    assert!(n == 0 && x["m"] == two["m"] && x["m.o"] != two["m.o"]);
    let o = two["m.o"].clone();
    for k in [0, 1, 5, 12, 13, 14, o.len() / 2, o.len() - 30, o.len() - 1] {
        let mut d = two.clone();
        d.insert("m.o".into(), o[..k].to_vec());
        assert!(build(d, first).unwrap().0 == two, "{k}")
    }
    for k in 0..9 {
        let mut d = two.clone();
        d.get_mut("m.o").unwrap()[k] ^= 1;
        let (x, n, _) = build(d, first).unwrap();
        assert!(x == two && n == 0, "{k}")
    }
    let bad = build(two.clone(), &first.replace("return x + 3", "return y")).unwrap_err();
    assert!(bad.starts_with("m.ku:5: "), "{bad}");
    // Programs that have nothing to do with each other, but for the names in them.
    let env = |n: &str, d: u64| std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let (n, from) = (env("KU_AGAIN", 24), env("KU_SEED", 1));
    let next = std::sync::atomic::AtomicU64::new(0);
    let shared = std::sync::atomic::AtomicU32::new(0);
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| loop {
                let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if k >= n {
                    break;
                }
                let source = |seed: u64| format!("use con\n{}{}fn main() {{\n    setup(1)\n    all()\n    show(u16(test({})))\n}}\n", programs::program(seed).0, programs::REST, programs::program(seed).1.iter().map(|t| format!("{t}(3)")).collect::<Vec<_>>().join(", "));
                let mut last = d.clone();
                // Three in turn, and the first one again.
                for seed in [0, 1, 2, 0].map(|i| from + k * 3 + i) {
                    let src = source(seed);
                    let Ok((clean, ..)) = build(d.clone(), &src) else { continue };
                    let (x, n, _) = build(last, &src).unwrap_or_else(|e| panic!("seed {seed}: {e}"));
                    assert!(x == clean, "seed {seed}");
                    shared.fetch_add(n, std::sync::atomic::Ordering::Relaxed);
                    last = x
                }
            });
        }
    });
    assert!(shared.into_inner() > 0)
}
/// The largest stage of the compiler: with the lines in it the file between the stages is longer
/// than a word can say.
#[test]
fn a_listing_of_a_large_program() {
    let (ku, mut d) = whole_kit();
    for p in ["parse", "front", "common", "lib"] {
        for f in ["", "src/"] {
            let Ok(all) = std::fs::read_dir(home().join(format!("self/{p}/{f}"))) else { continue };
            for e in all {
                let e = e.unwrap().path();
                if e.is_file() { d.insert(format!("w/{p}/{f}{}", e.file_name().unwrap().to_str().unwrap()), std::fs::read(&e).unwrap()); }
            }
        }
    }
    let made = |how: &[&str]| step(&ku, d.clone(), &[&["ku", "-O2", "-L", "usr"], how, &["w/parse"]].concat()).unwrap();
    let (plain, listed) = std::thread::scope(|s| {
        let l = s.spawn(|| made(&["-S"]));
        (made(&[]), l.join().unwrap())
    });
    assert!(plain["w/parse/build/ku-parse"] == listed["w/parse/build/ku-parse"]);
    assert!(listed["w/parse/build/ku-parse.lst"].len() > 0x10000 && listed.contains_key("w/parse/build/ku-parse.dbg"))
}
/// One command that starts the stages in turn, from a folder with all of them.
#[test]
fn as_one_command() {
    let (ku, mut d) = whole_kit();
    let hello = std::fs::read_to_string(home().join("examples/hello.ku")).unwrap();
    d.insert("a/hello.ku".into(), hello.clone().into());
    let before = d.len();
    let mut sizes = vec![];
    for (level, n) in [("-O0", 0), ("-O1", 1), ("-O2", 2)] {
        let mut after = step(&ku, d.clone(), &["ku", level, "-L", "usr", "-o", "b", "a/hello.ku"]).unwrap();
        // Nothing else is left behind, but for what the next time can use.
        assert_eq!(after.remove("b.o").is_some(), n == 2);
        assert_eq!(after.len(), before + 1);
        let b = after.remove("b").unwrap();
        let whole = with(&compiler().0, &[("hello", &hello)], n).unwrap();
        // At -O0 the library was made ahead: the same is done, by better code.
        if n == 0 {
            assert!(b.len() < whole.code.len());
            assert_eq!(run(&Image::fuzix(b.clone()), &["b"]).unwrap(), run(&whole, &["b"]).unwrap())
        } else { assert_eq!(b, whole.code) }
        sizes.push(b.len())
    }
    assert!(sizes[2] < sizes[0]);
    assert_eq!(step(&ku, d.clone(), &["ku", "-L", "usr", "a/none.ku"]).unwrap_err(), "'none' is not in any of the folders\n");
    assert_eq!(step(&ku, d, &["ku", "a/hello.ku"]).unwrap_err(), "cannot start the next stage\n")
}
/// `ku -l`: what others see of the library, and the code of all of its functions.
#[test]
fn the_library_made_ahead() {
    let (ku, all) = whole_kit();
    let mut d = all.clone();
    d.retain(|k, _| !k.starts_with("usr/heads/") && k != "usr/code" && k != "usr/facts");
    let after = step(&ku, d.clone(), &["ku", "-l", "-L", "usr"]).unwrap();
    assert!(after == all);
    let made: Vec<&String> = after.keys().filter(|k| !d.contains_key(*k)).collect();
    assert!(made.iter().all(|k| k.starts_with("usr/heads/") || *k == "usr/code" || *k == "usr/facts"), "{made:?}");
    let files: Vec<&str> = d.keys().filter_map(|k| k.strip_prefix("usr/lib/")).collect();
    assert_eq!(made.len(), files.len() + 2);
    let head = |n: &str| String::from_utf8(after[&format!("usr/heads/{n}.ku")].clone()).unwrap();
    assert!(head("con").starts_with("pub unsafe extern safe interrupt fn write(s: []u8)\n"));
    assert!(head("os").contains("\npub unsafe extern safe fn exit(code: u8) -> !\npub unsafe extern safe fn strerror"));
    assert!(head("prelude").starts_with("pub enum Option<T>"));
    // Every function in the headings is in the code, and all of the file is accounted for.
    let c = &after["usr/code"];
    let word = |i: usize| u16::from_be_bytes([c[i], c[i + 1]]) as usize;
    assert_eq!(c[..2], *b"L\x01");
    let (n, mut i, mut names, mut code) = (word(4), 6, vec![], vec![]);
    for _ in 0..n {
        let k = c[i];
        i += 1;
        if k == b'C' { code.push((word(i), word(i + 2))) }
        i += match k { b'C' => 4, b'G' => 2, b'X' | 0 => 0, _ => panic!("{k}") };
        if k == b'C' || k == b'X' {
            names.push(String::from_utf8(c[i + 1..i + 1 + c[i] as usize].to_vec()).unwrap());
            i += 1 + c[i] as usize
        }
    }
    for (size, open) in &code {
        for j in 0..*open { assert!(word(i + 4 * j) + 2 <= *size && word(i + 4 * j + 2) < n) }
        i += open * 4
    }
    assert_eq!(i, word(2));
    assert_eq!(i + code.iter().map(|c| c.0).sum::<usize>(), c.len());
    for f in files {
        let f = f.strip_suffix(".ku").unwrap();
        for l in head(f).lines().filter_map(|l| l.strip_prefix("pub unsafe extern ")).map(|l| l.trim_start_matches("safe ").trim_start_matches("interrupt ").strip_prefix("fn ").unwrap()) {
            let name = format!("{f}.{}", l.split('(').next().unwrap());
            assert!(names.contains(&name), "{name}")
        }
    }
    // The same comes out when it is made again.
    assert!(step(&ku, after.clone(), &["ku", "-l", "-L", "usr"]).unwrap() == after);
    // What cannot be made ahead.
    let mut wrong = |t: &str| {
        d.insert("usr/lib/own.ku".into(), t.into());
        step(&ku, d.clone(), &["ku", "-l", "-L", "usr"]).err().unwrap_or_else(|| panic!("taken: {t}"))
    };
    assert_eq!(wrong("pub fn id<T>(x: T) -> T { return x }\n"), "a function for any type cannot be made ahead in own.ku\n");
}
/// `ku -O0` takes the library made ahead, but not when the program has a file in place of one of it.
#[test]
fn when_the_library_made_ahead_is_taken() {
    let (ku, mut d) = whole_kit();
    let main = "use con\nfn main() { con.write(\"a\") }\n";
    d.insert("a/main.ku".into(), main.into());
    let make = |d: &BTreeMap<String, Vec<u8>>, more: &[&str]| step(&ku, d.clone(), &[&["ku", "-L", "usr", "-o", "b"], more, &["a/main.ku"]].concat()).map(|mut d| d.remove("b").unwrap_or_default());
    let says = |b: Vec<u8>| run(&Image::fuzix(b), &["b"]).unwrap().1;
    let source = with(&compiler().0, &[("main", main)], 0).unwrap().code;
    let ahead = make(&d, &[]).unwrap();
    assert!(ahead != source && says(ahead.clone()) == "a");
    let without = |n: &str| {
        let mut d = d.clone();
        d.remove(n);
        d
    };
    assert_eq!(make(&without("usr/code"), &[]).unwrap(), source);
    // The sources are not looked at, but by the others.
    let mut none = d.clone();
    none.retain(|k, _| !k.starts_with("usr/lib/"));
    assert_eq!(make(&none, &[]).unwrap(), ahead);
    for more in ["-O1", "-O2", "-c"] { assert!(make(&none, &[more]).is_err(), "{more}") }
    assert_eq!(says(make(&d, &["-R"]).unwrap()), "a");
    // con uses os, so its own os counts although the program does not name it.
    let os = String::from_utf8(d["usr/lib/os.ku"].clone()).unwrap();
    let mut own = d.clone();
    own.insert("a/os.ku".into(), os.clone().into());
    // With it goes what it has in assembly.
    own.insert("a/os.s".into(), std::fs::read(home().join("targets/fuzix/os.s")).unwrap());
    assert_eq!(make(&own, &[]).unwrap(), source);
    own.remove("a/os.ku");
    own.insert("a/con.ku".into(), "use os\npub fn write(s: []u8) {\n    let f = os.stdout()\n    let _ = os.write(&f, \"own\")\n}\n".into());
    assert_eq!(says(make(&own, &[]).unwrap()), "own");
    // More names than are read at once, before it and behind it; one that only begins like it.
    let mut far = d.clone();
    for i in 0..40 { far.insert(format!("a/{}{i}.ku", if i < 25 { "a" } else { "z" }), "\n".into()); }
    far.insert("a/con.kuu".into(), "".into());
    far.insert("a/co.ku".into(), "".into());
    assert_eq!(make(&far, &[]).unwrap(), ahead);
    far.insert("a/con.ku".into(), own["a/con.ku"].clone());
    assert_eq!(says(make(&far, &[]).unwrap()), "own")
}
/// A program that has only the headings, with the code from the library made ahead: it does the
/// same as one from the sources.
#[test]
fn programs_with_the_library_made_ahead() {
    let (ku, d) = whole_kit();
    let c = &compiler().0;
    let d = step(&ku, d, &["ku", "-l", "-L", "usr"]).unwrap();
    let make = |src: &str, code: Option<Vec<u8>>| {
        let mut d = d.clone();
        d.insert("a/main.ku".into(), src.into());
        if let Some(c) = code { d.insert("usr/code".into(), c); }
        let before = d.len();
        for (i, args) in [(&c.lex, "ku-lex t main a usr/heads"), (&c.decl, "usr/ku-decl t out.k out.k1"), (&c.parse, "usr/ku-parse out.k t out.kr out.k1"), (&c.tree, "usr/ku-tree out.kr t out.k out.k1"), (&c.borrow, "usr/ku-borrow out.kr t out.k out.k1 -a usr/facts"), (&c.lower, "ku-lower out.k out.k1"), (&c.gen1, "ku-gen out.k1 out")] {
            d = step(i, d, &args.split(' ').collect::<Vec<_>>())?
        }
        d.remove("t");
        d = step(&c.link, d, &["ku-link", "out", "usr/parts", "-", "usr/code"])?;
        assert_eq!(d.len(), before + 1);
        Ok::<_, String>(d.remove("out").unwrap())
    };
    let lots = LOTS;
    let hello = std::fs::read_to_string(home().join("examples/hello.ku")).unwrap();
    // Its own variables, those of the library, and both in one.
    let vars = "use con\nuse fmt\nvar a: [300]u8\nvar b: u16\nfn main() {\n    for i in 0..300 { a[i] = u8(i) }\n    b = 7\n    con.write(fmt.digits(12345, 0))\n    print(\"{b} {a[299]} {a[0]}\\n\")\n}\n";
    // Nothing of the library at all.
    let none = "fn main() -> u8 { return 3 }\n";
    // One whose result leads into what it gets.
    let from = "use con\nuse os\nvar a: u8\nfn list() {\n    let Ok(d) = os.open(\".\", os.READ) else { return }\n    var one: [os.NAME]u8\n    while let Ok(s) = os.readdir(&d, &mut one) {\n        if s.len == 0 { break }\n        con.write(s)\n    }\n}\nfn main() {\n    if a != 0 { list() }\n    con.putn(u16(a))\n}\n";
    // What drops an arena is no name that others can use, but the heading has to have it.
    let ends = "use arena\nuse con\nvar a: arena.Arena\nfn main() {\n    arena.start(&mut a, 300)\n    let n = arena.left(&a)\n    let b = arena.bytes(&mut a, 40)\n    b[39] = 2\n    con.putn(u16(n - arena.left(&a)) + u16(b[39]))\n}\n";
    for src in [lots, &hello, vars, none, from, ends] {
        let there = run(&Image::fuzix(make(src, None).unwrap()), &["main"]).unwrap();
        assert_eq!(there, run(&with(c, &[("main", src)], 0).unwrap(), &["main"]).unwrap());
    }
    // Who changes a variable of the library while somebody looks at it is found out as well.
    let two = |f: &str, more: &str| format!("use con\nuse fmt\n{more}\nfn main() {{\n    let a = fmt.digits(1, 0)\n    {f}\n    con.write(a)\n}}\n");
    let long = "let b = fmt.long(2, 0)";
    for (f, more, bad) in [
        (long, "", true),
        ("con.write(fmt.one(65, 3))", "", true),
        ("mine()", "fn mine() { deeper() }\nfn deeper() { con.write(fmt.digits(3, 0)) }", true),
        ("let g = fmt.digits\n    con.write(g(3, 0))", "", true),
        ("con.write(fmt.yes(true))", "", false),
        ("con.putn(5)", "", false),
        ("mine()", "fn mine() { con.putn(3) }\nfn other() { con.write(fmt.digits(3, 0)) }", false),
    ] {
        let src = two(f, more);
        let (from, ahead) = (with(c, &[("main", &src)], 0).map(|_| ()), make(&src, None).map(|_| ()));
        assert_eq!(from.is_err(), bad, "{src}\n{from:?}");
        assert_eq!(ahead, from, "{src}");
    }
    // The view comes from a function of the program that gives on what the library gave.
    let on = "use con\nuse fmt\nfn mine(n: u16) -> []u8 { return fmt.digits(n, 0) }\nfn main() {\n    let a = mine(1)\n    let b = mine(2)\n    con.write(a)\n    con.write(b)\n}\n";
    let said = make(on, None).unwrap_err();
    assert!(said.contains("which changes that"), "{said}");
    assert_eq!(with(c, &[("main", on)], 0).unwrap_err(), said);
    // A file that is not what it should be.
    let good = &d["usr/code"];
    let mut other = good.clone();
    other[1] += 1;
    assert_eq!(make(lots, Some(other)).unwrap_err(), "the code of the library has another form\n");
    for n in [0, 3] { assert_eq!(make(lots, Some(good[..n].to_vec())).unwrap_err(), "the code of the library has another form\n") }
    for n in [10, 2000, good.len() - 2500] { assert_eq!(make(lots, Some(good[..n].to_vec())).unwrap_err(), "the code of the library is damaged\n", "{n}") }
}
const LOTS: &str = r#"use con
use os
use str
use fmt
use mem
fn main(args: [][]u8) -> u8 {
    let q: u8 = 65
    let z: []u8 = "ab"
    print("{args.len} {-5:4} {0xbeef:04X} {70000} {true} {q:c} {z:5}|\n")
    var b: [20]u8
    let t = format(&mut b, "{12}+{34}")
    con.write(t)
    con.putn(65535)
    con.puthex(0x1a2b)
    if let Some(n) = str.number("1234") { con.putn(n) }
    mem.move(&mut b, 1, 0, 5)
    con.write(b[..6])
    con.write(os.strerror(2))
    if let Ok(f) = os.creat("zz") { let _ = os.write(&f, "hello") }
    if let Ok(f) = os.open("zz", os.READ) {
        var r: [9]u8
        if let Ok(n) = os.read(&f, &mut r) { con.write(r[..n]) }
    }
    let _ = os.unlink("zz")
    if !os.is_there("zz") { con.write(" gone") }
    if !os.is_folder("kit") { con.write(" no folder") }
    con.putc('\n')
    return 7
}
"#;
/// What an Option had in an earlier turn of a loop: only one statement writes to the value in it, and
/// yet it is not another name for what stands there. Both compilers were wrong in the same way.
#[test]
fn values_of_an_earlier_turn() {
    let head = "use con\nstruct P { a: u16, b: u16 }\nvar n: u16\nvar all: [8]P\nfn word() -> u16 {\n    n += 1\n    return n * 10\n}\nfn at() -> *P {\n    n += 1\n    all[n].a = n\n    all[n].b = n * 10\n    return &all[n] as *P\n}\nfn say(x: u16) {\n    con.putn(x)\n    con.putc(' ')\n}\n";
    for (body, out) in [
        // It is read before it is written.
        ("    var last: Option<u16> = None\n    loop {\n        let a = word()\n        if let Some(l) = last { say(l) }\n        if a > 50 { return }\n        last = Some(a)\n    }\n", "10 20 30 40 50 "),
        // With others between them.
        ("    var last: Option<u16> = None\n    loop {\n        let a = word()\n        let b = word()\n        if let Some(l) = last { say(l) }\n        if a > 80 { return }\n        say(b)\n        last = Some(a)\n    }\n", "20 10 40 30 60 50 80 70 "),
        // Written in some turns only, and read behind that.
        ("    var last: Option<u16> = None\n    loop {\n        let a = word()\n        if a % 30 == 10 { last = Some(a) }\n        if let Some(l) = last { say(l) }\n        if a > 60 { return }\n    }\n", "10 10 10 40 40 40 70 "),
        // A pointer a few bytes behind another one.
        ("    var last: Option<*u16> = None\n    loop {\n        let p = at()\n        if let Some(l) = last { say(unsafe { l.* }) }\n        if unsafe { p.a } > 4 { return }\n        last = Some(unsafe { &p.b as *u16 })\n    }\n", "10 20 30 40 "),
        // The one it was given stays the same.
        ("    let k = word()\n    var last: Option<u16> = None\n    for i in 0..3 {\n        if let Some(l) = last { say(l) }\n        last = Some(k)\n    }\n", "10 10 "),
    ] {
        let src = format!("{head}fn main() {{\n{body}}}\n");
        for level in 0..3 { assert_eq!(run(&with(&compiler().0, &[("main", &src)], level).unwrap(), &["main"]).unwrap().1, out, "ku -O{level}: {body}") }
        let whole = ku::compile_for(&src, &Options::default(), project::target("fuzix").unwrap()).unwrap();
        assert_eq!(run(&whole, &["main"]).unwrap().1, out, "Rust: {body}")
    }
}
/// A line can end behind `-> !`, where nothing follows because the function is written elsewhere.
#[test]
fn a_line_ends_behind_never() {
    let src = "use con\nunsafe extern fn stop(c: u8) -> !\nfn five() -> u16 { return 5 }\nfn main() { con.putn(five()) }\n";
    assert_eq!(run(&with(&compiler().0, &[("main", src)], 0).unwrap(), &["main"]).unwrap(), (0, "5".into()));
    assert!(ku::lexer::lex("unsafe extern fn stop() -> !\n").unwrap().iter().any(|t| t.t == ku::lexer::T::Nl))
}
/// The stages with a gap behind every piece of memory they take, which the emulator watches:
/// they are `unsafe`, so nothing else tells when one runs over an end.
fn fenced() -> &'static Stages {
    static C: OnceLock<Stages> = OnceLock::new();
    C.get_or_init(with_fences)
}
fn with_fences() -> Stages {
    fn copy(from: &std::path::Path, to: &std::path::Path) {
        std::fs::create_dir_all(to).unwrap();
        for e in std::fs::read_dir(from).unwrap() {
            let e = e.unwrap().path();
            let t = to.join(e.file_name().unwrap());
            if e.is_dir() { copy(&e, &t) } else { std::fs::copy(&e, &t).map(|_| ()).unwrap() }
        }
    }
    let dir = std::env::temp_dir().join(format!("ku-fences-{}", std::process::id()));
    copy(&home().join("self"), &dir);
    let p = dir.join("common/src/mem.ku");
    let t = std::fs::read_to_string(&p).unwrap();
    let t = t.replace("pub fn take(", "fn take_(").replace("pub fn start(", "fn start_(").replace("pub fn spare(", "fn spare_(").replace("pub fn over(", "fn over_(");
    std::fs::write(&p, t + &std::fs::read_to_string(home().join("tests/common/fences.ku")).unwrap()).unwrap();
    // What ku-parse hands on is all of its memory, with what is between the pieces.
    let p = dir.join("front/src/raw.ku");
    let t = std::fs::read_to_string(&p).unwrap();
    let open = "pub fn write(p: *u8, n: u16) {";
    assert!(t.contains(open));
    std::fs::write(&p, t.replace(open, &format!("{open}\n unsafe {{\n (0xfe00 as *usize).* = p as usize\n (0xfe02 as *u16).* = n\n (0xfe04 as *u16).* = 0\n }}\n"))).unwrap();
    // At the end of a stage all of its room is for what the next one is told.
    let p = dir.join("common/src/next.ku");
    let t = std::fs::read_to_string(&p).unwrap();
    let first = "    let rest = args[k + 1..]\n";
    assert!(t.contains(first));
    std::fs::write(&p, t.replace(first, &format!("{first}    unsafe {{ (0xfe0e as *usize).* = mem.begin() + 1200 }}\n"))).unwrap();
    let stage = |n: &str| Image::fuzix(Project::open(&dir.join(n)).unwrap().build(&small()).unwrap().code);
    let c = Stages { lex: stage("lex"), decl: stage("decl"), parse: stage("parse"), tree: stage("tree"), borrow: stage("borrow"), lower: stage("lower"), opt: stage("opt"), gen1: stage("gen"), gen2: stage("gen2"), link: stage("link"), cache: stage("cache"), list: stage("list") };
    std::fs::remove_dir_all(&dir).unwrap();
    c
}
/// The rules of SPEC, one by one, at every level. Mistakes are looked for as `ku -c` does.
#[test]
fn what_the_spec_says() {
    the_rules(&compiler().0)
}
#[test]
fn devices() {
    for l in 0..3 { device::check(&format!("-O{l}"), |s| with(&compiler().0, &[("main", s)], l)) }
}
/// The eye itself: a program that hands out memory in the same way and steps over an end.
#[test]
fn an_end_is_seen() {
    let own = std::fs::read_to_string(home().join("self/common/src/mem.ku")).unwrap().replace("pub fn take(", "fn take_(").replace("pub fn start(", "fn start_(").replace("pub fn spare(", "fn spare_(").replace("pub fn over(", "fn over_(");
    let own = own + &std::fs::read_to_string(home().join("tests/common/fences.ku")).unwrap();
    let say = std::fs::read_to_string(home().join("self/common/src/say.ku")).unwrap();
    for (what, good) in [
        ("p[9] = 1", true), ("p[10] = 1", false), ("p[13] = 1", false), ("q[9] = p[9]", true), ("q[0] = p[10]", false),
        // Behind what stays, where nothing is.
        ("k[4] = 1", true), ("k[200] = 1", false),
        ("let s = pool.spare(40)\n s[39] = 1", true), ("let s = pool.spare(40)\n s[40] = 1", false),
        // Given back, and taken again in one piece.
        ("pool.back(m)\n let r = pool.take(30)\n for i in 0..30 { r[i] = 0 }", true),
        ("pool.back(m)\n p[0] = 1", false),
    ] {
        let src = format!("use pool\nuse arena\nfn main() {{ unsafe {{ pool.start(2000, 80)\n let k = pool.keep(5)\n let m = pool.mark()\n let q = pool.take(10)\n let p = pool.take(10)\n for i in 0..10 {{ p[i] = 0 }}\n {what}\n }} }}\n");
        let i = with(&compiler().0, &[("main", &src), ("pool", &own), ("say", &say)], 0).unwrap();
        let mut w = World { fences: true, ..World::default() };
        let r = w.run(&i, None, &["x"], 60_000_000).map(|e| e.b);
        assert_eq!(r.is_ok(), good, "{what}: {r:?}")
    }
}
/// The same with an eye on the memory.
#[test]
fn nothing_beyond_an_end() {
    the_rules(fenced())
}
fn the_rules(c: &Stages) {
    // Those with a function that an interrupt calls: see `interrupts`.
    let all: Vec<_> = rules::all().into_iter().filter(|r| !rules::bare(&r.files)).collect();
    let one = |r: &rules::Case, level: u8| {
        let files: Vec<_> = r.files.iter().map(|(n, t)| (&**n, &**t)).collect();
        if matches!(r.want, rules::Want::Wrong(..)) { return all_of_it(c, &files).map(|_| (0, "no mistakes".into())) }
        run(&with(c, &files, level)?, &["x"])
    };
    let next = std::sync::atomic::AtomicUsize::new(0);
    let bad = std::sync::Mutex::new(vec![]);
    std::thread::scope(|s| {
        for _ in 0..8 {
            s.spawn(|| {
                while let Some(r) = all.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                    let levels = if matches!(r.want, rules::Want::Wrong(..)) { 0..1 } else { 0..3 };
                    if let Some(b) = levels.into_iter().find_map(|l| rules::judge(r, &one(r, l)).map(|b| format!("[-O{l}] {b}"))) {
                        bad.lock().unwrap().push(b)
                    }
                }
            });
        }
    });
    let mut bad = bad.into_inner().unwrap();
    bad.sort();
    assert!(bad.is_empty(), "{} of {}\n{}", bad.len(), all.len(), bad.join("\n"))
}
/// `ku -c`: what nobody uses is looked at too, as our own compiler always does, and nothing is made.
#[test]
fn everything_is_checked() {
    let (ku, mut d) = whole_kit();
    let check = |d: &BTreeMap<String, Vec<u8>>, what: &str| step(&ku, d.clone(), &["ku", "-c", "-L", "usr", what]);
    let before = d.len();
    // All that comes with it.
    let lib: Vec<String> = d.keys().filter_map(|k| k.strip_prefix("usr/lib/")?.strip_suffix(".ku")).filter(|n| *n != "prelude").map(|n| format!("use {n}\n")).collect();
    assert!(lib.len() > 8);
    d.insert("a/all.ku".into(), format!("{}fn main() {{ }}\n", lib.concat()).into());
    assert_eq!(check(&d, "a/all.ku").map_err(|e| panic!("{e}")).unwrap().len(), before + 1);
    // Each of them is fine as long as nobody looks.
    for (b, line) in [
        ("fn f() -> u8 { return true }", 1), ("fn f() { let x: u8 = 300 }", 1), ("fn f() { nobody() }", 1), ("let k: u8 = true", 1), ("const K = L", 1),
        ("fn f(s: []mut u8) {\n let a = s[..]\n s[0] = 1\n g(a)\n}\nfn g(s: []u8) { }", 3),
        ("own struct F { n: u8 } drop end\nfn end(f: F) { let F(_) = f }\nfn f() {\n let f = F(1)\n end(f)\n end(f)\n}", 6),
        ("var a: [4]u8\nfn f() -> u8 { return a[4] }", 2), ("fn f(n: u8) { }\nfn g() {\n f(1)\n f(1, 2)\n}", 4),
    ] {
        let src = format!("{b}\nfn main() {{ }}\n");
        let mine = ku::front_for(&src, project::target("fuzix").unwrap()).err().unwrap_or_else(|| panic!("ours takes {b}"));
        assert_eq!(mine.line, line, "{b}");
        d.insert("a/m.ku".into(), src.clone().into());
        let e = check(&d, "a/m.ku").err().unwrap_or_else(|| panic!("accepted: {b}"));
        assert!(e.starts_with(&format!("m.ku:{line}: ")), "{b}: {e}")
    }
    // Several, in the order of their lines.
    d.insert("a/m.ku".into(), "fn a() { no() }\nfn b() { }\nfn main() { b(1) }\nfn c() { let x: u8 = 256 }\n".into());
    let e = check(&d, "a/m.ku").unwrap_err();
    assert_eq!(e.lines().map(|l| l.split(':').nth(1).unwrap()).collect::<Vec<_>>(), ["1", "3", "4"], "{e}")
}
const LONG: &str = "use con
struct S { n: u8, v: u32, w: i32 }
var g: u32
var h: i32
var arr: [4]u32
var s: S
fn id(x: u32) -> u32 { return x }
fn mix(x: u32, k: u16, y: i32) -> u32 { return (x ^ u32(k)) + u32(y) }
fn neg(x: i32) -> i32 { return -x }
fn bump(x: &mut u32) -> u32 { x.* += 3
 return x.* }
fn bh(x: i32, y: i32) -> i32 { if x < y { return x }
 return y }
fn main() { f()
 con.puthex(u16(g >> 16))
 con.puthex(u16(g)) }
";
/// Programs with what they print, at the three levels in turn.
fn random(count: &str, many: u64, make: impl Fn(u64) -> Option<(String, String)> + Sync) {
    let env = |n: &str, d: u64| std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let (n, first) = (env(count, many), env("KU_SEED", 1));
    let next = std::sync::atomic::AtomicU64::new(first);
    compiler();
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| loop {
                let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if k >= first + n {
                    break;
                }
                let Some((src, want)) = make(k) else { continue };
                match with(fenced(), &[("main", &src)], (k % 3) as u8) {
                    Ok(i) => assert_eq!(run(&i, &["x"]).unwrap_or_else(|e| panic!("seed {k}: {e}\n{src}")), (0, want), "seed {k}\n{src}"),
                    Err(e) if e.contains("out of memory") || e.contains("too deep") => eprintln!("seed {k}: {e}"),
                    Err(e) => panic!("seed {k}: {e}\n{src}"),
                }
            });
        }
    })
}
#[test]
fn long_integers() {
    random("KU_LONG", 60, |k| {
        let (src, want) = long::program(LONG, k);
        Some((src, format!("{want:08X}")))
    })
}
const FUNCTIONS: &str = "use con
struct P { a: u16, b: u16, c: u16 }
fn inc(x: u16) -> u16 { return x + 1 }
fn dbl(x: u16) -> u16 { return x + x }
let table: [2]fn(u16) -> u16 = [inc, dbl]
fn times(n: u16, f: &fn(u16)) { for i in 0..n { f(i) } }
fn on(n: u16, f: &fn(u16)) { times(n, &f) }
fn map(x: u16, f: &fn(u16) -> u16) -> u16 { return f(f(x)) }
fn main() { con.putn(f()) }
";
#[test]
fn collections() {
    for (k, (extra, list)) in [collections::SLICES, collections::TRAVEL, collections::LISTS, collections::ITERATORS, collections::GIVEN].iter().enumerate() {
        for (n, (b, want)) in list.iter().enumerate() {
            let src = format!("use con\n{}{extra}fn f() -> u16 {{ {b} }}\nfn main() {{ con.putn(f()) }}\n", collections::PRE);
            let i = with(&compiler().0, &[("main", &src)], ((k + n) % 3) as u8).unwrap_or_else(|e| panic!("{e}\n{b}"));
            assert_eq!(run(&i, &["x"]), Ok((0, want.to_string())), "{b}")
        }
    }
    same("globals", include_str!("globals.ku"), &["x"])
}
#[test]
fn random_collections() {
    random("KU_LISTS", 60, |k| {
        let (src, h) = collections::program(k);
        Some((format!("use con\n{src}\nfn main() {{ con.putn(f()) }}\n"), h.to_string()))
    })
}
#[test]
fn chains_work() {
    let mut bad = vec![];
    for (n, (b, want)) in chains::cases().into_iter().enumerate() {
        let src = chains::with("use con\n", &format!("fn f() -> u16 {{ {b} }}\nfn main() {{ con.putn(f()) }}\n"));
        for level in if std::env::var("KU_ALL").is_ok() { 0..3 } else { let l = (n % 3) as u8; l..l + 1 } {
            let r = with(&compiler().0, &[("main", &src)], level).and_then(|i| run(&i, &["x"]));
            if r != Ok((0, want.to_string())) {
                bad.push(format!("-O{level} {r:?} not {want}: {b}"));
                break;
            }
        }
    }
    assert!(bad.is_empty(), "{}", bad.join("\n\n"));
    for (b, _) in chains::WRONG {
        let src = chains::with("use con\n", &format!("fn main() {{ {b} }}\n"));
        let e = with(&compiler().0, &[("main", &src)], 0).err().unwrap_or_else(|| panic!("accepted: {b}"));
        println!("{} {e}", b.escape_debug());
        assert!(e.starts_with("main.ku:"), "{e}")
    }
}
#[test]
fn random_chains() {
    random("KU_CHAINS", 60, |k| {
        let (src, h) = chains::program(k, "use con\n");
        Some((format!("{src}\nfn main() {{ con.putn(f()) }}\n"), h.to_string()))
    })
}
fn owner(items: &str, body: &str) -> String {
    format!("use con\n{}{items}\nfn f() -> u16 {{ {{ {body} }}\n return log }}\nfn main() {{ con.putn(f()) }}\n", owned::PRE)
}
#[test]
fn owned_values() {
    for (put, list) in [("", owned::WORK), (owned::PUT, owned::PLACES)] {
        for (k, (b, want)) in list.iter().enumerate() {
            let i = with(&compiler().0, &[("main", &owner(put, b))], (k % 3) as u8).unwrap_or_else(|e| panic!("{e}\n{b}"));
            assert_eq!(run(&i, &["x"]), Ok((0, want.to_string())), "{b}")
        }
    }
}
/// Every mistake is found, at the line where the compiler written in Rust finds it.
#[test]
fn mistakes_with_owned_values() {
    for (b, _) in owned::WRONG {
        let src = owner("", b);
        let e = with(&compiler().0, &[("main", &src)], 0).err().unwrap_or_else(|| panic!("accepted: {b}"));
        let want = ku::front_for(&src, project::target("fuzix").unwrap()).err().unwrap();
        // A return is where it stands, not where the variable was made.
        assert!(e.starts_with(&format!("main.ku:{}: ", want.line)), "{e}{}: {}\n{b}", want.line, want.msg)
    }
    for (b, _) in owned::WRONG_ITEMS {
        // Only what is used is looked at.
        let g: String = b.split("fn ").skip(1).enumerate().map(|(n, g)| format!("fn go{n}() {{ let g = {}\n }}\n", g.split('(').next().unwrap())).collect();
        let goes: String = (0..b.matches("fn ").count()).map(|n| format!("go{n}()\n")).collect();
        if b.starts_with("fn f()") {
            continue;
        }
        with(&compiler().0, &[("main", &owner(&format!("{b}\n{g}"), &goes))], 0).err().unwrap_or_else(|| panic!("accepted: {b}"));
    }
}
/// More than `ku-lower` has room for: it says so in words that a reader understands.
#[test]
fn too_many_owned_values() {
    let many = |n: usize, f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    let made = many(70, &|k| format!("let v{k} = open({k})\n"));
    let takes = many(70, &|k| format!("{}count(v{k}, 1)", if k == 0 { "" } else { " + " }));
    let e = with(&compiler().0, &[("main", &owner("", &format!("{made}let n = {takes}\n")))], 0).err().expect("accepted");
    assert!(e.contains("too many values with owners in one expression"), "{e}")
}
#[test]
fn random_closures() {
    random("KU_CLOSURES", 60, |k| closures::body(k).map(|(b, want)| (format!("{FUNCTIONS}fn f() -> u16 {{ {b} }}\n"), want.to_string())))
}
#[test]
fn fixed_closures() {
    same("functions", include_str!("functions.ku"), &["x"])
}
/// The same as a command, with what is known of the library: one that is lent out of a table has no
/// name, and `ku-borrow` must not look for it among those that have one.
#[test]
fn functions_out_of_a_table() {
    let src = include_str!("functions.ku");
    let r = ku::compile_for(src, &small(), project::target("fuzix").unwrap()).unwrap();
    let (ku, mut d) = whole_kit();
    d.insert("m.ku".into(), src.into());
    for level in ["-O0", "-O1", "-O2"] {
        let made = step(&ku, d.clone(), &["ku", level, "-L", "usr", "m.ku"]).unwrap_or_else(|e| panic!("{level}: {e}"));
        assert_eq!(run(&Image::fuzix(made["m"].clone()), &["x"]), run(&r, &["x"]), "{level}");
    }
}
/// Several functions with mistakes: all are told, by their lines, and by both compilers.
#[test]
fn all_mistakes() {
    let both = |src: &str, lines: &[u32]| {
        let e = with(&compiler().0, &[("main", src)], 0).err().unwrap();
        let mine = ku::front_for(src, project::target("fuzix").unwrap()).err().unwrap().in_file("main.ku").to_string();
        for (n, e) in [("ku", &*e), ("rust", &*mine)] {
            let at: Vec<u32> = e.lines().map(|l| l.strip_prefix("main.ku:").or(l.strip_prefix("line ")).and_then(|l| l.split(':').next()).and_then(|n| n.parse().ok()).unwrap_or_else(|| panic!("{n}: {l}"))).collect();
            assert_eq!(at, lines, "{n}: {e}");
        }
    };
    let main = |n: usize| format!("fn main() {{\n{} }}\n", (0..n).map(|i| format!("f{i}()\n")).collect::<String>());
    // Types, names, and what stands after a mistake in the same function.
    both(&format!("var g: u8\nfn f0() {{ g = true\n g = 1000 }}\nfn f1() {{ let x: u16 = 3 }}\nfn f2() {{ let y = none\n }}\nfn f3() {{ f1(5) }}\n{}", main(4)), &[2, 5, 7]);
    // Mistakes of grammar.
    both(&format!("fn f0() {{ let x = 1 +\n }}\nfn f1() {{ if {{ }} }}\nfn f2() {{ }}\nfn f3() {{ 5 5 }}\n{}", main(4)), &[2, 3, 5]);
    // Owners, and values that are missing.
    both(&format!("own struct F {{ n: u8 }} drop eat\nfn eat(f: F) {{ let F(n) = f }}\nfn f0() {{ let f = F(1)\n eat(f)\n eat(f) }}\nfn f1() -> u8 {{ }}\nfn f2() {{ let f = F(2)\n eat(f) }}\nfn f3() {{ let f = F(1)\n eat(f)\n eat(f) }}\n{}", main(4)), &[5, 6, 11]);
    // A first value that is read behind a mistake in a function knows nothing of the variables there.
    both("fn same(c: u8) -> u8 { return\n }\nfn up(c: u8) -> u8 { return c - 32 }\nlet modes: [2]fn(u8) -> u8 = [same, up]\nfn main() {\n    let f = same\n    print(\"{f(7)} {modes[1]('a')}\")\n}\n", &[1]);
    // Ten are enough.
    let l: String = (0..14).map(|i| format!("fn f{i}() {{ no{i}() }}\n")).collect();
    let src = format!("{l}{}", main(14));
    assert_eq!(with(&compiler().0, &[("main", &src)], 0).err().unwrap().lines().count(), 10);
    assert_eq!(ku::front(&src).err().unwrap().to_string().lines().count(), 10);
}
/// The frame of a function is made where it is first needed: ways that end before that, that
/// change a register with a parameter in it, that join again, and that go round.
#[test]
fn frames_where_they_are_needed() {
    same("frames", r#"use con
struct P { a: u8, b: u8, n: u16, next: Option<&P> }
var seen: u16
var left: u8 = 3
fn note(x: u16) -> u16 { seen = seen * 3 + x
    return seen }
fn two(p: &P, q: &P) -> u16 { return p.n * 2 + q.n }
// Over at once, by X alone.
fn short(p: &P) -> u8 {
    if p.a == 1 { return p.b }
    if p.a == 2 { return p.b + 1 }
    let x = note(p.n)
    return u8(note(p.n + x)) + p.b
}
// B is changed by the test while the number in it is still wanted.
fn number(p: &P, k: u8) -> u8 {
    if p.a > 4 { return 0 }
    let x = note(u16(p.b))
    return u8(x) + k + p.b
}
// Calls itself, so it stays a function.
fn more() -> u8 {
    left += 1
    if left < 3 { return more() }
    return left
}
// The number is wanted again only behind a call that comes after the last test.
fn after(k: u8) -> u8 {
    left = 0
    if k == 39 { return 7 }
    if k & 64 == 0 { return k }
    left = more()
    return k & 63
}
fn word(p: &P, k: u16) -> u16 {
    if p.a == 1 { return k }
    if p.b == 9 { return note(k) + k + p.n }
    return note(p.n) + k
}
// A rare way joins the common one.
fn rare(k: u8) -> u8 {
    if left == 0 {
        let x = note(7)
        let y = note(x + u16(k))
        left = u8((x ^ y) & 3) + 2
        assert(left != 0)
    }
    left -= 1
    return left
}
// The address of what is in the frame goes on.
fn inside(p: &P, k: u8) -> u8 {
    if k == 0 { return p.a }
    var t: [4]u8
    for i in 0..4 { t[i] = k + i }
    var s: u8 = 0
    for x in t { s += x }
    if s > 100 { note(u16(s)) }
    return s
}
fn round(p: &P, k: u8) -> u16 {
    var q = p
    var n: u16 = 0
    loop {
        if q.a == k { return n }
        n += two(q, p)
        let Some(r) = q.next else { break }
        q = r
    }
    return n + 1000
}
fn way(p: &P, k: u8) -> u16 {
    match k {
        0 => return p.n
        1 => return note(p.n)
        2 => { let x = note(1)
            return x + p.n + note(2) }
        3 => return two(p, p)
        _ => {}
    }
    return u16(p.b)
}
fn many(p: &P, a: u8, b: u16, c: u16) -> u16 {
    if p.a == 1 { return c }
    if a == 3 { return b + c }
    let x = note(b)
    return x + c + u16(a) + p.n
}
fn line(p: &P, from: &P) {
    print("{short(p)} {number(p, 5)} {word(p, 1000)} {inside(p, 0)} {inside(p, 30)} {many(p, 3, 5, 6)} {many(p, 4, 5, 6)}\n")
    for k in 0..5 { print("{round(from, k)} {way(p, k)} {rare(k)} ") }
    con.putc('\n')
}
fn main() {
    var c = P(5, 9, 300, None)
    var b = P(2, 9, 200, Some(&c))
    var a = P(1, 7, 100, Some(&b))
    print("{after(39)} {after(5)} {after(77)} {after(100)}\n")
    line(&a, &a)
    line(&b, &a)
    line(&c, &b)
    print("{seen}\n")
}
"#, &["x"]);
}
/// An assertion that does not hold says where it stands.
#[test]
fn an_assertion_says_where() {
    let src = "use con\nfn main(args: [][]u8) {\n con.putc('a')\n assert(args.len == 2)\n con.putc('b')\n}\n";
    for level in 0..3 {
        let i = with(&compiler().0, &[("where", src)], level).unwrap();
        assert_eq!(run(&i, &["x"]), Ok((255, "awhere.ku:4\n".into())), "-O{level}");
        assert_eq!(run(&i, &["x", "y"]), Ok((0, "ab".into())), "-O{level}");
    }
}
/// The grammar is that of the Rust version, also where nobody calls: both refuse the same lines.
#[test]
fn the_grammar_is_the_same() {
    let given = "struct S { a: u8, b: u8 }\nenum E { A(u8), B }\nfn g(a: u8) -> u8 { return a }\n";
    let cases = [
        // The last value in brackets may have a comma.
        "fn main() { let s = S(1, 2,)\nlet S(a, b,) = s\nprint(\"{a}{b}\") }",
        "fn main() { let e = E.A(1,)\nif let A(n,) = e { print(\"{n}\") } }",
        "fn main() { let o: Option<u8> = Some(1,)\nassert(true,)\nprint(\"{max(g(1,), u8(2,),)}\") }",
        "fn main() { g(,) }",
        "fn main() { let s = S(1,) }",
        // The heading and the body of a function that is not used.
        "fn f(a: u8 { }\nfn main() { }",
        "fn f(a u8) { }\nfn main() { }",
        "fn f() u8 { }\nfn main() { }",
        "fn f()\nfn main() { }",
        "fn f() -> u8\n{ return 1 }\nfn main() { }",
        "fn f() { let x = 1 +\n}\nfn main() { }",
        "fn f() { let con.b = 5 }\nfn main() { }",
        "fn f() { if let Some(1) = g(1) { } }\nfn main() { }",
        // No end: what was found before is said, too.
        "fn main() { let x = 1\nfn",
        "fn f() { x = }\nfn h() { y( }\nfn main() { }",
    ];
    let lines = |e: &str| -> Vec<u32> { e.lines().map(|l| l.strip_prefix("main.ku:").or(l.strip_prefix("line ")).and_then(|l| l.split(':').next()).and_then(|n| n.parse().ok()).unwrap_or_else(|| panic!("{l}"))).collect() };
    for c in cases {
        let src = format!("{given}{c}\n");
        let mine = ku::compile_for(&src, &small(), project::target("fuzix").unwrap());
        match (with(&compiler().0, &[("main", &src)], 0), mine) {
            (Ok(i), Ok(r)) => assert_eq!(run(&i, &["x"]), run(&r, &["x"]), "{c}"),
            (Err(e), Err(r)) => assert_eq!(lines(&e), lines(&r.in_file("main.ku").to_string()), "{c}: {e}"),
            (a, b) => panic!("{c}: ku {:?}, rust {:?}", a.err(), b.err().map(|e| e.to_string())),
        }
    }
}
/// What may be missing or fail, and texts with values in them.
#[test]
fn options_work() {
    for (n, src, want) in options::samples() {
        for level in 0..3 {
            let i = with(&compiler().0, &[("main", &src)], level).unwrap_or_else(|e| panic!("{n}: {e}"));
            let (b, said) = run(&i, &["x"]).unwrap();
            assert_eq!(format!("{said}[{b}]\n"), want, "{n} at -O{level}")
        }
    }
}
#[test]
fn mistakes_with_options() {
    for (b, ret, _) in options::WRONG {
        let src = options::wrong(b, ret);
        let e = with(&compiler().0, &[("main", &src)], 0).err().unwrap_or_else(|| panic!("accepted: {b}"));
        let want = ku::front_for(&src, project::target("fuzix").unwrap()).err().unwrap();
        assert!(e.starts_with(&format!("main.ku:{}: ", want.line)), "{e}{}: {}\n{b}", want.line, want.msg)
    }
}
/// Trees without `unsafe`: the same results, and the same mistakes at the same line.
#[test]
fn trees_with_nodes() {
    compiler();
    let bad: Vec<String> = std::thread::scope(|s| {
        let all: Vec<_> = nodes::RUNS.chunks(nodes::RUNS.len().div_ceil(4)).map(|c| s.spawn(move || {
            let mut bad = vec![];
            for (name, body, want) in c {
                let main = format!("use con\n{}{body}\nfn main() {{ con.putn(f()) }}\n", nodes::TREE);
                for level in [0, 1, 2] {
                    let got = with(&compiler().0, &[("main", &main), ("room", nodes::ROOM)], level).and_then(|i| run(&i, &["x"]));
                    if got != Ok((0, want.to_string())) { bad.push(format!("{name} at -O{level}: {got:?}, not {want}")) }
                }
            }
            bad
        })).collect();
        all.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    assert!(bad.is_empty(), "{}", bad.join("\n"))
}
#[test]
fn mistakes_with_nodes() {
    compiler();
    let t = project::target("fuzix").unwrap();
    let bad: Vec<String> = std::thread::scope(|s| {
        let all: Vec<_> = nodes::WRONG.chunks(nodes::WRONG.len().div_ceil(4)).map(|c| s.spawn(move || {
            c.iter().filter_map(|(name, body, _)| {
                let main = format!("{body}\nfn main() {{}}\n");
                let want = nodes::checked(&main, t).err().unwrap();
                let got = all_of_it(&compiler().0, &[("main", &format!("{}{main}", nodes::TREE)), ("room", nodes::ROOM)]);
                let same = got.as_ref().is_err_and(|g| g.starts_with(&format!("main.ku:{}: ", want.line)));
                (!same).then(|| format!("{name}: {}: {} and {got:?}", want.line, want.msg))
            }).collect::<Vec<_>>()
        })).collect();
        all.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    assert!(bad.is_empty(), "{}", bad.join("\n"))
}
/// Marks of an arena: the same results, and the same mistakes in the same words.
#[test]
fn marks_of_arenas() {
    compiler();
    let t = project::target("fuzix").unwrap();
    let whole = |body: &str| format!("{}{body}{}", marks::HEAD, marks::MAIN);
    let bad: Vec<String> = std::thread::scope(|s| {
        let right = marks::RIGHT.chunks(marks::RIGHT.len().div_ceil(3)).map(|c| s.spawn(move || {
            let mut bad = vec![];
            for (name, body, want) in c {
                for level in [0, 1, 2] {
                    let got = with(&compiler().0, &[("main", &whole(body))], level).and_then(|i| run(&i, &["x"]));
                    if got != Ok((0, want.to_string())) { bad.push(format!("{name} at -O{level}: {got:?}, not {want}")) }
                }
            }
            bad
        }));
        let wrong = marks::WRONG.chunks(marks::WRONG.len().div_ceil(2)).map(|c| s.spawn(move || {
            c.iter().filter_map(|(name, .., body)| {
                let want = ku::front_for(&whole(body), t).err().unwrap();
                let got = with(&compiler().0, &[("main", &whole(body))], 0).err();
                let same = got.as_ref().is_some_and(|g| g.starts_with(&format!("main.ku:{}: {}", want.line, want.msg)));
                (!same).then(|| format!("{name}: {}: {} and {got:?}", want.line, want.msg))
            }).collect::<Vec<_>>()
        }));
        let many = [s.spawn(move || marks::HOLDS.iter().filter_map(|(name, b, n)| {
            let got = |more| with(&compiler().0, &[("main", &whole(&marks::holding(b, more)))], 0).err();
            let (eight, nine) = (got(8 - n), got(9 - n));
            (eight.is_some() || !nine.as_ref().is_some_and(|e| e.contains("more than 8 marks in one function; split it"))).then(|| format!("holds {name}: {eight:?} and {nine:?}"))
        }).collect::<Vec<_>>())];
        let all: Vec<_> = right.chain(wrong).chain(many).collect();
        all.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    assert!(bad.is_empty(), "{}", bad.join("\n"))
}
/// What nobody uses is looked at as well, and nothing of it gets into the program.
#[test]
fn mistakes_in_what_nobody_uses() {
    let t = project::target("fuzix").unwrap();
    let head = "own struct F { n: u8 } drop end\nfn end(f: F) { let F(_) = f }\nstruct Li<T> { l: [..2]T }\nvar g: [4]u8\nfn get(s: []u8, i: u8) -> u8 { return s[i] }\n";
    let main = "\nfn main() { print(\"{get(g[..], 2)}\") }\n";
    let wrong = [
        "fn f() -> u8 { return 300 }", "fn f(a: u8) { return b }", "fn f(a: F) { end(a)\n end(a) }", "fn f() -> []u8 { var a: [3]u8\n return a[..] }",
        "fn f() { var a = g[..]\n g[0] = 1\n h(a) }\nfn h(a: []u8) { }", "fn f() { var a: u8\n h(a) }\nfn h(a: u8) { h(3) }",
        "struct Q { l: Li<F> }", "var q: Li<F>", "fn f(q: []Li<F>) { }", "fn f(p: *u8) { let q: Option<*Li<F>> = None }",
    ];
    for b in wrong {
        let src = format!("{head}{b}{main}");
        let line = ku::front_for(&src, t).err().unwrap_or_else(|| panic!("accepted: {b}")).line;
        let said = with(&compiler().0, &[("main", &src)], 0).err().unwrap_or_else(|| panic!("ku accepts: {b}"));
        assert!(said.starts_with(&format!("main.ku:{line}: ")), "{b}: line {line} and {said}")
    }
    // Also in another file, but not in one that comes with ku: here `term` finds too little in the
    // tty.ku that the program has.
    let dir = std::env::temp_dir().join(format!("ku-{}-comes", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let both = |main: &str, tty: &str, level: u8| {
        std::fs::write(dir.join("tty.ku"), tty).unwrap();
        let places = ku::modules::Places { dirs: vec![dir.clone()], target: t.files, ..Default::default() };
        let mine = ku::modules::load("main.ku", main, &places).and_then(|m| ku::check(&m)).err().map(|e| (std::path::Path::new(&*e.file.unwrap()).file_name().unwrap().to_str().unwrap().replace(" (comes with ku)", ""), e.line));
        let said = with(&compiler().0, &[("main", main), ("tty", tty)], level).err();
        match (&mine, &said) {
            (None, None) => (),
            (Some((f, line)), Some(s)) if s.starts_with(&format!("{f}:{line}: ")) => (),
            _ => panic!("{mine:?} and {said:?}")
        }
        mine.map(|m| m.0)
    };
    let tty = "use con\npub fn write(s: []u8) { con.write(s) }\n";
    let write = "use term\nfn main() { term.write(\"a\")\n term.flush() }\n";
    for level in [0, 2] {
        assert_eq!(both(write, tty, level), None);
        assert_eq!(both(&write.replace(" }", "\n term.key() }"), tty, level).as_deref(), Some("term.ku"));
        assert_eq!(both(write, &format!("{tty}fn f() -> u8 {{ return 300 }}\n"), level).as_deref(), Some("tty.ku"))
    }
    std::fs::remove_dir_all(&dir).unwrap();
    // Neither what it calls with nor its texts and variables matter.
    let more = "var room: [90]u8\nvar word = \"not there\"\nfn f(i: u8) -> u8 { room[i] = 1\n print(\"{word} and this\")\n return get(room[..], i) + get(g[..], 200) }\nfn h() -> u8 { return f(3) }";
    for level in 0..3 {
        let code = |b: &str| with(&compiler().0, &[("main", &format!("{head}{b}{main}"))], level).unwrap().code;
        let (without, with_it) = (code(""), code(more));
        assert!(without == with_it, "-O{level}: {} and {} bytes", without.len(), with_it.len())
    }
}
/// Some mistakes are only known when all functions were read. What was noted of them until then may
/// have been in a file for a while, and they are told of the file that they are in.
#[test]
fn mistakes_that_are_found_at_the_end() {
    let main = "use far\nfn main() { far.start() }\n";
    let mark = "use arena\nuse con\nstruct Num { v: u8, line: u16 } new trees\nvar trees: arena.Arena\nvar room: [100]u8\npub fn start() {\n unsafe { arena.give(&mut trees, &mut room) }\n let m = arena.mark(&mut trees)\n let a = new Num(1, 3)\n arena.back(m)\n con.putn(a.line)\n}\n";
    let many = |n: usize, last: &str| {
        let all = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
        let vars = (0..8).map(|i| format!("var v{i}: u8\n")).collect::<String>();
        let each = (0..8).map(|i| format!("v{i} += 1; ")).collect::<String>();
        format!("use con\nvar text: [4]u8\nfn deep() {{ text[0] = 65 }}\n{vars}{}pub fn start() {{\n deep()\n{} let s = text[..1]\n {last}\n con.write(s)\n}}\n", all(&|i| format!("fn f{i}() {{ {each}}}\n")), all(&|i| format!(" f{i}()\n")))
    };
    let c = &compiler().0;
    let of = |far: &str| with(c, &[("main", main), ("far", far)], 0);
    assert_eq!(of(mark).unwrap_err(), "far.ku:9: 'm' gives back what 'a' leads to, but that is used later\n");
    for n in [3, 100] {
        let line = 2 * n + 15;
        assert_eq!(of(&many(n, "deep()")).unwrap_err(), format!("far.ku:{line}: a view of a global is used in or behind this call, which changes that\n"));
        assert_eq!(run(&of(&many(n, "f1()")).unwrap(), &["x"]).unwrap().1, "A");
        // Nothing of it stays.
        let mut d = compiler().1.clone();
        d.insert("src/main.ku".into(), main.into());
        d.insert("src/far.ku".into(), many(n, "f1()").into());
        beside(c, &mut d, "");
        let d = step(&c.lex, d, &["ku-lex", "out.j", "main", "src", "lib"]).unwrap();
        let d = step(&c.decl, d, &["ku-decl", "out.j", "out.k0", "out.k"]).unwrap();
        let d = step(&c.parse, d, &["ku-parse", "out.k0", "out.j", "out.kr", "out.k"]).unwrap();
        let d = step(&c.tree, d, &["ku-tree", "out.kr", "out.j", "out.k0", "out.k"]).unwrap();
        let d = step(&c.borrow, d, &["ku-borrow", "out.kr", "out.j", "out.k0", "out.k"]).unwrap();
        assert!(!d.contains_key("out.kr"))
    }
}
/// What ku-parse had in memory is still there when ku-tree makes the trees, in its old place, and
/// ku-tree has what is between its own end and that: the difference in size between the two. A
/// program needs no more of it than for the longest name, and for the statements that give a variable without a
/// value what it begins with. So it can only run out here, when one of the two has another size.
#[test]
fn ku_tree_is_smaller_than_ku_parse() {
    let c = &compiler().0;
    let of = |n: &str| sources(n);
    let small = vec![("main".to_string(), "fn main() {}\n".to_string())];
    // Names as long as they may be, and what gets a node of its own there.
    let name = "x".repeat(59);
    let many = format!("use con\nown struct Big {{ a: u16, b: u16, c: u16, d: u16 }} drop {0}\nfn {0}(b: Big) {{ let Big(a, _, _, _) = b\n con.putn(a) }}\nfn f({1}) {{\n var p: Option<*u8> = None\n{2}}}\nfn main() {{ f({3}) }}\n",
        name, (0..6).map(|i| format!("{}{i}: Big, ", &name[1..])).collect::<String>().trim_end_matches(", "), " p = None\n".repeat(80), vec!["Big(1, 2, 3, 4)"; 6].join(", "));
    let programs = [("small", small), ("many", vec![("main".to_string(), many)]), ("lex", of("lex")), ("lower", of("lower"))];
    // The names of the files are on the stack, as long as the system lets them be: that is no part of it.
    let between = |parse: &Image, tree: &Image, files: &[(String, String)], to: &str| {
        let t: Vec<String> = ["out.j", "out.kr", "out.k", "out.k0"].iter().map(|n| format!("{to}{n}")).collect();
        let [j, kr, k, k0] = [0, 1, 2, 3].map(|i| t[i].as_str());
        let mut d = compiler().1.clone();
        for (n, t) in files { d.insert(format!("src/{n}.ku"), t.as_bytes().to_vec()); }
        let mut d = step(&c.lex, d, &["ku-lex", j, "main", "src", "lib"])?;
        d.insert("ku-parse".into(), parse.code.clone());
        d.insert("ku-tree".into(), tree.code.clone());
        d.insert("ku-list".into(), c.list.code.clone());
        let d = step(&c.decl, d, &["ku-decl", j, k0, k])?;
        let d = step(parse, d, &["ku-parse", k0, j, kr, k])?;
        let said = step_said(tree, d, &["ku-tree", kr, j, k0, k])?.1;
        Ok::<usize, String>(said.split(' ').next().unwrap().parse().unwrap())
    };
    let check = |set: &str, parse: &Image, tree: &Image| {
        // Stages made with -O0 are too large to compile ku-lex, or one that is larger.
        let programs = &programs[..if set == "-O0" { 2 } else { 4 }];
        let long = "folder/".repeat(15);
        let all: Vec<_> = programs.iter().map(|p| (p, "")).chain([(&programs[programs.len() / 2], &*long)]).map(|((n, files), to)| match between(parse, tree, files, to) {
            Ok(k) => k,
            Err(e) if e.contains("do not belong together") => panic!("{set}: ku-tree has become too large for the place that ku-parse leaves for it: less than 256 bytes are between the two; make ku-tree smaller"),
            Err(e) => panic!("{set}, {n}: {e}"),
        }).collect();
        eprintln!("{set}: {all:?} bytes between ku-tree and what ku-parse had");
        let (least, most) = (*all.iter().min().unwrap(), *all.iter().max().unwrap());
        assert!(most - least <= 400, "{set}: it depends on the program: {all:?}");
        assert!(least >= 256, "{set}: ku-tree has become too large for the place that ku-parse leaves for it: only {least} bytes are between the two; make ku-tree smaller");
    };
    let make = |n: &str, level: u8| {
        let files = sources(n);
        with(c, &files.iter().map(|(n, t)| (n.as_str(), t.as_str())).collect::<Vec<_>>(), level).unwrap()
    };
    std::thread::scope(|s| {
        s.spawn(|| check("made by the Rust version", &c.parse, &c.tree));
        for (set, level) in [("-O0", 0), ("-O1", 1), ("-O2", 2)] {
            let (check, make) = (&check, &make);
            s.spawn(move || std::thread::scope(|s| {
                let parse = s.spawn(|| make("parse", level));
                let tree = make("tree", level);
                check(set, &parse.join().unwrap(), &tree)
            }));
        }
    })
}
/// Both compilers find the same, at the same line.
#[test]
fn views_of_what_changes() {
    compiler();
    let t = project::target("fuzix").unwrap();
    let bad: Vec<String> = std::thread::scope(|s| {
        let all: Vec<_> = views::ALL.chunks(views::ALL.len().div_ceil(4)).map(|c| s.spawn(move || {
            c.iter().filter_map(|(name, body, _)| {
                let src = views::program(body);
                let want = ku::front_for(&src, t).err();
                let got = with(&compiler().0, &[("main", &src)], 0).err();
                let same = match (&want, &got) {
                    (None, None) => true,
                    (Some(w), Some(g)) => g.starts_with(&format!("main.ku:{}: ", w.line)),
                    _ => false,
                };
                (!same).then(|| format!("{name}: {want:?} and {got:?}"))
            }).collect::<Vec<_>>()
        })).collect();
        all.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    assert!(bad.is_empty(), "{}", bad.join("\n"))
}
/// Many calls while a global is looked at: what is kept of them must not be written over.
#[test]
fn many_calls_during_a_view() {
    let t = project::target("fuzix").unwrap();
    let program = |calls: usize, wrong: Option<usize>| {
        let mut s = String::from("use con\nvar g: [4]u8 = [65, 66, 67, 68]\nfn bad() { g[0] = 1 }\n");
        (0..calls).for_each(|i| s += &format!("fn f{i}() {{ con.putn({i}) }}\n"));
        // Two functions: what is kept of the first one is still needed behind the second.
        for f in 0..2 {
            s += &format!("fn t{f}() {{\nlet s = g[..]\n");
            (0..calls).for_each(|i| s += &if f == 0 && wrong == Some(i) { "bad()\n".into() } else { format!("f{i}()\n") });
            s += "con.write(s)\n}\n";
        }
        s + "fn main() {\nt0()\nt1()\n}\n"
    };
    for name in ["m", "a_rather_long_name_for_a_file_of_a_program"] {
        for calls in [1, 8, 12, 16, 24, 32, 40] {
            same(name, &program(calls, None), &["x"]);
            for wrong in [0, calls / 2, calls - 1] {
                let src = program(calls, Some(wrong));
                let want = ku::front_for(&src, t).err().unwrap().line;
                let got = with(&compiler().0, &[(name, &src)], 0).err().unwrap_or_else(|| panic!("{name}, {calls} calls, {wrong}: not found"));
                assert!(got.starts_with(&format!("{name}.ku:{want}: ")), "{name}, {calls} calls, {wrong}: line {want}, but {got}")
            }
        }
    }
}
/// Whatever goes behind a pointer needs `unsafe`, also where no `.*` is written. What was only
/// lent, or just made with `&`, does not.
#[test]
fn behind_a_pointer() {
    let t = project::target("fuzix").unwrap();
    let head = "enum E { A(u16), B }\nstruct S { e: E, n: u16 }\nvar g: E\nvar s: S\nvar o: Option<u16>\nvar l: [..4]u8\nvar a: [4]u8\nfn take(s: []u8) -> u16 { return u16(s.len) }\n";
    let raw = [
        "fn f(p: *E) -> u16 {\nmatch p.* { A(n) => return n, B => return 0 }\n}",
        "fn f(p: *E) {\nmatch p.* { A(ref mut n) => n.* = 3, B => {} }\n}",
        "fn f(p: *S) -> u16 {\nmatch p.e { A(n) => return n, B => return 0 }\n}",
        "fn f(p: *E) -> u16 {\nif let A(n) = p.* { return n }\nreturn 0\n}",
        "fn f(p: *E) -> u16 {\nlet A(n) = p.* else { return 0 }\nreturn n\n}",
        "fn f(p: *E) {\nwhile let A(n) = p.* { g = A(n) }\n}",
        "fn f(p: *Option<u16>) -> u16 {\nif let Some(n) = p.* { return n }\nreturn 0\n}",
        "fn f(p: *[4]u8) -> u16 {\nlet s = p[..]\nreturn u16(s.len)\n}",
        "fn f(p: *[4]u8) -> u16 {\nlet s = p[1..3]\nreturn u16(s.len)\n}",
        "fn f(p: *u8) -> u16 {\nlet s = p[0..3]\nreturn u16(s.len)\n}",
        "fn f(p: *[..4]u8) -> u16 {\nlet s = p[..]\nreturn u16(s.len)\n}",
        "fn f(p: *[..4]u8) {\np.push(3)\n}",
        "fn f(p: *[..4]u8) {\np.clear()\n}",
        "fn f(p: *[..4]u8) -> u16 {\nif let Some(n) = p.pop() { return u16(n) }\nreturn 0\n}",
        "fn f(p: *[..4]u8) -> u16 {\nreturn u16(p.len)\n}",
        "fn f(p: *u8) -> u8 {\nreturn p[1]\n}",
        "fn f(p: *S) {\np.n = 1\n}",
        "fn f(p: *S) -> *u16 {\nreturn &p.n as *u16\n}",
        "fn f(p: *u8) -> *u8 {\nreturn &p[1] as *u8\n}",
    ];
    let safe = [
        "fn f(p: &E) -> u16 {\nmatch p.* { A(n) => return n, B => return 0 }\n}",
        "fn f(p: &mut E) {\nmatch p.* { A(ref mut n) => n.* = 3, B => {} }\n}",
        "fn f(p: &E) -> u16 {\nif let A(n) = p.* { return n }\nreturn 0\n}",
        "fn f(p: &[4]u8) -> u16 {\nlet s = p[..]\nreturn u16(s.len)\n}",
        "fn f(p: &mut [..4]u8) {\np.push(3)\n}",
        "fn f() -> u16 {\nlet p = &g\nmatch p.* { A(n) => return n, B => return 0 }\n}",
        "fn f() -> u16 {\nlet p = &a\nlet s = p[..]\nreturn u16(s.len)\n}",
        "fn f() -> u16 {\nreturn take(&a) + take(&l) + take(a[1..]) + take(\"abc\")\n}",
        "fn f() {\nlet p = &mut l\np.push(3)\n}",
        "fn f(p: *[4]u8) -> u16 {\nreturn u16(p.len)\n}",
        "fn f() -> u16 {\nlet p = &g\nlet s = format(&mut a, \"x\")\nreturn u16(s.len) + take(s[..1])\n}",
    ];
    let bad: Vec<String> = std::thread::scope(|s| {
        let all: Vec<_> = raw.iter().map(|b| (*b, true)).chain(safe.iter().map(|b| (*b, false))).collect();
        let parts: Vec<_> = all.chunks(all.len().div_ceil(4)).map(|c| {
            let c = c.to_vec();
            s.spawn(move || c.into_iter().filter_map(|(b, raw)| {
                let mut wrong = vec![];
                // With `unsafe` around all of it, where that is needed.
                for trusted in if raw { &[false, true][..] } else { &[false] } {
                    let trusted = *trusted;
                    // Only what is called is looked at.
                    let of = [("()", ""), ("[4]u8", "a"), ("[..4]u8", "l"), ("Option<", "o"), ("u8", "a[0]"), ("E", "g"), ("S", "s")];
                    let (_, given) = of.iter().find(|(t, _)| ["fn f(p: *", "fn f(p: &", "fn f(p: &mut ", "fn f"].iter().any(|h| b.starts_with(&format!("{h}{t}")))).unwrap();
                    let given = if given.is_empty() { String::new() } else { format!("&{}{given}{}", if b.starts_with("fn f(p: &mut ") { "mut " } else { "" }, b.strip_prefix("fn f(p: *").map_or(String::new(), |t| format!(" as *{}", &t[..t.find(')').unwrap()]))) };
                    let b = if trusted { b.replacen("{\n", "{ unsafe {\n", 1) + " }" } else { b.to_string() };
                    let src = format!("{head}{b}\nfn main() {{ let r = f({given}) }}\n");
                    let src = if b.contains("->") { src } else { src.replace("let r = ", "") };
                    let line = src[..src.find("fn f(").unwrap()].lines().count() + 2;
                    let ours = ku::front_for(&src, t).err().map(|e| format!("main.ku:{}: {}", e.line, e.msg));
                    let own = with(&compiler().0, &[("main", &src)], 0).err();
                    let ok = |e: &Option<String>| match e {
                        Some(e) => raw && !trusted && e.starts_with(&format!("main.ku:{line}: ")) && e.contains("only used in unsafe"),
                        None => !raw || trusted,
                    };
                    if !ok(&ours) || !ok(&own) { wrong.push(format!("unsafe {trusted}: {ours:?} and {own:?}\n{b}")) }
                }
                (!wrong.is_empty()).then(|| wrong.join("\n"))
            }).collect::<Vec<_>>())
        }).collect();
        parts.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    assert!(bad.is_empty(), "{}", bad.join("\n\n"))
}
/// What a pointer leads to is only used in `unsafe { }`, wherever it came from.
#[test]
fn a_pointer_that_came_from_elsewhere() {
    let t = project::target("fuzix").unwrap();
    let head = "use arena\nstruct S { n: u8, l: [..4]u8 }\nstruct Q { p: *u16 }\nenum E { A(u16), B }\nvar r: arena.Arena\nfn at(p: *u16) -> *u16 { return p + 5000 }\nfn os(p: *S) -> *S { return p + 50 }\nfn oe(p: *E) -> *E { return p + 50 }\nfn oa(p: *[4]u8) -> *[4]u8 { return p + 50 }\nfn may(p: *u16) -> Option<*u16> { return Some(p + 5000) }\nfn with(f: &fn() -> *u16) -> *u16 { return f() }\nfn w(p: &mut u16) { p.* = 7 }\n";
    let first = "fn main() { var a: u16 = 1\n var s = S(1, [])\n var e = A(1)\n var l: [4]u8\n arena.start(&mut r, 600)\n";
    let wrong = [
        "let k = at(&a as *u16)\n k.* = 7", "let k: *u16 = at(&a as *u16)\n print(\"{k.*}\")", "at(&a as *u16).* = 7", "let k = os(&s as *S)\n k.n = 7", "let k = os(&s as *S)\n k.l.push(1)", "let k = os(&s as *S)\n let c = k.*",
        "let k = arena.take(&mut r, 2)\n k.* = 7", "let k = oe(&e as *E)\n match k.* { A(ref mut n) => n.* = 7\n B => {} }", "let k = oa(&l as *[4]u8)\n for p in &mut k.* { p.* = 7 }", "for q in &mut l { let k = os(&s as *S)\n k.n = q.* }",
        "let k = with(|| { return at(&a as *u16) })\n k.* = 7", "let f = at\n let k = f(&a as *u16)\n k.* = 7", "let k = if a == 1 { at(&a as *u16) } else { &a as *u16 }\n k.* = 7", "let q = Q(&a as *u16)\n q.p.* = 7",
        "let (k, n) = (at(&a as *u16), 1)\n k.* = 7", "let k = at(&a as *u16) as *u8\n k.* = 7", "let k = at(&a as *u16)\n w(&mut k.*)",
        // What a loop or a chain goes over, and what a part of an expression gives.
        "var x: [..2]*S\n x.push((&s as *S) + 500)\n for k in x { k.n = 7 }", "for k in (&mut l).map(|q| (q as *u8) + 500) { k.* = 7 }", "let k = (0..2).map(|i| (&a as *u16) + 500).any(|k| k.* == 9)",
        "let k = (0..2).map(|i| (&a as *u16) + 500).fold(0, |z, k| z + k.*)", "var x: [..2]*u16\n x.push(&a as *u16)\n for (p, k) in (&mut l).zip(x) { k.* = 7 }", "let k = (if a == 0 { (&a as *u16) + 500 } else { &a as *u16 }).*",
        "if let Some(k) = may(&a as *u16) { k.* = 7 }", "let o = Some(&a as *u16)\n match o { Some(k) => k.* = 7\n None => {} }",
    ];
    let bad: Vec<String> = std::thread::scope(|s| {
        let all: Vec<_> = wrong.chunks(wrong.len().div_ceil(4)).map(|c| s.spawn(move || c.iter().filter_map(|b| {
            let src = format!("{head}{first} {b}\n}}\n");
            let ours = ku::front_for(&src, t).err().map(|e| format!("main.ku:{}: {}", e.line, e.msg));
            let own = with(&compiler().0, &[("main", &src)], 0).err();
            let ok = |e: &Option<String>| e.as_ref().is_some_and(|e| e.contains("only used in unsafe"));
            let same = ours.as_ref().zip(own.as_ref()).is_some_and(|(a, b)| a.split(' ').next() == b.split(' ').next());
            let trusted = ku::front_for(&format!("{head}{first} unsafe {{ {b} }}\n}}\n"), t).err();
            (!ok(&ours) || !ok(&own) || !same || trusted.is_some()).then(|| format!("{ours:?} and {own:?}, unsafe: {trusted:?}\n{b}"))
        }).collect::<Vec<_>>())).collect();
        all.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    assert!(bad.is_empty(), "{}", bad.join("\n\n"))
}
/// The elements themselves in a chain, and addresses that `map` makes of them, may be followed. As long as they
/// are, nobody may change what they lead to.
#[test]
fn addresses_on_their_way_through_a_chain() {
    let t = project::target("fuzix").unwrap();
    let head = "struct S { n: u16, m: u16 }\nvar g: [3]u16\nfn go(f: &fn(u16) -> u16) -> u16 { return f(3) }\nfn main() { var l: [3]S\n for s in &mut l { s.* = S(1, 2) }\n for p in &mut g { p.* = 5 }\n var v: u16 = 4\n";
    let fine = [
        ("for p in (&mut l).map(|s| &mut s.m) { p.* += 1 }\n for (i, p) in (&l).map(|s| &s.m).enumerate() { print(\"{i}{p.*} \") }", "03 13 23 "),
        ("for p in (0..2).map(|i| &g[i]) { print(\"{go(|x| x + p.*)} \") }", "8 8 "),
        ("for p in (&mut g).map(|p| p).filter(|p| p.* > 4) { p.* -= 1 }\n print(\"{g[2]} {(&l).map(|s| &s.m).any(|m| m.* == 2)}\")", "4 true"),
        ("for (a, b) in (&mut g).rev().zip(&l) { a.* += b.n }\n print(\"{g[0]} {(0..2).fold(&g[0] as *u16, |p, i| p + 1) == &g[2] as *u16}\")", "6 true"),
        ("print(\"{(if v == 4 { &v } else { &g[0] }) as *u16 == &v as *u16}\")", "true"),
    ];
    for (b, want) in fine {
        let src = format!("{head} {b}\n}}\n");
        let ours = ku::compile_for(&src, &Options::default(), t).unwrap_or_else(|e| panic!("{e}\n{b}"));
        assert_eq!(run(&ours, &["x"]).unwrap().1, want, "{b}");
        for level in [0, 2] { assert_eq!(run(&with(&compiler().0, &[("main", &src)], level).unwrap_or_else(|e| panic!("{e}\n{b}")), &["x"]).unwrap().1, want, "-O{level}: {b}") }
    }
    let wrong = [
        ("for p in (0..2).map(|i| &g[i]) {\n g[0] = 7\n print(\"{p.*}\") }", 1), ("for p in (0..2).map(|i| &v) {\n v = 7\n print(\"{p.*}\") }", 1), ("let k = (0..2).map(|i| &v).any(|p| {\n v = 7\n p.* == 7 })", 1),
        ("for p in (&mut l).map(|s| &s.m) { p.* = 1 }", 0), ("for p in (&l).map(|s| &mut s.m) { p.* = 1 }", 0),
    ];
    for (b, line) in wrong {
        let src = format!("{head} {b}\n}}\n");
        assert_eq!(ku::front_for(&src, t).err().unwrap_or_else(|| panic!("accepted: {b}")).line, 8 + line, "{b}");
        let own = with(&compiler().0, &[("main", &src)], 0).err().unwrap_or_else(|| panic!("ku accepts: {b}"));
        assert!(own.starts_with(&format!("main.ku:{}: ", 8 + line)), "{b}: {own}")
    }
    // A mistake in a closure without lines of its own is told where that stands.
    let src = format!("{head} let k = (&v as *u16) + 9\n\n print(\"{{go(|x| x + k.*)}}\")\n}}\n");
    assert!(with(&compiler().0, &[("main", &src)], 0).unwrap_err().starts_with("main.ku:10: "))
}
/// Both compilers accept the same, and nothing that has an owner is left behind.
#[test]
fn random_flights() {
    let (yes, no) = (std::sync::atomic::AtomicU64::new(0), std::sync::atomic::AtomicU64::new(0));
    let t = project::target("fuzix").unwrap();
    random("KU_FLIGHTS", 160, |k| {
        let src = options::flights(k);
        let mine = with(&compiler().0, &[("main", &src)], (k % 3) as u8);
        match ku::compile_for(&src, &ku::codegen::Options::default(), t) {
            Err(e) => {
                let m = mine.err().unwrap_or_else(|| panic!("seed {k}: only one says {}\n{src}", e.msg));
                assert!(m.starts_with("main.ku:"), "seed {k}: {m}\n{src}");
                no.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                None
            }
            Ok(i) => {
                let (b, said) = run(&i, &["x"]).unwrap_or_else(|e| panic!("seed {k}: {e}\n{src}"));
                assert!(b == 0 && said.ends_with(" 0"), "seed {k}: {said}\n{src}");
                yes.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                Some((src, said))
            }
        }
    });
    let (yes, no) = (yes.into_inner(), no.into_inner());
    println!("{yes} accepted, {no} refused");
    assert!(yes > 0 && no > 0, "{yes} {no}")
}
/// To change a number in an enum where it is takes no longer than to put a new one there.
#[test]
fn a_value_changed_where_it_is() {
    let src = |arm: &str| format!("enum X {{ Num(u16), Neg(u8) }}\nstruct T {{ is: X, up: u8 }}\nvar pool: [16]T\nfn main() {{\n for i in 0..16 {{ pool[i] = T(Num(i as u16), 0) }}\n for k in 0..50 {{ for i in 0..16 {{ match pool[i].is {{ {arm}\n _ => {{}} }} }} }}\n if let Num(n) = pool[3].is {{ print(\"{{n}}\") }}\n}}\n");
    let t = project::target("fuzix").unwrap();
    let both = |arm: &str| {
        let s = src(arm);
        let theirs = ku::compile_for(&s, &ku::codegen::Options::default(), t).unwrap();
        [theirs, with(&compiler().0, &[("main", &s)], 2).unwrap()].map(|i| {
            let e = World::default().run(&i, None, &["x"], 60_000_000).unwrap();
            assert_eq!(String::from_utf8_lossy(&e.said), "53");
            e.cycles
        })
    };
    let (there, new) = (both("Num(ref mut n) => n.* += 1"), both("Num(n) => pool[i].is = Num(n + 1)"));
    assert!(there[0] <= new[0] && there[1] <= new[1], "{there:?} {new:?}")
}
/// An array stays where it is while a loop goes over it, also when the turn is the last one.
#[test]
fn arrays_that_a_loop_goes_over() {
    let src = |inside: &str, behind: &str| {
        format!("own struct F {{ n: u8 }} drop c\nfn c(f: F) {{ let F(_) = f }}\nfn mk() -> [2]F {{ return mk() }}\nfn take(a: [2]F) {{ }}\nfn look(f: &F) {{ }}\nfn main() {{\n let b = mk()\n for x in &b {{\n let y = mk()\n for z in &y {{ }}\n {inside}\n break\n }}\n {behind}\n}}\n")
    };
    let t = project::target("fuzix").unwrap();
    let (good, bad) = (src("take(y)", "take(b)"), src("take(b)\n look(x)", ""));
    assert!(ku::front_for(&good, t).is_ok());
    with(&compiler().0, &[("main", &good)], 0).unwrap();
    let want = ku::front_for(&bad, t).err().unwrap();
    assert_eq!(with(&compiler().0, &[("main", &bad)], 0).err().unwrap().trim(), format!("main.ku:{}: {}", want.line, want.msg))
}
/// A type with itself inside is a mistake, not the end of the compiler.
#[test]
fn types_without_an_end() {
    let t = project::target("fuzix").unwrap();
    for b in ["struct N { v: u8, next: Option<N> }", "enum N { A, B(u8, N) }", "struct M { n: [2]N }\nstruct N { m: Option<M> }", "struct B<T> { v: T, more: Option<B<T>> }\nstruct N { b: B<u8> }"] {
        for own in ["", "own struct F { n: u8 } drop end\nfn end(f: F) { let F(_) = f }\n"] {
            let src = format!("{own}{b}\nfn go(n: &N) {{ }}\nfn take(n: N) {{ let k = n }}\nfn main() {{ let g = go\n let t = take }}\n");
            for e in [with(&compiler().0, &[("main", &src)], 0).err(), ku::front_for(&src, t).err().map(|e| e.msg)] {
                assert!(e.as_ref().is_some_and(|e| e.contains("contains itself")), "{e:?}\n{src}")
            }
        }
    }
}
#[test]
fn random_failures() {
    random("KU_FAILS", 60, |k| Some(options::failing(k)))
}
#[test]
fn random_texts() {
    random("KU_TEXTS", 60, |k| Some(options::texts(k)))
}
#[test]
fn outside_stops_and_inside_costs_nothing() {
    for level in 0..3 {
        let make = |b: &str| with(&compiler().0, &[("m", &ranges::small(b))], level).unwrap_or_else(|e| panic!("{b}: {e}"));
        std::thread::scope(|s| {
            s.spawn(|| for b in ranges::STOP {
                let r = run(&make(b), &["x"]).unwrap_or_else(|e| panic!("{b}: {e}"));
                assert!(r.0 == 255 && r.1.starts_with("index out of range at $"), "-O{level} {b}: {r:?}");
            });
            for (b, want) in ranges::GONE {
                let i = make(b);
                assert_eq!((ranges::checks(&i.code), run(&i, &["x"]).unwrap()), (false, (*want, String::new())), "-O{level} {b}")
            }
        })
    }
    for b in ["return a[8]", "return a[..9][0]", "return \"abc\"[3]", "return a[5..3][0]"] {
        let e = with(&compiler().0, &[("m", &ranges::small(b))], 0).err().unwrap_or_else(|| panic!("accepted: {b}"));
        assert!(e.starts_with("m.ku:7: "), "{b}: {e}")
    }
}
#[test]
fn no_way_to_an_element_goes_without_a_check() {
    let all = touch::all();
    let wrong = std::sync::Mutex::new(vec![]);
    std::thread::scope(|s| {
        for part in 0..8 {
            let (all, wrong) = (&all, &wrong);
            s.spawn(move || {
                for (m, t) in all.iter().enumerate().skip(part).step_by(8) {
                    for level in (0..3).filter(|l| touch::every() || (m / 14 + m) % 3 == *l as usize) {
                        let i = match with(&compiler().0, &[("m", &t.src)], level) {
                            Ok(i) => i,
                            Err(e) => {
                                let n = e.split(':').nth(1).and_then(|n| n.parse::<usize>().ok()).unwrap_or(1);
                                wrong.lock().unwrap().push(format!("{}: {e}\n{}", t.name, t.src.lines().nth(n - 1).unwrap_or("")));
                                break;
                            }
                        };
                        for (k, w) in t.ways.iter().enumerate() {
                            for inside in [false, true] {
                                let r = run(&i, &touch::args(k, inside));
                                if !r.as_ref().is_ok_and(|r| touch::fine(r.0, &r.1, inside)) {
                                    wrong.lock().unwrap().push(format!("-O{level} {}, inside: {inside}: {w}\n  {r:?}", t.name))
                                }
                            }
                        }
                    }
                }
            });
        }
    });
    let wrong = wrong.into_inner().unwrap();
    assert!(wrong.is_empty(), "{} wrong\n{}", wrong.len(), wrong.iter().take(400).cloned().collect::<Vec<_>>().join("\n"))
}
/// An index outside stops at the same place, whatever each compiler knows of it.
#[test]
fn random_ranges() {
    ranges_agree(1_000_000, ranges::program)
}
#[test]
fn random_calls() {
    ranges_agree(2_000_000, ranges::calling)
}
fn ranges_agree(from: u64, program: fn(u64) -> String) {
    let count: u64 = std::env::var("KU_RANGES").ok().and_then(|n| n.parse().ok()).unwrap_or(120);
    let next = std::sync::atomic::AtomicU64::new(0);
    let said = |i: &Image| run(i, &["x"]).map(|r| (r.0, r.1.split('$').next().unwrap().to_string()));
    compiler();
    std::thread::scope(|s| {
        for _ in 0..8 {
            s.spawn(|| loop {
                let seed = from + next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if seed >= from + count {
                    break;
                }
                let src = program(seed);
                let r = ku::compile_for(&src, &Options { range: ku::codegen::Range::All, ..small() }, project::target("fuzix").unwrap());
                let i = with(fenced(), &[("main", &src)], (seed % 3) as u8);
                match (r, i) {
                    // This one works out more numbers before the program runs.
                    (Ok(r), Ok(i)) => assert_eq!(said(&r).unwrap(), said(&i).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{src}")), "seed {seed}\n{src}"),
                    (Err(_), Err(_)) => (),
                    (_, Err(e)) if ["too many types", "too many ways", "out of memory", "outside the array", "ends behind", "does not fit"].iter().any(|t| e.contains(t)) => (),
                    (r, i) => panic!("seed {seed}: {:?} {:?}\n{src}", r.err(), i.err()),
                }
            });
        }
    })
}
/// How main may look, said as by the other compiler.
#[test]
fn the_form_of_main() {
    for (head, good) in [
        ("main()", true), ("main() -> u8", true), ("main(args: [][]u8)", true), ("main(args: [][]u8) -> u8", true), ("main(args: [][]u8) -> Result<u8, Error>", true),
        ("main(n: u16)", false), ("main() -> u16", false), ("main() -> bool", false), ("main(args: []u8)", false), ("main(args: []*u8)", false), ("main(args: []*u16)", false), ("main(args: *u8)", false),
        ("main(args: [][]u8, n: u8)", false), ("main(a: u8, b: [][]u8)", false), ("main(args: [][]u8) -> i8", false), ("main(n: u8) -> Result<u8, Error>", false), ("main() -> Result<u16, Error>", false),
    ] {
        let src = format!("\nfn {head} {{ {} }}\n", if head.contains("Result") { "return Ok(0)" } else if head.contains("bool") { "return true" } else if head.contains("->") { "return 0" } else { "" });
        let r = ku::compile_for(&src, &small(), project::target("fuzix").unwrap());
        let i = with(&compiler().0, &[("m", &src)], 0);
        assert_eq!((r.is_ok(), i.is_ok()), (good, good), "{head}: {:?} {:?}", r.err(), i.err());
        if let Err(e) = i { assert!(e.starts_with("m.ku:2: main is written fn main(), with "), "{head}: {e}") }
    }
}
#[test]
fn a_file_that_is_not_there() {
    assert_eq!(with(&compiler().0, &[("a", "use nothing\nfn main() { }\n")], 0).err().unwrap(), "'nothing' is not in any of the folders\n")
}
/// Files, folders and other programs, with both compilers.
#[test]
fn the_system_by_name() {
    let src = std::fs::read_to_string(home().join("tests/system.ku")).unwrap();
    let want = "folder: ok\nd/one: hello, there\nrename: ok\nagain: no such file\nd/one is not there\nd/two: hello, there\ntrue false true false\n[.][..][three][two]\nremove: ok\nremove: no such file\n\
back\nsaid: not on the screen\nexecutable: ok\nexecutable: no such file\n\
20 bytes, 5 0\nthe child says this\n5\ncannot sta 127\ntrue\ntrue\n";
    let mut all: Vec<_> = [Options::default(), small()].iter().map(|o| ku::compile_for(&src, o, project::target("fuzix").unwrap()).unwrap()).collect();
    all.extend((0..3).map(|l| with(&compiler().0, &[("system", &src)], l).unwrap()));
    for (k, i) in all.iter().enumerate() {
        let mut w = World::new(Disk::Memory([("t".to_string(), i.code.clone())].into()), b"");
        let e = w.run(i, None, &["t"], 60_000_000).unwrap_or_else(|e| panic!("{k}: {e}"));
        assert_eq!((e.b, String::from_utf8_lossy(&e.said).into_owned()), (0, want.to_string()), "{k}");
        let mut w = World::new(Disk::Memory([("t".to_string(), i.code.clone())].into()), b"");
        let e = w.run(i, None, &["t", "a", "b"], 60_000_000).unwrap_or_else(|e| panic!("{k}: {e}"));
        assert_eq!((e.b, String::from_utf8_lossy(&e.said).into_owned()), (5, "exec: no such file\nthe child says this\n".to_string()), "{k}")
    }
}
#[test]
fn tuples() {
    same("tuples", &std::fs::read_to_string(home().join("tests/tuples.ku")).unwrap(), &["x"])
}
#[test]
fn fixed_long_integers() {
    same("wide", &std::fs::read_to_string(home().join("tests/wide.ku")).unwrap(), &["x"])
}
#[test]
fn copies() {
    let src = std::fs::read_to_string(home().join("tests/copies.ku")).unwrap();
    for o in [Options::default(), small()] {
        let i = ku::compile_for(&src, &o, project::target("fuzix").unwrap()).unwrap();
        assert_eq!(run(&i, &["x"]).unwrap().1, "5 15 5 15 3 9 9 10 9 27 7 21 1 8 9")
    }
    same("copies", &src, &["x"])
}
/// The compiler compiles itself; what comes out does so too, and nothing changes any more.
#[test]
fn what_a_test_leaves() {
    same("again", &std::fs::read_to_string(home().join("tests/again.ku")).unwrap(), &["x"])
}
#[test]
fn arrays_beside_each_other() {
    same("beside", &std::fs::read_to_string(home().join("tests/beside.ku")).unwrap(), &["x"])
}
/// Variables that live in one branch of a loop share registers with others; long sums. The
/// compiler written in Rust says what comes out.
#[test]
fn random_lives() {
    random("KU_LIVES", 90, |k| {
        let src = lives::program(k);
        // Numbers alone may be more than their type can hold.
        let i = match ku::compile_for(&src, &Options { search: false, ..small() }, project::target("fuzix").unwrap()) {
            Ok(i) => i,
            Err(e) if e.msg.contains("does not fit") => return None,
            Err(e) => panic!("seed {k}: {e}\n{src}"),
        };
        run(&i, &["x"]).ok().map(|r| (src, r.1))
    })
}
/// The programs that race against C, as the machine itself compiles them, and a sum of more
/// terms than would fit on the stack one inside the other.
#[test]
fn the_race() {
    std::thread::scope(|s| {
        for n in ["sieve", "queens", "life", "sort", "crc", "mandel"] {
            s.spawn(move || same(n, &std::fs::read_to_string(home().join(format!("demo/race/{n}.ku"))).unwrap(), &["x"]));
        }
        s.spawn(|| {
            let sum = |t: &str| (0..40).map(|k| format!("{t}[(i + {k}) & 7]")).collect::<Vec<_>>().join([" + ", " - "][t.len() - 1]);
            let src = format!("use con\nvar b: [8]u8\nvar ww: [8]u16\nfn main() {{\n for i in u16(0)..8 {{\n  b[i] = u8(i * 77 + 5)\n  ww[i] = i * 7919 + 3\n }}\n for i in u16(0)..8 {{\n  con.putn(u16({}))\n  con.putn({})\n }}\n}}\n", sum("b"), sum("ww"));
            same("sums", &src, &["x"])
        });
    });
}
/// Bits turned round, comparisons by the high byte, loops that begin at once: each program
/// answers with 0 when all is right.
#[test]
fn rotations_and_bounds() {
    for n in ["turns", "bytes", "entries"] {
        let src = std::fs::read_to_string(home().join(format!("tests/{n}.ku"))).unwrap();
        for level in 0..3 {
            assert_eq!(run(&with(&compiler().0, &[(n, &src)], level).unwrap(), &["x"]), Ok((0, String::new())), "{n} -O{level}")
        }
    }
}
/// A loop that waits for an interrupt reads its variable in every turn, with all compilers.
#[test]
fn waiting() {
    let byte = "var flag: u8\nfn wait(x: u8) {\n flag = x\n while flag == 0 { }\n}\nfn main() {\n wait(1)\n wait(2)\n wait(3)\n}\n";
    let word = "var flag: u16\nvar out: u16\nfn wait(x: u16) {\n var n: u16 = 0\n flag = x\n while flag == 0 { n += 1 }\n out = n\n}\nfn main() {\n wait(1)\n wait(2)\n wait(3)\n}\n";
    // The turn uses what the test has read: the test must read it again all the same.
    let inside = "var flag: u8\nvar out: u8\nfn wait(x: u8) {\n flag = x\n while flag == 0 { out = flag }\n}\nfn main() {\n wait(1)\n wait(2)\n wait(3)\n}\n";
    for (src, load) in [(byte, &[0xf6][..]), (word, &[0xfc, 0xbe, 0xfe]), (inside, &[0xf6, 0x7d])] {
        // A jump back, with the variable read from its address in between.
        let reads = |i: &Image| {
            let c = &i.code;
            (0..c.len() - 1).any(|k| {
                let to = k as i32 + 2 + c[k + 1] as i8 as i32;
                c[k] == 0x27 && to >= 0 && to < k as i32 && (to as usize..k).any(|j| load.contains(&c[j]) && j + 3 <= k)
            })
        };
        for o in [Options::default(), small()] {
            assert!(reads(&ku::compile_for(src, &o, project::target("fuzix").unwrap()).unwrap()), "ours: {src}")
        }
        for level in 0..3 {
            assert!(reads(&with(&compiler().0, &[("main", src)], level).unwrap()), "-O{level}: {src}")
        }
    }
}
/// Parts that somebody else made, with registers and a direct page of their own: arguments and
/// results go as ABI-6809.md says, and U, Y, S and DP come back on both sides.
#[test]
fn parts_of_others() {
    // `page`: uses a page of its own by direct addresses. `back`: calls what it got twice, and
    // looks at U, Y, S and DP after that. `both`: gives DP back, calls, and takes its page again.
    // `frame`: as compilers for C make them, a frame in U, and everything else is spoiled.
    let low = "
page:   pshs dp,u,y
        stb ,-s
        tfr x,d
        adda #1
        tfr a,dp
        lda ,s+
        sta <$10
        inc <$10
        ldu #$1234
        ldy #$4321
        ldb <$10
        ldx #$5555
        puls dp,u,y,pc
back:   pshs dp,u,y
        ldu #$1357
        ldy #$2468
        leas -4,s
        std ,s
        sts 2,s
        tfr x,d
        jsr [,s]
        jsr [,s]
        cmps 2,s
        bne 1f
        cmpu #$1357
        bne 1f
        cmpy #$2468
        bne 1f
        pshs d
        tfr dp,a
        cmpa 6,s
        puls d
        bne 1f
        leas 4,s
        puls dp,u,y,pc
1:      ldd #$dead
        leas 4,s
        puls dp,u,y,pc
both:   pshs dp,u,y
        tfr x,u
        pshs d
        tfr u,d
        adda #1
        tfr a,dp
        lda #7
        sta <$20
        lda 2,s
        tfr a,dp
        ldd #100
        puls x
        jsr ,x
        tfr d,x
        tfr u,d
        adda #1
        tfr a,dp
        lda <$20
        cmpa #7
        beq 1f
        ldx #0
1:      tfr x,d
        puls dp,u,y,pc
frame:  pshs u,y
        tfr s,u
        leas -6,s
        std -2,u
        stx -4,u
        ldd 6,u
        addd -4,u
        addd -2,u
        ldx #$aaaa
        ldy #$bbbb
        andcc #$fe
        leas ,u
        puls u,y,pc
";
    let ku = "pub unsafe extern fn page(at: *u8, v: u8) -> u8
pub unsafe extern safe fn back(f: fn(u16) -> u16, n: u16) -> u16
pub unsafe extern fn both(at: *u8, f: fn(u16) -> u16) -> u16
pub unsafe extern safe fn frame(a: u16, b: u16, c: u16) -> u16
";
    let main = "use low
var n: u8
var sum: u16
var wide: u32
var room: [512]u8
fn add(x: u16) -> u16 {
    n += 1
    sum += x
    wide += 70000
    return x * 2 + u16(n)
}
fn main() {
    var k: u16 = 0
    for i in 0..3 {
        sum = sum + i
        k += u16(unsafe { low.page(&room[0] as *u8, u8(i) + 40) })
        k += low.back(add, 10 + i)
        k += unsafe { low.both(&room[0] as *u8, add) }
        k += low.frame(sum, k, u16(n))
    }
    print(\"{n} {sum} {wide} {k}\")
}
";
    // The same in here.
    let (mut n, mut sum, mut wide, mut k) = (0u8, 0u16, 0u32, 0u16);
    for i in 0..3u16 {
        sum += i;
        k += i + 41;
        let mut add = |x: u16| {
            n += 1;
            sum += x;
            wide += 70000;
            x * 2 + n as u16
        };
        let x = add(10 + i);
        k += add(x);
        k += add(100);
        k = k + sum + k + n as u16
    }
    for level in 0..3 {
        let i = with(&compiler().0, &[("main", main), ("low", ku), ("low.s", low)], level).unwrap_or_else(|e| panic!("-O{level}: {e}"));
        assert_eq!(run(&i, &["x"]), Ok((0, format!("{n} {sum} {wide} {k}"))), "-O{level}");
    }
}
/// The files of a stage, or of tku, main first.
fn sources(n: &str) -> Vec<(String, String)> {
    let mut files = vec![];
    let folders = if n == "tku" { vec![n.to_string()] } else { vec![format!("self/{n}"), "self/common".into()] };
    let folders = if n == "decl" || n == "parse" || n == "tree" { [folders, vec!["self/front".into()]].concat() } else { folders };
    for d in folders {
        for e in std::fs::read_dir(home().join(d).join("src")).unwrap() {
            let p = e.unwrap().path();
            if p.extension().is_some_and(|e| e == "ku") {
                files.push((p.file_stem().unwrap().to_str().unwrap().to_string(), std::fs::read_to_string(&p).unwrap()))
            }
        }
    }
    files.sort_by_key(|f| f.0 != "main");
    files
}
#[test]
fn compiles_itself() {
    let stage = &|c: &Stages, n: &str, level: u8| {
        let files = sources(n);
        with(c, &files.iter().map(|(n, t)| (n.as_str(), t.as_str())).collect::<Vec<_>>(), level).unwrap()
    };
    let all = |c: &Stages, level: u8| std::thread::scope(|s| {
        let [lex, decl, parse, tree, borrow, lower, opt, gen1, gen2, link, cache, list] = ["lex", "decl", "parse", "tree", "borrow", "lower", "opt", "gen", "gen2", "link", "cache", "list"].map(|n| s.spawn(move || stage(c, n, level))).map(|h| h.join().unwrap());
        Stages { lex, decl, parse, tree, borrow, lower, opt, gen1, gen2, link, cache, list }
    });
    // Not with -O0: stages made that way are too large to make themselves.
    let mut last = all(&compiler().0, 1);
    for level in [1, 2] {
        let second = all(&last, level);
        let third = all(&second, level);
        for (n, a, b) in [("lex", &second.lex, &third.lex), ("decl", &second.decl, &third.decl), ("parse", &second.parse, &third.parse), ("tree", &second.tree, &third.tree), ("borrow", &second.borrow, &third.borrow), ("lower", &second.lower, &third.lower), ("opt", &second.opt, &third.opt), ("gen", &second.gen1, &third.gen1), ("gen2", &second.gen2, &third.gen2), ("link", &second.link, &third.link), ("cache", &second.cache, &third.cache), ("list", &second.list, &third.list)] {
            assert_eq!(a.code, b.code, "{n}");
            eprintln!("{n}: {} bytes, made with -O{level}", b.code.len())
        }
        last = third
    }
    let third = last;
    // They make the same as those that the Rust version has made. The way that has to stay open
    // is from one -O2 compiler to the next.
    let programs = ["lower", "parse", "decl", "gen2", "opt", "tku", "gen", "borrow", "tree", "list", "lex", "asm", "pack", "cache", "link", "ku"];
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| for _ in 0..4 {
        s.spawn(|| while let Some(n) = programs.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
            let files = sources(n);
            let files: Vec<_> = files.iter().map(|(n, t)| (n.as_str(), t.as_str())).collect();
            assert!(with(&compiler().0, &files, 0).unwrap().code == with(&third, &files, 0).unwrap().code, "{n}: with -O0");
            let made = with(&compiler().0, &files, 2).unwrap();
            let (again, _, free) = with_free(&third, &files, 2).unwrap();
            assert!(made.code == again.code, "{n}: with -O2");
            eprintln!("{n}: the stages had these bytes left: {free:?}");
            // For the way that always has to go: the next -O2 compiler, made by this one.
            for (s, free) in free { assert!(free >= 4096, "{n}: only {free} bytes left in {s}; is a function too large, or one put into too many?") }
        });
    });
    limits(&third, "the compiler made by itself");
    nests(&third, "the compiler made by itself");
    large_files(&third);
    let slope = std::fs::read_to_string(home().join("examples/slope/src/main.ku")).unwrap();
    let files = [("slope", &*slope)];
    assert_eq!(with(&compiler().0, &files, 2).unwrap().code, with(&third, &files, 2).unwrap().code, "slope");
    for f in ["hello", "files", "copy"] {
        let t = std::fs::read_to_string(home().join(format!("examples/{f}.ku"))).unwrap();
        assert_eq!(with(&compiler().0, &[(f, &t)], 2).unwrap().code, with(&third, &[(f, &t)], 2).unwrap().code, "{f}")
    }
    // As a command, twice: what was made the first time is taken by the one that it made too.
    let (ku, d) = whole_kit();
    let mut own = d.clone();
    for (n, i) in [("ku-lex", &third.lex), ("ku-decl", &third.decl), ("ku-parse", &third.parse), ("ku-tree", &third.tree), ("ku-borrow", &third.borrow), ("ku-lower", &third.lower), ("ku-opt", &third.opt), ("ku-gen2", &third.gen2), ("ku-link", &third.link), ("ku-cache", &third.cache)] {
        own.insert(format!("usr/{n}"), i.code.clone());
    }
    let hello = std::fs::read(home().join("examples/files.ku")).unwrap();
    let twice = |mut d: BTreeMap<String, Vec<u8>>| {
        d.insert("m.ku".into(), hello.clone());
        let once = step(&ku, d, &["ku", "-O2", "-L", "usr", "m.ku"]).unwrap();
        let mut w = World::new(Disk::Memory(once.clone()), b"");
        let e = w.run(&ku, None, &["ku", "-O2", "-L", "usr", "m.ku"], 8_000_000_000).unwrap();
        let Disk::Memory(d) = w.disk else { unreachable!() };
        assert!(d == once);
        (String::from_utf8_lossy(&e.said).into_owned(), d["m"].clone())
    };
    let (said, code) = twice(own);
    assert!(said.contains(" functions are as before"), "{said}");
    assert_eq!((said, code), twice(d));
}
/// Every function of the stages that comes back to itself asks for the stack on the way, and from
/// one that asks to the next there is no more on it than the second number of `mem.start` says:
/// `mem.stack` lies that much above the end of the memory. An interrupt puts 12 bytes there too.
/// Not looked at: where a mistake is written (in ku-tree that takes more, but there is a gap nobody
/// uses, and nothing is made after it), and what a function that is a value uses.
#[test]
fn the_stack_is_asked_for() {
    let mut ends: std::collections::BTreeSet<String> = ["range.", "panic.", "oops.begin", "spot.where"].map(String::from).into();
    let names = ["parse", "decl", "gen2", "lower", "opt", "borrow", "tree", "gen", "lex", "asm", "cache", "link"];
    for (f, t) in names.iter().flat_map(|n| sources(n)) {
        for l in t.lines().filter(|l| l.contains("-> !")) {
            if let Some(n) = l.trim_start_matches("pub ").strip_prefix("fn ") { ends.insert(format!("{f}.{}", n.split('(').next().unwrap())); }
        }
    }
    // One that nobody asks in is found, and what it takes.
    let turn = |asks: &str| stack::look(&["a.f:", asks, "0103 3406        8  pshs  a,b", "0105 bd0100      8  jsr   a.f", "0108 3586       10  puls  a,b,pc", "", "mem.deep:", "0200 10b30000    8  cmpd  mem.stack", "0204 39          5  rts"].join("\n"), &ends);
    assert_eq!(turn("").rounds, [["a.f"]]);
    let f = turn("0100 bd0200      8  jsr   mem.deep");
    assert_eq!((f.rounds.len(), f.most), (0, 6));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let bad = std::sync::Mutex::new(vec![]);
    std::thread::scope(|s| for _ in 0..4 {
        s.spawn(|| while let Some(n) = names.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
            let files = sources(n);
            // What it says there itself.
            let below = files[0].1.lines().filter_map(|l| l.trim().strip_prefix("mem.start(")?.strip_suffix(')')?.split_once(", ")?.1.parse::<i32>().ok()).min().unwrap();
            let rust = Project::open(&home().join("self").join(n)).unwrap().build(&Options { inline: Inline::Small, ..small() }).unwrap().list();
            let files: Vec<_> = files.iter().map(|(n, t)| (n.as_str(), t.as_str())).collect();
            let own = String::from_utf8(listed(n, &files, 2)["out.lst"].clone()).unwrap();
            for (who, text) in [("by the Rust version", rust), ("by itself with -O2", own)] {
                let f = stack::look(&text, &ends);
                eprintln!("ku-{n} {who}: {} functions ask, {} + 12 of {below} bytes: {}{}", f.asking, f.most, f.way, if f.values.is_empty() { String::new() } else { format!("; not looked into: {}", f.values.join(" ")) });
                for r in f.rounds { bad.lock().unwrap().push(format!("ku-{n} {who}: nobody asks in {}", r.join(" "))) }
                if f.most + 12 > below { bad.lock().unwrap().push(format!("ku-{n} {who}: {} + 12 bytes and not {below}: {}", f.most, f.way)) }
            }
        });
    });
    let bad = bad.into_inner().unwrap();
    assert!(bad.is_empty(), "{}", bad.join("\n"))
}
/// Programs that are larger and larger in one way each: where they get too large for the memory or
/// the stack of a stage, it has to say so. It must not go on with what the stack has run into.
fn limits(c: &Stages, who: &str) {
    let ways = limits::ways();
    let tries: Vec<(&limits::Way, u8)> = ways.iter().filter(|w| w.least[0] > 0).flat_map(|w| [0, 1, 2].map(|l| (w, l))).collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| for _ in 0..4 {
        s.spawn(|| while let Some((way, level)) = tries.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
            let what = |n: usize| format!("{who} with -O{level}: {n} {}", way.name);
            // Whether it was made. It has to be right, or there is a mistake that says why.
            let goes = |n: usize| {
                let src = way.program(n);
                match with(c, &[("main", &src)], *level) {
                    Ok(i) => {
                        let r = ku::compile_for(&src, &small(), project::target("fuzix").unwrap()).unwrap();
                        assert_eq!(run(&i, &["x"]), run(&r, &["x"]), "{}", what(n));
                        true
                    }
                    Err(e) => {
                        assert!(["something is nested too deep", "out of memory", "too many", "too large"].iter().any(|t| e.contains(t)), "{}: {e}", what(n));
                        false
                    }
                }
            };
            let least = way.least[*level as usize / 2];
            assert!(goes(least), "{}", what(least));
            let (mut yes, mut no) = (least, least * 2);
            while no < 1000 && goes(no) { (yes, no) = (no, no * 2) }
            while no - yes > 1 {
                let n = (yes + no) / 2;
                if goes(n) { yes = n } else { no = n }
            }
            eprintln!("{}", what(yes));
            for n in [yes - 1, yes, yes + 1, yes + 2, yes * 3 / 2, yes * 2, yes * 3, yes * 5] { goes(n); }
        });
    })
}
/// Values within values, one deeper each time around where a stage says that it is too deep: until then
/// they have to be right. The largest of each kind is looked for, and those around it are tried.
fn nests(c: &Stages, who: &str) {
    let head = "use con\nstruct T { v: u16, n: *T }\nvar m: [2]u16\nvar a: [8]u16\nfn id(p: *T) -> *T { return p }\nfn f(x: u16) -> u16 { return x + a[1] }\n";
    type Way = (&'static str, usize, fn(usize) -> String);
    let ways: [Way; 6] = [
        ("pointers behind pointers", 24, |n| format!("t{}.v", ".n".repeat(n))),
        ("pointers in arguments", 24, |n| format!("{}id(t{}).v{}", "f(".repeat(n / 16), ".n".repeat(n), ")".repeat(n / 16))),
        ("casts", 60, |n| format!("a[3]{}", " as u8 as u16".repeat(n))),
        ("casts like calls", 8, |n| format!("{}a[3]{}", "u16(u8(".repeat(n), "))".repeat(n))),
        ("bits turned around", 60, |n| format!("{}a[3]", "~".repeat(n))),
        ("sums in indexes", 16, |n| format!("a[(t{}.v + t{}.v) & 7]", ".n".repeat(n), ".n".repeat(n))),
    ];
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| for _ in 0..4 {
        s.spawn(|| while let Some((name, least, of)) = ways.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
            for level in [0, 2] {
                let goes = |n: usize| {
                    let src = format!("{head}fn main() {{ unsafe {{\n let t = (&m) as *T\n t.v = 3\n t.n = t\n a[1] = 2\n a[3] = 260\n con.putn({})\n}} }}\n", of(n));
                    match with(c, &[("main", &src)], level) {
                        Ok(i) => {
                            let r = ku::compile_for(&src, &small(), project::target("fuzix").unwrap()).unwrap();
                            assert_eq!(run(&i, &["x"]), run(&r, &["x"]), "{who} with -O{level}: {n} {name}");
                            true
                        }
                        Err(e) => {
                            assert!(["nested too deep", "out of memory"].iter().any(|t| e.contains(t)), "{who} with -O{level}: {n} {name}: {e}");
                            false
                        }
                    }
                };
                let (mut yes, mut no) = (*least, 250);
                assert!(goes(yes) && !goes(no), "{who} with -O{level}: {name}");
                while no - yes > 1 { let m = (yes + no) / 2; if goes(m) { yes = m } else { no = m } }
                eprintln!("{who} with -O{level}: {yes} {name}");
                for n in [yes - 2, yes - 1, yes + 2, yes + 3, yes + 5, yes + 8, yes + 13] { goes(n); }
            }
        });
    })
}
#[test]
fn what_nests_is_right_or_told() { nests(&compiler().0, "the compiler made by the Rust version") }
/// A function that is called in one place only goes there. When that place is in a small one that is
/// copied to all its calls, it is not one place any more: the copies call it.
#[test]
fn what_a_copied_function_calls_is_not_copied() {
    let of = |n: usize| format!("use con\nvar a: [64]u8\nvar n: u8\nfn add(x: u8) {{\n a[n & 63] = x + 1\n n += 1\n if n & 15 == 0 {{ con.putn(u16(a[3])) }}\n}}\nfn b(x: u8) {{ add(x) }}\nfn main() {{\n{} con.putn(u16(n) + u16(a[n - 1 & 63]))\n}}\n",
        (0..n).map(|i| format!(" b({})\n", i * 7 % 200)).collect::<String>());
    for level in [1, 2] {
        let [few, many] = [2, 10].map(|n| {
            let i = with(&compiler().0, &[("main", &of(n))], level).unwrap();
            let r = ku::compile_for(&of(n), &small(), project::target("fuzix").unwrap()).unwrap();
            assert_eq!(run(&i, &["x"]), run(&r, &["x"]));
            i.code.len()
        });
        assert!((many - few) / 8 <= 8, "{} bytes for a call with -O{level}", (many - few) / 8);
    }
}
#[test]
fn what_is_too_large_is_told() { limits(&compiler().0, "the compiler made by the Rust version") }
/// What is counted in a byte somewhere, up to that number, just that many, and more: the same comes out
/// as from the Rust version, or it is said that there are too many.
#[test]
fn as_many_as_a_byte_counts() {
    let all = |n: usize, by: &str, f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<Vec<_>>().join(by);
    let ways: Vec<(&str, Box<dyn Fn(usize) -> String + Sync>)> = vec![
        ("variants", Box::new(|n| format!("enum E {{ {} }}\nfn f(e: E) -> u16 {{ match e {{ V0 => return 1, V{} => return 3, _ => return 4 }} }}\nfn main() {{ con.putn(f(V0) * 100 + f(V1) * 10 + f(V{})) }}\n", all(n, ", ", &|i| format!("V{i}")), n - 1, n - 1))),
        ("fields", Box::new(|n| format!("struct S {{ {} }}\nfn g(s: &S) -> u16 {{ return u16(s.a0) * 10 + u16(s.a{}) }}\nfn main() {{ let s = S({})\n con.putn(g(&s)) }}\n", all(n, ", ", &|i| format!("a{i}: u8")), n - 1, all(n, ", ", &|i| format!("{}", i % 9))))),
        ("parameters", Box::new(|n| format!("fn f({}) -> u8 {{ return a0 * 10 + a{} }}\nfn main() {{ con.putn(u16(f({}))) }}\n", all(n, ", ", &|i| format!("a{i}: u8")), n - 1, all(n, ", ", &|i| format!("{}", i % 9))))),
        ("values in a variant", Box::new(|n| format!("enum E {{ A({}), B }}\nfn main() {{ let e = B\n match e {{ B => con.putn(2), _ => con.putn(3) }} }}\n", all(n, ", ", &|_| "u8".into())))),
        ("arms", Box::new(|n| format!("fn f(x: u16) -> u16 {{ match x {{ {}, _ => return 9 }} }}\nfn main() {{ con.putn(f({})) }}\n", all(n, ",\n", &|i| format!("{i} => return {}", i + 1)), n - 1))),
        ("values of an arm", Box::new(|n| format!("fn f(x: u16) -> u16 {{ match x {{ {} => return 1,\n _ => return 9 }} }}\nfn main() {{ con.putn(f({}) * 10 + f({n})) }}\n", all(n, " | ", &|i| format!("{i}")), n - 1))),
        ("values in a list", Box::new(|n| format!("var t: [{n}]u16 = [{}]\nfn main() {{ con.putn(t[{}]) }}\n", all(n, ", ", &|i| format!("{i}")), n - 1))),
        ("variables", Box::new(|n| format!("fn main() {{ {}\n con.putn(a{}) }}\n", all(n, "\n", &|i| format!("var a{i}: u16 = {i}")), n - 1))),
        ("functions", Box::new(|n| format!("fn f0(a: u16) -> u16 {{ return a }}\n{}\nfn main() {{ con.putn(f{}(1)) }}\n", all(n - 1, "\n", &|i| format!("fn f{}(a: u16) -> u16 {{ return f{i}(a) + 1 }}", i + 1)), n - 1))),
        ("texts", Box::new(|n| format!("{}\nfn main() {{ {} }}\n", all(n.div_ceil(8), "\n", &|i| format!("fn f{i}() {{ {} }}", all(8, "\n", &|k| format!("con.write(\"{i}x{k}\")")))), all(n.div_ceil(8), "\n", &|i| format!("f{i}()"))))),
    ];
    let tries: Vec<_> = ways.iter().flat_map(|w| [255, 256, 257, 300, 513].map(|n| (w, n))).collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| for _ in 0..4 {
        s.spawn(|| while let Some(((name, of), n)) = tries.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
            let src = format!("use con\n{}", of(*n));
            let right = ku::compile_for(&src, &small(), project::target("fuzix").unwrap()).map(|r| run(&r, &["x"]).unwrap());
            for level in [0, 2] {
                match with(&compiler().0, &[("main", &src)], level) {
                    Ok(i) => assert_eq!(Ok(run(&i, &["x"]).unwrap()), right.as_ref().map_err(|e| e.msg.clone()).cloned(), "{n} {name} with -O{level}"),
                    Err(e) => assert!(["out of memory", "nested too deep", "too many", "an enum has 1 to 256 variants"].iter().any(|t| e.contains(t)), "{n} {name} with -O{level}: {e}"),
                }
            }
        });
    })
}
/// Places in a file of tokens are numbers of 16 bits. A source file that needs more is too large, and
/// one that needs just as many as there are is not.
fn large_files(c: &Stages) {
    // The last function has a text of k letters more.
    let of = |n: usize, k: usize| format!("use con\nvar a: [8]u16\n{}fn main() {{\n con.write(\"{}\")\n con.putn(f{}(1))\n}}\n",
        (0..n).map(|i| format!("fn f{i}(x: u16) -> u16 {{\n a[{}] = x + a[{}] * 3\n if x > a[2] {{ a[3] = x }} else {{ a[4] += {i} }}\n return {}\n}}\n", i & 7, i + 1 & 7, if i == 0 { "x".into() } else { format!("f{}(x) + a[1]", i - 1) })).collect::<String>(),
        "z".repeat(k), n - 1);
    let fits = |n: usize, k: usize| {
        let mut d = compiler().1.clone();
        d.insert("src/main.ku".into(), of(n, k).into());
        match step(&c.lex, d, &["ku-lex", "out.j", "main", "src", "lib"]) {
            Ok(_) => true,
            Err(e) => {
                assert!(e.starts_with("main.ku:") && e.ends_with(": this file is too large; put some of it into another one\n"), "{e}");
                false
            }
        }
    };
    let most = |mut yes: usize, mut no: usize, f: &dyn Fn(usize) -> bool| {
        assert!(f(yes) && !f(no));
        while no - yes > 1 { let m = (yes + no) / 2; if f(m) { yes = m } else { no = m } }
        yes
    };
    let n = most(100, 2000, &|n| fits(n, 0));
    let k = most(0, 250, &|k| fits(n, k));
    eprintln!("{n} functions and {k} letters, {} bytes", of(n, k).len());
    std::thread::scope(|s| {
        for (n, k) in [(n, k), (n, k - 1), (n - 1, 0)] {
            s.spawn(move || {
                let src = of(n, k);
                let r = ku::compile_for(&src, &small(), project::target("fuzix").unwrap()).unwrap();
                assert_eq!(run(&with(c, &[("main", &src)], 0).unwrap(), &["x"]), run(&r, &["x"]), "{n} {k}");
            });
        }
        for (n, k) in [(n + 1, 0), (n + 40, 0), (2 * n, 0), (2 * n + 40, 0)] { s.spawn(move || assert!(!fits(n, k))); }
    })
}
#[test]
fn a_file_that_is_too_large_is_told() { large_files(&compiler().0) }
/// What all functions have in common grows while they are looked at, and `ku-borrow` gets it at the
/// same place as the tree of each function: where a large one has been, there may be something
/// else by then.
#[test]
fn a_large_function_before_many_others() {
    let kinds = ["u8", "u16", "i8", "i16"];
    let of = |n: usize| (0..6).map(|k| kinds[n >> (2 * k) & 3]).collect::<Vec<_>>();
    // Each is looked at when the one before it calls it.
    let id = |n: usize| n * 41 + 7;
    let call = |n: usize| if n == 90 { "s".into() } else { format!("g{}(1, 2, 3, 4, 5, {}, s)", id(n), n % 9) };
    let others: String = (0..90).map(|n| {
        let p: String = of(id(n)).iter().enumerate().map(|(k, t)| format!("{}a{k}: {t}", if k == 0 { "" } else { ", " })).collect();
        format!("fn g{}({p}, s: []u8) -> []u8 from s {{ return {} }}\n", id(n), call(n + 1))
    }).collect();
    let next = std::sync::atomic::AtomicUsize::new(3);
    let made = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| for _ in 0..4 {
        s.spawn(|| loop {
            let n = next.fetch_add(3, std::sync::atomic::Ordering::Relaxed);
            if n > 150 { break }
            let large: String = (0..n).map(|k| format!("  a[{}] = a[{}] + {k}\n", k % 8, (k + 1) % 8)).collect();
            let src = format!("use con\nvar a: [8]u16\nfn f() {{\n{large}}}\n{others}fn main() {{ f()\n con.putn(a[3])\n con.putc(' ')\n let s: []u8 = \"four\"\n con.putn(u16({}.len)) }}\n", call(0));
            match with(&compiler().0, &[("main", &src)], 0) {
                Ok(i) => {
                    let r = ku::compile_for(&src, &small(), project::target("fuzix").unwrap()).unwrap();
                    assert_eq!(run(&i, &["x"]), run(&r, &["x"]), "{n}");
                    made.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                }
                Err(e) => assert!(e.contains("out of memory"), "{n}: {e}")
            }
        });
    });
    assert!(made.into_inner() > 5)
}
/// The edges of every integer type (SPEC 25), each worked out in three ways: by a function that
/// knows nothing of the values, with variables whose values can be seen, and as constants.
#[test]
fn edges_of_integers() {
    let texts = [("u8", 8, false), ("i8", 8, true), ("u16", 16, false), ("i16", 16, true), ("u32", 32, false), ("i32", 32, true)].map(|(t, bits, signed)| {
        let cut = |v: i64| if signed { v << (64 - bits) >> (64 - bits) } else { v & ((1 << bits) - 1) };
        let (min, max) = if signed { (-1i64 << (bits - 1), (1i64 << (bits - 1)) - 1) } else { (0, (1i64 << bits) - 1) };
        let values = if signed { vec![min, -7, -1, 0, 2, max] } else { vec![0, 1, 7, max / 2 + 1, max] };
        let mut src = String::new();
        let mut calls = vec![];
        let mut want = vec![];
        for (n, op) in [("add", "+"), ("sub", "-"), ("mul", "*"), ("div", "/"), ("rem", "%")] {
            src += &format!("fn {n}(a: {t}, b: {t}) -> {t} {{ return a {op} b }}\n");
            for a in &values {
                for b in &values {
                    let v = match (n, *b) {
                        ("add", b) => a + b,
                        ("sub", b) => a - b,
                        ("mul", b) => a.wrapping_mul(b),
                        // All ones for how often it goes in, then the sign.
                        ("div", 0) => if *a < 0 { 1 } else { -1 },
                        ("rem", 0) => *a,
                        ("div", b) => a / b,
                        (_, b) => a % b,
                    };
                    want.push(cut(v));
                    calls.push((format!("{n}({a}, {b})"), format!("var a: {t} = {a}\n var b: {t} = {b}\n show(i32(a {op} b))"), (*b != 0 || op.len() == 1 && !"/%".contains(op)).then(|| format!("{t}({a}) {op} {t}({b})"))));
                }
            }
        }
        for (n, op) in [("left", "<<"), ("right", ">>")] {
            src += &format!("fn {n}(a: {t}, b: u8) -> {t} {{ return a {op} b }}\n");
            for a in &values {
                for b in [0, 1, 7, 8, 9, 15, 16, 17, 31, 32, 255] {
                    let v = if n == "left" { if b < 32 { a << b } else { 0 } } else { a >> b.min(63) };
                    want.push(cut(v));
                    calls.push((format!("{n}({a}, {b})"), format!("var a: {t} = {a}\n var b: u8 = {b}\n show(i32(a {op} b))"), (b < 32).then(|| format!("{t}({a}) {op} {b}"))));
                }
            }
        }
        for a in signed.then_some(&values).into_iter().flatten() {
            want.extend([cut(-a), cut(a.abs())]);
            calls.push((format!("neg({a})"), format!("var a: {t} = {a}\n show(i32(-a))"), Some(format!("-{t}({a})"))));
            calls.push((format!("size({a})"), format!("var a: {t} = {a}\n show(i32(abs(a)))"), None));
        }
        if signed {
            src += &format!("fn neg(a: {t}) -> {t} {{ return -a }}\nfn size(a: {t}) -> {t} {{ return abs(a) }}\n");
        }
        (t, src, calls, want.into_iter().map(|v| v as i32).collect::<Vec<_>>())
    });
    let mut all = vec![];
    for (t, src, calls, want) in &texts {
        for way in 0..3 {
            let lines = calls.iter().zip(want).filter_map(|(c, w)| Some((match way {
                0 => format!("show(i32({}))", c.0),
                1 => c.1.clone(),
                _ => format!("show(i32({}))", c.2.as_ref()?),
            }, *w))).collect::<Vec<_>>();
            for part in lines.chunks(60) {
                let mut s = src.clone() + "fn show(n: i32) { print(\"{n} \") }\n";
                for (i, l) in part.iter().enumerate() {
                    s += &format!("fn f{i}() {{ {} }}\n", l.0);
                }
                s += &format!("fn main() {{\n{} }}\n", (0..part.len()).map(|i| format!("f{i}()\n")).collect::<String>());
                all.push((format!("{t} {way}"), s, part.to_vec()));
            }
        }
    }
    let check = |(name, src, part): &(String, String, Vec<(String, i32)>)| {
        let fuzix = || project::target("fuzix").unwrap();
        let mut made = vec![("rust", ku::compile_for(src, &Options::default(), fuzix())), ("small", ku::compile_for(src, &small(), fuzix()))]
            .into_iter().map(|(n, i)| (n, i.map_err(|e| format!("{e:?}")))).collect::<Vec<_>>();
        made.extend([("O0", 0), ("O1", 1), ("O2", 2)].map(|(n, l)| (n, with(&compiler().0, &[("edges", src)], l))));
        made.into_iter().flat_map(|(how, i)| {
            let got = i.and_then(|i| run(&i, &["x"])).unwrap_or_else(|e| panic!("{name} {how}: {e}\n{src}")).1;
            let got = got.split_whitespace().map(|n| n.parse::<i32>().unwrap()).collect::<Vec<_>>();
            assert_eq!(got.len(), part.len());
            got.iter().zip(part).filter(|(g, p)| **g != p.1).map(|(g, p)| format!("{name} {how}: {} is {g}, not {}", p.0, p.1)).collect::<Vec<_>>()
        }).collect::<Vec<_>>()
    };
    compiler();
    let wrong = std::thread::scope(|s| {
        let n = all.len().div_ceil(6);
        let t = all.chunks(n).map(|c| s.spawn(move || c.iter().flat_map(check).collect::<Vec<_>>())).collect::<Vec<_>>();
        t.into_iter().flat_map(|t| t.join().unwrap()).collect::<Vec<_>>()
    });
    assert!(wrong.is_empty(), "{} wrong\n{}", wrong.len(), wrong.iter().take(60).cloned().collect::<Vec<_>>().join("\n"))
}
/// What both compilers must refuse about them.
#[test]
fn mistakes_with_integers() {
    for (line, rust, own) in [
        ("print(\"{a << n}\")", "how far to shift is a u8", "how far to shift is a u8"),
        ("print(\"{a >> i8(1)}\")", "how far to shift is a u8", "how far to shift is a u8"),
        ("print(\"{a >> u32(n)}\")", "how far to shift is a u8", "how far to shift is a u8"),
        ("a <<= n", "how far to shift is a u8", "how far to shift is a u8"),
        ("print(\"{a << 32}\")", "leaves nothing", "leaves nothing"),
        ("print(\"{a >> 256}\")", "leaves nothing", "leaves nothing"),
        ("print(\"{a << -1}\")", "leaves nothing", "leaves nothing"),
        ("print(\"{1 << 32}\")", "leaves nothing", "leaves nothing"),
        ("print(\"{u32(a) << 32}\")", "leaves nothing", "leaves nothing"),
        ("print(\"{a / 0}\")", "division by zero", "division by zero"),
        ("print(\"{a % 0}\")", "division by zero", "division by zero"),
        ("print(\"{7 / 0}\")", "division by zero", "division by zero"),
        ("print(\"{u32(a) / 0}\")", "division by zero", "division by zero"),
        ("a /= 0", "division by zero", "division by zero"),
        ("let b: u8 = 256", "does not fit", "does not fit"),
        ("let b: i8 = -129", "does not fit", "does not fit"),
        ("let b: u16 = 5 - 7", "does not fit", "does not fit"),
        ("var b = 40000; b = -1", "does not fit", "does not fit"),
        ("var b = 3000000000; b = -1", "does not fit", "does not fit"),
    ] {
        let src = format!("fn main(args: [][]u8) {{\n    let n = u16(args.len)\n    var a: u16 = n\n    {line}\n    print(\"{{a}}\")\n}}\n");
        for o in [Options::default(), small()] {
            let e = ku::compile_for(&src, &o, project::target("fuzix").unwrap()).err().unwrap_or_else(|| panic!("{line}: taken"));
            assert!(e.msg.contains(rust) && e.line == 4, "{line}: {e:?}")
        }
        let e = with(&compiler().0, &[("m", &src)], 0).err().unwrap_or_else(|| panic!("{line}: taken by ku"));
        assert!(e.contains(own) && e.starts_with("m.ku:4:"), "{line}: {e}")
    }
}
/// An expression looks at things from left to right (SPEC 7): every line of the program says
/// what it must give, and shows a dot when it does.
#[test]
fn left_to_right() {
    let src = std::fs::read_to_string(home().join("tests/left_to_right.ku")).unwrap();
    let mut said = vec![];
    for (n, o) in [("rust", Options::default()), ("small", small()), ("plain", Options { search: false, ..Options::default() })] {
        said.push((n, run(&ku::compile_for(&src, &o, project::target("fuzix").unwrap()).unwrap(), &["x"])))
    }
    for (n, l) in [("O0", 0), ("O1", 1), ("O2", 2)] {
        said.push((n, with(&compiler().0, &[("order", &src)], l).and_then(|i| run(&i, &["x"]))))
    }
    let bad = said.iter().filter(|s| s.1.as_ref().map_or(true, |s| s.0 != 0 || s.1.contains('[') || !s.1.ends_with("\n1 0 2\n"))).map(|(n, s)| format!("{n}: {}", s.as_ref().map_or_else(|e| e.clone(), |s| s.1.clone()))).collect::<Vec<_>>();
    assert!(bad.is_empty(), "{}", bad.join("\n"))
}
/// Constants of 32 bits, also made from others, and variables that begin with a value: the
/// first stage of a program keeps only what fits in 16 bits and works out the rest again.
#[test]
fn constants_and_first_values() {
    let src = r#"
const BIG: u32 = 100000
const A: u32 = BIG * 3 + 65535
const B: u32 = 5 + BIG
const E: i32 = -100000
const F = E / 3
const G = E * -7
const H: u32 = BIG << 5 | 1
const I = E >> 3
const J = E % 7
const LOW = -5
const EDGE = 65535
const MASK: u8 = ~5
const BYTE = u8(BIG) | ~2
const MOST: u32 = u32(MASK) * 1000
struct Pair { t: []u8, n: u16 }
let P = Pair("gh", 300)
struct Box<T> { v: T }
var a = 5
var b: Box<u8>= Box(7)
var c: [3]u32 = [
    BIG,
    A,
    7,
]
let d: []u8 = "text"
var n: i32 = E
var e: u16
fn main() {
    e = 9
    print("{A} {B} {F} {G} {H} {I} {J} {LOW} {EDGE} {BIG * BIG} {BIG - 100001} {~BIG} {BIG % 7}\n")
    print("{MASK} {BYTE} {MOST} {P.t} {P.n}\n")
    print("{a} {b.v} {c[0]} {c[1]} {c[2]} {d} {n} {e}\n")
}
"#;
    let want = "365535 100005 -33333 700000 3200001 -12500 -5 -5 65535 1410065408 4294967295 4294867295 5\n250 253 250000 gh 300\n5 7 100000 365535 7 text -100000 9\n";
    for o in [Options::default(), small()] {
        assert_eq!(run(&ku::compile_for(src, &o, project::target("fuzix").unwrap()).unwrap(), &["x"]).unwrap().1, want)
    }
    for l in 0..3 {
        assert_eq!(run(&with(&compiler().0, &[("m", src)], l).unwrap(), &["x"]).unwrap().1, want, "O{l}")
    }
    for (src, line) in [
        ("var c: [2]u16 = [\n    1,\n    \"x\",\n]\nfn main() { print(\"{c[1]}\") }\n", 3),
        ("const A: u8 = 5\nconst B: u16 = 6\nfn main() { print(\"{A + B}\") }\n", 3),
        ("const U: u16 = 300\nconst B: u8 = 5\nconst Z: u32 = U * U\nfn main() { print(\"{Z}\") }\n", 3),
        ("const U: u16 = 300\nconst B: u8 = 5\nconst Z = -U\nfn main() { print(\"{Z}\") }\n", 3),
        ("const U: u16 = 300\nconst B: u8 = 5\nconst Z = B << 7\nfn main() { print(\"{Z}\") }\n", 3),
        ("const U: u16 = 300\nconst B: u8 = 5\nconst Z: u16 = U - 301 + 5\nfn main() { print(\"{Z}\") }\n", 3),
        ("const U: u16 = 300\nconst B: u8 = 5\nconst Z: u16 = 65535 + 1\nfn main() { print(\"{Z}\") }\n", 3),
        ("const U: u16 = 300\nconst B: u8 = 5\nconst Z: u8 = 9 * 60\nfn main() { print(\"{Z}\") }\n", 3),
        ("const U: u16 = 300\nconst B: u8 = 5\nconst Z = B + U\nfn main() { print(\"{Z}\") }\n", 3),
        ("const U: u16 = 300\nconst B: u8 = 5\nlet Z: u16 = U * 300\nfn main() { print(\"{Z}\") }\n", 3),
    ] {
        assert_eq!(ku::compile_for(src, &Options::default(), project::target("fuzix").unwrap()).err().map(|e| e.line), Some(line), "{src}");
        let e = with(&compiler().0, &[("m", src)], 0).err().unwrap_or_else(|| panic!("{src}: taken by ku"));
        assert!(e.starts_with(&format!("m.ku:{line}:")), "{src}: {e}")
    }
}
