//! A program stops before the stack runs into its variables or its memory, and who never comes back to
//! itself pays nothing for that. The machines that run programs here look at every instruction whether
//! the stack is still where it may be, with room for an interrupt.
use ku::codegen::{Inline, Options};
use ku::fuzix::{Disk, World};
use ku::link::Image;
use ku::project::{self, Target};
use ku::stack::{self, Hits};
use ku::{compile_for, text};
use std::collections::BTreeMap;
use std::path::Path;
#[path = "common/all.rs"]
mod all;

const OPTIONS: [fn() -> Options; 4] = [Options::default, || Options { size: 30.0, inline: Inline::Small, ..Options::default() }, || Options { search: false, ..Options::default() }, || Options { inline: Inline::Off, ..Options::default() }];
fn target(n: &str) -> &'static Target { project::target(n).unwrap() }
/// What it says, on the output and the error output, or how it could not go on.
fn run(src: &str, o: &Options, t: &'static Target) -> Result<String, String> {
    let i = compile_for(src, o, t).unwrap_or_else(|e| panic!("{e}\n{src}"));
    if t.name == "fuzix" {
        let e = World::default().run(&i, None, &["x"], 30_000_000)?;
        return Ok(String::from_utf8_lossy(&e.said).into());
    }
    ku::run::machine(&i, 30_000_000).map(|e| String::from_utf8_lossy(&e.0).into())
}
/// The version written in ku: its stages and what they need. KU_KIT says where they are already.
fn kit() -> &'static BTreeMap<String, Vec<u8>> {
    static KIT: std::sync::OnceLock<BTreeMap<String, Vec<u8>>> = std::sync::OnceLock::new();
    fn add(d: &mut BTreeMap<String, Vec<u8>>, p: &Path, n: &str) {
        for e in std::fs::read_dir(p).unwrap() {
            let e = e.unwrap();
            let to = format!("{n}/{}", e.file_name().to_str().unwrap());
            if e.path().is_dir() { add(d, &e.path(), &to) } else { d.insert(to, std::fs::read(e.path()).unwrap()); }
        }
    }
    KIT.get_or_init(|| {
        let given = std::env::var("KU_KIT");
        let at = given.as_ref().map_or_else(|_| std::env::temp_dir().join(format!("ku-stack-{}", std::process::id())), |k| k.into());
        if given.is_err() { ku::kit(&at).unwrap() }
        let mut d = BTreeMap::new();
        add(&mut d, &at, "kit");
        if given.is_err() { std::fs::remove_dir_all(&at).unwrap() }
        d
    })
}
/// What that makes of a program, or says.
fn in_ku(src: &str, level: u64, t: &Target) -> Result<Image, String> {
    let mut d = kit().clone();
    d.insert("x.ku".into(), src.into());
    let mut w = World::new(Disk::Memory(d), b"");
    let e = w.run(&Image::fuzix(kit()["kit/ku"].clone()), None, &["ku", &format!("-O{level}"), "-t", t.name, "-L", "kit", "x.ku"], 2_000_000_000)?;
    let said = String::from_utf8_lossy(&e.said).into_owned();
    if e.b != 0 { return Err(said) }
    let Disk::Memory(mut d) = w.disk else { unreachable!() };
    if t.name == "fuzix" { return Ok(Image::fuzix(d.remove("x").unwrap())) }
    let mut i = Image::board(d.remove("x.bin").unwrap());
    i.bss.1 = u16::from_str_radix(said.split("memory up to ").nth(1).unwrap().get(..4).unwrap(), 16).unwrap() - i.bss.0;
    Ok(i)
}
fn run_it(i: &Image, t: &Target, most: u64) -> Result<String, String> {
    if t.name == "fuzix" { return World::default().run(i, None, &["x"], most).map(|e| String::from_utf8_lossy(&e.said).into()) }
    ku::run::machine(i, most).map(|e| String::from_utf8_lossy(&e.0).into())
}
/// What the version in ku makes stops in time as well.
#[test]
fn what_is_made_by_the_one_in_ku() {
    all::each(ROUNDS.iter().flat_map(|r| ["fuzix", "multicomp"].map(|t| (r, t))).flat_map(|(r, t)| [0, 2].map(|l| (r, t, l))), |(r, t, l)| {
        let src = |n: u16| format!("use con\nvar before: [40]u8\n{}\nfn main() {{ con.putn(f({n}))\n for b in &before {{ if b.* != 0 {{ con.write(\"broken\") }} }} }}\n", r.1);
        let t = target(t);
        for (n, want) in [(100, "7"), (60000, "stack overflow\n")] {
            assert_eq!(run_it(&in_ku(&src(n), l, t).unwrap_or_else(|e| panic!("{}: {e}", r.0)), t, 30_000_000), Ok(want.into()), "{} for {}, -O{l}", r.0, t.name)
        }
    });
    let (n, first) = (number("KU_STACKS", 400) / 8, number("KU_SEED", 1));
    let ends = std::sync::Mutex::new(BTreeMap::<&str, u32>::new());
    all::each(first..first + n, |k| {
        let src = program(k);
        let t = target(if k % 3 == 0 { "multicomp" } else { "fuzix" });
        let i = in_ku(&src, k % 2 * 2, t).unwrap_or_else(|e| panic!("seed {k}: {e}\n{src}"));
        let end = run_it(&i, t, 3_000_000).unwrap_or_else(|e| e);
        let what = ["no end", "stack overflow", "done"].into_iter().find(|w| end.contains(*w)).unwrap_or_else(|| panic!("seed {k}: {end}\n{src}"));
        *ends.lock().unwrap().entry(what).or_default() += 1
    });
    eprintln!("{:?}", ends.lock().unwrap());
}
fn number(n: &str, d: u64) -> u64 { std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d) }
const ROUNDS: &[(&str, &str)] = &[
    ("itself, with an array", "fn f(n: u16) -> u16 { var a: [20]u8\n a[usize(n) % 20] = u8(n)\n if n == 0 { return 7 }\n return f(n - 1) + u16(a[usize(n) % 20] & 0) }"),
    ("itself twice", "fn g(n: u16, k: u16) -> u16 { if n == 0 { return k }\n return g(n - 1, k + 1) - g(0, 1) }\nfn f(n: u16) -> u16 { return g(n, 7) }"),
    ("three in a round", "struct P { l: u32, r: u32 }\nfn a(n: u16, p: &P) -> u32 { if n == 0 { return p.l }\n let q = P(p.r, p.l)\n return b(n - 1, &q) + 1 }\nfn b(n: u16, p: &P) -> u32 { if n == 0 { return p.r }\n let q = P(p.l / 7, p.l)\n return c(n - 1, &q) + 1 }\nfn c(n: u16, p: &P) -> u32 { if n == 0 { return p.r }\n if n & 1 != 0 { return a(n - 1, p) + 1 }\n return b(n - 1, p) + 1 }\nfn f(n: u16) -> u16 { let p = P(1, 1)\n return u16(a(n, &p)) * 0 + 7 }"),
    ("by a value", "var g: fn(u16) -> u16 = one\nfn one(n: u16) -> u16 { if n == 0 { return 7 }\n return g(n - 1) + 1 - 1 }\nfn two(n: u16) -> u16 { if n == 0 { return 7 }\n g = one\n let k = g(n - 1)\n g = two\n return k }\nfn f(n: u16) -> u16 { g = two\n return g(n) }"),
    ("by a function that is lent", "var c: u16\nfn each(n: u16, go: &fn(u16) -> u16) -> u16 { return go(n) + 1 }\nfn f(n: u16) -> u16 { if n == 0 { return 7 }\n let k = each(n - 1, &f)\n c += 1\n return k - 1 }"),
    ("a list given back", "fn g(n: u16) -> [..8]u8 { var l: [..8]u8\n if n != 0 { let m = g(n - 1)\n for x in m { let _ = l.push(x) } }\n if l.len < 7 { let _ = l.push(1) }\n return l }\nfn f(n: u16) -> u16 { let l = g(n + 7)\n return u16(l.len) }"),
    ("something to drop", "own struct D { n: u8 } drop gone\nvar c: u16\nfn gone(d: D) { let D(n) = d\n c += u16(n) }\nfn g(n: u16) { let d = D(1)\n if n != 0 { g(n - 1) } }\nfn f(n: u16) -> u16 { g(n)\n return 7 }"),
    ("long division at the bottom", "fn g(n: u16, k: i32) -> i32 { if n == 0 { return k / 3 % 1000 }\n return g(n - 1, k) + 1 }\nfn f(n: u16) -> u16 { return u16(g(n, -50)) * 0 + 7 }"),
];
#[test]
fn it_stops_in_time() {
    all::each(ROUNDS.iter().flat_map(|r| ["fuzix", "multicomp"].map(|t| (r, t))).flat_map(|(r, t)| OPTIONS.map(|o| (r, t, o()))), |(r, t, o)| {
        let src = |n: u16| format!("use con\nvar before: [40]u8\n{}\nfn main() {{ con.putn(f({n}))\n for b in &before {{ if b.* != 0 {{ con.write(\"broken\") }} }} }}\n", r.1);
        assert_eq!(run(&src(100), &o, target(t)), Ok("7".into()), "{} for {t}", r.0);
        assert_eq!(run(&src(60000), &o, target(t)), Ok("stack overflow\n".into()), "{} for {t}", r.0);
    })
}
/// Its memory grows while it runs, and is taken by functions that are deep in others.
#[test]
fn memory_in_use_is_left_alone() {
    for o in OPTIONS { memory(|s, t| run(s, &o(), t)) }
    for l in [0, 2] { memory(|s, t| run_it(&in_ku(s, l, t)?, t, 30_000_000)) }
}
fn memory(run: impl Fn(&str, &'static Target) -> Result<String, String>) {
    let deep = "fn f(n: u16) -> u16 { var a: [20]u8\n a[usize(n) % 20] = u8(n)\n if n == 0 { return 7 }\n return f(n - 1) + u16(a[usize(n) % 20] & 0) }\n";
    let all_of = format!("use con\nuse os\n{deep}fn main() {{ let m = os.memory(KEEP)\n for x in &mut m[..] {{ x.* = 9 }}\n con.putn(f(DEEP))\n for x in m {{ if x != 9 {{ con.write(\"broken\") }} }} }}\n");
    // Without rounds all that the stack needs stays free, however little was asked for.
    let wide = "use con\nuse os\nfn g(n: u8) -> u8 { var a: [900]u8\n for x in &mut a { x.* = n }\n return a[usize(n)] }\nfn main() { let m = os.memory(600)\n for x in &mut m[..] { x.* = 9 }\n con.putn(u16(g(7)))\n for x in m { if x != 9 { con.write(\"broken\") } } }\n";
    let nodes = |to: &str, n: u16| format!("use con\nuse arena\nvar room: arena.Arena\nstruct N {{ v: u16, next: Option<Shared<N>> }} new unsafe take\nunsafe fn take(n: usize) -> *u8 {{ return arena.take(&mut room, n) }}\nfn f(n: u16, last: Option<Shared<N>>) -> u16 {{ if n == 0 {{ return 7 }}\n let p = new N(n, last)\n let k = f(n - 1, Some(p))\n if p.v != n {{ con.write(\"broken\") }}\n return k }}\nfn main() {{ {to}\n con.putn(f({n}, None)) }}\n");
    let t = target("fuzix");
    for (keep, n, want) in [("3000", "60", "7"), ("3000", "5000", "stack overflow\n"), ("600", "2", "7"), ("600", "5000", "stack overflow\n")] {
        assert_eq!(run(&all_of.replace("KEEP", keep).replace("DEEP", n), t), Ok(want.into()), "{keep} {n}");
    }
    assert_eq!(run(wide, t), Ok("7".into()));
    for t in ["fuzix", "multicomp"] {
        assert_eq!(run(&nodes("arena.start(&mut room, 30000)", 50), target(t)), Ok("7".into()), "{t}");
        assert_eq!(run(&nodes("arena.start(&mut room, 30000)", 60000), target(t)), Ok("stack overflow\n".into()), "{t}");
        // Both come nearer to each other.
        let end = run(&format!("use con\nuse heap\nvar c: u16\nfn f(n: u16) {{ let p = heap.more(20) as *u8\n for i in 0..20 {{ unsafe {{ p[i] = 9 }} }}\n c += 1\n if n != 0 {{ f(n - 1) }}\n for i in 0..20 {{ if unsafe {{ p[i] }} != 9 {{ con.write(\"broken\") }} }} }}\nfn main() {{ f(60)\n con.putn(c)\n f(60000) }}\n"), target(t));
        assert!(matches!(end.as_deref(), Ok("61stack overflow\n" | "61out of memory\n")), "{t}: {end:?}");
    }
}
/// Nothing is put in where it is not needed: no function comes back to itself with more on the stack.
#[test]
fn others_pay_nothing() {
    let asks = |src: &str| compile_for(src, &Options { inline: Inline::Off, ..Options::default() }, target("fuzix")).unwrap();
    let i = asks("use con\nfn h(n: u16) -> u16 { return n * 3 }\nfn g(n: u16) -> u16 { return h(n) + h(n + 1) }\nfn main() { con.putn(g(4)) }\n");
    assert!(i.stack.ask.is_empty() && !i.syms.contains_key("over.") && !i.syms.contains_key("panic."));
    // A call at the end with nothing on the stack is a jump.
    let i = asks("use con\nfn even(n: u16) -> bool { if n == 0 { return true }\n return odd(n - 1) }\nfn odd(n: u16) -> bool { if n == 0 { return false }\n return even(n - 1) }\nfn main() { if even(50000) { con.write(\"even\") } }\n");
    assert!(i.stack.ask.is_empty(), "{:?}", i.stack);
    // One of a round is enough.
    let i = asks("use con\nfn a(n: u16) -> u16 { if n == 0 { return 1 }\n return b(n - 1) + 1 }\nfn b(n: u16) -> u16 { if n == 0 { return 1 }\n return a(n - 1) + 2 }\nfn main() { con.putn(a(5)) }\n");
    assert_eq!(i.stack.ask.len(), 1, "{:?}", i.stack);
}
/// What cannot be enough is a mistake, and what may not be is looked at by main.
#[test]
fn from_the_start() {
    let src = |room: u32, deep: u32| format!("use con\nvar room: [{room}]u8\nfn g(n: u8) -> u8 {{ var a: [{deep}]u8\n for x in &mut a {{ x.* = n }}\n return a[usize(n)] }}\nfn main() {{ room[1] = g(7)\n con.putn(u16(room[1])) }}\n");
    let no = |room, deep, t| compile_for(&src(room, deep), &Options::default(), target(t)).unwrap_err().msg;
    assert!(no(40000, 20000, "fuzix").contains("bytes of stack"));
    assert!(no(41000, 20000, "multicomp").contains("bytes of stack"));
    assert_eq!(run(&src(40000, 15000), &Options::default(), target("fuzix")), Ok("7".into()));
    // Long arguments take it away.
    let i = compile_for(&src(40000, 16300), &Options::default(), target("fuzix")).unwrap();
    assert!(i.syms.contains_key("over."));
    // The one in ku says the same.
    for l in [0, 2] {
        for (room, deep, t) in [(40000, 20000, "fuzix"), (41000, 20000, "multicomp")] { assert!(in_ku(&src(room, deep), l, target(t)).err().unwrap().contains("too much memory")) }
        assert_eq!(run_it(&in_ku(&src(40000, 15000), l, target("fuzix")).unwrap(), target("fuzix"), 30_000_000), Ok("7".into()));
    }
    let long = "a".repeat(60);
    for (k, i) in [i, in_ku(&src(40000, 16000), 0, target("fuzix")).unwrap(), in_ku(&src(40000, 16300), 2, target("fuzix")).unwrap()].iter().enumerate() {
        let mut ends = [0; 2];
        for n in 1..25 {
            let args: Vec<&str> = std::iter::repeat_n(long.as_str(), n).collect();
            let e = World::default().run(i, None, &args, 30_000_000).unwrap();
            ends[match (e.b, e.said.as_slice()) { (0, b"7") => 0, (255, b"stack overflow\n") => 1, _ => panic!("{k}: {} {:?}", e.b, String::from_utf8_lossy(&e.said)) }] += 1
        }
        assert!(ends[1] > 0, "{k}: {ends:?}")
    }
}
/// Interrupts have their own place below everything, also one in the other.
#[test]
fn room_for_interrupts() {
    let need = |hits: &Hits| {
        let mut items = text::parse("        bsr main\nhalt.:  bra halt.\n", "start").unwrap();
        let mut names = vec![];
        for (n, t) in [("main", " pshs d,x\n bsr f\n puls d,x,pc"), ("f", " leas -10,s\n leas 10,s\n rts"), ("slow", " orcc #$40\n leas -20,s\n bsr f\n leas 20,s\n rti"), ("fast", " pshs d\n puls d\n rti")] {
            items.push(text::Item::Label(n.into()));
            items.extend(text::parse(t, n).unwrap());
            names.push(n.to_string())
        }
        stack::guard(&mut items, &mut names, &[], hits, target("multicomp").panic, target("multicomp"), 0).main
    };
    // main: its own address, 4, f's address, 10.
    let own = 2 + 4 + 2 + 10;
    assert_eq!(need(&Hits::default()), own + 12);
    assert_eq!(need(&Hits { irq: Some("slow"), firq: None }), own + 12 + 20 + 2 + 10);
    assert_eq!(need(&Hits { irq: None, firq: Some("fast") }), own + 12);
    assert_eq!(need(&Hits { irq: Some("fast"), firq: Some("slow") }), own + 12 + 3 + 32);
    assert_eq!(need(&Hits { irq: Some("slow"), firq: Some("fast") }), own + 12 + 32);
}
/// Functions that call each other by chance, directly and as values, until there is no stack left. What
/// they need without rounds is never less than what they use.
#[test]
fn by_chance() {
    let (n, first) = (number("KU_STACKS", 400), number("KU_SEED", 1));
    let next = std::sync::atomic::AtomicU64::new(first);
    let ends = std::sync::Mutex::new(std::collections::BTreeMap::<String, u32>::new());
    std::thread::scope(|s| for _ in 0..4 {
        s.spawn(|| loop {
            let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            if k >= first + n { break }
            let src = program(k);
            let o = OPTIONS[k as usize % 4]();
            let t = target(if k % 3 == 0 { "multicomp" } else { "fuzix" });
            let i = compile_for(&src, &o, t).unwrap_or_else(|e| panic!("seed {k}: {e}\n{src}"));
            let end = if t.name == "fuzix" {
                let mut w = World::default();
                let e = w.run(&i, None, &["x"], 3_000_000);
                if i.stack.ask.is_empty() {
                    let used = 0xdffe - 160 - 64 - w.low as i32;
                    assert!(used <= i.stack.main, "seed {k}: {used} of {}\n{src}", i.stack.main)
                }
                e.map(|e| String::from_utf8_lossy(&e.said).into())
            } else { ku::run::machine(&i, 3_000_000).map(|e| String::from_utf8_lossy(&e.0).into()) };
            let end: String = end.unwrap_or_else(|e| e);
            let what = ["no end", "stack overflow", "done"].iter().find(|w| end.contains(**w)).unwrap_or_else(|| panic!("seed {k}: {end}\n{src}"));
            *ends.lock().unwrap().entry(format!("{what}{}", if i.stack.ask.is_empty() { ", nobody asks" } else { "" })).or_default() += 1
        });
    });
    eprintln!("{:?}", ends.lock().unwrap());
}
fn program(seed: u64) -> String {
    let mut x = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
    let mut r = |n: u64| { x ^= x << 13; x ^= x >> 7; x ^= x << 17; (x >> 20) % n };
    let n = 2 + r(6);
    let up = r(3) == 0;
    let mut s = String::from("use con\nvar sum: u32\nvar still: u32\n");
    let types = ["u16", "u8", "u32"];
    let kind: Vec<u64> = (0..n).map(|_| r(4)).collect();
    // Those of the first kind can be values.
    let first: Vec<u64> = (0..n).filter(|k| kind[*k as usize] == 0).collect();
    if !first.is_empty() { s += &format!("var at: [2]fn(u16) -> u16 = [f{}, f{}]\n", first[r(first.len() as u64) as usize], first[r(first.len() as u64) as usize]) }
    let args = |k: u64, n: &str| match kind[k as usize] { 0 => format!("f{k}({n})"), 1 => format!("f{k}({n}, 3)"), 2 => format!("f{k}({n}, 3, &still)"), _ => format!("f{k}({n}, 1, 2, 3)") };
    for k in 0..n {
        let head = match kind[k as usize] { 0 => "n: u16".into(), 1 => format!("n: u16, a: {}", types[r(3) as usize]), 2 => "n: u16, a: u16, p: &u32".into(), _ => "n: u16, a: u16, b: u8, c: u32".to_string() };
        s += &format!("fn f{k}({head}) -> u16 {{\n    if n == 0 {{ return 1 }}\n    var t: u16 = n\n");
        let size = [0, 1, 3, 9, 40, 130, 300][r(7) as usize];
        if size != 0 { s += &format!("    var l: [{size}]u8\n    l[usize(n) % {size}] = u8(n)\n") }
        for _ in 0..1 + r(3) {
            let low = if up { k + 1 } else { 0 };
            if low >= n { break }
            let to = low + r(n - low);
            let call = if !up && !first.is_empty() && r(4) == 0 { format!("at[usize(n) & 1](n - 1)") } else { args(to, "n - 1") };
            s += &match r(6) {
                0 => format!("    if n & 7 == {} {{ return {call} }}\n", r(8)),
                1 => format!("    if n & 3 == 1 {{ t += {call} }}\n"),
                2 => format!("    t ^= {call} / 3\n"),
                3 => format!("    sum += u32(t) * 7 / 3\n    t = {call}\n"),
                4 => format!("    t += {call} * (t + {})\n", r(9)),
                _ => format!("    if t & 1 != 0 {{ t = {call} }} else {{ t += 1 }}\n"),
            };
        }
        if size != 0 { s += &format!("    t += u16(l[usize(n) % {size}])\n") }
        s += "    return t\n}\n"
    }
    s + &format!("fn main() {{ let k = {}\n    sum += u32(k)\n    con.write(\"done\") }}\n", args(0, if up { "20" } else { "9000" }))
}
