//! Slices, lists, iterators, the files that come with the language, min and its like.
use ku::codegen::{Inline, Options};

fn options() -> [Options; 5] {
    let quick = Options { effort: 15_000, ..Options::default() };
    [quick.clone(), Options { size: 30.0, ..quick.clone() }, Options { search: false, ..quick.clone() }, Options { inline: Inline::Off, ..quick.clone() }, Options { inline: Inline::All, ..quick }]
}
fn run(src: &str) -> u16 {
    let r: Vec<u16> = options().iter().map(|o| {
        let i = ku::compile(src, o).unwrap_or_else(|e| panic!("{e}\n{src}"));
        ku::run::call(&i, &mut ku::run::load(&i), "f", &[]).unwrap_or_else(|e| panic!("{e}\n{src}\n{}", i.list())).ret
    }).collect();
    assert!(r.iter().all(|x| *x == r[0]), "{r:?}\n{src}");
    r[0]
}
#[path = "common/collections.rs"]
mod cases;
use cases::PRE;
fn all(cases: &(&str, &[(&str, u16)])) {
    for (b, want) in cases.1 {
        assert_eq!(run(&format!("{PRE}{}fn f() -> u16 {{ {b} }}", cases.0)), *want, "{b}")
    }
}
#[test]
fn slices() {
    all(&cases::SLICES);
}
#[test]
fn slices_travel() {
    all(&cases::TRAVEL);
}
#[test]
fn lists() {
    all(&cases::LISTS);
}
#[test]
fn iterators() {
    all(&cases::ITERATORS);
    let it = format!("{PRE}struct Count {{ at: u16, end: u16 }} next next\nfn next(c: &mut Count) -> Option<u16> {{ if c.at == c.end {{ return None }}\n c.at += 1\n return Some(c.at) }}\nfn upto(n: u16) -> Count {{ return Count(0, n) }}\n");
    let e = |src: &str, why: &str| {
        let m = ku::front(&format!("{it}{src}")).err().unwrap_or_else(|| panic!("accepted: {src}")).msg;
        assert!(m.contains(why), "{m}")
    };
    e("fn f() { for i in P(1, 2) { } }", "'for' over a P needs to know what gives the next one");
    e("fn f() { var c = upto(3)\n for i in &c { } }", "gives its values one by one");
}
#[test]
fn what_comes_without_use() {
    all(&cases::GIVEN);
    // A function of the program with the same name comes first.
    assert_eq!(run("fn min(a: u16) -> u16 { return a + 1 }\nfn f() -> u16 { return min(4) }"), 5);
}
#[test]
fn stopping() {
    let t = |src: &str, want: &str| for o in options() {
        let i = ku::compile(src, &o).unwrap_or_else(|e| panic!("{e}\n{src}"));
        assert_eq!(String::from_utf8(ku::run::machine(&i, 1_000_000).unwrap().0).unwrap(), want, "{src}")
    };
    t("use con\nfn get(o: Option<u8>) -> u8 { match o { Some(x) => return x, None => panic(\"nothing here\") } }\nfn main() { con.putc(get(Some('a')))\n con.putc(get(None))\n con.putc('b') }", "anothing here\n");
    t("use con\nvar n: u8\nfn main() {\n con.putc('a')\n assert(n == 1)\n con.putc('b') }", "a:5\n");
}
#[test]
fn library() {
    let t = |b: &str, want: u16| assert_eq!(run(&format!("unsafe\nuse str\nuse mem\nuse arena\nuse names\nvar room: [100]u8\nvar heads: [8]Option<*names.Name>\nvar buf: [8]u8 = \"abcdefgh\"\nfn n(o: Option<u16>) -> u16 {{ match o {{ Some(x) => return x, None => return 60000 }} }}\nfn b(x: bool) -> u16 {{ if x {{ return 1 }}\n return 0 }}\nfn f() -> u16 {{ {b} }}")), want, "{b}");
    t("return b(str.eq(\"abc\", \"abc\")) * 100 + b(str.eq(\"abc\", \"abd\")) * 10 + b(str.eq(\"ab\", \"abc\"))", 100);
    t("return b(str.starts(\"while\", \"wh\")) * 100 + b(str.starts(\"wh\", \"while\")) * 10 + b(str.starts(\"x\", \"\"))", 101);
    t("return n(str.find(\"abc\", 'c')) * 10 + str.from(\"hello\").len", 25);
    t("return str.until(\"ab=c\", '=').len * 100 + str.until(\"abc\", '=').len * 10 + str.until(\"\", 0).len", 230);
    t("return n(str.number(\"65535\")) - n(str.number(\"65500\"))", 35);
    t("return n(str.number(\"65536\")) - n(str.number(\"12a\")) + n(str.number(\"\"))", 60000);
    t("mem.move(&buf, 2, 0, 4)\n return u16(buf[2] - 'a') * 1000 + u16(buf[5] - 'a') * 100 + u16(buf[6] - 'a')", 306);
    t("mem.move(&buf, 0, 2, 4)\n return u16(buf[0] - 'a') * 1000 + u16(buf[3] - 'a') * 100 + u16(buf[4] - 'a')", 2504);
    t("mem.fill(buf[1..3], 'z')\n return u16(buf[0]) + u16(buf[2]) + u16(buf[3])", 97 + 122 + 100);
    t("arena.start(&room)\n var k: u16 = 0\n if k == 0 { let m = arena.mark()\n while arena.left() >= 30 { arena.take(30)\n k += 1 }\n k = k * 100 + arena.left() }\n return k * 10 + b(arena.left() == 100)", 3101);
    t("arena.start(&room)\n let s = arena.text(\"xyz\")\n return b(str.eq(s, \"xyz\") && &s[0] == &room[0]) * 100 + arena.left()", 197);
    t("arena.start(&room)\n var t = names.new(&heads)\n var i: u16 = 0\n for c in \"abcdefghi\" { i += 1\n match names.put(&t, buf[..1]) { Some(p) => p.value += i, None => return 1 }\n buf[0] = c }\n buf[0] = 'd'\n let p = names.find(&t, buf[..1])\n let q = names.find(&t, \"zz\")\n if q != None { return 2 }\n if let Some(n) = p { return n.value }\n return 3", 5);
    t("arena.start(&room)\n var t = names.new(&heads)\n match names.put(&t, \"same\") { Some(p) => p.value = 7, None => return 1 }\n match names.put(&t, \"same\") { Some(p) => return p.value + p.text.len, None => return 1 }", 11);
}
/// Nodes in the arena of the library, in a file without `unsafe`: what goes when.
#[test]
fn arena() {
    let head = "use arena
struct Node { value: u16, next: Option<ref Node> } new arena.take
struct Name { value: u16 } new arena.keep
var room: [60]u8
fn list(n: u16) -> Option<ref Node> {
    var l: Option<ref Node> = None
    for i in 0..n { l = Some(new Node(i, l)) }
    return l
}
fn sum(l: Option<ref Node>) -> u16 {
    var n: u16 = 0
    var rest = l
    while let Some(p) = rest { n += p.value
        rest = p.next }
    return n
}
fn early(n: u16) -> u16 {
    let m = arena.mark()
    let l = list(n)
    if n > 5 { return sum(l) }
    return 100
}
fn wins(n: u16) -> bool {
    let m = arena.mark()
    list(n)
    if n < 3 { return false }
    arena.stay(m)
    return true
}
fn f() -> u16 {
    arena.start(&room)
";
    for (body, want) in [
        // Each turn gives back what it took, also when it is left in the middle.
        ("var n: u16 = 0\n for i in 0..20 { let m = arena.mark()\n n += sum(list(8))\n if i & 1 != 0 { continue }\n n += 1 }\n return n * 100 + arena.left()", 57060),
        ("return early(8) * 100 + early(3) * 10 + arena.left()", 3860),
        // A try that is good stays, one that is not goes.
        ("return u16(wins(2)) * 1000 + u16(wins(4)) * 100 + arena.left()", 144),
        ("let a = arena.mark()\n list(2)\n let b = arena.mark()\n list(3)\n arena.back(b)\n let n = arena.left()\n arena.back(a)\n return n * 100 + arena.left()", 5260),
        // What is kept is on the other side.
        ("var k: Option<ref Name> = None\n if room[0] == 0 { let m = arena.mark()\n list(4)\n k = Some(new Name(7))\n list(1) }\n list(5)\n if let Some(x) = k { return x.value * 100 + arena.left() }\n return 0", 738),
        ("if room[0] == 0 { let k = arena.kept()\n new Name(1)\n list(1)\n arena.text(\"abc\") }\n return arena.left()", 56),
        ("let b = arena.bytes(10)\n for i in 0..10 { b[i] = u8(i) }\n return u16(b[9]) * 100 + arena.left()", 950),
    ] { assert_eq!(run(&format!("{head}{body}\n}}")), want, "{body}") }
    // More than there is, and before there is any.
    for (first, n) in [("arena.start(&room)\n", 16), ("", 1)] {
        let i = ku::compile(&format!("use con\n{head}return 0\n}}\nfn main() {{ {first}list({n})\n con.write(\"wrong\") }}"), &Options::default()).unwrap();
        assert_eq!(String::from_utf8(ku::run::machine(&i, 1_000_000).unwrap().0).unwrap(), "out of memory in the arena\n")
    }
}
#[test]
fn mistakes() {
    let t = |b: &str, why: &str| {
        let src = format!("{PRE}own struct F {{ id: u8 }} drop end\nfn end(f: F) {{ let F(_) = f }}\n{b}");
        let m = ku::front(&src).err().unwrap_or_else(|| panic!("accepted: {b}")).msg;
        assert!(m.contains(why), "{m} instead of {why}")
    };
    t("fn f() -> bool { return g[..] == g[..] }", "slices are not compared with ==");
    t("fn f() { let s = g[4..2] }", "4..2 runs backwards");
    t("fn f(p: *u8) { let s = p[1..] }", "a pointer does not know where its data ends");
    t("fn f() { g[1..2] = 5 }", "cannot be assigned");
    t("fn f() { let s: []u16 = &g }", "expected []u16");
    t("fn f() -> u8 { return l[5] }", "index 5 is outside the list");
    t("fn f() { l.push(300) }", "300 does not fit in u8");
    t("fn f() { l.push() }", "push takes one value");
    t("fn f() { l.len = 3 }", "cannot be assigned");
    t("fn f() { let a: [..3]u8 = []\n a.push(1) }", "does not change");
    t("var a: [..3]F", "a list cannot hold a F");
    t("let a: [..2]u8 = [1, 2, 3]", "room for 2 elements");
    t("fn f() { let x = min(1) }", "min takes two integers");
    t("fn f(a: u8, b: u16) { let x = min(a, b) }", "expected u8, found u16");
    t("fn f() -> u8 { let x = panic(\"a\") }", "returns nothing");
    // Nothing is lost where the program stops.
    let src = format!("{PRE}own struct F {{ id: u8 }} drop end\nfn end(f: F) {{ let F(_) = f }}\nfn f(x: F) {{ panic(\"a\") }}");
    assert!(ku::front(&src).is_ok());
}
#[test]
fn random_collections() {
    let get = |k: &str, d: u64| std::env::var(k).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let (from, count) = (get("KU_SEED", 1), get("KU_LISTS", 120));
    let one = |seed: u64| {
        let (src, h) = cases::program(seed);
        for (n, o) in options().iter().enumerate() {
            let i = ku::compile(&src, o).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{src}"));
            let got = ku::run::call(&i, &mut ku::run::load(&i), "f", &[]).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{src}")).ret;
            assert!(got == h, "seed {seed}, options {n}: {got} instead of {h}\n{}", &src[src.find("fn f()").unwrap()..]);
        }
    };
    let n = std::thread::available_parallelism().map_or(2, |n| n.get() as u64);
    std::thread::scope(|s| {
        for k in 0..n {
            let one = &one;
            s.spawn(move || (from + k..from + count).step_by(n as usize).for_each(one));
        }
    })
}
