//! Slices, lists, iterators, the files that come with the language, min and its like.
use ku::codegen::{Inline, Options};
#[path = "common/all.rs"]
mod all;

fn options() -> [Options; 6] {
    let quick = Options { effort: 15_000, ..Options::default() };
    [quick.clone(), Options { size: 30.0, ..quick.clone() }, Options { search: false, ..quick.clone() }, Options { inline: Inline::Off, ..quick.clone() }, Options { inline: Inline::All, ..quick.clone() }, Options { inline: Inline::Small, size: 30.0, ..quick }]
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
    all::each(cases.1, |(b, want)| {
        assert_eq!(run(&format!("{PRE}{}fn f() -> u16 {{ {b} }}", cases.0)), *want, "{b}")
    });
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
    let t = |b: &str, want: u16| assert_eq!(run(&format!("use str\nuse mem\nuse arena\nuse names\nvar room: [100]u8\nvar heads: [8]Option<*names.Name>\nvar buf: [8]u8 = \"abcdefgh\"\nfn n(o: Option<u16>) -> u16 {{ match o {{ Some(x) => return x, None => return 60000 }} }}\nfn w(o: Option<usize>) -> u16 {{ match o {{ Some(x) => return u16(x), None => return 60000 }} }}\nfn b(x: bool) -> u16 {{ if x {{ return 1 }}\n return 0 }}\nfn f() -> u16 {{ {b} }}")), want, "{b}");
    t("return b(str.eq(\"abc\", \"abc\")) * 100 + b(str.eq(\"abc\", \"abd\")) * 10 + b(str.eq(\"ab\", \"abc\"))", 100);
    t("return b(str.starts(\"while\", \"wh\")) * 100 + b(str.starts(\"wh\", \"while\")) * 10 + b(str.starts(\"x\", \"\"))", 101);
    t("return unsafe { w(str.find(\"abc\", 'c')) * 10 + u16(str.from(&\"hello\"[0] as *u8).len) }", 25);
    t("return u16(str.until(\"ab=c\", '=').len * 100 + str.until(\"abc\", '=').len * 10 + str.until(\"\", 0).len)", 230);
    t("return n(str.number(\"65535\")) - n(str.number(\"65500\"))", 35);
    t("return n(str.number(\"65536\")) - n(str.number(\"12a\")) + n(str.number(\"\"))", 60000);
    t("mem.move(&mut buf, 2, 0, 4)\n return u16(buf[2] - 'a') * 1000 + u16(buf[5] - 'a') * 100 + u16(buf[6] - 'a')", 306);
    t("mem.move(&mut buf, 0, 2, 4)\n return u16(buf[0] - 'a') * 1000 + u16(buf[3] - 'a') * 100 + u16(buf[4] - 'a')", 2504);
    t("mem.fill(&mut buf[1..3], 'z')\n return u16(buf[0]) + u16(buf[2]) + u16(buf[3])", 97 + 122 + 100);
    t("var a = unsafe { arena.new(&mut room) }\n var k: u16 = 0\n if k == 0 { let m = unsafe { arena.mark(&mut a) }\n while u16(arena.left(&a)) >= 30 { arena.take(&mut a, 30)\n k += 1 }\n k = k * 100 + u16(arena.left(&a)) }\n return k * 10 + b(u16(arena.left(&a)) == 100)", 3101);
    t("var a = unsafe { arena.new(&mut room) }\n let s = unsafe { arena.text(&mut a, \"xyz\") }\n return b(str.eq(s, \"xyz\") && (&s[0]) as usize == (&room[0]) as usize) * 100 + u16(arena.left(&a))", 197);
    t("var t = unsafe { names.new(&mut heads, arena.new(&mut room)) }\n var i: u16 = 0\n for c in \"abcdefghi\" { i += 1\n match unsafe { names.put(&mut t, buf[..1]) } { Some(p) => unsafe { p.value += i }, None => return 1 }\n buf[0] = c }\n buf[0] = 'd'\n let p = unsafe { names.find(&t, buf[..1]) }\n let q = unsafe { names.find(&t, \"zz\") }\n if q != None { return 2 }\n if let Some(n) = p { return unsafe { n.value } }\n return 3", 5);
    t("var t = unsafe { names.new(&mut heads, arena.new(&mut room)) }\n match unsafe { names.put(&mut t, \"same\") } { Some(p) => unsafe { p.value = 7 }, None => return 1 }\n match unsafe { names.put(&mut t, \"same\") } { Some(p) => return unsafe { p.value + u16(p.text.len) }, None => return 1 }", 11);
    // Without room for a name there is none, and those before it are still there.
    t("var t = unsafe { names.new(&mut heads, arena.new(&mut room[..18])) }\n if unsafe { names.put(&mut t, \"one\") == None || names.put(&mut t, \"two\") != None } { return 1 }\n return unsafe { b(names.find(&t, \"one\") != None) * 10 + b(names.find(&t, \"two\") != None) }", 10);
}
/// Nodes in the arena of the library: what goes when.
#[test]
fn arena() {
    let head = "use arena
use con
struct Node { value: u16, next: Option<Shared<Node>> } new unsafe node
struct Name { value: u16 } new unsafe name
struct Other { value: u16 } new unsafe other
var a: arena.Arena
var b: arena.Arena
var room: [60]u8
var small: [10]u8
fn node(n: usize) -> *u8 { return arena.take(&mut a, n) }
fn name(n: usize) -> *u8 { return arena.keep(&mut a, n) }
fn other(n: usize) -> *u8 { return arena.take(&mut b, n) }
fn list(n: u16) -> Option<Shared<Node>> {
    var l: Option<Shared<Node>> = None
    for i in 0..n { l = Some(new Node(i, l)) }
    return l
}
fn sum(l: Option<Shared<Node>>) -> u16 {
    var n: u16 = 0
    var rest = l
    while let Some(p) = rest { n += p.value
        rest = p.next }
    return n
}
fn b2(x: bool) -> u16 { return if x { 1 } else { 0 } }
fn early(n: u16) -> u16 {
    let m = unsafe { arena.mark(&mut a) }
    let l = list(n)
    if n > 5 { return sum(l) }
    return 100
}
fn wins(n: u16) -> bool {
    let m = unsafe { arena.mark(&mut a) }
    list(n)
    if n < 3 { return false }
    arena.stay(m)
    return true
}
fn f() -> u16 {
    unsafe { a = arena.new(&mut room) }
";
    for (body, want) in [
        // Each turn gives back what it took, also when it is left in the middle.
        ("var n: u16 = 0\n for i in 0..20 { let m = unsafe { arena.mark(&mut a) }\n n += sum(list(8))\n if i & 1 != 0 { continue }\n n += 1 }\n return n * 100 + u16(arena.left(&a))", 57060),
        ("return early(8) * 100 + early(3) * 10 + u16(arena.left(&a))", 3860),
        // A try that is good stays, one that is not goes.
        ("return u16(wins(2)) * 1000 + u16(wins(4)) * 100 + u16(arena.left(&a))", 144),
        ("let x = unsafe { arena.mark(&mut a) }\n list(2)\n let y = unsafe { arena.mark(&mut a) }\n list(3)\n arena.back(y)\n let n = u16(arena.left(&a))\n arena.back(x)\n return n * 100 + u16(arena.left(&a))", 5260),
        // What is kept is on the other side.
        ("var k: Option<Shared<Name>> = None\n if room[0] == 0 { let m = unsafe { arena.mark(&mut a) }\n list(4)\n k = Some(new Name(7))\n list(1) }\n list(5)\n if let Some(x) = k { return x.value * 100 + u16(arena.left(&a)) }\n return 0", 738),
        ("if room[0] == 0 { let k = unsafe { arena.kept(&mut a) }\n new Name(1)\n list(1)\n unsafe { arena.text(&mut a, \"abc\") } }\n return u16(arena.left(&a))", 56),
        ("let l = unsafe { arena.bytes(&mut a, 10) }\n for i in 0..10 { l[i] = u8(i) }\n return u16(l[9]) * 100 + u16(arena.left(&a))", 950),
        // Two of them: each mark knows its own, whichever goes first.
        ("unsafe { b = arena.new(&mut small) }\n let x = unsafe { arena.mark(&mut a) }\n list(2)\n let y = unsafe { arena.mark(&mut b) }\n let o = new Other(5)\n list(1)\n arena.back(x)\n let n = u16(arena.left(&a)) * 100 + u16(arena.left(&b)) * 10 + o.value\n arena.back(y)\n return n + u16(arena.left(&b)) * 1000", 16085),
        ("unsafe { b = arena.new(&mut small) }\n if room[0] == 0 { let y = unsafe { arena.mark(&mut b) }\n new Other(5)\n list(2) }\n return u16(arena.left(&a)) * 100 + u16(arena.left(&b))", 5210),
        // One in another, and one that is made anew.
        ("unsafe { b = arena.new(arena.bytes(&mut a, 20)) }\n new Other(1)\n list(1)\n let n = u16(arena.left(&a)) * 100 + u16(arena.left(&b))\n unsafe { a = arena.new(&mut room) }\n return n * 10 + b2(u16(arena.left(&a)) == 60)", 36181),
    ] { assert_eq!(run(&format!("{head}{body}\n}}")), want, "{body}") }
    // More than there is, and before there is any.
    for (first, n) in [("unsafe { a = arena.new(&mut room) }\n", 16), ("", 1)] {
        let i = ku::compile(&format!("{head}return 0\n}}\nfn main() {{ {first}list({n})\n con.write(\"wrong\") }}"), &Options::default()).unwrap();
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
    t("fn f(p: *u8) { let s = unsafe { p[1..] } }", "a pointer does not know where its data ends");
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
