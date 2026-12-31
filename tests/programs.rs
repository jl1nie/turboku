use ku::codegen::{Inline, Options};
use ku::run::{Ram, call, load, machine};

fn all_options() -> [Options; 6] {
    [Options::default(), Options { size: 30.0, ..Options::default() }, Options { search: false, ..Options::default() }, Options { inline: Inline::Off, ..Options::default() }, Options { inline: Inline::All, ..Options::default() }, Options { inline: Inline::Small, size: 30.0, ..Options::default() }]
}
fn read(p: &str) -> String {
    std::fs::read_to_string(format!("{}/{p}", env!("CARGO_MANIFEST_DIR"))).unwrap()
}
fn bug(src: &str) -> String {
    match ku::front(src) {
        Ok(_) => panic!("accepted: {src}"),
        Err(e) => e.to_string(),
    }
}
/// Results of the shared C suite, from its own Python models (DrPitre/6809-c-benchmarks).
#[test]
fn kr16_results() {
    let s = [0u32, 1, 0x1234, 0xffff];
    let gcd = |mut a: u32, mut b: u32| { while b != 0 { (a, b) = (b, a % b) } a };
    let models: [(&str, Box<dyn Fn(u32) -> u32>); 8] = [
        ("mul16", Box::new(|s| (0..256).map(|i| ((s + (i + 1) * 4051) & 0xffff).wrapping_mul((257 + (i + 1) * 257) & 0xffff)).fold(0, |a: u32, b| a.wrapping_add(b)))),
        ("div16", Box::new(|s| (0..192).map(|i| { let v = (s + (i + 1) * 4051) & 0xffff; let d = (i * 37 + (s & 255)) % 255 + 1; v / d + 17 * (v % d) }).sum())),
        ("gcd16", Box::new(move |s| (0..64).map(|i| gcd((s + i * 257) & 0xffff, i * 37 + 1)).sum())),
        ("calls16", Box::new(|s| (0..128).fold(s, |a, i| { let c = (s ^ (i * 257)) & 0xffff; ((a + i + 1) & 0xffff) ^ (c * 2 & 0xffff) ^ (c / 128) }))),
        ("mix16", Box::new(|s| (0..1024).fold(s, |a, _| { let a = a ^ (a << 7 & 0xffff); let a = a ^ (a >> 9); (a + 0x9e37) & 0xffff }))),
        ("crc16", Box::new(|s| (0..256).fold(s, |c, b| (0..8).fold(c ^ (b << 8), |c, _| if c & 0x8000 != 0 { (c << 1 ^ 0x1021) & 0xffff } else { c << 1 & 0xffff })))),
        ("search16", Box::new(|s| (0..96).fold(0, |c: u32, i| (c * 3 + if i % 2 == 0 { (s % 64 + i * 13) % 64 + 1 } else { 0 }) & 0xffff))),
        ("list16", Box::new(|s| (0..64).fold(0, |c: u32, i| { let k = (s % 32 + i * 17) % 32; ((c * 3) ^ ((s + k * 4051) & 0xffff)) & 0xffff }))),
    ];
    for (n, f) in models {
        for o in all_options() {
            let i = ku::compile(&read(&format!("bench/kr16/{n}.ku")), &o).unwrap();
            for s in s {
                let r = call(&i, &mut load(&i), "bench_run", &[s as u16]).unwrap();
                assert_eq!(r.ret as u32, f(s) & 0xffff, "{n} seed {s:04x}");
            }
        }
    }
    let mut want = vec![];
    for s in [0u32, 1, 0x1234, 0xffff] {
        let (mut st, mut v) = (s, vec![]);
        for _ in 0..64 {
            st = (st * 109 + 89) & 0xffff;
            v.push(st)
        }
        let mut sorted: Vec<u32> = v.iter().map(|x| x >> 8).collect();
        sorted.sort();
        let sort = sorted.iter().fold(0, |c: u32, x| (c * 3 + x) & 0xffff);
        let mut w = v[1..].to_vec();
        w.push(v[63]);
        let copy = w.iter().enumerate().map(|(i, x)| x ^ (i as u32 * 257)).sum::<u32>() & 0xffff;
        let mut x = s;
        for i in 0..256u32 {
            x = match (x ^ i) % 8 {
                0 => x + 17, 1 => x ^ 0xa55a, 2 => x * 3, 3 => x / 2, 4 => x + i * 257,
                5 => (x * 8) | (x / 8192), 6 => x.wrapping_sub(19), _ => x + x / 256,
            } & 0xffff
        }
        let (mut val, mut sum) = ((s % 2048) as i32 - 1024, 0i32);
        for i in 0..128 {
            let d = i * 37 % 101 - 50;
            val += if val < 0 { 97 + d } else { -89 - d };
            sum += val
        }
        want.push([sort, copy, x, sum as u32 & 0xffff])
    }
    for (k, n) in ["insertion_sort", "copy16", "switch16", "signed16"].iter().enumerate() {
        for o in all_options() {
            let i = ku::compile(&read(&format!("bench/kr16/{n}.ku")), &o).unwrap();
            for (s, w) in s.iter().zip(&want) {
                assert_eq!(call(&i, &mut load(&i), "bench_run", &[*s as u16]).unwrap().ret as u32, w[k], "{n} seed {s:04x}");
            }
        }
    }
}
/// The game kernels leave the memory that the C sources describe.
#[test]
fn game_results() {
    fn run(n: &str, o: &Options) -> (ku::link::Image, Ram) {
        let i = ku::compile(&read(&format!("bench/game/{n}.ku")), o).unwrap();
        let mut m = load(&i);
        call(&i, &mut m, "init", &[]).unwrap();
        call(&i, &mut m, "run", &[]).unwrap();
        (i, m)
    }
    for o in all_options() {
        let get = |n: &str, s: &str, len: usize| {
            let (i, m) = run(n, &o);
            let a = i.syms[s] as usize;
            m.0[a..a + len].to_vec()
        };
        let mut w = vec![];
        for i in 0..16i32 {
            let mut p = [i * 200 - 1500 + i - 8, i * 111 + 7 - i];
            for p in &mut p {
                if *p > 127 * 16 { *p -= 4096 }
                if *p < -128 * 16 { *p += 4096 }
                w.extend((*p as i16).to_be_bytes())
            }
            w.extend([(i - 8) as u8, (7 - i) as u8])
        }
        assert_eq!(get("objmove", "objs", 96), w);
        let mut n = 0;
        for i in 0..12i32 {
            for j in i + 1..12 {
                n += (((i - j) * 7).abs() < 8 && ((i - j) * 5).abs() < 8) as u8
            }
        }
        assert_eq!(get("collide", "csink", 1), [n]);
        let (mut x, mut w) = (0xace1u16, vec![]);
        for _ in 0..32 {
            x ^= x << 7;
            x ^= x >> 9;
            x ^= x << 8;
            w.push(x as u8)
        }
        assert_eq!(get("rng", "noise", 32), w);
        assert_eq!(get("rng", "rng_state", 2), x.to_be_bytes());
        assert_eq!(get("memops", "mdst", 40), [0xaa; 40]);
        assert_eq!(get("strupr", "sdst", 24), b"HELLO VECTREX WORLD 123\0");
        let (mut s, mut h) = (0u16, 0u8);
        for b in 1..=64u8 {
            s += b as u16;
            h = h.rotate_left(1) ^ b
        }
        assert_eq!(get("checksum", "csink", 2), (s ^ (h as u16) << 8).to_be_bytes());
        assert_eq!(get("isort", "keys", 16), (1..=16).collect::<Vec<u8>>());
        assert_eq!(get("statem", "state", 1), [1]);
        assert_eq!(get("statem", "timer", 1), [4]);
        assert_eq!(get("bcdscore", "score_bcd", 3), [0x12, 0x35, 0x76]);
        let c = |v: i32| v.clamp(-128, 127) as u8;
        assert_eq!(get("clamp", "cxo", 8), (0..8).map(|i| c(i * 90 - 300)).collect::<Vec<_>>());
        assert_eq!(get("clamp", "cyo", 8), (0..8).map(|i| c(400 - i * 120)).collect::<Vec<_>>());
    }
}
#[test]
fn files_on_the_machine() {
    for o in all_options() {
        let i = ku::compile(&read("examples/files.ku"), &o).unwrap();
        assert_eq!(ku::run::machine(&i, 1_000_000).unwrap().0, b"open 1\ncd\nclose 1\nopen 2\nkept\nclose 2\n");
    }
}
#[test]
fn closures_on_the_machine() {
    for o in all_options() {
        let i = ku::compile(&read("examples/closures.ku"), &o).unwrap();
        assert_eq!(ku::run::machine(&i, 1_000_000).unwrap().0, b"609\nnnbaaa\nNNBAAA\nnnbaaa\n");
    }
}
#[test]
fn slope_on_the_machine() {
    let want = "3*x+4 -> 3, 26 bytes\nx*x+5*x+6 -> x+x+5, 54 bytes\n(x+1)*(x+2) -> x+2+x+1, 40 bytes\nx*x*x*(2*x+7) -> ((x+x)*x+x*x)*(2*x+7)+x*x*x*2, 83 bytes\n";
    for o in all_options() {
        let i = ku::project::Project::open(&std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/slope")).unwrap().build(&o).unwrap();
        assert_eq!(String::from_utf8(machine(&i, 1_000_000).unwrap().0).unwrap(), want);
    }
}
#[test]
fn hello_on_the_machine() {
    for o in all_options() {
        let i = ku::compile(&read("examples/hello.ku"), &o).unwrap();
        let (t, _) = machine(&i, 1_000_000).unwrap();
        assert_eq!(String::from_utf8(t).unwrap(), "Hello, 6809!\ngcd(1071, 462) = 21\nthe first l in hello: at 2\narea of Rect(6, 7) = 42\narea of Circle(5) = 75\n");
    }
}
fn value(src: &str, args: &[u16]) -> u16 {
    let mut r = None;
    for o in all_options() {
        let i = ku::compile(src, &o).unwrap_or_else(|e| panic!("{e}: {src}"));
        let v = call(&i, &mut load(&i), "f", args).unwrap().ret;
        assert!(r.is_none_or(|r| r == v));
        r = Some(v)
    }
    r.unwrap()
}
#[test]
fn division() {
    for (a, b) in [(0u16, 1u16), (1, 1), (65535, 1), (65535, 255), (65535, 256), (65535, 65535), (40000, 257), (255, 256), (1000, 7), (32768, 32767), (65280, 255), (511, 2), (12345, 200)] {
        assert_eq!(value("fn f(a: u16, b: u16) -> u16 { return a / b }", &[a, b]), a / b, "{a} / {b}");
        assert_eq!(value("fn f(a: u16, b: u16) -> u16 { return a % b }", &[a, b]), a % b, "{a} % {b}");
        let (x, y) = (a as i16, b as i16);
        assert_eq!(value("fn f(a: i16, b: i16) -> i16 { return a / b }", &[a, b]) as i16, x.wrapping_div(y), "{x} / {y}");
        assert_eq!(value("fn f(a: i16, b: i16) -> i16 { return a % b }", &[a, b]) as i16, x.wrapping_rem(y), "{x} % {y}");
        assert_eq!(value("fn f(a: u16, b: u16) -> u16 { return a * b }", &[a, b]), a.wrapping_mul(b), "{a} * {b}");
    }
    for a in (0..256).step_by(7) {
        for b in [1, 2, 3, 10, 100, 127, 128, 200, 255] {
            assert_eq!(value("fn f(a: u8, b: u8) -> u8 { return a / b }", &[a, b]), a / b);
            assert_eq!(value("fn f(a: u8, b: u8) -> u8 { return a % b }", &[a, b]), a % b);
        }
    }
}
#[test]
fn enums_and_match() {
    // Variants are numbered in order; a byte when nothing carries a value.
    assert_eq!(value("enum C { Red, Green, Blue }\nfn f(n: u8) -> u8 {\n var c = Red\n if n > 5 { c = C.Blue }\n match c { Red => return 10, Green => return 20, Blue => return u8(sizeof(C)) + 30 }\n}", &[9]), 31);
    let shape = "enum S { Dot, Circle(u8), Rect(u8, u16) }\nfn area(s: &S) -> u16 { match s.* { Dot => return 0, Circle(r) => return u16(r) * 3, Rect(w, h) => return u16(w) * h } }\n";
    assert_eq!(value(&format!("{shape}fn f(n: u16) -> u16 {{ var s = Rect(7, n)\n let a = area(&s)\n s = Circle(5)\n return a + area(&s) + sizeof(S) }}"), &[100]), 700 + 15 + 4);
    // By value: the callee may change its copy only.
    assert_eq!(value(&format!("{shape}fn g(mut s: S) -> u16 {{ s = Dot\n return area(&s) }}\nfn f(n: u16) -> u16 {{ let s = Rect(2, n)\n return g(s) + area(&s) }}"), &[50]), 100);
    // Alternatives, constants and '_' in integer matches.
    let m = "const K = 40\nfn f(n: u16) -> u16 { match n { 1 | 2 => return 5, K => return 6, _ => return 7 } }";
    assert_eq!([1, 2, 40, 3, 296].map(|n| value(m, &[n])), [5, 5, 6, 7, 7]);
    // A table when the keys are dense, with and without holes.
    let t = "fn f(n: u8) -> u8 { match n { 0 => return 9, 1 => return 8, 2 => return 7, 3 => return 6, 5 => return 5, 6 => return 4, _ => return 1 } }";
    assert_eq!([0, 3, 4, 5, 6, 7, 128, 255].map(|n| value(t, &[n])), [9, 6, 1, 5, 4, 1, 1, 1]);
}
#[test]
fn generic_types() {
    // Option<u8> goes back in D, Option<u16> in B and X, a larger Result through a place of the caller's.
    let s = "fn a(n: u8) -> Option<u8> { if n > 9 { return None }\n return Some(n + 1) }
fn b(n: u16) -> Option<u16> { if n > 9 { return None }\n return Some(n * 1000) }
struct P { x: u16, y: u16 }
fn c(n: u16) -> Result<P, u8> { if n > 9 { return Err(77) }\n return Ok(P(n, n + 5)) }
fn f(n: u16) -> u16 {
    var t = 0
    match a(u8(n)) { Some(v) => t += u16(v), None => t += 100 }
    match b(n) { Some(v) => t += v, None => t += 200 }
    let r = c(n)
    match r { Ok(p) => t += p.x * p.y, Err(e) => t += u16(e) }
    return t
}";
    assert_eq!(value(s, &[3]), 4 + 3000 + 24);
    assert_eq!(value(s, &[10]), 100 + 200 + 77);
    let i = ku::compile(s, &Options::default()).unwrap();
    assert_eq!((i.abis["a"].ret_w, i.abis["b"].ret_w, i.abis["c"].ret_w), (2, 3, 0));
    // Two uses of one definition differ only in layout.
    assert_eq!(value("struct Pair<A, B> { a: A, b: B }\nfn f() -> u16 { var p: Pair<u8, u16> = Pair(0, 0)\n var q: Pair<u16, Option<*u8>> = Pair(0, None)\n p.b = 500\n q.a = 7\n return p.b + q.a + sizeof(Pair<u8, u16>) + sizeof(Pair<u16, Option<*u8>>) }", &[]), 507 + 3 + 4);
    // The argument of a type is inferred from later use.
    assert_eq!(value("fn f(n: u16) -> u16 { var r = None\n if n > 3 { r = Some(n) }\n match r { Some(v) => return v, None => return 1 } }", &[9]), 9);
    // Linked data through pointers to a generic type.
    assert_eq!(value("struct List<T> { v: T, next: Option<&List<T>> }\nfn f() -> u16 { var a: List<u16> = List(0, None)\n var b: List<u16> = List(0, None)\n a.v = 1\n b.v = 20\n b.next = None\n a.next = Some(&b)\n var rest = Some(&a)\n var s = 0\n while let Some(p) = rest { s += p.v\n rest = p.next }\n return s }", &[]), 21);
}
#[test]
fn inference() {
    let ty = |src: &str, v: &str| {
        let p = ku::front(src).unwrap_or_else(|e| panic!("{e}"));
        p.funcs.last().unwrap().vars.iter().find(|x| x.name == v).unwrap().ty.clone()
    };
    assert_eq!(ty("fn f(n: u8) -> u8 { var c = 0\n c += n\n return c }", "c"), "u8");
    assert_eq!(ty("fn f() { var c = 0\n c += 1 }", "c"), "i16");
    assert_eq!(ty("fn f() { var c = 40000\n c += 1 }", "c"), "u16");
    // Fixed by a line further down.
    assert_eq!(ty("fn g(n: i8) {}\nfn f() { var c = 5\n var d = c\n g(d) }", "c"), "i8");
    assert_eq!(ty("fn f(n: u16) { for i in 0..n {} }", "i"), "u16");
    assert_eq!(ty("fn f() -> Option<i8> { let r = Some(3)\n return r }", "r"), "Option<i8>");
    assert_eq!(ty("fn f(p: *u8) -> Option<*u8> { var q = None\n q = Some(p)\n return q }", "q"), "Option<*u8>");
}
#[test]
fn mistakes_are_reported() {
    let c = "enum C { Red, Green, Blue }\n";
    assert_eq!(bug(&format!("{c}fn f(c: C) -> u8 {{\n match c {{\n Red => return 1\n Blue => return 2\n }}\n}}")), "line 3: match on C misses Green");
    assert!(bug("fn f(r: Option<u8>) { match r { Some(v) => {} } }").contains("misses None"));
    assert!(bug("fn f(n: u16) { match n { 1 => {} } }").contains("does not cover every value"));
    assert!(bug(&format!("{c}fn f(c: C) {{ match c {{ Red => {{}}, Red => {{}}, _ => {{}} }} }}")).contains("matched twice"));
    assert!(bug(&format!("{c}fn f(c: C) {{ match c {{ Red | Green | Blue => {{}}, _ => {{}} }} }}")).contains("never used"));
    assert!(bug("fn f(r: Option<u8>) { match r { Some(a, b) => {}, None => {} } }").contains("carries 1 values, not 2"));
    assert!(bug("fn f(a: u8, b: u16) -> u16 { return a + b }").contains("the two sides differ: u8 and u16"));
    assert!(bug("fn f(a: u8) { var x = a\n x = 300 }").contains("300 does not fit in u8"));
    assert!(bug("fn f() { let x = 1\n x = 2 }").contains("does not change"));
    assert!(bug("fn f(n: u8) { if n { } }").contains("must be bool"));
    assert!(bug("fn f(n: u8) -> u8 { if n > 1 { return 1 } }").contains("without returning"));
    assert!(bug("fn f() { var r = None }").contains("type of 'r' is not known"));
    assert!(bug("fn f(n) {}").contains("needs a type"));
    assert!(bug("var a: [4]u8\nfn f() -> u8 { return a[4] }").contains("outside the array"));
    assert!(bug("struct L { v: u8, next: L }\nfn f(l: L) {}").contains("contains itself"));
    assert!(bug("fn f(p: Option) {}").contains("needs its type arguments"));
}
#[test]
fn devices_are_not_cached() {
    let s = "const S = 0xFFD0 as *u8\nfn f() -> u8 { let a = unsafe { S.* }\n let b = unsafe { S.* }\n unsafe {\n     S.* = 1\n     S.* = 1\n }\n return a + b }";
    let i = ku::compile(s, &Options::default()).unwrap();
    let t = i.list();
    assert_eq!((t.matches("ldb   $ffd0").count() + t.matches("addb  $ffd0").count(), t.matches("stb   $ffd0").count()), (2, 2), "{t}");
}
#[test]
fn evaluation_order() {
    // From left to right; a compound assignment finds its place once.
    let s = "var g: u8\nvar a: [4]u8\nfn next() -> u8 { g += 1\n return g }\n";
    assert_eq!(value(&format!("{s}fn f() -> u8 {{ return next() * 10 + next() }}"), &[]), 12);
    assert_eq!(value(&format!("{s}fn f() -> u8 {{ return g + next() }}"), &[]), 1);
    assert_eq!(value(&format!("{s}fn f() -> u8 {{ a[next()] += 5\n return a[1] * 10 + g }}"), &[]), 51);
    assert_eq!(value(&format!("{s}fn f(n: u8) -> u8 {{ if n > 3 && next() == 1 {{ return g + 10 }}\n return g }}"), &[1]), 0);
}

/// A result written straight into a variable that the callee, or the value itself, still reads.
#[test]
fn values_that_overlap() {
    let src = r#"struct P2 { a: u8, b: u8, c: u8 }
struct Q { a: P2, b: P2 }
enum Big { Z, W(u16, u8), P(i16, i16) }
var g: Q
var e: Big
fn sw() -> Q { return Q(g.b, g.a) }
fn fl(b: *Big) -> Big { match unsafe { b.* } { Z => return Z, W(x, y) => return W(x, y), P(x, y) => return P(y, x) } }
fn cp(p: *Q) -> Q { let t = unsafe { Q(p.b, p.a) }
 return t }
fn f() -> u16 { g = Q(P2(1, 2, 3), P2(4, 5, 6))
 g = sw()
 var l = Q(g.a, g.b)
 l = Q(l.b, l.a)
 var bad = 0
 if g.a.a != 4 || g.a.c != 6 || g.b.a != 1 || g.b.c != 3 { bad |= 1 }
 if l.a.a != 1 || l.a.c != 3 || l.b.a != 4 || l.b.c != 6 { bad |= 2 }
 l = cp(&l as *Q)
 if l.a.a != 4 || l.a.c != 6 || l.b.a != 1 || l.b.c != 3 { bad |= 4 }
 e = P(7, 9)
 e = fl(&e as *Big)
 match e { P(x, y) => if x != 9 || y != 7 { bad |= 8 }, _ => bad |= 16 }
 return bad }
"#;
    assert_eq!(value(src, &[]), 0);
}
