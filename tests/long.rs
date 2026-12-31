//! 32-bit integers: fixed cases, and random programs against a direct evaluation in Rust.
use ku::codegen::{Inline, Options};
#[path = "common/long.rs"]
mod long;
fn options() -> [Options; 6] {
    [Options { effort: 15_000, ..Options::default() }, Options { size: 30.0, effort: 10_000, ..Options::default() }, Options { search: false, ..Options::default() }, Options { inline: Inline::Off, effort: 10_000, ..Options::default() }, Options { inline: Inline::All, effort: 10_000, ..Options::default() }, Options { inline: Inline::Small, size: 30.0, effort: 10_000, ..Options::default() }]
}
const PRE: &str = "
struct S { n: u8, v: u32, w: i32 }
var g: u32
var h: i32
var arr: [4]u32
var s: S
var bytes: [4]u8
fn id(x: u32) -> u32 { return x }
fn mix(x: u32, k: u16, y: i32) -> u32 { return (x ^ u32(k)) + u32(y) }
fn neg(x: i32) -> i32 { return -x }
fn bump(x: &mut u32) -> u32 { x.* += 3
 return x.* }
fn bh(x: i32, y: i32) -> i32 { if x < y { return x }
 return y }
fn opt(x: u32) -> Option<u32> { if x & 1 == 0 { return None }
 return Some(x) }
fn or(o: Option<u32>, d: u32) -> u32 { match o { Some(v) => return v, None => return d } }
fn each(f: &fn(u32) -> u32, x: u32) -> u32 { return f(f(x)) }
";
/// The value as the two words of g.
fn run(body: &str) -> u32 {
    let src = format!("{PRE}fn f() {{ {body} }}");
    let r: Vec<u32> = options().iter().map(|o| {
        let i = ku::compile(&src, o).unwrap_or_else(|e| panic!("{e}\n{body}"));
        let mut m = ku::run::load(&i);
        ku::run::call(&i, &mut m, "f", &[]).unwrap_or_else(|e| panic!("{e}\n{body}"));
        let a = i.syms["g"] as usize;
        u32::from_be_bytes(m.0[a..a + 4].try_into().unwrap())
    }).collect();
    assert!(r.iter().all(|x| *x == r[0]), "{r:x?}\n{body}");
    r[0]
}
#[test]
fn long_integers() {
    let t = |b: &str, want: u32| assert_eq!(run(b), want, "{b}");
    t("g = 70000", 70000);
    t("let x = 100000\n g = x", 100000);
    t("let x = -100000\n g = u32(x)", (-100000i32) as u32);
    t("var x = 1\n for i in 0..12 { x = x * 10 / 3 }\n g = u32(x * 100000)", { let mut x = 1i32; for _ in 0..12 { x = x * 10 / 3 } (x * 100000) as u32 });
    t("arr[2] = 5\n arr[2] += 0xFFFF\n arr[3] = arr[2]\n var t: u32 = 0\n for v in arr { t += v }\n g = t", 2 * (65535 + 5));
    t("for p in &mut arr { p.* += 0x10001 }\n g = arr[0] + arr[3]", 0x20002);
    t("s.v = 0x12345678\n s.w = -2\n g = s.v + u32(s.w)", 0x12345676);
    t("var x: u32 = 9\n g = bump(&mut x) * 0x10000 + x", 12 * 65536 + 12);
    t("g = or(opt(0x20001), 7) + or(opt(0x20002), 7)", 0x20008);
    t("var n: u32 = 0\n g = each(|x| { n += 1\n return x * 3 + n }, 100000)", (100000 * 3 + 1) * 3 + 2);
    t("let t = [1]u32".replace("let t = [1]u32", "g = replace(&mut g, 6) + g").as_str(), 6);
    // Constants are worked out exactly, then find their type like any other literal.
    t("let x = 7 << 18\n g = u32(x)", 7 << 18);
    t("let x = 300 * 200\n let y: u16 = x\n g = u32(y)", 60000);
    t("let x = -(200 * 300)\n g = u32(x)", (-60000i32) as u32);
    t("g = u32(bytes[(70000 * 2) & 7]) + u32(100000 * 3 / 1000)", 300);
    t("let k: u8 = 1000 - 990\n g = u32(k)", 10);
    t("if u32(65535) + 1 == 65536 && i32(-1) < 0 { g = 1 }", 1);
    t("var a: i32 = -7\n g = u32(a / 2) ^ u32(a % 4)", (-3i32) as u32 ^ (-3i32) as u32);
    t("bytes[u16(g + 2)] = 9\n g = u32(bytes[2]) << 24", 9 << 24);
}
#[test]
fn long_mistakes() {
    let t = |b: &str, why: &str| {
        let e = ku::front(&format!("{PRE}fn f() {{ {b} }}")).err().unwrap_or_else(|| panic!("accepted: {b}")).msg;
        assert!(e.contains(why), "{e}\n{b}")
    };
    t("let c: u16 = 3\n g = g + c", "u32(x)");
    t("let x: u16 = 7 << 18", "1835008 does not fit in u16");
    t("let x: u16 = 5 - 7", "-2 does not fit in u16");
    t("let x = 1 / 0", "division by zero");
    t("let x = 65536 * 65536", "does not fit in 32 bits");
    t("g = 5000000000", "does not fit in 32 bits");
    t("let c: u16 = 70000", "does not fit in u16");
    t("bytes[g] = 1", "32-bit value cannot be used here");
    t("for i in 0..g { }", "32-bit value cannot be used here");
    t("match g { 1 => {}, _ => {} }", "32-bit value cannot be used here");
}
#[test]
fn random_long_integers() {
    let get = |k: &str, d: u64| std::env::var(k).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let (from, count) = (get("KU_SEED", 1), get("KU_LONG", 80));
    for seed in from..from + count {
        let (src, want) = long::program(PRE, seed);
        for o in options() {
            let i = ku::compile(&src, &o).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{}", &src[PRE.len()..]));
            let mut r = ku::run::load(&i);
            ku::run::call(&i, &mut r, "f", &[]).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{}", &src[PRE.len()..]));
            let at = i.syms["g"] as usize;
            assert_eq!(u32::from_be_bytes(r.0[at..at + 4].try_into().unwrap()), want, "seed {seed}, search {}\n{}", o.search, &src[PRE.len()..]);
        }
    }
}
