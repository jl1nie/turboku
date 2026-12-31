//! Programs with nodes, for both compilers: what `new` makes and a `Shared` leads to, in files that
//! do not begin with `unsafe`.
use ku::modules::{self, Places};
use ku::project;
use std::fs;
use std::sync::atomic::{AtomicU32, Ordering};

pub const ROOM: &str = "
var pool: [600]u8
pub var used: usize
pub fn take(n: usize) -> *u8 {
    let p = &pool[used] as *u8
    used += n
    return p
}
pub fn high() -> usize { return used }
";
pub const TREE: &str = "
use room
const ADD: u8 = 1
const MUL: u8 = 2
enum Ex {
    w: u8
    Num(u16)
    Name(Shared<Var>)
    Neg(Shared<Ex>)
    Bin(u8, Shared<Ex>, Shared<Ex>)
    Call(Parts)
    Nil
} new unsafe room.take
struct Parts { f: u8, args: Option<Shared<Item>>, n: u8 }
struct Item { next: Option<Shared<Item>>, a: Shared<Ex> } new unsafe room.take
struct Var { value: u16, uses: u8, node: Option<Shared<Ex>> } new unsafe room.take
enum Turn { Off, On(u16) }
struct Has { t: Turn, r: Option<Shared<Item>>, n: u16 } new unsafe room.take
fn num(v: u16) -> Shared<Ex> { return new Num(2, v) }
fn bin(op: u8, a: Shared<Ex>, b: Shared<Ex>) -> Shared<Ex> { return new Bin(2, op, a, b) }
fn eval(e: Shared<Ex>) -> u16 {
    match e {
        Num(v) => return v
        Name(v) => { v.uses += 1
                     return v.value }
        Neg(a) => return 0 - eval(a)
        Bin(op, a, b) => {
            let x = eval(a)
            let y = eval(b)
            if op == ADD { return x + y }
            return x * y
        }
        Call(ref p) => {
            var n: u16 = 0
            var rest = p.args
            while let Some(i) = rest {
                n += eval(i.a)
                rest = i.next
            }
            return n
        }
        Nil => return 0
    }
}
// The kinds stay, what is in them changes.
fn fold(e: Shared<Ex>) -> Shared<Ex> {
    match e {
        Neg(ref mut a) => a.* = fold(a.*)
        Bin(op, ref mut a, ref mut b) => {
            a.* = fold(a.*)
            b.* = fold(b.*)
            if let Num(x) = a.* && let Num(y) = b.* {
                if op == ADD { return num(x + y) }
                return num(x * y)
            }
        }
        _ => {}
    }
    return e
}
fn use_of(v: Shared<Var>) -> Shared<Ex> {
    if let Some(n) = v.node { return n }
    let n = new Name(2, v)
    v.node = Some(n)
    return n
}
";
/// What the compiler in Rust makes of TREE and `body`, with ROOM beside them.
pub fn checked(body: &str, t: &'static project::Target) -> Result<ku::ir::Program, ku::Error> {
    static N: AtomicU32 = AtomicU32::new(0);
    let dir = std::env::temp_dir().join(format!("ku-nodes-{}-{}", std::process::id(), N.fetch_add(1, Ordering::Relaxed)));
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("room.ku"), ROOM).unwrap();
    let r = modules::load("main.ku", &format!("{TREE}{body}"), &Places { dirs: vec![dir.clone()], target: t.files, ..Default::default() });
    fs::remove_dir_all(&dir).unwrap();
    ku::check(&r?)
}
/// What `f` gives.
pub const RUNS: &[(&str, &str, u16)] = &[
    ("eval", "fn f() -> u16 { return eval(bin(ADD, num(3), bin(MUL, num(4), new Neg(2, num(5))))) }", 65519),
    ("fold", "fn f() -> u16 { let e = fold(new Neg(2, bin(ADD, num(3), num(4))))\n if let Neg(a) = e && let Num(n) = a { return n }\n return 99 }", 7),
    // Shared nodes, and one that leads to itself in the end.
    ("shared", "fn f() -> u16 { let v = new Var(7, 0, None)\n let e = bin(ADD, use_of(v), bin(MUL, use_of(v), num(2)))\n let r = eval(e)\n return r * 10 + u16(v.uses) + u16(use_of(v) == use_of(v)) * 100 }", 312),
    ("list", "fn f() -> u16 { var l: Option<Shared<Item>> = None\n for i in 1..4 { l = Some(new Item(l, num(i))) }\n return eval(new Call(2, Parts(1, l, 3))) }", 6),
    // Each kind takes what it needs: 4, 4, 4, 7, 2 and 5 bytes.
    ("sizes", "fn f() -> u16 { let v = new Var(0, 0, None)\n var at = room.used\n let n = num(1)\n var r = u16(room.used - at)\n at = room.used\n use_of(v).w = 1\n r = r * 10 + u16(room.used - at)\n at = room.used\n bin(ADD, n, n).w = 1\n r = r * 10 + u16(room.used - at)\n at = room.used\n let nil = new Nil(1)\n r = r * 10 + u16(room.used - at)\n return r * 10 + u16(nil.w) }", 44721),
    ("common", "fn f() -> u16 { let e = num(3)\n e.w = 1\n e.w += 4\n return u16(e.w) }", 5),
    ("inside", "fn f() -> u16 { let e = new Call(2, Parts(1, None, 3))\n if let Call(ref mut p) = e { p.n += 4 }\n if let Call(p) = e { return u16(p.n) }\n return 0 }", 7),
    ("two of one", "fn f() -> u16 { let e = bin(ADD, num(1), num(2))\n if let Bin(ref mut o, ref mut a, ref mut b) = e { swap(a, b) }\n if let Bin(_, a, _) = e { return eval(a) }\n return 0\n }\nfn swap(a: &mut Shared<Ex>, b: &mut Shared<Ex>) { let t = a.*\n a.* = b.*\n b.* = t }", 2),
    ("changed by others", "fn f() -> u16 { let e = new Call(2, Parts(1, None, 3))\n if let Call(ref mut p) = e { more(e)\n p.n += 4 }\n if let Call(p) = e { return u16(p.n) }\n return 0\n }\nfn more(e: Shared<Ex>) { if let Call(ref mut p) = e { p.n += 1\n p.args = None } }", 8),
    ("in a field", "fn f() -> u16 { let h = new Has(On(3), None, 5)\n if let On(n) = h.t { h.t = Off\n h.n += n }\n return h.n * 10 + u16(h.r == None) }", 81),
    // One arm for several kinds that have the same in the same place, to read and to write.
    ("either", "fn f() -> u16 { let e = new Add(2, num(3), num(4))\n let g = new Sub(2, num(9), num(5), 6)\n return both(e) * 10 + both(g)\n }\nenum Two { w: u8, Add(Shared<Ex>, Shared<Ex>), Sub(Shared<Ex>, Shared<Ex>, u8), One(Shared<Ex>) } new unsafe room.take\nfn both(e: Shared<Two>) -> u16 {\n match e { Add(ref mut a, b) | Sub(ref mut a, b, _) => { a.* = num(eval(a.*) + 1)\n return eval(a.*) + eval(b) }\n One(a) => return eval(a) } }", 95),
    ("either value", "fn f() -> u16 { return sum(A(3, 4)) * 10 + sum(B(5, 6, 7))\n }\nenum V { A(u16, u8), B(u16, u8, u8), C }\nfn sum(v: V) -> u16 {\n match v { A(n, k) | B(n, k, _) => return n + u16(k)\n C => return 0 } }", 81),
    // Several looks in one condition.
    ("looks", "fn f() -> u16 { return ask(num(1)) * 1000 + ask(new Neg(2, num(30))) * 100 + ask(new Neg(2, num(3))) * 10 + ask(bin(ADD, num(2), num(9)))\n }\nfn ask(e: Shared<Ex>) -> u16 {\n if let Neg(a) = e && let Num(n) = a && n > 9 { return 7 }\n if let Bin(op, a, _) = e && op == ADD && let Num(n) = a { return n }\n if let Neg(a) = e && let Num(n) = a { return n } else { return 4 } }", 4732),
    ("looks and goes on", "fn f() -> u16 { var r: u16 = 0\n for i in 0..6 {\n let o = part(i)\n if let Some(n) = o && n != 3 { r += n } else if let Some(n) = o { r += n * 100 } else { r += 1000 }\n if let Some(n) = o && n == 4 { break }\n }\n return r\n }\nfn part(i: u16) -> Option<u16> { if i == 0 { return None }\n return Some(i) }", 1307),
    ("looks at what has an owner", "own struct F { n: u16 } drop gone\nvar shut: u16\nfn gone(f: F) { let F(n) = f\n shut = shut * 10 + n }\nfn make(n: u16) -> Option<F> { if n == 0 { return None }\n return Some(F(n)) }\nfn try_(n: u16) -> u16 { if let Some(f) = make(n) && f.n > 1 { return f.n }\n return 9 }\nfn f() -> u16 { let a = try_(0) * 100 + try_(1) * 10 + try_(2)\n return a * 10 + shut }", 9932),
    // What stands behind the values is asked of the Shared.
    ("at once", "fn f() -> u16 { return u16(new Num(3, 7).w) * 100 + new Var(5, 0, None).value }", 305),
    // The values are read before the memory is taken: what gives it may change them.
    ("values first", "struct At { a: u16, b: u8 } new unsafe room.take\nfn f() -> u16 { let at = room.used\n let a = new At(u16(room.used), 1)\n return (a.a - u16(at)) * 10 + u16(room.used - at) }", 3),
    ("a value of its own", "fn f() -> u16 { let h = new Has(On(u16(num(3).w)), Some(new Item(None, num(6))), 7)\n if let On(n) = h.t && let Some(i) = h.r { return n * 100 + eval(i.a) * 10 + h.n }\n return 0 }", 267),
    // With the rest of the language: closures, owners, lists, tuples, failures, long numbers.
    ("closures", "fn each(l: Option<Shared<Item>>, g: &fn(Shared<Item>)) { var r = l\n while let Some(i) = r { g(i)\n r = i.next } }\nfn f() -> u16 { var l: Option<Shared<Item>> = None\n for i in 1..4 { l = Some(new Item(l, num(i))) }\n var n: u16 = 0\n let v = new Var(10, 0, None)\n each(l, |i| { n = n * 10 + eval(i.a)\n v.uses += 1\n i.a = use_of(v) })\n each(l, |i| { n += eval(i.a) })\n return n + u16(v.uses) }", 357),
    ("what a closure changes", "fn twice(g: &fn()) { g()\n g() }\nfn f() -> u16 { let e = new Call(2, Parts(1, None, 3))\n if let Call(ref mut p) = e { twice(|| { p.n += 4 }) }\n if let Call(p) = e { return u16(p.n) }\n return 0 }", 11),
    ("beside an owner", "own struct F { n: u16 } drop gone\nvar shut: u16\nfn gone(f: F) { let F(n) = f\n shut = shut * 10 + n }\nfn part(e: Shared<Ex>) -> u16 { let a = F(1)\n if let Neg(x) = e { let b = F(2)\n return eval(x) }\n return a.n }\nfn f() -> u16 { let n = part(new Neg(2, num(30))) + part(num(3))\n return n * 1000 + shut }", 31211),
    ("lists", "fn f() -> u16 { var l: [..4]Shared<Ex>\n l.push(num(3))\n l.push(num(4))\n var n: u16 = 0\n for e in l { n = n * 10 + eval(e) }\n l[0] = l[1]\n let s = l[..]\n return n * 100 + eval(s[0]) + u16(s[0] == s[1]) * 10 }", 3414),
    ("pairs", "fn two(n: u16) -> (Shared<Ex>, u8) { return (num(n), 5) }\nfn f() -> u16 { let (e, k) = two(7)\n return eval(e) * 10 + u16(k) }", 75),
    ("failures", "fn some(n: u16) -> Result<Shared<Ex>, u8> { if n > 5 { return Err(9) }\n return Ok(num(n)) }\nfn both(n: u16) -> Result<u16, u8> { return Ok(eval(some(n)?) + eval(some(n + 1)?)) }\nfn f() -> u16 { var r: u16 = 0\n for i in 4..7 { match both(i) { Ok(n) => r = r * 10 + n, Err(k) => r = r * 10 + u16(k) } }\n return r }", 999),
    ("long", "enum L { at: u32, k: u8, A(u32, u8), B(i32) } new unsafe room.take\nfn f() -> u16 { let a = new A(70000, 1, 80000, 2)\n let b = new B(1, 2, 0 - 5)\n a.at += 5\n var r: u16 = 0\n if let A(ref mut n, k) = a { n.* += a.at\n r = u16(n.* - 150000) * 10 + u16(k) }\n if let B(n) = b && n < 0 { r = r * 10 + u16(b.k) }\n return r }", 522),
    ("or else", "fn first(e: Shared<Ex>) -> u16 { let Bin(_, a, _) = e else { return 9 }\n let Num(n) = a else { return 8 }\n return n }\nfn f() -> u16 { return first(bin(ADD, num(4), num(5))) * 100 + first(num(1)) * 10 + first(bin(ADD, new Nil(1), num(5))) }", 498),
    ("moved to global", "var top: Option<Shared<Ex>>\nfn f() -> u16 { top = Some(num(5))\n let was = replace(&mut top, None)\n if let Some(e) = was && top == None { return eval(e) }\n return 0 }", 5),
    ("while it changes", "fn f() -> u16 { let l = new Item(Some(new Item(None, num(2))), num(1))\n var n: u16 = 0\n var at = Some(l)\n while let Some(i) = at { match i.next { Some(x) => { i.next = None\n n += 10\n at = Some(x) }\n None => at = None }\n n += eval(i.a) }\n return n + u16(l.next == None) * 100 }", 113),
    // `new` is a plain name elsewhere, and so is `Shared` where no type stands.
    ("words", "fn new(n: u16) -> u16 { return n + 1 }\nfn f() -> u16 { let Shared = new(3)\n return Shared }", 4),
    // What the rules do not see: `e` leads to memory that was given back and is another node now.
    ("back", "fn f() -> u16 { let at = room.used\n let e = num(3)\n room.used = at\n let v = new Var(77, 5, None)\n if let Neg(a) = e { return 1 }\n return u16(e.w) }", 77),
];
/// Each has one mistake, and what is said of it.
pub const WRONG: &[(&str, &str, &str)] = &[
    ("number", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { let x = 0x1234 as Shared<Ex> }", "a Shared comes from new and from nowhere else"),
    ("other", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { let x = e as Shared<Var> }", "a Shared comes from new and from nowhere else"),
    ("pointer", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { let x = v as *u8 }", "a Shared comes from new and from nowhere else"),
    ("optional", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { let x: Option<Shared<Ex>> = 5 as Option<Shared<Ex>> }", "a Shared comes from new and from nowhere else"),
    ("sum", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { let x = e + 1 }", "expected an integer, found Shared<Ex>"),
    ("index", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { let x = e[1] }", "[ ] works on arrays, slices, lists and pointers, found Shared<Ex>"),
    ("order", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { if e < e { } }", "have no order"),
    ("other kind", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { if let Num(a, b) = e { } }", "'Num' carries 1 values, not 2"),
    ("other type", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { eval(v) }", "expected Shared<Ex>, found Shared<Var>"),
    ("no look", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { let x = e.value }", "not every Ex has a field 'value'"),
    ("all", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { e.* = Nil }", ".* works on pointers, found Shared<Ex>"),
    ("copy", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { let x = e.* }", ".* works on pointers, found Shared<Ex>"),
    ("change", "fn f(mut e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { e = Num(1, 3) }", "a Ex is made with new in front"),
    ("misses", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { match e { Num(n) => {}, Neg(a) => {} } }", "match on Ex misses Name, Bin, Call, Nil"),
    ("plain", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { let x = new On(3) }", "new makes what is defined with new"),
    ("no value", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { var x: Shared<Ex>\n eval(x) }", "needs a value; if it may be missing"),
    ("may be none", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { eval(v.node) }", "expected Shared<Ex>, found Option<Shared<Ex>>"),
    ("local", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { var n: u16 = 1\n keeps(&n as *u16)\n}\nstruct K { p: *u16 } new unsafe room.take\nfn keeps(p: *u16) {}\nfn g() { var n: u16 = 1\n let k = new K(&n as *u16) }", "a node would keep the address of 'n'"),
    ("local in a value", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { }\nstruct K { p: Option<*u16>, n: u8 } new unsafe room.take\nfn g(k: u8) { var n: u16 = 1\n let a = new K(Some(&n as *u16), k) }", "a node would keep the address of 'n'"),
    ("local later", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { }\nstruct K { p: *u16 } new unsafe room.take\nlet one: u16 = 1\nfn g() { var n: u16 = 1\n let k = new K(&one as *u16)\n k.p = &n as *u16 }", "a node would keep the address of 'n'"),
    ("view", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { }\nstruct K { s: []u8 } new unsafe room.take\nfn g(k: Shared<K>) { var a: [4]u8\n k.s = a[..2] }", "a node would keep the address of 'a'"),
    ("view new", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { }\nstruct K { s: []u8 } new unsafe room.take\nfn g() { var a: [4]u8\n let k = new K(a[..2]) }", "a node would keep the address of 'a'"),
    ("view given", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { }\nstruct K { s: []u8 } new unsafe room.take\nfn g(s: []u8) { let k = new K(s) }", "nobody said that it lives long enough"),
    // What is in a node may still turn, by another Shared to it.
    ("turns deep", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { match e { Call(ref mut p) => if let Some(ref mut i) = p.args { none(e)\n i = i }, _ => {} }\n}\nfn none(e: Shared<Ex>) { if let Call(ref mut p) = e { p.args = None } }", "would lead into an enum"),
    ("lent to one that turns it", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { part(&mut h.t, h)\n}\nfn part(t: &mut Turn, h: Shared<Has>) { if let On(ref mut n) = t.* { h.t = Off\n n.* = 1 } }", "is used by what is lent to it"),
    ("turns", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { if let On(ref mut n) = h.t { h.t = Off\n n.* = 1 } }", "is used later"),
    ("turns in a call", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { if let On(ref mut n) = h.t { off(h)\n n.* = 1 }\n}\nfn off(h: Shared<Has>) { h.t = Off }", "changes 'nodes of Has'"),
    ("gone", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { if let Some(ref mut i) = h.r { h.r = None\n i = i } }", "would lead into an enum"),
    ("a list of nodes themselves", "var l: [..4]Ex", "write Shared<Ex>"),
    ("no value for each", "fn g() { var a: [2]Shared<Ex>\n eval(a[0]) }", "needs a value"),
    ("view and closure", "fn g(h: Shared<Has>) { if let On(ref mut n) = h.t { go(|| { h.t = Off })\n n.* = 1 } }\nfn go(g: &fn()) { g() }", "is used later"),
    ("not a function", "struct S { a: u8 } new unsafe ADD", "there is no fn"),
    ("either place", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { match e { Bin(_, a, _) | Neg(a) => {}, _ => {} } }", "can only name the same values, of the same type and in the same place"),
    ("either type", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { match e { Num(a) | Neg(a) => {}, _ => {} } }", "can only name the same values, of the same type and in the same place"),
    ("either names", "fn f(e: Shared<Ex>, v: Shared<Var>, h: Shared<Has>) { match e { Neg(a) | Nil => {}, _ => {} } }", "can only name the same values, of the same type and in the same place"),
    ("by value", "fn g(e: Ex) {}", "write Shared<Ex>"),
    ("array", "var a: [3]Item", "write Shared<Item>"),
    ("in place", "struct S { i: Item }", "write Shared<Item>"),
    ("raw", "fn g(p: *Ex) {}", "write Shared<Ex>"),
    ("size", "fn g() -> u16 { return sizeof(Ex) }", "write Shared<Ex>"),
    ("no node", "fn g(p: Shared<Parts>) {}", "Shared leads to what new makes, and Parts is not made that way"),
    ("global", "var g: Shared<Ex>", "needs a value"),
    ("shared", "enum S { w: u8, A }", "only an enum that ends in new"),
    ("types", "struct S<T> { a: T } new unsafe room.take", "cannot have type parameters"),
    ("owner", "own struct F { a: u8 } drop c\nfn c(f: F) { let F(_) = f }\nstruct S { a: Option<F> } new unsafe room.take", "a node cannot hold what has an owner"),
    ("taker", "struct S { a: u8 } new unsafe room.high", "has to be a fn(usize) -> *u8"),
];
