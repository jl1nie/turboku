//! Views: small programs, and what is wrong with them.
const COMMON: &str = r#"fn use_(s: []u8) { print("{s}") }
fn put(to: []mut u8, c: u8) { to[0] = c }
fn tail(s: []u8) -> []u8 { return s[1..] }
fn part(a: []u8, b: []mut u8) -> []u8 from b { return b[..2] }
fn fill(b: &mut [8]u8) { b[0] = 1 }
fn swap(a: &mut u8, b: &mut u8) { let t = a.*
 a.* = b.*
 b.* = t }
struct Box { s: []u8, n: u8 }
fn boxed(s: []u8) -> Box { return Box(s, 1) }
var g: [8]u8
var kept: []u8 = ""
fn some(b: &mut [8]u8) -> Option<[]u8> { return Some(b[..2]) }
fn view() -> []u8 { return g[..3] }
fn touch() { g[0] = 9 }
fn calm() { print(".") }
fn each_(s: []u8, f: &fn(u8)) { for c in s { f(c) } }
"#;

/// Name, body of main or (with a ! in front) the whole program, and a part of what is said; nothing
/// when all is right.
pub const ALL: &[(&str, &str, &str)] = &[
    ("two formats", r#"var a: [8]u8
 var b: [8]u8
let x = format(&mut a, "one")
 let y = format(&mut a, "two")
 use_(x)
 use_(y)"#, "is used later"),
    ("in a loop, behind a pattern", r#"var a: [8]u8
while let Some(s) = some(&mut a) && s.len != 0 { use_(s) }"#, ""),
    ("last use", r#"var a: [8]u8
 var b: [8]u8
let x = format(&mut a, "one")
 use_(x)
 let y = format(&mut a, "two")
 use_(y)"#, ""),
    ("write under view", r#"var a: [8]u8
 var b: [8]u8
let x = a[..3]
 a[0] = 1
 use_(x)"#, "is used later"),
    ("read under view", r#"var a: [8]u8
 var b: [8]u8
let x = a[..3]
 print("{a[0]}")
 use_(x)"#, ""),
    ("other array", r#"var a: [8]u8
 var b: [8]u8
let x = a[..3]
 b[0] = 1
 use_(x)"#, ""),
    ("read under change", r#"var a: [8]u8
 var b: [8]u8
let x: []mut u8 = &mut a
 print("{a[0]}")
 x[0] = 1"#, "is used later"),
    ("through a call", r#"var a: [8]u8
 var b: [8]u8
let x = tail(&a)
 a[0] = 1
 use_(x)"#, "is used later"),
    ("from b, a changes", r#"var a: [8]u8
 var b: [8]u8
let x = part(&a, &mut b)
 a[0] = 1
 use_(x)"#, ""),
    ("from b, b changes", r#"var a: [8]u8
 var b: [8]u8
let x = part(&a, &mut b)
 b[0] = 1
 use_(x)"#, "is used later"),
    ("swap same", r#"var a: [8]u8
 var b: [8]u8
swap(&mut b[0], &mut b[1])
 var n: u8 = 1
 swap(&mut n, &mut n)"#, "is used later"),
    ("format itself", r#"var a: [8]u8
 var b: [8]u8
format(&mut a, "{a[..3]}")"#, "is used later"),
    ("in a struct", r#"var a: [8]u8
 var b: [8]u8
let x = boxed(&a)
 a[1] = 2
 use_(x.s)"#, "is used later"),
    ("loop, view of last turn", r#"var a: [8]u8
 var b: [8]u8
var x: []u8 = ""
 for i in 0..3 {
 use_(x)
 x = a[..2]
 a[0] = 1
 }"#, "is used later"),
    ("loop, new each turn", r#"var a: [8]u8
 var b: [8]u8
for i in 0..3 {
 let x = a[..2]
 use_(x)
 a[0] = 1
 }"#, ""),
    ("one branch", r#"var a: [8]u8
 var b: [8]u8
var x: []u8 = "k"
 if a[0] == 0 { x = a[..2] }
 a[0] = 1
 use_(x)"#, "is used later"),
    ("other branch", r#"var a: [8]u8
 var b: [8]u8
var x: []u8 = a[..2]
 if a[0] == 0 { a[0] = 1 } else { use_(x) }"#, ""),
    ("for changes what it goes over", r#"var a: [8]u8
 var b: [8]u8
for c in a { a[1] = c }"#, "is used later"),
    ("for by address", r#"var a: [8]u8
 var b: [8]u8
for p in &mut a { p.* = 1 }"#, ""),
    ("reborrow", r#"var a: [8]u8
 var b: [8]u8
let x: []mut u8 = &mut a
 put(x, 1)
 put(x, 2)
 x[1] = 3"#, ""),
    ("reborrow used under", r#"var a: [8]u8
 var b: [8]u8
let x: []mut u8 = &mut a
 let y = x[..2]
 x[0] = 1
 use_(y)"#, "is used later"),
    ("inner block ends", r#"var a: [8]u8
 var b: [8]u8
var x: []u8 = ""
 { var c: [4]u8
 x = c[..2] }
 use_(x)"#, "is gone where"),
    ("two parts of one mut", r#"!fn f(m: []mut u8) { let a = m[..2]
 let b = m[2..]
 use_(a)
 use_(b) }
fn main() { var a: [8]u8
 f(&mut a) }"#, ""),
    ("two mut parts of one mut", r#"!fn f(m: []mut u8) { let a: []mut u8 = &mut m[..2]
 let b: []mut u8 = &mut m[2..]
 a[0] = 1
 b[0] = 1 }
fn main() { var a: [8]u8
 f(&mut a) }"#, "is used later"),
    ("format to a param itself", r#"!fn f(m: []mut u8) { format(m, "{m[..2]}") }
fn main() { var a: [8]u8
 f(&mut a) }"#, "is used later"),
    ("fields apart", r#"!struct P { a: [4]u8, b: [4]u8 }
fn main() { var p = zero()
 let x = p.a[..2]
 p.b[0] = 1
 use_(x) }
var pp: P
fn zero() -> P { return pp }"#, ""),
    ("field the same", r#"!struct P { a: [4]u8, b: [4]u8 }
fn main() { var p = zero()
 let x = p.a[..2]
 p.a[0] = 1
 use_(x) }
var pp: P
fn zero() -> P { return pp }"#, "is used later"),
    ("field, all changes", r#"!struct P { a: [4]u8, b: [4]u8 }
fn main() { var p = zero()
 let x = p.a[..2]
 p = zero()
 use_(x) }
var pp: P
fn zero() -> P { return pp }"#, "is used later"),
    ("lent, then worked out", r#"!fn next_(b: &mut [8]u8) -> u8 { b[0] += 1
 return b[0] }
fn set(b: &mut [8]u8, x: u8) { b[1] = x }
fn main() { var a: [8]u8
 set(&mut a, next_(&mut a)) }"#, "is used later"),
    ("worked out, then lent", r#"!fn next_(b: &mut [8]u8) -> u8 { b[0] += 1
 return b[0] }
fn set(b: &mut [8]u8, x: u8) { b[1] = x }
fn main() { var a: [8]u8
 let n = next_(&mut a)
 set(&mut a, n) }"#, ""),
    ("let of an address", r#"var a: [8]u8
 var b: [8]u8
let p = &a[0]
 a[0] = 1
 print("{p.*}")"#, "is used later"),
    ("empty to write", r#"put("", 1)"#, ""),
    ("read-only param", r#"!fn f(s: []u8) { s[0] = 1 }
fn main() { var a: [3]u8
 f(&a) }"#, "only a view to read"),
    ("let array to write", r#"!let t: [3]u8 = [1, 2, 3]
fn main() { put(&mut t, 1) }"#, "does not change"),
    ("text to write", r#"put("abc", 1)"#, "write &mut in front"),
    ("return of a buffer", r#"!fn temp(w: []u8, to: []mut u8) -> []u8 from to { return format(to, "{w}") }
fn name() -> []u8 {
 var buf: [20]u8
 return temp("x", &mut buf) }
fn main() { use_(name()) }"#, "this leads"),
    ("wrong from", r#"!fn temp(w: []u8, to: []mut u8) -> []u8 from to { return w }
fn main() { var b: [4]u8
 use_(temp("x", &mut b)) }"#, "this leads"),
    ("from without a view", r#"!fn size(w: []u8, to: []u8) -> u16 from to { return w.len + to.len }
fn main() { let n = size("x", "y")
 assert(n == 2) }"#, "stands behind a result"),
    ("from what is no view", r#"!fn temp(w: []u8, n: u8) -> []u8 from n { return w }
fn main() { use_(temp("x", 1)) }"#, "neither lent nor a slice"),
    ("letters of a text", r#"!fn at(i: u8) -> u8 { return "abcd"[i] }
fn main() { assert(at(2) == 'c' && "xyz"[0] == 'x') }"#, ""),
    ("letter behind a text", r#"let c = "abc"[3]
 assert(c == 0)"#, "outside the"),
    ("change of a letter", r#""abc"[1] = 5"#, "only a view to read"),
    ("letter lent to change", r#"!fn set(x: &mut u8) { x.* = 3 }
fn main() { set(&mut "abc"[1]) }"#, "only a view to read"),
    ("letter behind a pointer", r#"let p = &"abc"[0] as *u8
 assert(p[1] == 'b')"#, "only used in unsafe"),
    ("from missing", r#"!fn temp(w: []u8, to: []u8) -> []u8 { return w }
fn main() { var b: [4]u8
 use_(temp("x", &b)) }"#, "has to say into which"),
    ("kept in a global", r#"!fn f(s: []u8) { kept = s }
fn main() { f("a") }"#, "would keep a view"),
    ("local in a global by a call", r#"var a: [8]u8
 var b: [8]u8
kept = tail(&a)"#, "would keep a view"),
    ("kept in a parameter", r#"!fn f(b: &mut Box, s: []u8) { b.s = s }
fn main() { var x = Box("a", 1)
 f(&mut x, "b") }"#, "would keep a view"),
    ("global direct", r#"let x = g[..3]
 g[0] = 1
 use_(x)"#, "is used later"),
    ("global by a call", r#"let x = view()
 touch()
 use_(x)"#, "is used later"),
    ("global, harmless call", r#"let x = view()
 calm()
 use_(x)"#, ""),
    ("raw write", r#"let p = 0x1234 as *u8
 p[0] = 1"#, "only used in unsafe"),
    ("closure reads", r#"var a: [8]u8
 var b: [8]u8
let x = a[..3]
 var n: u16 = 0
 each_(x, |c| { n += u16(c) })
 print("{n}")"#, ""),
    ("closure changes it", r#"var a: [8]u8
 var b: [8]u8
let x = a[..3]
 each_(x, |c| { a[0] = c })"#, "is used later"),
    ("chain", r#"var a: [8]u8
 var b: [8]u8
let x = a[..3]
 let n = x.map(|c| c + 1).sum()
 a[0] = u8(n)"#, ""),
    ("chain changes", r#"var a: [8]u8
 var b: [8]u8
for c in a.map(|c| c + 1) { a[0] = c }"#, "is used later"),
    ("rev changes what it goes over", r#"var a: [8]u8
 var b: [8]u8
for c in a.rev() { a[1] = c }"#, "is used later"),
    ("step_by changes what it goes over", r#"var a: [8]u8
 var b: [8]u8
for c in a.step_by(2) { a[1] = c }"#, "is used later"),
    ("enumerate changes what it goes over", r#"var a: [8]u8
 var b: [8]u8
for (i, c) in a.enumerate() { a[1] = c }"#, "is used later"),
    ("zip, the first changes what it goes over", r#"var a: [8]u8
 var b: [8]u8
for (c, d) in a.zip(b) { a[1] = c }"#, "is used later"),
    ("zip, the second changes what it goes over", r#"var a: [8]u8
 var b: [8]u8
for (d, c) in b.zip(a) { a[1] = c }"#, "is used later"),
    ("zip behind a map changes what it goes over", r#"var a: [8]u8
 var b: [8]u8
for (d, c) in b.map(|x| x + 1).zip(a) { a[1] = c }"#, "is used later"),
    ("rev and enumerate changes what it goes over", r#"var a: [8]u8
 var b: [8]u8
for (i, c) in a.rev().enumerate() { a[1] = c }"#, "is used later"),
    ("enumerate and another one changes", r#"var a: [8]u8
 var b: [8]u8
for (i, c) in a.enumerate() { b[i] = c }"#, ""),
    ("taken from an option", r#"var a: [8]u8
 var b: [8]u8
let o: Option<[]u8> = Some(a[..2])
 if let Some(x) = o {
 a[0] = 1
 use_(x) }"#, "is used later"),
    ("match binding, done", r#"var a: [8]u8
 var b: [8]u8
let o: Option<[]u8> = Some(a[..2])
 if let Some(x) = o { use_(x) }
 a[0] = 1"#, ""),
    ("read under a pointer that writes", r#"var a: [8]u8
 let x = a[0]
 for p in &mut a { p.* = x }
 let q = &mut a[1]
 q.* = x
 a[1] = 3
 print("{q.*}")"#, "is used later"),
    ("read under a pointer that writes, done", r#"var a: [8]u8
 let x = a[0]
 for p in &mut a { p.* = x }
 let q = &mut a[1]
 q.* = x
 print("{q.*}{a[1]}")"#, ""),
    ("the global gets another one", r#"!fn other() -> u16 { kept = "xyz"
 return 0 }
fn both(s: []u8, n: u16) -> usize { return s.len * 10 + usize(n) }
fn main() { print("{both(kept, other())}") }"#, ""),
    ("a place that waits for its value", r#"!fn set() -> u8 { g[2] = 1
 return 0 }
fn main() { g[g[1] & 7] = set() }"#, ""),
    ("a call changes what a loop goes over", r#"for c in g { touch()
 print("{c}") }"#, "is used later"),
    ("a lent slice moves on", r#"!fn skip(b: &mut Box) -> []u8 { while b.s.len != 0 && b.s[0] == ' ' { b.s = b.s[1..] }
 let t = b.s[..1]
 b.s = b.s[1..]
 return t }
fn main() { var b = boxed("  ab")
 use_(skip(&mut b)) }"#, ""),
    // What a closure does is done by the call that gets it.
    ("closure for a call changes what is named", r#"!enum Turn { Off, On(u16) }
struct Has { t: Turn, n: u16 }
var h: Has
var k: u16
fn go(g: &fn()) { g() }
fn on(g: &fn()) { go(&g) }
fn off() { h.t = Off }
fn main() { if let On(ref mut n) = h.t { go(|| { h.t = Off })
  n.* = 1 } }"#, "is used later"),
    ("closure handed on changes it", r#"!enum Turn { Off, On(u16) }
struct Has { t: Turn, n: u16 }
var h: Has
var k: u16
fn go(g: &fn()) { g() }
fn on(g: &fn()) { go(&g) }
fn off() { h.t = Off }
fn main() { if let On(ref mut n) = h.t { on(|| { h.t = Off })
  n.* = 1 } }"#, "is used later"),
    ("closure calls what changes it", r#"!enum Turn { Off, On(u16) }
struct Has { t: Turn, n: u16 }
var h: Has
var k: u16
fn go(g: &fn()) { g() }
fn on(g: &fn()) { go(&g) }
fn off() { h.t = Off }
fn main() { if let On(ref mut n) = h.t { go(|| { off() })
  n.* = 1 } }"#, "is used later"),
    ("function for a call changes it", r#"!enum Turn { Off, On(u16) }
struct Has { t: Turn, n: u16 }
var h: Has
var k: u16
fn go(g: &fn()) { g() }
fn on(g: &fn()) { go(&g) }
fn off() { h.t = Off }
fn main() { if let On(ref mut n) = h.t { go(&off)
  n.* = 1 } }"#, "is used later"),
    ("closure in what is called", r#"!enum Turn { Off, On(u16) }
struct Has { t: Turn, n: u16 }
var h: Has
var k: u16
fn go(g: &fn()) { g() }
fn on(g: &fn()) { go(&g) }
fn off() { h.t = Off }
fn both() { go(|| { h.t = Off }) }
fn main() { if let On(ref mut n) = h.t { both()
  n.* = 1 } }"#, "is used later"),
    ("closure changes something else", r#"!enum Turn { Off, On(u16) }
struct Has { t: Turn, n: u16 }
var h: Has
var k: u16
fn go(g: &fn()) { g() }
fn on(g: &fn()) { go(&g) }
fn off() { h.t = Off }
fn main() { if let On(ref mut n) = h.t { go(|| { k = 2 })
  n.* = 1 } }"#, ""),
    ("another closure changes it", r#"!enum Turn { Off, On(u16) }
struct Has { t: Turn, n: u16 }
var h: Has
var k: u16
fn go(g: &fn()) { g() }
fn on(g: &fn()) { go(&g) }
fn off() { h.t = Off }
fn both() { go(|| { h.t = Off }) }
fn main() { if let On(ref mut n) = h.t { go(|| { k = 2 })
  n.* = 1 }
 both() }"#, ""),
    ("closure beside what it changes", r#"!enum Turn { Off, On(u16) }
struct Has { t: Turn, n: u16 }
var h: Has
var k: u16
fn go(g: &fn()) { g() }
fn on(g: &fn()) { go(&g) }
fn off() { h.t = Off }
fn piece(t: &mut Turn, g: &fn()) { if let On(ref mut n) = t.* { g()
  n.* = 1 } }
fn main() { piece(&mut h.t, || { h.t = Off }) }"#, "is used by what is lent to it"),
    ("slice while a closure writes", r#"!var a: [8]u8
fn go(g: &fn()) { g() }
fn main() { let s = a[..2]
 go(|| { a[0] = 1 })
 use_(s) }"#, "is used later"),
    ("one that never comes back changes it", r#"!enum Turn { Off, On(u16) }
struct Has { t: Turn, n: u16 }
var h: Has
var back: Option<fn()>
fn off() { h.t = Off }
fn stop_() -> ! {
  if let Some(b) = back { b() }
  panic("x")
}
fn look(n: u16) { if n == 9 { stop_() } }
fn main() { back = Some(off)
 h.t = On(1)
 if let On(ref mut n) = h.t { look(1)
  n.* = 2 } }"#, ""),
    ("one that comes back changes it", r#"!enum Turn { Off, On(u16) }
struct Has { t: Turn, n: u16 }
var h: Has
var back: Option<fn()>
fn off() { h.t = Off }
fn stop_() { if let Some(b) = back { b() } }
fn look(n: u16) { if n == 9 { stop_() } }
fn main() { back = Some(off)
 h.t = On(1)
 if let On(ref mut n) = h.t { look(1)
  n.* = 2 } }"#, "is used later"),
    ("a closure that never comes back", r#"!enum Turn { Off, On(u16) }
struct Has { t: Turn, n: u16 }
var h: Has
fn off() -> ! {
  h.t = Off
  panic("x")
}
fn go(g: &fn()) { g() }
fn main() { h.t = On(1)
 if let On(ref mut n) = h.t { go(|| { off() })
  n.* = 2 } }"#, ""),
];
pub fn program(body: &str) -> String {
    match body.strip_prefix('!') {
        Some(b) => format!("{b}\n{COMMON}"),
        None => format!("{COMMON}fn main() {{\n {body}\n}}\n"),
    }
}
