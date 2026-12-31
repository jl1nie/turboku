//! Programs in which nodes go before the end, for both compilers: who may still look at them.
pub const HEAD: &str = "use con
use arena
var trees: arena.Arena
var names: arena.Arena
fn tree(n: usize) -> *u8 { return arena.take(&mut trees, n) }
fn long(n: usize) -> *u8 { return arena.keep(&mut trees, n) }
fn name(n: usize) -> *u8 { return arena.take(&mut names, n) }
struct Node { v: u16, next: Option<Shared<Node>> } new unsafe tree
struct Long { v: u16 } new unsafe long
struct Name { v: u16, of: Option<Shared<Node>> } new unsafe name
enum Ex { Num(u16), Neg(Shared<Ex>) } new unsafe tree
var room: [300]u8
var other: [100]u8
var seven: u16 = 7
fn cons(v: u16, n: Option<Shared<Node>>) -> Shared<Node> { return new Node(v, n) }
fn sum(n: Option<Shared<Node>>) -> u16 {
    var s: u16 = 0
    var p = n
    while let Some(x) = p {
        s += x.v
        p = x.next
    }
    return s
}
fn here() -> arena.Mark { return unsafe { arena.mark(&mut trees) } }
fn used() -> u16 { return u16(300 - arena.left(&trees)) }
fn call(f: &fn(u16) -> u16) -> u16 { return f(3) }
";
pub const MAIN: &str = "
fn main() {
    unsafe {
        trees = arena.new(&mut room)
        names = arena.new(&mut other)
    }
    con.putn(f())
}
";
/// What is right, and what it gives.
pub const RIGHT: &[(&str, &str, u16)] = &[
    ("before the mark", "fn f() -> u16 { let l = cons(3, None)
 { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(1, Some(l))
 l.v += sum(Some(a)) }
 return l.v * 10 + used() }", 74),
    ("another arena", "fn f() -> u16 { let m = unsafe { arena.mark(&mut names) }
 let a = cons(4, None)
 let b = new Name(5, Some(a))
 a.v += b.v
 arena.back(m)
 return a.v }", 9),
    ("the other way round", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let b = new Name(5, None)
 let a = cons(4, None)
 arena.back(m)
 return b.v }", 5),
    ("the other side", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let k = new Long(8)
 cons(1, None)
 arena.back(m)
 return k.v }", 8),
    ("it stays", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(4, None)
 arena.stay(m)
 return a.v }", 4),
    ("the best one", "fn f() -> u16 { var best: Option<Shared<Node>> = None
 var most: u16 = 0
 for i in 0..6 { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(i ^ 2, None)
 if a.v > most { most = a.v
 arena.stay(m)
 best = Some(a) } }
 return sum(best) * 100 + used() }", 716),
    ("the best one, first", "fn f() -> u16 { var best: Option<Shared<Node>> = None
 var most: u16 = 0
 for i in 0..6 { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(i ^ 2, None)
 if a.v <= most { continue }
 most = a.v
 best = Some(a)
 arena.stay(m) }
 return sum(best) }", 7),
    ("a new value", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 var a = cons(4, None)
 let n = a.v
 arena.back(m)
 a = cons(5, None)
 return a.v + n }", 9),
    ("the inner one goes", "fn f() -> u16 { let x = unsafe { arena.mark(&mut trees) }
 let a = cons(1, None)
 let y = unsafe { arena.mark(&mut trees) }
 let n = cons(2, Some(a)).v
 arena.back(y)
 return a.v + n }", 3),
    ("the inner one stays", "fn f() -> u16 { let x = unsafe { arena.mark(&mut trees) }
 let y = unsafe { arena.mark(&mut trees) }
 let a = cons(6, None)
 arena.stay(y)
 return a.v }", 6),
    ("one way out", "fn f() -> u16 { return sum(Some(g(seven))) }
fn g(n: u16) -> Shared<Node> { let l = cons(n, None)
 let m = unsafe { arena.mark(&mut trees) }
 let a = cons(1, Some(l))
 if n == 7 { arena.stay(m)
 return a }
 return l }", 8),
    ("both ways", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(6, None)
 let n = a.v
 if seven == 7 { arena.back(m) } else { arena.stay(m) }
 return n }", 6),
    ("out of a loop", "fn f() -> u16 { let l = g()
 return l.v }
fn g() -> Shared<Node> { var i: u16 = 0
 loop { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(i, None)
 if a.v == 5 { arena.stay(m)
 return a }
 i += 1 } }", 5),
    ("a turn that breaks", "fn f() -> u16 { var l: Option<Shared<Node>> = None
 loop { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(9, None)
 arena.stay(m)
 l = Some(a)
 break }
 return sum(l) }", 9),
    ("ways of a match", "fn f() -> u16 { let l = cons(3, None)
 let m = unsafe { arena.mark(&mut trees) }
 let e = new Neg(new Num(seven))
 var r = l
 match e { Neg(x) => match x { Num(n) => l.v = n, Neg(_) => {} }, Num(_) => {} }
 arena.back(m)
 return r.v }", 7),
    ("in the end nothing", "fn f() -> u16 { var l: Option<Shared<Node>> = None
 let m = unsafe { arena.mark(&mut trees) }
 l = Some(cons(1, l))
 l = None
 arena.back(m)
 return sum(l) + 2 }", 2),
    ("what is left of it is a number", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let n = sum(Some(cons(1, Some(cons(2, None)))))
 arena.back(m)
 return n }", 3),
    ("an arena in a variable", "fn f() -> u16 { var bytes: [20]u8
 var a = unsafe { arena.new(&mut bytes) }
 let m = unsafe { arena.mark(&mut a) }
 arena.take(&mut a, 5)
 let l = cons(5, None)
 arena.back(m)
 return l.v * 100 + u16(arena.left(&a)) }", 520),
    ("all ways of a match", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(6, None)
 match new Num(seven) { Num(n) => { a.v += n
 arena.stay(m) }, Neg(_) => arena.stay(m) }
 return a.v }", 13),
    ("a loop in a loop", "fn f() -> u16 { let l = cons(0, None)
 let m = unsafe { arena.mark(&mut trees) }
 for i in 0..3 { let a = cons(i, Some(l))
 for k in 0..2 { let n = unsafe { arena.mark(&mut trees) }
 let b = cons(k, Some(a))
 if k == 1 { break }
 l.v += b.v + a.v } }
 arena.back(m)
 return l.v }", 3),
    ("left by one of two ways", "fn f() -> u16 { let l = cons(1, None)
 let m = unsafe { arena.mark(&mut trees) }
 let a = cons(2, None)
 loop { if seven == 7 { arena.back(m)
 break }
 if seven == 8 { arena.stay(m)
 return a.v } }
 let b = cons(3, None)
 return l.v + b.v }", 4),
    ("other values with owners", "fn f() -> u16 { let l = g()
 return l.v }
own struct File { id: u8 } drop close
fn close(f: File) { let File(n) = f
 seven += u16(n) }
fn g() -> Shared<Node> { let f = File(1)
 return cons(4, None) }", 4),
    ("a closure uses an older one", "fn f() -> u16 { return g(cons(9, None)).v }
fn g(p: Shared<Node>) -> Shared<Node> { p.v = call(|x| x + p.v)
 let m = unsafe { arena.mark(&mut trees) }
 return p }", 12),
    ("another function lets it stay", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(4, None)
 on(seven, m)
 return a.v }
fn on(n: u16, m: arena.Mark) { if n == 7 { arena.stay(m) } else { arena.stay(m) } }", 4),
    ("older than the mark, given with it", "fn f() -> u16 { let a = cons(4, None)
 let m = here()
 return last(m, a) }
fn last(m: arena.Mark, n: Shared<Node>) -> u16 { arena.back(m)
 return n.v }", 4),
    ("a function in a table lets it stay", "var all: [1]fn(arena.Mark) = [arena.stay]
fn f() -> u16 { let m = here()
 let a = cons(4, None)
 all[0](m)
 return a.v }", 4),
    ("a function in a table for another arena", "fn that(m: arena.Mark) { arena.back(m) }
fn far() -> arena.Mark { return unsafe { arena.mark(&mut names) } }
var all: [1]fn() -> arena.Mark = [far]
fn f() -> u16 { let m = all[0]()
 let a = cons(4, None)
 that(m)
 return a.v }", 4),
    ("a view of an older one", "fn line(x: Shared<Node>) -> &u16 { return &x.v }
fn f() -> u16 { let a = cons(4, None)
 let r = line(a)
 let m = here()
 let b = cons(5, None)
 arena.back(m)
 return r.* }", 4),
    ("nobody gets there", "fn f() -> u16 { loop { return 4 }
 let m = unsafe { arena.mark(&mut trees) }
 let a = cons(1, None)
 arena.back(m)
 return a.v }", 4),
    ("taken out again", "fn f() -> u16 { var o = Some(cons(2, None))
 var n: u16 = 0
 for i in 0..3 { let m = unsafe { arena.mark(&mut trees) }
 n += sum(o)
 o = Some(cons(i, None))
 n += sum(replace(&mut o, None)) }
 return n }", 5),
    // One of the things that nobody finds: only eight variables of a function are looked at.
    // What was just made leads only to what it got.
    ("a new node with nothing from there", "fn g() -> Shared<Name> { let m = unsafe { arena.mark(&mut trees) }
let a = cons(4, None)
return new Name(a.v, None) }
fn f() -> u16 { return g().v }", 4),
    ("a new node with an older one", "fn g(a: Shared<Node>) -> Shared<Name> { let m = unsafe { arena.mark(&mut trees) }
let t = cons(3, None)
return new Name(t.v, Some(a)) }
fn f() -> u16 { let b = g(cons(5, None))
return b.v + sum(b.of) }", 8),
    ("made again by who it is lent to", "fn again(m: &mut arena.Mark) { unsafe { m.* = arena.mark(&mut trees) } }
fn f() -> u16 { var m = unsafe { arena.mark(&mut trees) }
again(&mut m)
let a = cons(4, None)
return a.v }", 4),
    ("another one by replace", "fn f() -> u16 { var m = unsafe { arena.mark(&mut trees) }
let v = cons(4, None).v
unsafe { arena.back(replace(&mut m, arena.mark(&mut trees))) }
let b = cons(3, None)
return v + b.v }", 7),
];
/// What is wrong: which Shared is used, and the mark that gives its memory back. Without a name it is
/// a value on its way.
pub const WRONG: &[(&str, &str, &str, &str)] = &[
    ("given with it to one function", "", "m", "fn f() -> u16 { let m = here()
 let a = cons(4, None)
 return last(m, a) }
fn last(m: arena.Mark, n: Shared<Node>) -> u16 { arena.back(m)
 return n.v }"),
    ("given with it, the node first", "", "m", "fn f() -> u16 { let m = here()
 let a = cons(4, None)
 return last(a, m) }
fn last(n: Shared<Node>, m: arena.Mark) -> u16 { arena.back(m)
 return n.v }"),
    ("given with it, and seen before that", "", "m", "fn f() -> u16 { let m = here()
 let a = cons(4, None)
 return last(m, a) }
fn last(m: arena.Mark, n: Shared<Node>) -> u16 { let v = n.v
 arena.back(m)
 return v }"),
    ("a function in a table gives it back", "a", "m", "var all: [1]fn(arena.Mark) = [arena.back]
fn f() -> u16 { let m = here()
 let a = cons(4, None)
 all[0](m)
 return a.v }"),
    ("a function in a table makes the mark", "a", "m", "var all: [1]fn() -> arena.Mark = [here]
fn f() -> u16 { let m = all[0]()
 let a = cons(4, None)
 arena.back(m)
 return a.v }"),
    ("a closure gives it back", "a", "m", "fn with(g: &fn(arena.Mark), m: arena.Mark) { g(m) }
fn f() -> u16 { let m = here()
 let a = cons(4, None)
 with(|k| { arena.back(k) }, m)
 return a.v }"),
    ("a view from a function", "r", "m", "fn line(x: Shared<Node>) -> &u16 { return &x.v }
fn f() -> u16 { let m = here()
 let a = cons(4, None)
 let r = line(a)
 arena.back(m)
 return r.* }"),
    ("a view of what the function made", "r", "m", "fn line(x: Shared<Node>) -> &u16 { return &x.v }
fn made() -> &u16 { return line(cons(4, None)) }
fn f() -> u16 { let m = here()
 let r = made()
 arena.back(m)
 return r.* }"),
    ("a view in a struct from a function", "r", "m", "struct See { n: &u16 }
fn see(x: Shared<Node>) -> See { return See(&x.v) }
fn f() -> u16 { let m = here()
 let a = cons(4, None)
 let r = see(a)
 arena.back(m)
 return r.n.* }"),
    ("the mark came back from a function", "a", "k", "fn same(m: arena.Mark) -> arena.Mark { return m }
fn f() -> u16 { let m = here()
 let a = cons(4, None)
 let k = same(m)
 arena.back(k)
 return a.v }"),
    ("a mark in an Option", "a", "k", "fn f() -> u16 { let m = here()
 let a = cons(4, None)
 let o = Some(m)
 if let Some(k) = o { arena.back(k) }
 return a.v }"),
    ("another function does nothing with it", "a", "m", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(4, None)
 on(m)
 return a.v }
fn on(m: arena.Mark) { con.putn(1) }"),
    ("another function may drop it", "a", "m", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(4, None)
 on(seven, m)
 return a.v }
fn on(n: u16, m: arena.Mark) { if n == 7 { arena.stay(m) } else { let k = m } }"),
    ("behind it", "a", "m", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(4, None)
 arena.back(m)
 return a.v }"),
    ("out of the function", "", "m", "fn f() -> u16 { return g().v }
fn g() -> Shared<Node> { let m = unsafe { arena.mark(&mut trees) }
 return cons(4, None) }"),
    ("out of the function, by name", "", "m", "fn f() -> u16 { return g().v }
fn g() -> Shared<Node> { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(4, None)
 return a }"),
    ("out of the block", "l", "m", "fn f() -> u16 { var l: Option<Shared<Node>> = None
 if seven == 7 { let m = unsafe { arena.mark(&mut trees) }
 l = Some(cons(4, None)) }
 return sum(l) }"),
    ("into the next turn", "l", "m", "fn f() -> u16 { var l: Option<Shared<Node>> = None
 for i in 0..4 { let m = unsafe { arena.mark(&mut trees) }
 l = Some(cons(i, l)) }
 return used() }"),
    ("out of a loop", "l", "m", "fn f() -> u16 { var l = cons(1, None)
 loop { let m = unsafe { arena.mark(&mut trees) }
 l = cons(2, None)
 if seven == 7 { break } }
 return l.v }"),
    ("a copy", "b", "m", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(4, None)
 let b = a
 arena.back(m)
 return b.v }"),
    ("out of a node", "b", "m", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(4, Some(cons(5, None)))
 let b = a.next
 arena.back(m)
 return sum(b) }"),
    ("by a pattern", "x", "m", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let e = new Neg(new Num(3))
 if let Neg(x) = e { arena.back(m)
 if let Num(n) = x { return n } }
 return 0 }"),
    ("the name of a value in it", "n", "m", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let e = new Num(3)
 if let Num(ref mut n) = e { arena.back(m)
 n.* += 1
 return n.* }
 return 0 }"),
    ("out of an Option", "x", "m", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(4, Some(cons(5, None)))
 let Some(x) = a.next else { return 0 }
 arena.back(m)
 return x.v }"),
    ("on one of two ways", "a", "m", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(4, None)
 if seven == 7 { arena.back(m) } else { arena.stay(m) }
 return a.v }"),
    ("where they meet", "a", "m", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(4, None)
 if seven == 7 { arena.stay(m) }
 return a.v }"),
    ("where they meet, the other way", "a", "m", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(4, None)
 if seven == 7 { cons(1, None) } else { arena.stay(m) }
 return a.v }"),
    ("where ways of a match meet", "a", "m", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(4, None)
 match seven { 1 => arena.stay(m), 2 => {}, _ => {} }
 return a.v }"),
    ("the outer one goes", "a", "x", "fn f() -> u16 { let x = unsafe { arena.mark(&mut trees) }
 let y = unsafe { arena.mark(&mut trees) }
 let a = cons(6, None)
 arena.stay(y)
 arena.back(x)
 return a.v }"),
    ("the right one of two arenas", "a", "m", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let n = unsafe { arena.mark(&mut names) }
 let a = cons(4, None)
 let b = new Name(1, Some(a))
 arena.back(n)
 arena.back(m)
 return a.v }"),
    ("the second arena", "b", "n", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let n = unsafe { arena.mark(&mut names) }
 let a = cons(4, None)
 let b = new Name(1, Some(a))
 arena.back(n)
 return b.v }"),
    ("what is kept", "k", "m", "fn f() -> u16 { let m = unsafe { arena.kept(&mut trees) }
 let k = new Long(4)
 arena.forget(m)
 return k.v }"),
    ("a mark from another function", "a", "m", "fn f() -> u16 { let m = here()
 let a = cons(4, None)
 arena.back(m)
 return a.v }"),
    ("a mark that is made again", "a", "m", "fn f() -> u16 { var m = unsafe { arena.mark(&mut trees) }
 let a = cons(4, None)
 unsafe { m = arena.mark(&mut trees) }
 return a.v }"),
    ("a try that is not good", "l", "m", "fn f() -> u16 { var l = cons(1, None)
 for i in 0..5 { let m = unsafe { arena.mark(&mut trees) }
 l = cons(i, None)
 if l.v == 3 { arena.stay(m)
 break } }
 return l.v }"),
    ("another function gives it back", "a", "m", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(4, None)
 away(1, m)
 return a.v }
fn away(n: u16, m: arena.Mark) { if n > 1 { away(n - 1, m) } else { arena.back(m) } }"),
    ("before a call begins", "", "m", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 return add(cons(4, None), gone(m)) }
fn gone(m: arena.Mark) -> u16 { arena.back(m)
 return 1 }
fn add(n: Shared<Node>, k: u16) -> u16 { return n.v + k }"),
    ("in a closure", "a", "m", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 let a = cons(4, None)
 arena.back(m)
 return call(|x| x + a.v) }"),
    ("one of two marks", "a", "m", "fn f() -> u16 { let m = if seven == 8 { unsafe { arena.mark(&mut names) } } else { unsafe { arena.mark(&mut trees) } }
 let a = cons(4, None)
 arena.back(m)
 return a.v }"),
    ("behind a loop that only one way leaves", "a", "n", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
 loop { if seven == 6 { continue } else { break }
 if seven == 5 { break } }
 let a = cons(4, None)
 if seven == 8 { let n = m }
 return a.v }"),
    ("what was made in a condition", "l", "m", "fn f() -> u16 { var l = cons(1, None)
 var i: u16 = 0
 while i < 3 { let m = unsafe { arena.mark(&mut trees) }
 i += 1
 if i == 1 { continue }
 l = cons(i, None) }
 return l.v }"),
    ("in a variable from before the loop", "l", "m", "fn f() -> u16 { var l = cons(1, None)
 var m = unsafe { arena.mark(&mut trees) }
 for i in 0..3 { l = cons(u16(i), Some(l))
 m = unsafe { arena.mark(&mut trees) } }
 return 0 }"),
    ("in a new node in another arena", "b", "m", "fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
let b = new Name(5, Some(cons(4, None)))
arena.back(m)
return b.v }"),
    ("in a new node out of the function", "", "m", "fn g() -> Shared<Name> { let m = unsafe { arena.mark(&mut trees) }
return new Name(5, Some(cons(4, None))) }
fn f() -> u16 { return g().v }"),
    ("in a new node at the other side", "b", "m", "struct Both { a: Shared<Node>, k: u8 } new unsafe long
fn f() -> u16 { let m = unsafe { arena.mark(&mut trees) }
let b = new Both(cons(4, None), 5)
arena.back(m)
return b.a.v }"),
    ("lent to who makes another one", "a", "m", "fn again(m: &mut arena.Mark) { unsafe { m.* = arena.mark(&mut trees) } }
fn f() -> u16 { var m = unsafe { arena.mark(&mut trees) }
let a = cons(4, None)
again(&mut m)
return a.v }"),
    ("taken out by replace", "a", "m", "fn f() -> u16 { var m = unsafe { arena.mark(&mut trees) }
let a = cons(4, None)
unsafe { arena.back(replace(&mut m, arena.mark(&mut names))) }
return a.v }"),
    ("given to a function in a variable", "a", "m", "fn f() -> u16 { let k: fn(arena.Mark) = arena.back
let m = unsafe { arena.mark(&mut trees) }
let a = cons(4, None)
k(m)
return a.v }"),
];
/// What holds marks in a function, and how many; eight are all that it may hold.
pub const HOLDS: &[(&str, &str, usize)] = &[
    ("nothing", "", 0),
    ("names", " let a = here()\n var b = here()\n", 2),
    ("given at once", " arena.back(here())\n", 0),
    ("a loop", " for i in 0..3 { let m = here() }\n", 1),
    ("a value again", " var m = here()\n m = here()\n", 1),
    ("a way", " let m = if seven > 3 { here() } else { here() }\n", 2),
    ("out of an Option", " if let Some(m) = Some(here()) { arena.back(m) }\n", 1),
    ("replace", " var m = here()\n let o = replace(&mut m, here())\n", 4),
    ("nobody has it", " let _ = here()\n here()\n", 1),
    ("a closure", " call(|x| { let m = here()\n return x })\n", 0),
];
/// Such a function with `more` marks before that.
pub fn holding(body: &str, more: usize) -> String {
    let before: String = (0..more).map(|i| format!(" let q{i} = here()\n")).collect();
    format!("fn f() -> u16 {{\n{before}{body} return 1 }}")
}
