//! Programs with own types, and what is wrong with some.
pub const PRE: &str = "
own struct File { id: u8, pos: u16 } drop close
own struct Pair { a: File, b: File, n: u16 } drop apart
own struct Tiny { t: u8 } drop done
var log: u16
var slot: Option<File>
var table: [3]Option<File>
fn note(n: u16) { log = log * 10 + n }
fn open(n: u8) -> File { note(u16(n))
 return File(n, 0) }
fn try(n: u8) -> Result<File, u8> { if n == 0 { return Err(9) }
 return Ok(open(n)) }
fn read(f: &mut File) -> u16 { f.pos += 1
 return f.pos + u16(f.id) }
fn peek(o: &Option<File>) -> u16 { match o.* { Some(_) => return 1, None => return 0 } }
fn close(f: File) { let File(id, _) = f
 note(u16(id) + 4) }
fn apart(p: Pair) { let Pair(a, b, n) = p
 note(n) }
fn both(a: File, b: File) { close(b)
 close(a) }
fn count(f: File, n: u16) -> u16 { close(f)
 return n }
fn done(t: Tiny) -> bool { let Tiny(v) = t
 note(u16(v))
 return true }
";
/// The body of a function without a result, and what it notes in `log`.
pub const WORK: &[(&str, u16)] = &[
    ("var a = open(1)\n let b = a\n close(b)", 15),
    ("var a = open(1)\n var i = 0\n loop { i += 1\n if i == 3 { close(a)\n break } }", 15),
    ("var a = open(1)\n for i in 0..1 { close(a)\n a = open(2) }\n close(a)", 1526),
    ("var a = open(1)\n if log == 1 { close(a) } else { close(a)\n note(0) }", 15),
    ("var a = open(1)\n if log == 1 { close(a)\n return log }\n close(a)\n note(0)", 15),
    ("var a = open(1)\n note(read(&mut a))\n note(read(&mut a))\n close(a)", 1235),
    ("var a = open(1)\n let b = open(2)\n both(a, b)", 1265),
    ("var a = open(1)\n var b = open(2)\n let c = a\n a = b\n b = c\n both(a, b)", 1256),
    ("close(open(1))", 15),
    ("note(count(open(1), 3))", 153),
    ("let p = Pair(open(1), open(2), 3)\n let Pair(a, b, n) = p\n note(n)\n both(a, b)", 12365),
    ("match try(1) { Ok(a) => close(a), Err(e) => note(u16(e)) }", 15),
    ("match try(0) { Ok(a) => close(a), Err(e) => note(u16(e)) }", 9),
    ("let r = try(1)\n match r { Ok(_) => note(3), Err(_) => note(4) }\n match r { Ok(a) => close(a), Err(_) => {} }", 135),
    ("var o: Option<File> = None\n o = Some(open(1))\n note(peek(&o))\n match o { Some(a) => close(a), None => {} }", 115),
    ("let a = Tiny(3)\n if done(a) && log == 3 { note(1) }", 31),
    ("var a = Tiny(3)\n let b = replace(&mut a, Tiny(4))\n if done(b) { note(0) }\n if done(a) { note(1) }", 3041),
    // What is still held is dropped, the last one first.
    ("var a = open(1)", 15),
    ("let a = open(1)\n let b = open(2)", 1265),
    ("if log == 0 { var a = open(1) }\n note(0)", 150),
    ("var a = open(1)\n if log == 0 { close(a) } else { note(3) }", 135),
    ("var a = open(1)\n if log == 1 { close(a) } else { note(3) }\n note(2)", 152),
    ("var a = open(1)\n if log == 1 { return u16(a.id) * 7 + log }", 8),
    ("open(1)", 15),
    ("var a = open(1)\n a = open(2)\n close(a)", 1256),
    ("var a = open(1)\n a = open(u8(read(&mut a)))", 1256),
    ("slot = Some(open(1))\n slot = None\n note(0)", 150),
    ("slot = Some(open(1))\n replace(&mut slot, None)", 15),
    ("table[1] = Some(open(1))\n table[1] = Some(open(2))\n table[1] = None", 1256),
    ("match try(1) { Ok(_) => note(3), Err(_) => {} }", 135),
    ("match try(1) { Err(_) => {}, _ => note(3) }", 135),
    ("let p = Pair(open(1), open(2), 3)\n let Pair(a, _b, _) = p\n close(a)", 1256),
    // Names for parts without an owner stand between, and tuples of more than two.
    ("let p = Pair(open(1), open(2), 3)\n let Pair(_a, b, n) = p\n note(n)\n close(b)", 12365),
    ("let (_, b, _c, d) = (1, open(1), open(2), 4)\n close(b)\n note(u16(d))", 12546),
    ("let t = (open(1), 3, open(2), 4)\n let (_a, n, c, _) = t\n note(u16(n))\n close(c)", 12365),
    ("let p = Pair(open(1), open(2), 3)", 12365),
    ("var a: Option<File> = None\n for i in 0..2 { a = Some(open(i + 1)) }\n match a { Some(f) => close(f), None => {} }", 1256),
    ("for i in 0..2 { let a = open(i + 1)\n if log == 1 { continue }\n close(a) }", 1526),
    ("loop { var a = open(1)\n if log == 1 { break }\n close(a) }", 15),
    ("var a = open(1)\n var i = 0\n while i < 2 { i += 1\n if log == 1 { close(a)\n break } }", 15),
    ("var a = open(1)\n var i = 0\n while i < 2 { i += 1\n if log == 7 { close(a)\n break } }\n note(0)", 150),
    ("var a: File\n a = open(1)", 15),
    ("var a: File\n for i in 0..2 { a = open(i + 1) }", 1526),
    ("let (a, _b) = (open(1), open(2))\n note(0)", 12065),
    ("var x: u8\n if log == 0 { x = 4 } else { x = 5 }\n note(u16(x))", 4),
];
pub const PUT: &str = "fn put(i: u8, o: Option<File>) { match replace(&mut table[i], o) { Some(f) => close(f), None => {} } }\n";
/// The same behind PUT.
pub const PLACES: &[(&str, u16)] = &[
    ("put(1, Some(open(1)))\n put(1, Some(open(2)))\n put(1, None)", 1256),
    ("put(1, Some(open(1)))\n note(peek(&table[1]))\n note(peek(&table[2]))\n put(1, None)", 1105),
    ("match replace(&mut slot, Some(open(1))) { Some(f) => close(f), None => note(8) }\n match replace(&mut slot, None) { Some(f) => close(f), None => note(9) }", 185),
];
/// The body of a function, and a part of what is said.
pub const WRONG: &[(&str, &str)] = &[
    ("var a = open(1)\n close(a)\n close(a)", "'a' was given away on line"),
    ("var a = open(1)\n let b = a\n note(read(&mut a))\n close(b)", "was given away"),
    ("var a = open(1)\n close(a)\n note(u16(a.id))", "was given away"),
    ("var a = open(1)\n close(a)\n a.pos = 3", "was given away"),
    ("var a = open(1)\n if log == 1 { close(a) }\n close(a)", "was given away"),
    ("var a = open(1)\n if log == 0 && count(a, 1) == 1 { note(1) }\n close(a)", "behind && or ||"),
    ("var a = open(1)\n match log { 1 => close(a), _ => {} }\n close(a)", "was given away"),
    ("var a = open(1)\n for i in 0..3 { close(a) }", "inside the loop"),
    ("var a = open(1)\n while count(a, 0) == 1 { note(1) }", "inside the loop"),
    ("var a = open(1)\n loop { close(a)\n if log == 3 { continue }\n break }", "inside the loop"),
    ("let a = Tiny(1)\n if log == 0 && done(a) { note(1) }", "behind && or ||"),
    ("var a = open(1)\n for i in 0..2 { if log == 1 { close(a) } }", "inside the loop"),
    ("var x: u8\n note(u16(x))", "'x' may have no value yet"),
    ("var x: u8\n if log == 0 { x = 1 }\n note(u16(x))", "'x' may have no value yet"),
    ("var x: u8\n for i in 0..3 { x = i }\n note(u16(x))", "'x' may have no value yet"),
    ("var x: u16\n x += 1", "'x' may have no value yet"),
    ("var o: Option<u8>\n match o { Some(n) => note(u16(n)), None => {} }", "'o' may have no value yet"),
    ("var p: (u8, u16)\n p.0 = 1", "'p' may have no value yet"),
    ("var a = open(1)\n both(a, a)", "in the same expression"),
    ("var a = open(1)\n note(count(a, read(&mut a)))", "in the same expression"),
    ("var a = open(1)\n a = replace(&mut a, a)", "in the same expression"),
    ("var a: File\n close(a)", "no value yet"),
    ("var a: File\n if log == 0 { a = open(1) }\n close(a)", "no value yet"),
    ("let p = Pair(open(1), open(2), 3)\n close(p.a)", "out of a field"),
    ("let x = table[0]", "out of an array"),
    ("match slot { Some(a) => close(a), None => {} }", "out of the global"),
    ("match table[1] { Some(a) => close(a), None => {} }", "out of an array"),
    ("for p in &table { match p.* { Some(a) => close(a), None => {} } }", "what a pointer points to"),
    ("for v in table { note(1) }", "are not copied"),
    ("var a = open(1)\n let p = &a\n close(a)\n note(u16(p.id))", "is used later"),
    ("var p: Option<*File> = None\n var a = open(1)\n p = Some(&a as *File)\n close(a)", "cannot be kept"),
    ("var p = Pair(open(1), open(2), 3)\n let q = &p.a\n p = Pair(open(3), open(4), 3)\n note(u16(q.id))", "is used later"),
    ("var a = open(1)\n close(&a)", "expected File"),
    ("var a = open(1)\n note(read(a))", "takes this as &mut File"),
];
/// Whole functions.
pub const WRONG_ITEMS: &[(&str, &str)] = &[
    ("fn g(f: &File) { close(f.*) }", "only lent"),
    ("fn g(f: &File) -> File { return f.* }", "only lent"),
    ("fn g(f: &File) { let File(a, b) = f.* }", "only lent"),
    ("fn g(o: &Option<File>) { match o.* { Some(f) => close(f), None => {} } }", "only lent"),
    ("fn g(o: &Pair) { slot = Some(o.a) }", "out of a field"),
    ("var kept: Option<&File>\nfn g(f: &File) { kept = Some(f) }", "nobody said that it lives long enough"),
    ("struct Box<T> { v: T }\nfn g(b: Box<File>) { let c = b\n let d = b }", "was given away"),
    ("enum E { A, B(File) }\nfn g(b: E) { let c = b\n let d = b }", "was given away"),
    ("own struct G { n: u8 }", "names what drops it"),
    ("own struct G { n: u8 } drop nobody", "no fn 'nobody'"),
    ("own struct G { n: u8 } drop note", "takes a G and nothing else"),
    ("own struct G { n: u8 } drop g\nfn g(x: G) -> File { let G(_) = x\n return open(1) }", "takes a G and nothing else"),
    ("own struct G<T> { n: T } drop g\nfn g(x: G<u8>) { let G(_) = x }", "type parameters"),
    ("own struct G { n: u8 } drop g\nfn g(x: G) { note(1) }", "'x' has to be taken apart here"),
    ("own struct G { n: u8 } drop g\nfn g(x: G) { if log == 1 { return }\n let G(_) = x }", "'x' has to be taken apart here"),
    ("own enum E { A }", "'own' goes before struct"),
    ("fn g(p: &File) { }\nfn h() { g(&open(1)) }", "needs something in memory"),
    ("fn f() { let p = Tiny(1)\n let q = p as u8 }", "convert with 'as'"),
];
