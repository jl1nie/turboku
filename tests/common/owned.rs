//! Programs with own types, and what is wrong with some.
pub const PRE: &str = "
own struct File { id: u8, pos: u16 }
own struct Pair { a: File, b: File, n: u16 }
own struct Tiny { t: u8 }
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
fn peek(o: &Option<File>) -> u16 { match o { Some(_) => return 1, None => return 0 } }
fn close(f: File) { let File(id, _) = f
 note(u16(id) + 4) }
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
    ("var a = open(1)\n note(read(&a))\n note(read(&a))\n close(a)", 1235),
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
    ("var a = Tiny(3)\n let b = replace(a, Tiny(4))\n if done(b) { note(0) }\n if done(a) { note(1) }", 3041),
];
pub const PUT: &str = "fn put(i: u8, o: Option<File>) { match replace(table[i], o) { Some(f) => close(f), None => {} } }\n";
/// The same behind PUT.
pub const PLACES: &[(&str, u16)] = &[
    ("put(1, Some(open(1)))\n put(1, Some(open(2)))\n put(1, None)", 1256),
    ("put(1, Some(open(1)))\n note(peek(&table[1]))\n note(peek(&table[2]))\n put(1, None)", 1105),
    ("match replace(slot, Some(open(1))) { Some(f) => close(f), None => note(8) }\n match replace(slot, None) { Some(f) => close(f), None => note(9) }", 185),
];
/// The body of a function, and a part of what is said.
pub const WRONG: &[(&str, &str)] = &[
    ("var a = open(1)\n close(a)\n close(a)", "'a' was given away on line"),
    ("var a = open(1)\n let b = a\n note(read(&a))\n close(b)", "was given away"),
    ("var a = open(1)\n close(a)\n note(u16(a.id))", "was given away"),
    ("var a = open(1)\n close(a)\n a.pos = 3", "was given away"),
    ("var a = open(1)\n if log == 1 { close(a) }\n close(a)", "was given away"),
    ("var a = open(1)\n if log == 0 && count(a, 1) == 1 { note(1) }\n close(a)", "was given away"),
    ("var a = open(1)\n match log { 1 => close(a), _ => {} }\n close(a)", "was given away"),
    ("var a = open(1)\n for i in 0..3 { close(a) }", "inside the loop"),
    ("var a = open(1)\n while count(a, 0) == 1 { note(1) }", "inside the loop"),
    ("var a = open(1)\n loop { close(a)\n if log == 3 { continue }\n break }", "inside the loop"),
    ("var a = open(1)\n both(a, a)", "in the same expression"),
    ("var a = open(1)\n note(count(a, read(&a)))", "in the same expression"),
    ("var a = open(1)\n a = replace(a, a)", "in the same expression"),
    ("var a: File\n close(a)", "no value yet"),
    ("var a: File\n if log == 0 { a = open(1) }\n close(a)", "no value yet"),
    ("let p = Pair(open(1), open(2), 3)\n close(p.a)", "out of a field"),
    ("let x = table[0]", "out of an array"),
    ("match slot { Some(a) => close(a), None => {} }", "out of the global"),
    ("match table[1] { Some(a) => close(a), None => {} }", "out of an array"),
    ("for p in &table { match p { Some(a) => close(a), None => {} } }", "what a pointer points to"),
    ("for v in table { note(1) }", "are not copied"),
    ("var a = open(1)\n let p = &a\n close(a)", "cannot be kept"),
    ("var p: Option<*File> = None\n var a = open(1)\n p = Some(&a)\n close(a)", "cannot be kept"),
    ("var p = Pair(open(1), open(2), 3)\n let q = &p.a\n both(open(3), open(4))", "cannot be kept"),
    ("var a = open(1)\n close(&a)", "expected File"),
    ("var a = open(1)\n note(read(a))", "takes this as &mut File"),
    ("var a = open(1)", "'a' may still hold a File at a return"),
    ("if log == 0 { var a = open(1) }", "at the end of its block"),
    ("var a = open(1)\n if log == 0 { close(a) }", "'a' may still hold"),
    ("let a = Tiny(1)\n if log == 0 && done(a) { note(1) }", "'a' may still hold"),
    ("open(1)", "thrown away"),
    ("var a = open(1)\n a = open(2)\n close(a)", "lost here"),
    ("slot = Some(open(1))", "is lost"),
    ("replace(slot, None)", "thrown away"),
    ("match try(1) { Ok(_) => {}, Err(_) => {} }", "the File in Ok is thrown away"),
    ("match try(1) { Err(_) => {}, _ => {} }", "thrown away"),
    ("let p = Pair(open(1), open(2), 3)\n let Pair(a, _, _) = p\n close(a)", "the File in Pair is thrown away"),
    ("var a: Option<File> = None\n for i in 0..3 { a = Some(open(1)) }\n match a { Some(f) => close(f), None => {} }", "lost here"),
    ("loop { var a = open(1)\n if log == 1 { break }\n close(a) }", "turn of the loop ends early"),
];
/// Whole functions.
pub const WRONG_ITEMS: &[(&str, &str)] = &[
    ("fn g(f: &File) { close(f) }", "only lent"),
    ("fn g(f: &File) -> File { return f }", "only lent"),
    ("fn g(f: &File) { let File(a, b) = f }", "only lent"),
    ("fn g(o: &Option<File>) { match o { Some(f) => close(f), None => {} } }", "only lent"),
    ("fn g(o: &Pair) { slot = Some(o.a) }", "out of a field"),
    ("struct Keep { p: *File }\nfn g(f: &File) -> Keep { return Keep(&f) }", "cannot be kept"),
    ("struct Box<T> { v: T }\nfn g(b: Box<File>) { let c = b\n let d = b }", "was given away"),
    ("enum E { A, B(File) }\nfn g(b: E) { let c = b\n let d = b }", "was given away"),
    ("own enum E { A }", "'own' goes before struct"),
    ("fn g(p: &File) { }\nfn h() { g(&open(1)) }", "needs something in memory"),
    ("fn f() { let p = Tiny(1)\n let q = p as u8 }", "convert with 'as'"),
    ("fn g(f: File) { }", "'f' may still hold a File at the end of the function"),
    ("fn g(f: File, n: u16) { if n > 3 { close(f) } }", "'f' may still hold"),
    ("fn g(f: File, n: u16) { if n > 3 { return }\n close(f) }", "'f' may still hold a File at a return"),
    ("fn g(o: Option<File>) { match o { Some(_) => {}, None => {} } }", "'o' may still hold"),
    ("fn g(o: Option<File>) { match o { Some(f) => {}, None => {} } }", "'f' may still hold"),
    ("fn g(o: Option<File>) { if peek(&o) == 0 { return }\n match o { Some(f) => close(f), None => {} } }", "'o' may still hold"),
];
