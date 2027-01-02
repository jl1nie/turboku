//! Every way to touch an element, for elements of every kind, in every place that holds some.
//! Each way is a function of its own; how many arguments the program gets says which one runs,
//! and whether its index is inside.
pub struct Touch {
    pub name: String,
    pub src: String,
    pub ways: Vec<String>,
}
/// Added to the number of the way for an index that is inside.
pub const INSIDE: usize = 200;
/// All settings for each of them, and not one: with KU_TOUCH.
pub fn every() -> bool {
    std::env::var("KU_TOUCH").is_ok()
}
pub fn fine(end: u8, said: &str, inside: bool) -> bool {
    if inside { end == 0 && said.ends_with("on") } else { end == 255 && said.contains("index out of range at $") && !said.contains("on") }
}
pub fn args(way: usize, inside: bool) -> Vec<&'static str> {
    vec!["x"; way + 1 + if inside { INSIDE } else { 0 }]
}
/// The type, two values of it, and what kind it is of.
const TYPES: &[(&str, &str, &str, &str)] = &[
    ("u8", "1", "7", "int"), ("i8", "-1", "7", "int"), ("u16", "1", "700", "int"), ("i16", "-1", "700", "int"), ("u32", "1", "70000", "int"), ("i32", "-1", "70000", "int"),
    ("bool", "true", "false", "bool"), ("C", "Down", "Up", "enum"), ("E", "One(1)", "Two(70000)", "one"), ("Option<u16>", "Some(1)", "None", "some"), ("Option<u32>", "Some(1)", "None", "some"),
    ("P", "P(1, 2, 3)", "P(4, 5, 6)", "struct"), ("[]u8", "\"ab\"", "\"\"", "slice"), ("[3]u16", "", "", "array"), ("[3]u32", "", "", "array"), ("Q", "", "", "large"),
];
/// The name; globals, with T for the type; what the function gets, and what is given; what stands
/// at its start; the thing with elements; the one element.
const PLACES: &[(&str, &str, &str, &str, &str, &str, &str)] = &[
    ("global", "var g: [3]T\nvar h: [3]T", "", "", "", "g", "g[@]"),
    ("local", "", "", "", "var a: [3]T\n", "a", "a[@]"),
    ("slice", "var g: [3]T\nvar h: [3]T", "s: []mut T", "&mut g[..]", "", "s", "s[@]"),
    ("list", "var l: [..5]T\nvar h: [3]T", "", "", "l.clear()\n l.push(nil)\n l.push(nil)\n l.push(nil)\n", "l", "l[@]"),
    ("field", "struct H { x: u8, a: [3]T, y: u16 }\nvar q: H\nvar h: [3]T", "", "", "", "q.a", "q.a[@]"),
    ("lent field", "struct H { x: u8, a: [3]T, y: u16 }\nvar q: H\nvar h: [3]T", "q: &mut H", "&mut q", "", "q.a", "q.a[@]"),
    ("lent array", "var g: [3]T\nvar h: [3]T", "a: &mut [3]T", "&mut g", "", "a", "a[@]"),
    ("lent list", "var l: [..5]T\nvar h: [3]T", "l: &mut [..5]T", "&mut l", "l.clear()\n l.push(nil)\n l.push(nil)\n l.push(nil)\n", "l", "l[@]"),
    ("pointer", "var g: [3]T\nvar h: [3]T", "", "", "let p = &mut g\n", "p", "p[@]"),
    ("rows", "var m: [3][2]T\nvar h: [3]T", "", "", "", "", "m[@][1]"),
    ("columns", "var m: [2][3]T\nvar h: [3]T", "", "", "", "m[1]", "m[1][@]"),
    ("structs", "struct H { x: u8, a: [2]T, y: u16 }\nvar q: [3]H\nvar h: [3]T", "", "", "", "", "q[@].a[1]"),
    ("in structs", "struct H { x: u8, a: [3]T }\nvar q: [2]H\nvar h: [3]T", "", "", "", "q[1].a", "q[1].a[@]"),
    ("slice of slices", "var g: [3]T\nvar h: [3]T\nvar w: [2]W\nstruct W { s: []mut T }", "", "", "w[1].s = &mut g[..]\n", "w[1].s", "w[1].s[@]"),
];
/// Types of the index, what is outside, and what its value is made of.
const INDEXES: &[(&str, &str)] = &[("u8", "3"), ("u16", "3"), ("i8", "-1"), ("i16", "3"), ("u8", "255"), ("u16", "40000"), ("i8", "3"), ("i16", "-1")];
pub fn all() -> Vec<Touch> {
    let mut out = vec![];
    for (n, &(t, v, w, kind)) in TYPES.iter().enumerate() {
        for (m, &(place, globals, param, given, first, whole, one)) in PLACES.iter().enumerate() {
            // A list of anything but numbers is only in a variable of a function.
            let mine = place.ends_with("list") && ["bool", "enum", "one", "some", "slice"].contains(&kind);
            let own = if mine { format!("var l: [..5]{t}\n ") } else { String::new() };
            let globals = if mine { "var h: [3]T" } else { globals };
            let first = if param.is_empty() { format!("{own}{first}") } else { first.to_string() };
            let (it, far) = INDEXES[(n * 3 + m) % INDEXES.len()];
            let mut ways: Vec<String> = vec![];
            let mut way = |s: String| ways.push(s);
            let x = one.replace('@', "i");
            // What is done with one element.
            way(format!("let v = {x}\n keep(&v)"));
            way(format!("var v = nil\n v = {x}\n keep(&v)"));
            way(format!("keep(&{x})"));
            way(format!("change(&mut {x})"));
            way(format!("{x} = nil"));
            way(format!("{} = nil\n {x} = {}", one.replace('@', "0"), one.replace('@', "0")));
            way(format!("{} = {x}", one.replace('@', "0")));
            way(format!("let o = replace(&mut {x}, nil)\n keep(&o)"));
            way(format!("let r = &{x}\n keep(&r.*)"));
            way(format!("let v = ({x}, 1)\n keep(&v.0)"));
            way(format!("var v = Some({x})\n if let Some(ref y) = v {{ keep(y) }}"));
            if kind != "slice" {
                way(format!("let v = get()\n keep(&v)"));
            }
            if !v.is_empty() {
                way(format!("{x} = {v}"));
                way(format!("{x} = {w}"));
                way(format!("let o = replace(&mut {x}, {v})\n keep(&o)"));
            }
            if ["int", "bool", "enum"].contains(&kind) {
                way(format!("if {x} == {v} {{ print(\"=\") }}"));
                way(format!("if {x} != k {{ print(\"!\") }}"));
                way(format!("take({x})"));
            }
            match kind {
                "int" => {
                    for op in ["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>"] {
                        way(format!("{x} {op}= 3"));
                        let k = if op.len() == 2 { "3" } else { "k" };
                        way(format!("{x} {op}= {k}"));
                        way(format!("let v = {x} {op} {k}\n take(v)"))
                    }
                    way(format!("{x} += {x}"));
                    way(format!("{x} = {x} + 1"));
                    way(format!("{x} = -{x}").replace("= -", if t.starts_with('u') { "= ~" } else { "= -" }));
                    way(format!("if {x} < k {{ print(\"<\") }}"));
                    way(format!("k += {x}"));
                    way(format!("let v = u8({x})\n put(v)"));
                    way(format!("let v = u32({x})\n put(u8(v))"));
                    way(format!("print(\"{{{x}}}\")"));
                    way(format!("let v = max({x}, k)\n take(v)"))
                }
                "bool" => {
                    way(format!("if {x} {{ print(\"t\") }}"));
                    way(format!("{x} = !{x}"));
                    way(format!("while {x} && k {{ break }}"))
                }
                "enum" => way(format!("match {x} {{ Up => print(\"u\")\n Down => print(\"d\") }}")),
                "one" => {
                    way(format!("match {x} {{ One(a) => put(a)\n Two(b) => put(u8(b))\n No => print(\"n\") }}"));
                    way(format!("match {x} {{ One(ref mut a) => a.* += 1\n Two(ref mut b) => b.* += 1\n No => print(\"n\") }}"));
                    way(format!("if let One(a) = {x} {{ put(a) }}"));
                    way(format!("let One(a) = {x} else {{ return }}\n put(a)"))
                }
                "some" => {
                    way(format!("if let Some(a) = {x} {{ put(u8(a)) }}"));
                    way(format!("if let Some(ref mut a) = {x} {{ a.* += 1 }}"));
                    way(format!("match {x} {{ Some(ref a) => put(u8(a.*))\n None => print(\"n\") }}"))
                }
                "struct" | "large" => {
                    for (f, v) in [("a", "1"), ("b", "2"), ("c", "70000")] {
                        way(format!("let v = {x}.{f}\n put(u8(v))"));
                        way(format!("{x}.{f} = {v}"));
                        way(format!("{x}.{f} += 1"));
                        way(format!("{x}.{f} <<= 1"));
                        way(format!("let o = replace(&mut {x}.{f}, {v})\n put(u8(o))"))
                    }
                    if kind == "struct" {
                        way(format!("let P(a, b, c) = {x}\n put(a)"))
                    } else {
                        way(format!("let v = {x}.m[2]\n put(v)"));
                        way(format!("{x}.m[2] = 1"));
                        way(format!("{x}.w[1] += 1"))
                    }
                }
                "slice" => {
                    way(format!("let v = {x}.len\n put(u8(v))"));
                    way(format!("for v in {x} {{ put(v) }}"));
                    way(format!("let v = {x}[..0]\n keep(&v)"))
                }
                _ => {
                    way(format!("let v = {x}[1]\n put(u8(v))"));
                    way(format!("{x}[1] = 1"));
                    way(format!("{x}[1] += 1"));
                    way(format!("{x}[1] <<= 1"));
                    way(format!("for v in {x} {{ put(u8(v)) }}"));
                    way(format!("for v in &mut {x} {{ v.* = 1 }}"));
                    way(format!("let v = {x}[..2]\n put(u8(v[1]))"))
                }
            }
            // What is done with a part. Outside starts one later there.
            let end = match far { "3" => "4", "-1" => "65535", n => n };
            if !whole.is_empty() {
                for part in ["[j..]", "[..j]", "[1..j]", "[j..j]"] {
                    way(format!("let v = {whole}{part}\n put(u8(v.len))"));
                    way(format!("each({whole}{part})"));
                    way(format!("for v in &{whole}{part} {{ sink += 1 }}"))
                }
                way(format!("let v = {whole}[1..][i]\n keep(&v)"));
                way(format!("{whole}[..2][i] = {whole}[0]"))
            }
            // A slice in there may be a view of what changes, for all that is known.
            if kind == "slice" {
                ways.retain(|w| !w.contains("replace") && !(w.contains(" = ") && w.contains(&one.replace('@', "0"))) && !w.contains("[..2][i]"))
            }
            // Nobody may look into such a list of somebody else's; its elements are copied and replaced.
            if mine && !param.is_empty() {
                let lends = [format!("&{x}"), format!("&mut {x}"), "&l[".into(), "l[j..".into(), "l[..".into(), "l[1..".into(), "ref ".into()];
                ways.retain(|w| !lends.iter().any(|l| w.replace("replace(&mut ", "").contains(l)))
            }
            let mut src = format!("struct P {{ a: u8, b: u16, c: u32 }}\nstruct Q {{ a: u8, m: [5]u8, b: u16, w: [2]u32, c: u32 }}\nenum C {{ Up, Down }}\nenum E {{ One(u8), Two(u32), No }}\n{}\nvar i: {it} = {far}\nvar j: u16 = {end}\nvar sink: u8\nvar nil: {t}\n", globals.replace('T', t).replace(&format!("{t}wo"), "Two"));
            src += &format!("fn put(v: u8) {{ sink ^= v }}\nfn keep(v: &{t}) {{ sink += 1 }}\nfn change(v: &mut {t}) {{ v.* = nil }}\nfn each(s: []{t}) {{ for v in &s {{ sink += 1 }} }}\n");
            if ["int", "bool", "enum"].contains(&kind) {
                src += &format!("var k: {t}{}\nfn take(v: {t}) {{ if v == k {{ sink += 1 }} }}\n", if kind == "enum" { String::new() } else { format!(" = {w}") })
            }
            let (params, gives) = (param.replace('T', t), given);
            if kind != "slice" {
                src += &format!("fn get_({params}) -> {t} {{ {}return {x} }}\n", first.replace('T', t));
                for w in &mut ways {
                    *w = w.replace("get()", &format!("get_({})", if param.is_empty() { String::new() } else if param.starts_with("s:") { "&mut s[..]".into() } else { param.split(':').next().unwrap().to_string() }))
                }
            }
            for (k, w) in ways.iter().enumerate() {
                src += &format!("fn w{k}({params}) {{ {}{w} }}\n", first.replace('T', t))
            }
            src += &format!("fn main(args: [][]u8) {{ {}var n = args.len - 1\n if n >= {INSIDE} {{ n -= {INSIDE}\n i = 1\n j = 2 }}\n match n {{\n", if param.is_empty() { "" } else { &own });
            for k in 0..ways.len() {
                src += &format!(" {k} => w{k}({gives})\n")
            }
            src += " _ => { } }\n print(\"on\") }\n";
            out.push(Touch { name: format!("{t} in {place}, {it} {far}"), src, ways })
        }
    }
    out
}
