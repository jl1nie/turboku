//! What is judged of owners and views is written twice, in src/safe and in ku. This reads both and says where they
//! have gone apart: a function that only one has, an enum whose variants differ, and a function that does not name the
//! same variants as its other one. `same.txt` says which file belongs to which, and what may differ and why.
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// Without comments, and with nothing in what is written in quotes.
fn plain(s: &str) -> String {
    let c: Vec<char> = s.chars().collect();
    let (mut to, mut i) = (String::new(), 0);
    let end = |mut i: usize, q: char| {
        while i < c.len() && c[i] != q { i += if c[i] == '\\' { 2 } else { 1 } }
        i + 1
    };
    while i < c.len() {
        match c[i] {
            '/' if c.get(i + 1) == Some(&'/') => while i < c.len() && c[i] != '\n' { i += 1 },
            '"' => {
                to += "\"\"";
                i = end(i + 1, '"')
            }
            // 'a' and '\n', but not the 'a of Rust.
            '\'' if c.get(i + 1) == Some(&'\\') || c.get(i + 2) == Some(&'\'') => {
                to.push('0');
                i = end(i + 1, '\'')
            }
            x => {
                to.push(x);
                i += 1
            }
        }
    }
    to
}
fn word(s: &str) -> &str {
    &s[..s.find(|c: char| !c.is_alphanumeric() && c != '_').unwrap_or(s.len())]
}
/// Where `what` stands as a word.
fn words<'a>(s: &'a str, what: &'a str) -> impl Iterator<Item = usize> + 'a {
    let part = |c: char| c.is_alphanumeric() || c == '_';
    s.match_indices(what).map(|m| m.0).filter(move |&i| !s[..i].ends_with(part) && !s[i + what.len()..].starts_with(part))
}
/// What is between the next braces.
fn body(s: &str) -> &str {
    let from = s.find('{').unwrap() + 1;
    let mut deep = 1;
    for (i, c) in s[from..].char_indices() {
        deep += (c == '{') as i32 - (c == '}') as i32;
        if deep == 0 { return &s[from..from + i] }
    }
    panic!("no end: {}", &s[..60.min(s.len())])
}
#[derive(Default)]
struct File {
    /// With all bodies of that name.
    fns: BTreeMap<String, String>,
    enums: BTreeMap<String, Vec<String>>,
    structs: BTreeSet<String>,
}
fn read(text: &str) -> File {
    let s = plain(text);
    let mut f = File::default();
    for i in words(&s, "fn") {
        let name = word(s[i + 2..].trim_start());
        // `fn(u8)` is a type.
        if name.is_empty() { continue }
        *f.fns.entry(name.into()).or_default() += body(&s[i..]);
    }
    for i in words(&s, "struct") { f.structs.insert(word(s[i + 6..].trim_start()).into()); }
    for i in words(&s, "enum") {
        let (mut deep, mut flat) = (0, String::new());
        for c in body(&s[i..]).chars() {
            deep -= ")]}".contains(c) as i32;
            if deep == 0 && !")]}".contains(c) { flat.push(c) }
            deep += "([{".contains(c) as i32;
        }
        // Fields that all variants of an enum in ku have begin with a small letter.
        let all = flat.split([',', '\n']).map(|v| word(v.trim())).filter(|v| v.starts_with(char::is_uppercase)).map(String::from).collect();
        f.enums.insert(word(s[i + 4..].trim_start()).into(), all);
    }
    f
}
/// What differs: which file, what in it, and how.
fn apart(both: &BTreeMap<String, (File, File)>) -> Vec<(String, String, String)> {
    let mut out = vec![];
    // Names of structs say nothing: in ku nothing tells them from a variant.
    let structs: BTreeSet<&String> = both.values().flat_map(|(r, k)| r.structs.iter().chain(&k.structs)).collect();
    let variants: BTreeSet<&String> = both.values().flat_map(|(r, _)| r.enums.values().flatten()).filter(|v| !structs.contains(v)).collect();
    let only = |a: &BTreeSet<&String>, b: &BTreeSet<&String>| a.difference(b).map(|v| v.as_str()).collect::<Vec<_>>().join(", ");
    for (n, (r, k)) in both {
        for name in r.enums.keys().chain(k.enums.keys()).collect::<BTreeSet<_>>() {
            match (r.enums.get(name), k.enums.get(name)) {
                (Some(a), Some(b)) if a != b => out.push((n.clone(), format!("enum {name}"), format!("{} in Rust, {} in ku", a.join(" "), b.join(" ")))),
                (Some(_), None) => out.push((n.clone(), format!("enum {name}"), "only in Rust".into())),
                (None, Some(_)) => out.push((n.clone(), format!("enum {name}"), "only in ku".into())),
                _ => {}
            }
        }
        for name in r.fns.keys().chain(k.fns.keys()).collect::<BTreeSet<_>>() {
            let (Some(a), Some(b)) = (r.fns.get(name), k.fns.get(name)) else {
                out.push((n.clone(), format!("fn {name}"), if r.fns.contains_key(name) { "only in Rust" } else { "only in ku" }.into()));
                continue
            };
            let a: BTreeSet<_> = variants.iter().copied().filter(|v| words(a, v).any(|i| a[..i].ends_with("::"))).collect();
            let b: BTreeSet<_> = variants.iter().copied().filter(|v| words(b, v).next().is_some()).collect();
            if a != b { out.push((n.clone(), format!("fn {name}"), format!("only Rust names [{}], only ku [{}]", only(&a, &b), only(&b, &a)))) }
        }
    }
    out
}
#[derive(Default)]
struct List {
    /// The file in ku for one in Rust, and why it is not there yet.
    files: BTreeMap<String, (String, Option<String>)>,
    /// What may differ in which file.
    may: BTreeSet<(String, String)>,
}
/// `own.rs = self/..., not yet: WHY`, and below it `fn NAME: WHY` and `enum NAME: WHY`.
fn list(text: &str) -> Result<List, String> {
    let mut l = List::default();
    let mut of = String::new();
    for (i, t) in text.lines().enumerate().filter(|(_, t)| !t.trim().is_empty() && !t.starts_with('#')) {
        let bad = |w: &str| format!("same.txt:{}: {w}", i + 1);
        let (what, why) = t.split_once(':').map_or((t, ""), |(a, b)| (a.trim(), b.trim()));
        if let Some((r, k)) = what.split_once(" = ") {
            of = r.to_string();
            let (k, yet) = k.strip_suffix(", not yet").map_or((k, false), |k| (k, true));
            if yet == why.is_empty() { return Err(bad("a reason belongs to 'not yet', and only to that")) }
            l.files.insert(of.clone(), (k.into(), yet.then(|| why.into())));
        } else {
            if why.is_empty() { return Err(bad("no reason")) }
            if !l.may.insert((of.clone(), what.into())) { return Err(bad("this is there twice")) }
        }
    }
    Ok(l)
}
#[test]
fn both_are_written_the_same() {
    let home = Path::new(env!("CARGO_MANIFEST_DIR"));
    let l = list(include_str!("same.txt")).unwrap();
    let mut wrong = vec![];
    let mut both = BTreeMap::new();
    for e in std::fs::read_dir(home.join("src/safe")).unwrap() {
        let n = e.unwrap().file_name().into_string().unwrap();
        if n == "mod.rs" { continue }
        let Some((k, yet)) = l.files.get(&n) else {
            wrong.push(format!("{n}: same.txt does not say which file in ku belongs to it"));
            continue
        };
        match (std::fs::read_to_string(home.join(k)), yet) {
            (Ok(k), None) => { both.insert(n.clone(), (read(&std::fs::read_to_string(home.join("src/safe").join(&n)).unwrap()), read(&k))); }
            (Ok(_), Some(_)) => wrong.push(format!("{n}: {k} is there now, so 'not yet' can go")),
            (Err(_), None) => wrong.push(format!("{n}: there is no {k}")),
            (Err(_), Some(why)) => println!("{n}: not looked at: {why}"),
        }
    }
    for n in l.files.keys().filter(|n| !home.join("src/safe").join(n).exists()) { wrong.push(format!("{n}: only same.txt has it")) }
    let mut may = l.may.clone();
    for (n, what, how) in apart(&both) {
        if !may.remove(&(n.clone(), what.clone())) { wrong.push(format!("{n}: {what}: {how}")) }
    }
    for (n, what) in may.iter().filter(|m| both.contains_key(&m.0)) { wrong.push(format!("{n}: {what}: same.txt lets it differ, but it does not")) }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"))
}
/// It finds what it is there for.
#[test]
fn what_differs_is_found() {
    let rust = r#"
        pub(crate) enum Of { Place(Spot), /// not "Gone"
            Caller(V, bool), Held { v: V, n: usize } }
        enum May { Read, Change }
        struct Spot<'a> { c: &'a str }
        impl Spot<'_> { fn new(c: char) -> bool { c == '{' || c == '\'' } }
        fn far(of: &Of, f: fn(u8) -> u8) -> bool { matches!(of, Of::Caller(..) | Of::Held { .. }) && "Of::Place".len() == 9 }
        fn left() { }
        fn and() -> May { May::Read }
    "#;
    let ku = "
        pub enum Of {
            next: Option<Shared<Of>>
            Place(Shared<Spot>)
            Caller(u8, bool)
            Held(u8, usize)
        } new unsafe room.take
        enum May { Read, Change }
        struct Spot { c: []u8 }
        fn new(c: u8) -> bool { return c == '{' || c == '\\'' }
        fn far(of: &Of, f: fn(u8) -> u8) -> bool { return match of.* { Caller(_, _) | Held(_, _) => true, _ => false } }     // Place
        fn left() { }
        fn and() -> May { return Read }
    ";
    let of = |r: &str, k: &str| {
        let d = apart(&BTreeMap::from([("a.rs".to_string(), (read(r), read(k)))]));
        d.into_iter().map(|(_, what, how)| format!("{what}: {how}")).collect::<Vec<_>>()
    };
    assert_eq!(of(rust, ku), [""; 0]);
    assert_eq!(of(rust, &ku.replace(" | Held(_, _)", "")), ["fn far: only Rust names [Held], only ku []"]);
    assert_eq!(of(rust, &ku.replace("return Read", "return Change")), ["fn and: only Rust names [Read], only ku [Change]"]);
    assert_eq!(of(rust, &ku.replace("fn left", "fn right")), ["fn left: only in Rust", "fn right: only in ku"]);
    assert_eq!(of(rust, &ku.replace("Read, Change", "Change, Read")), ["enum May: Read Change in Rust, Change Read in ku"]);
    assert_eq!(of(rust, &ku.replace("enum May", "enum Can")), ["enum Can: only in ku", "enum May: only in Rust"]);
    for bad in ["a.rs = a.ku, not yet", "a.rs = a.ku: why", "a.rs = a.ku\nfn f", "a.rs = a.ku\nfn f: x\nfn f: y"] { assert!(list(bad).is_err(), "{bad}") }
}
