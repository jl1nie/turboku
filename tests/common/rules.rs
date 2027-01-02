//! The rules of SPEC, each with programs: what they write, or where they are wrong. The answers
//! come from SPEC and not from a compiler. How the files look is in tests/rules/README.md.
use std::path::PathBuf;

/// What has to come out.
#[derive(Debug, Clone, PartialEq)]
pub enum Want {
    /// What it writes, up to a `$`, and the number it ends with.
    Says(String, u8),
    /// The file, the line and the kind of mistake.
    Wrong(String, u32, String),
}
pub struct Case {
    pub rule: String,
    /// Where it stands.
    pub place: String,
    pub want: Want,
    /// What is right too: of two mistakes another compiler may tell the other one first.
    pub or: Option<Want>,
    /// The first one is the program.
    pub files: Vec<(String, String)>,
}
/// The kinds of mistakes, and words that one of the compilers says then.
#[allow(dead_code)]
pub const KINDS: &[(&str, &[&str])] = &[
    ("alternatives", &["the same values", "the same in all alternatives"]),
    ("args", &["arguments", "expected ','"]),
    ("borrow", &["still", "is used"]),
    ("circle", &["circle"]),
    ("compare", &["not compared", "cannot be compared", "this compares", "says where a value is"]),
    ("constant", &["does not change", "only lent for reading", "only a view to read"]),
    ("convert", &["convert with", "to get a bool", "'bool' is not defined"]),
    ("drop", &["what drops it"]),
    ("escape", &["outlive", "gone", "long", "ends before", "cannot put a view"]),
    ("inside", &["would lead into an enum"]),
    ("atomic", &["write atomic { }", "an atomic var cannot hold"]),
    ("arena", &["has to be an arena", "there is no var"]),
    ("goeson", &["goes on with the line before"]),
    ("main", &["main is written", "only called by the system"]),
    ("mark", &["an own struct has no new"]),
    ("from", &["has to say", "from"]),
    ("iterator", &["what gives the next one", "goes from an Option", "fn(&mut", "drop or next"]),
    ("large", &["larger than the address space"]),
    ("interrupt", &["interrupt fn", "by the interrupt"]),
    ("lent", &["lent", "place of its own", "with an owner cannot be kept"]),
    ("lend", &["replace changes this", "write & and", "write &mut and", "write &mut in front", "write & alone"]),
    ("letgo", &["lets go of"]),
    ("lost", &["may have failed"]),
    ("list", &["a list belongs in", "expected an expression", "can only hold integers"]),
    ("missing", &["misses", "does not cover"]),
    ("moved", &["given away", "moved out", "cannot be copied", "are not copied"]),
    ("name", &["not defined", "not a file used", "already", "there is no fn"]),
    ("never", &["can be reached", "without returning", "must leave"]),
    ("node", &["Shared", "node", "behind new", "in front", "with new", "by new", "ends in new", "fn(usize) -> *u8", "not every", "not in all variants", "have no order", "expected an integer", "cannot be compared", "plain value", "works on pointers"]),
    ("number", &["does not fit", "leaves nothing"]),
    ("order", &["have no order", "expected an integer"]),
    ("part", &["no part of an expression"]),
    ("owned", &["one owner", "values with owners", "values have owners", "has an owner"]),
    ("pointer", &["Option<", "is 0"]),
    ("private", &["not pub", "which is not", "only the file"]),
    ("range", &["is outside the", "is more than the", "runs backwards", "ends behind the last"]),
    ("syntax", &["goes before var", "goes right before fn", "expected", "needs a type", "belong in a loop", "do not chain"]),
    ("twice", &["matched twice", "must stand alone", "is never used"]),
    ("type", &["usize only", "expected", "must be bool", "differ", "cannot be used here", "u8", "?"]),
    ("unnamed", &["has no name here", "without a name"]),
    ("unsafe", &["unsafe"]),
    ("unset", &["no value yet", "needs a value", "expected '='"]),
    ("value", &["gives nothing", "has no effect"]),
    ("variant", &["the variant is", "expected a name"]),
    ("zero", &["by 0", "by zero"]),
    ("zeros", &["out of nothing"]),
];

/// It has a function that an interrupt calls: that is for a board without a system.
#[allow(dead_code)]
pub fn bare(files: &[(String, String)]) -> bool {
    files.iter().any(|f| f.1.contains("interrupt fn irq(") || f.1.contains("interrupt fn firq("))
}
pub fn all() -> Vec<Case> {
    // Those of the proofs are in the same form.
    let from = std::env::var("RULES").unwrap_or("tests/rules".into());
    let mut names: Vec<_> = std::fs::read_dir(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(&from)).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "txt")).collect();
    names.sort();
    let mut out: Vec<Case> = vec![];
    for p in names {
        let name = p.file_name().unwrap().to_str().unwrap().to_string();
        let mut rule = String::new();
        for (i, l) in std::fs::read_to_string(&p).unwrap().lines().enumerate() {
            let place = format!("{from}/{name}:{}", i + 1);
            if let Some(r) = l.strip_prefix("# ") {
                rule = r.into()
            } else if let Some(w) = l.strip_prefix("= ") {
                let (t, n) = match w.strip_suffix(']').and_then(|w| w.rsplit_once('[')).and_then(|(t, n)| Some((t.strip_suffix(' ').unwrap_or(t), n.parse().ok()?))) {
                    Some((t, n)) => (t, n),
                    None => (w, 0),
                };
                out.push(Case { rule: rule.clone(), place, want: Want::Says(t.replace("\\n", "\n"), n), or: None, files: vec![("main".into(), String::new())] })
            } else if let Some(w) = l.strip_prefix("! ") {
                let mut all = w.split(" | ").map(|w| {
                    let (at, kind) = w.split_once(' ').unwrap_or_else(|| panic!("{place}: a line and a kind"));
                    let (f, n) = at.split_once(':').unwrap_or(("main", at));
                    Want::Wrong(f.into(), n.parse().unwrap(), kind.into())
                });
                let (want, or) = (all.next().unwrap(), all.next());
                out.push(Case { rule: rule.clone(), place, want, or, files: vec![("main".into(), String::new())] })
            } else {
                let c = out.last_mut().unwrap_or_else(|| panic!("{place}: what is this?"));
                match l.strip_prefix("@ ") {
                    Some(n) => c.files.push((n.into(), String::new())),
                    None => {
                        let t = &mut c.files.last_mut().unwrap().1;
                        *t += l;
                        *t += "\n"
                    }
                }
            }
        }
    }
    for c in &mut out {
        // Only what stands in main, on one line with its head so that lines keep their numbers.
        let t = &mut c.files[0].1;
        if !t.contains("fn main(") {
            let at = if t.starts_with("unsafe\n") { 7 } else { 0 };
            t.insert_str(at, "fn main() { ");
            *t += "}\n"
        }
    }
    out
}
/// Whether that is what should come out; if not, what is wrong.
#[allow(dead_code)]
pub fn judge(c: &Case, got: &Result<(u8, String), String>) -> Option<String> {
    let bad = |want: &Want| match (want, got) {
        (Want::Says(t, n), Ok((b, said))) => (b, said.trim_end_matches(' ')) != (n, t.trim_end_matches(' ')) && (*b, said.split_inclusive('$').next().unwrap_or("")) != (*n, &**t),
        (Want::Wrong(f, n, kind), Err(e)) => {
            let words = KINDS.iter().find(|k| k.0 == kind).map_or(&[][..], |k| k.1);
            !e.starts_with(&format!("{f}.ku:{n}: ")) || !words.iter().any(|w| e.lines().next().unwrap().contains(w))
        }
        _ => true,
    };
    (bad(&c.want) && c.or.as_ref().is_none_or(bad)).then(|| format!("{}: {}\n  wanted {:?}\n  got    {:?}", c.place, c.rule, c.want, got))
}
