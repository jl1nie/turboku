//! The compiler written in ku for the m68k: the files of self/ as they are for the 6809, but for the
//! functions and variables that have to be others there. Those are in self/m68k, in a file with the same path.
//! So nothing of the m68k is in a stage for the 6809, and what is the same for both is written once.
//!
//! Above each item there that takes the place of one of self/ stands `// for NAME 1a2b3c4d`, with a sum of that one:
//! when somebody changes it, this says so, and the other one has to be looked at again. An item without such a
//! line is new. `// without NAME 1a2b3c4d` is for what the m68k does without.
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// A file in pieces: each item with the comments above it, by its name.
fn items(text: &str) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = vec![];
    let mut above = String::new();
    let mut open = false;
    for l in text.lines() {
        let starts = l.starts_with(|c: char| c.is_ascii_alphabetic());
        let inside = open && (l.starts_with([' ', '\t', '}', ']', ')']) || l.is_empty());
        if starts {
            out.push((name(l), std::mem::take(&mut above) + l + "\n"));
            open = true
        } else if inside && !(l.is_empty() && !text_open(&out)) {
            out.last_mut().unwrap().1 += &format!("{l}\n")
        } else {
            above += l;
            above += "\n"
        }
    }
    if !above.is_empty() { out.push((String::new(), above)) }
    out
}
/// Whether the last item has a bracket that is not closed yet.
fn text_open(out: &[(String, String)]) -> bool {
    let code: String = out.last().map(|i| i.1.lines().map(|l| l.split("//").next().unwrap()).collect()).unwrap_or_default();
    let n = |c: [char; 3]| code.chars().filter(|x| c.contains(x)).count();
    n(['(', '[', '{']) > n([')', ']', '}'])
}
fn name(line: &str) -> String {
    let mut kind = "";
    for w in line.split(|c: char| !(c.is_alphanumeric() || c == '_')).filter(|w| !w.is_empty()) {
        match w {
            "pub" | "own" | "unsafe" | "extern" | "safe" | "mut" => (),
            "use" | "fn" | "var" | "let" | "const" | "struct" | "enum" if kind.is_empty() => kind = w,
            w => return if kind == "use" { format!("use {w}") } else { w.into() },
        }
    }
    line.into()
}
/// Of the code alone: what is said about it may change.
fn sum(item: &str) -> String {
    let code = item.lines().filter(|l| !l.trim_start().starts_with("//")).flat_map(|l| l.trim_end().bytes().chain([10]));
    format!("{:08x}", code.fold(0x811c9dc5u32, |h, x| (h ^ x as u32).wrapping_mul(0x01000193)))
}
fn patched(base: &str, own: &str, file: &str) -> Result<String, String> {
    let mut all = items(base);
    let mut wrong = vec![];
    let mut find = |all: &[(String, String)], n: &str, s: &str| {
        let Some(k) = all.iter().position(|i| i.0 == n) else {
            wrong.push(format!("{file}: '{n}' is not in self/ any more"));
            return None
        };
        let now = sum(&all[k].1);
        if now != s { wrong.push(format!("{file}: '{n}' of self/ has changed ({s}, now {now}): look at self/m68k again")) }
        Some(k)
    };
    for (n, text) in items(own) {
        let mut rest = String::new();
        let mut place = None;
        for l in text.split_inclusive('\n') {
            let w: Vec<&str> = l.split_whitespace().collect();
            match w[..] {
                ["//", "for", n, s] if s.len() == 8 => place = find(&all, n, s),
                ["//", "for", "use", n, s] if s.len() == 8 => place = find(&all, &format!("use {n}"), s),
                ["//", "without", n, s] if s.len() == 8 => if let Some(k) = find(&all, n, s) { all.remove(k); },
                _ => rest += l,
            }
        }
        match place {
            Some(k) => all[k] = (n, rest),
            // What is new comes last, but the files that it uses come first.
            None if n.starts_with("use ") => {
                let k = all.iter().position(|i| i.0.starts_with("use ")).map_or(0, |k| k + 1);
                all.insert(k, (n, rest))
            }
            None => all.push((n, rest)),
        }
    }
    if wrong.is_empty() { Ok(all.into_iter().map(|i| i.1).collect()) } else { Err(wrong.join("\n")) }
}
fn files(d: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    let mut l: Vec<PathBuf> = std::fs::read_dir(d)?.map(|e| e.map(|e| e.path())).collect::<Result<_, _>>()?;
    l.sort();
    for p in l {
        if p.is_dir() {
            if !p.ends_with("build") { files(&p, out)? }
        } else { out.push(p) }
    }
    Ok(())
}
/// All files of the compiler for the m68k, by their paths in self/.
pub fn sources(home: &Path) -> Result<BTreeMap<String, String>, String> {
    let dir = home.join("self");
    let bad = |e: std::io::Error| e.to_string();
    let mut l = vec![];
    files(&dir, &mut l).map_err(bad)?;
    let mut out = BTreeMap::new();
    let mut wrong = vec![];
    for p in l {
        let path = p.strip_prefix(&dir).unwrap().to_str().unwrap().to_string();
        if path.starts_with("m68k/") || path.starts_with("lib/") || !(path.ends_with(".ku") || path.ends_with(".toml") || path.ends_with(".m68k.s")) { continue }
        let text = std::fs::read_to_string(&p).map_err(bad)?;
        // ku-code has some files of ku-lower: they are links.
        let real = p.canonicalize().map_err(bad)?;
        let real = real.strip_prefix(dir.canonicalize().map_err(bad)?).unwrap().to_path_buf();
        out.insert(path, match std::fs::read_to_string(dir.join("m68k").join(&real)) {
            Ok(own) => patched(&text, &own, &real.display().to_string()).unwrap_or_else(|e| { wrong.push(e); text }),
            Err(_) => text,
        });
    }
    wrong.sort();
    wrong.dedup();
    if wrong.is_empty() { Ok(out) } else { Err(wrong.join("\n")) }
}
/// Writes them into a folder.
pub fn write(home: &Path, to: &Path) -> Result<(), String> {
    for (path, text) in sources(home)? {
        let p = to.join(path);
        std::fs::create_dir_all(p.parent().unwrap()).and_then(|_| std::fs::write(p, text)).map_err(|e| e.to_string())?
    }
    Ok(())
}
/// What self/m68k has to be for a folder that has the files of self/ as they should be for the m68k. This is how it
/// was made, and how a larger change goes into it.
pub fn take(home: &Path, from: &Path) -> Result<(), String> {
    let bad = |e: std::io::Error| e.to_string();
    let dir = home.join("self");
    let mut l = vec![];
    files(from, &mut l).map_err(bad)?;
    for p in l.iter().filter(|p| p.extension().is_some_and(|e| e == "ku")) {
        let path = p.strip_prefix(from).unwrap();
        let there = dir.join(path);
        if !there.exists() || there.is_symlink() { continue }
        let (base, new) = (std::fs::read_to_string(&there).map_err(bad)?, std::fs::read_to_string(p).map_err(bad)?);
        let (base, new) = (items(&base), items(&new));
        let mut out = String::new();
        for (n, t) in base.iter().filter(|i| !i.0.is_empty()) { if !new.iter().any(|i| i.0 == *n) { out += &format!("// without {n} {}\n", sum(t)) } }
        for (n, t) in new.iter().filter(|i| !i.0.is_empty()) {
            match base.iter().find(|i| i.0 == *n) {
                Some(b) if sum(&b.1) == sum(t) => (),
                Some(b) => out += &format!("// for {n} {}\n{t}", sum(&b.1)),
                None => out += t,
            }
        }
        let to = dir.join("m68k").join(path);
        if out.is_empty() { let _ = std::fs::remove_file(to); continue }
        std::fs::create_dir_all(to.parent().unwrap()).and_then(|_| std::fs::write(to, out)).map_err(bad)?
    }
    Ok(())
}
