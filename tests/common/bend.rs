//! Breaks a text a little: a name in place of another, a line twice, a `&` that is missing.
use crate::programs::Rng;

/// Words, numbers, texts and signs; what is between them stays with the one before.
fn pieces(src: &str) -> Vec<String> {
    let mut l: Vec<String> = vec![];
    let c: Vec<char> = src.chars().collect();
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let mut i = 0;
    while i < c.len() {
        let from = i;
        if word(c[i]) { while i < c.len() && word(c[i]) { i += 1 } }
        else if c[i] == ' ' { while i < c.len() && c[i] == ' ' { i += 1 } }
        else if i + 1 < c.len() && ["==", "!=", "<=", ">=", "&&", "||", "->", "=>", "..", "<<", ">>", "+=", "-=", "*=", "|=", "^=", "&="].contains(&&*c[i..i + 2].iter().collect::<String>()) { i += 2 }
        else { i += 1 }
        l.push(c[from..i].iter().collect())
    }
    l
}
const TYPES: [&str; 7] = ["u8", "i8", "u16", "i16", "u32", "i32", "bool"];
const SIGNS: [&[&str]; 4] = [&["+", "-", "*", "/", "%", "|", "^", "<<", ">>"], &["==", "!=", "<", "<=", ">", ">="], &["&&", "||"], &["=", "+=", "-=", "*=", "^="]];
pub fn bend(src: &str, seed: u64) -> String {
    let mut r = Rng(seed.wrapping_mul(0x2545_F491_4F6C_DD1D) | 1);
    for _ in 0..5 { r.next(); }
    // One thing only: which of two mistakes is told first is another matter.
    once(src, &mut r)
}
fn once(src: &str, r: &mut Rng) -> String {
    let mut lines: Vec<&str> = src.lines().collect();
    // Not the head, which every program has.
    let first = lines.iter().position(|l| l.contains("fn f0") || l.contains("fn main")).unwrap_or(0);
    let n = first + r.n((lines.len() - first) as u64) as usize;
    let flat = |l: &str| !l.contains(['{', '}']) || l.contains("print(");
    match r.n(100) {
        0..=9 if flat(lines[n]) => { lines.remove(n); return lines.join("\n") + "\n" }
        10..=17 if flat(lines[n]) => { let l = lines[n]; lines.insert(n, l); return lines.join("\n") + "\n" }
        18..=29 if n + 1 < lines.len() && flat(lines[n]) && flat(lines[n + 1]) => { lines.swap(n, n + 1); return lines.join("\n") + "\n" }
        // Moved further down.
        30..=36 if flat(lines[n]) => {
            let l = lines.remove(n);
            let to = (n + r.n(8) as usize).min(lines.len());
            lines.insert(to, l);
            return lines.join("\n") + "\n"
        }
        _ => (),
    }
    let head: String = lines[..first].iter().map(|l| format!("{l}\n")).collect();
    let mut l = pieces(&(lines[first..].join("\n") + "\n"));
    let name = |s: &str| s.len() > 1 && s.starts_with(['v', 'p', 'g', 'q', 'x', 'c', 'n', 'b', 'K', 'N']) && s[1..].chars().all(|c| c.is_ascii_digit());
    let all = |l: &[String], f: &dyn Fn(&str) -> bool| (0..l.len()).filter(|i| f(&l[*i])).collect::<Vec<_>>();
    for _ in 0..20 {
        match r.n(20) {
            0..=6 => {
                let at = all(&l, &name);
                if at.len() < 2 { continue }
                let i = *r.of(&at);
                // Mostly one that is near.
                let near: Vec<usize> = at.iter().copied().filter(|k| k.abs_diff(i) < 120).collect();
                let k = if r.yes(80) { *r.of(&near) } else { *r.of(&at) };
                if l[i] == l[k] { continue }
                l[i] = l[k].clone()
            }
            7 | 8 => {
                let at = all(&l, &|s| TYPES.contains(&s));
                if at.is_empty() { continue }
                l[*r.of(&at)] = r.of(&TYPES).to_string()
            }
            9 | 10 => {
                let k = SIGNS[r.n(4) as usize];
                let at = all(&l, &|s| k.contains(&s));
                if at.is_empty() { continue }
                l[*r.of(&at)] = r.of(k).to_string()
            }
            11 | 12 => {
                let at = all(&l, &|s| s == "var" || s == "let");
                if at.is_empty() { continue }
                let i = *r.of(&at);
                l[i] = if l[i] == "var" { "let" } else { "var" }.into()
            }
            13 => {
                let at = all(&l, &|s| s == "&" || s == "mut");
                if at.is_empty() { continue }
                l.remove(*r.of(&at));
            }
            14 => {
                let at = all(&l, &|s| s == "&");
                if at.is_empty() { continue }
                l.insert(*r.of(&at) + 1, "mut ".into())
            }
            15 | 16 => {
                let at = all(&l, &|s| s.starts_with(|c: char| c.is_ascii_digit()));
                if at.is_empty() { continue }
                l[*r.of(&at)] = r.of(&["0", "1", "2", "7", "9", "100", "255", "256", "300", "65535", "65536", "70000"]).to_string()
            }
            17 => {
                let at = all(&l, &|s| ["break", "continue", "return", "None", "true"].contains(&s));
                if at.is_empty() { continue }
                l[*r.of(&at)] = r.of(&["break", "continue", "return", "None", "true"]).to_string()
            }
            _ => {
                let at = all(&l, &|s| !s.trim().is_empty());
                let i = *r.of(&at);
                match r.n(3) { 0 => { l.remove(i); } 1 => { let s = l[i].clone(); l.insert(i, s) } _ => { let k = *r.of(&at); l.swap(i, k) } }
            }
        }
        break
    }
    head + &l.concat()
}
