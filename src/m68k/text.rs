//! Assembly text of the m68k, in the syntax of GNU `as` as far as programs of ku need it: what
//! `asm::text` writes, comments behind `|`, labels that are numbers (`1:`, `1b`, `1f`), and data in
//! `.byte`, `.word`, `.ascii` and `.asciz`, with `.even` behind it.
use super::asm::{Arg, Index, Ins, Item, Part, Size, intern};
use std::collections::HashMap;

/// The items of a text. Labels that are numbers become names that begin with `own`.
pub fn parse(text: &str, own: &str) -> Result<Vec<Item>, String> {
    let mut out: Vec<Item> = vec![];
    let mut data: Vec<u8> = vec![];
    // How often each number was there so far.
    let mut seen: HashMap<String, u32> = HashMap::new();
    for (n, l) in text.lines().enumerate() {
        let bad = |e: String| format!("line {}: {e}", n + 1);
        let mut l = strip(l).trim();
        while let Some((name, rest)) = l.split_once(':').filter(|x| !x.0.is_empty() && x.0.chars().all(in_name)) {
            flush(&mut out, &mut data);
            out.push(Item::Label(if number_label(name) {
                let k = seen.entry(name.into()).or_default();
                *k += 1;
                format!("{own}.{name}.{k}")
            } else {
                name.into()
            }));
            l = rest.trim()
        }
        if l.is_empty() {
            continue;
        }
        let (op, rest) = l.split_once(char::is_whitespace).unwrap_or((l, ""));
        let rest = rest.trim();
        if op.starts_with('.') {
            match op {
                ".byte" | ".word" | ".long" => {
                    for v in split(rest) {
                        let v = number(v.trim()).ok_or_else(|| bad(format!("'{v}' is not a number")))? as u32;
                        data.extend(&v.to_be_bytes()[match op { ".byte" => 3, ".word" => 2, _ => 0 }..])
                    }
                }
                ".ascii" | ".asciz" => {
                    let t = rest.strip_prefix('"').and_then(|t| t.strip_suffix('"')).ok_or_else(|| bad("expected \"text\"".into()))?;
                    data.extend(t.replace("\\n", "\n").bytes());
                    if op == ".asciz" { data.push(0) }
                }
                ".even" => flush(&mut out, &mut data),
                _ => return Err(bad(format!("'{op}' is not known here"))),
            }
            continue;
        }
        flush(&mut out, &mut data);
        let (name, size) = match op.rsplit_once('.') {
            Some((name, s)) => (name, Some(match s {
                "b" => Size::B,
                "w" => Size::W,
                "l" => Size::L,
                "d" => Size::D,
                "x" => Size::X,
                "s" if name.starts_with('f') => Size::S,
                "s" => Size::B,
                _ => return Err(bad(format!("size '{s}'"))),
            })),
            None => (op, None),
        };
        let op = intern(name).ok_or_else(|| bad(format!("'{name}' is not an instruction")))?;
        let goes = name.starts_with('b') && !name.starts_with("bf") && !["btst", "bchg", "bclr", "bset"].contains(&name) || name.starts_with("db") || name.starts_with("fb") || name.starts_with("fdb");
        let mut args = vec![];
        let all = split(rest);
        for (k, a) in all.iter().enumerate() {
            let a = a.trim();
            // {offset:width} belongs to the operand before it.
            let (a, field) = match a.split_once('{') { Some((a, f)) => (a.trim(), Some(f)), None => (a, None) };
            let near = |s: &str| -> String {
                let Some((d, way)) = s.split_at_checked(s.len().saturating_sub(1)).filter(|x| number_label(x.0) && matches!(x.1, "b" | "f")) else { return s.into() };
                let k = seen.get(d).copied().unwrap_or(0) + (way == "f") as u32;
                format!("{own}.{d}.{k}")
            };
            args.push(arg(a, goes && k + 1 == all.len(), &near).ok_or_else(|| bad(format!("'{a}' is not an operand")))?);
            if let Some(f) = field {
                let (o, w) = f.strip_suffix('}').and_then(|f| f.split_once(':')).ok_or_else(|| bad("expected {offset:width}".into()))?;
                let part = |s: &str| match reg(s) { Some(n) if n < 8 => Some(Part::D(n)), Some(_) => None, None => number(s.trim_start_matches('#')).map(|n| Part::Imm(n as u8)) };
                args.push(part(o).zip(part(w)).map(|(o, w)| Arg::Field(o, w)).ok_or_else(|| bad("expected {offset:width}".into()))?)
            }
        }
        out.push(Item::Ins(Ins { op, size, args }))
    }
    flush(&mut out, &mut data);
    Ok(out)
}
/// The names an instruction asks for.
pub fn names(i: &Item) -> Vec<&str> {
    let Item::Ins(i) = i else { return vec![] };
    i.args.iter().filter_map(|a| match a {
        Arg::Sym(s, _) | Arg::PcRel(s, _) | Arg::PcRelIdx(s, ..) | Arg::ImmSym(s, _) | Arg::Label(s, _) => Some(s.as_str()),
        _ => None,
    }).collect()
}
fn flush(out: &mut Vec<Item>, data: &mut Vec<u8>) {
    if !data.is_empty() {
        data.resize(data.len().next_multiple_of(2), 0);
        out.push(Item::Bytes(std::mem::take(data)))
    }
}
/// Without what is behind a `|`, which may stand in a text or as a character.
fn strip(l: &str) -> &str {
    let (mut text, mut was) = (false, ' ');
    for (n, c) in l.char_indices() {
        match c {
            '"' if was != '\\' && !alone(l, n) => text = !text,
            '|' if !text && !alone(l, n) => return &l[..n],
            _ => (),
        }
        was = c
    }
    l
}
/// Whether the character there stands as itself: 'c'.
fn alone(s: &str, n: usize) -> bool {
    let b = s.as_bytes();
    n > 1 && b[n - 1] == b'\'' && b[n - 2] == b'#'
}
/// At the commas that are not in ( ), and not a character.
fn split(s: &str) -> Vec<&str> {
    let (mut out, mut from, mut deep) = (vec![], 0, 0);
    for (n, c) in s.char_indices() {
        match c {
            '(' => deep += 1,
            ')' => deep -= 1,
            ',' if deep == 0 && !alone(s, n) => {
                out.push(&s[from..n]);
                from = n + 1
            }
            _ => (),
        }
    }
    if !s.trim().is_empty() { out.push(&s[from..]) }
    out
}
fn in_name(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '.'
}
fn number_label(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit())
}
fn number(s: &str) -> Option<i64> {
    if let Some(r) = s.strip_prefix('-') {
        return Some(-number(r)?);
    }
    if let Some(r) = s.strip_prefix('\'') {
        return match r.trim_end_matches('\'').as_bytes() { [c] => Some(*c as i64), [] if r.starts_with('\'') => Some(39), _ => None };
    }
    match s.strip_prefix("0x") {
        Some(h) => i64::from_str_radix(h, 16).ok(),
        None => s.parse().ok(),
    }
}
/// 0 to 7 are data registers, 8 to 15 address registers.
fn reg(s: &str) -> Option<u8> {
    match s.strip_prefix('%')? {
        "sp" => Some(15),
        "fp" => Some(14),
        r => {
            let (k, n) = r.split_at_checked(1)?;
            let n: u8 = n.parse().ok().filter(|n| *n < 8)?;
            match k { "d" => Some(n), "a" => Some(n + 8), _ => None }
        }
    }
}
fn regs(s: &str) -> Option<u16> {
    s.split('/').try_fold(0, |all, p| {
        let (a, b) = p.split_once('-').unwrap_or((p, p));
        Some(all | (reg(a)?..=reg(b)?).fold(0u16, |m, r| m | 1 << r))
    })
}
/// A name with a number behind it.
fn symbol(s: &str, near: &dyn Fn(&str) -> String) -> Option<(String, i32)> {
    let at = s.find(['+', '-']).unwrap_or(s.len());
    let (name, add) = s.split_at(at);
    let ok = !name.is_empty() && name.chars().all(in_name);
    let add = if add.is_empty() { 0 } else { number(add.trim_start_matches('+'))? as i32 };
    (ok && (!name.as_bytes()[0].is_ascii_digit() || near(name) != name)).then(|| (near(name), add))
}
fn arg(s: &str, goes: bool, near: &dyn Fn(&str) -> String) -> Option<Arg> {
    if let Some(r) = reg(s) {
        return Some(if r < 8 { Arg::D(r) } else { Arg::A(r - 8) });
    }
    if let Some(v) = s.strip_prefix('#') {
        return number(v).map(Arg::Imm).or_else(|| symbol(v, near).map(|(n, o)| Arg::ImmSym(n, o)));
    }
    if s == "%ccr" {
        return Some(Arg::Ccr);
    }
    if let Some(r) = s.strip_prefix("%fp").and_then(|r| r.parse().ok()).filter(|n| *n < 8) {
        return Some(Arg::Fp(r));
    }
    if let Some((h, l)) = s.split_once(':') {
        return Some(Arg::Pair(reg(h).filter(|r| *r < 8)?, reg(l).filter(|r| *r < 8)?));
    }
    if s.starts_with('%') {
        return Some(Arg::Regs(regs(s)?));
    }
    if goes {
        return symbol(s, near).map(|(n, o)| Arg::Label(n, o));
    }
    if let Some(r) = s.strip_prefix("-(") {
        return Some(Arg::Pre(reg(r.strip_suffix(')')?).filter(|r| *r > 7)? - 8));
    }
    if let Some(r) = s.strip_suffix(")+") {
        return Some(Arg::Post(reg(r.strip_prefix('(')?).filter(|r| *r > 7)? - 8));
    }
    if let Some(r) = s.strip_suffix(").l").or(s.strip_suffix(").w")) {
        let r = r.strip_prefix('(')?;
        return number(r).map(|n| Arg::Abs(n as i32)).or_else(|| symbol(r, near).map(|(n, o)| Arg::Sym(n, o)));
    }
    let Some((before, inside)) = s.split_once('(') else {
        return number(s).map(|n| Arg::Abs(n as i32)).or_else(|| symbol(s, near).map(|(n, o)| Arg::Sym(n, o)));
    };
    // d(an,xn) and (d,an,xn) are the same.
    let mut parts: Vec<&str> = inside.strip_suffix(')')?.split(',').map(str::trim).collect();
    if !before.is_empty() {
        parts.insert(0, before)
    }
    let first = if parts[0].starts_with('%') { "0" } else { parts.remove(0) };
    let pc = *parts.first()? == "%pc";
    let base = if pc { None } else { Some(reg(parts[0]).filter(|r| *r > 7)? - 8) };
    let index = match parts.get(1) {
        Some(x) => {
            let (x, scale) = x.split_once('*').unwrap_or((x, "1"));
            let (r, w) = x.split_once('.')?;
            Some(Index { reg: reg(r)?, long: match w { "l" => true, "w" => false, _ => return None }, scale: scale.parse().ok()? })
        }
        None => None,
    };
    match (base, index, number(first)) {
        (Some(b), None, d) => Some(Arg::Disp(b, d? as i32)),
        (Some(b), Some(x), d) => Some(Arg::Idx(Some(b), d? as i32, x)),
        (None, None, None) => symbol(first, near).map(|(n, o)| Arg::PcRel(n, o)),
        (None, Some(x), None) => symbol(first, near).map(|(n, o)| Arg::PcRelIdx(n, o, x)),
        _ => None,
    }
}
