//! A small text assembler for the run-time routines, and for reading the assembly
//! that C compilers print (GNU, vasm, LWASM and LLVM spellings of the same instructions).
use crate::asm::{Arg, Ins, R, Sym, encode, intern};
use std::collections::HashMap;

#[derive(Debug, Clone)]
pub enum Item {
    Label(String),
    Ins(Ins),
    /// name = value
    Equ(String, String),
    Skip(usize),
}
fn reg(s: &str) -> Option<R> {
    Some(match s.trim().to_ascii_lowercase().as_str() {
        "a" => R::A, "b" => R::B, "d" => R::D, "x" => R::X, "y" => R::Y, "u" => R::U,
        "s" => R::S, "pc" | "pcr" => R::Pc, "cc" => R::Cc, "dp" => R::Dp,
        _ => return None,
    })
}
/// symbol + constant
pub fn value(s: &str) -> Result<(Option<String>, i32), String> {
    let s = s.trim().trim_start_matches('(').trim_end_matches(')');
    let (mut sym, mut v, mut sign) = (None, 0, 1);
    let b = s.as_bytes();
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'+' => sign = 1,
            b'-' => sign = -sign,
            b' ' => (),
            b'$' | b'0'..=b'9' if !(b[i].is_ascii_digit() && s[i..].ends_with(['f', 'b']) && s[i..].len() == 2) => {
                let hex = b[i] == b'$' || s[i..].starts_with("0x");
                let st = if b[i] == b'$' { i + 1 } else if hex { i + 2 } else { i };
                let mut j = st;
                while j < b.len() && (if hex { b[j].is_ascii_hexdigit() } else { b[j].is_ascii_digit() }) {
                    j += 1
                }
                v += sign * i32::from_str_radix(&s[st..j], if hex { 16 } else { 10 }).map_err(|e| format!("{s}: {e}"))?;
                sign = 1;
                i = j;
                continue;
            }
            _ => {
                let mut j = i;
                while j < b.len() && !matches!(b[j], b'+' | b'-' | b' ' | b')') {
                    j += 1
                }
                if sym.is_some() || sign < 0 {
                    return Err(format!("expression {s}"));
                }
                sym = Some(s[i..j].to_string());
                i = j;
                continue;
            }
        }
        i += 1
    }
    Ok((sym, v))
}
fn operand(op: &str, a: &str) -> Result<Arg, String> {
    let a = a.trim();
    if a.is_empty() {
        return Ok(Arg::No);
    }
    if matches!(op, "pshs" | "puls" | "pshu" | "pulu") {
        let mut m = 0;
        for r in a.split(',') {
            m |= reg(r).ok_or(format!("register {r}"))?.bit()
        }
        return Ok(Arg::Regs(m));
    }
    if matches!(op, "tfr" | "exg") {
        let (x, y) = a.split_once(',').ok_or("two registers")?;
        return Ok(Arg::Pair(reg(x).ok_or("register")?, reg(y).ok_or("register")?));
    }
    if let Some(v) = a.strip_prefix('#') {
        let (s, v) = value(v)?;
        return Ok(match s { None => Arg::Imm(v), Some(s) => Arg::ImmSym(Sym::Name(s), v) });
    }
    // Distance between two labels, in jump tables.
    if op == "fdb" {
        let d = a.trim_end_matches("&65535").trim_matches(['(', ')']);
        if let Some((x, y)) = d.split_once('-')
            && !x.is_empty()
            && !x.starts_with('$')
            && x.parse::<i32>().is_err()
            && y.parse::<i32>().is_err()
        {
            return Ok(Arg::To(Sym::Name(format!("{x}-{y}"))));
        }
    }
    if op.starts_with('b') && op != "bita" && op != "bitb" || op == "jsr" && !a.contains([',', '[']) || op == "jmp" && !a.contains([',', '[']) || op == "fdb" && a.contains(|c: char| c.is_ascii_alphabetic() && !a.starts_with('$')) {
        let (s, v) = value(a)?;
        return Ok(match s { Some(s) if v == 0 => Arg::To(Sym::Name(s)), Some(s) => Arg::To(Sym::Name(format!("{s}+{v}"))), None => Arg::Imm(v) });
    }
    if matches!(op, "fcb" | "fdb") {
        return Ok(Arg::Imm(value(a)?.1));
    }
    let (ind, a) = match a.strip_prefix('[') { Some(x) => (true, x.trim_end_matches(']').trim()), None => (false, a) };
    if let Some(d) = a.strip_prefix('<') {
        let (s, v) = value(d)?;
        return Ok(match s { None => Arg::Dir(v), Some(s) => Arg::IxSym(R::Dp, Sym::Name(s), v) });
    }
    let Some((o, r)) = a.rsplit_once(',') else {
        let (s, v) = value(a.trim_start_matches('>'))?;
        let s = s.map_or(Sym::Abs, Sym::Name);
        return Ok(if ind { Arg::ExtInd(s, v) } else { Arg::Ext(s, v) });
    };
    let (o, r) = (o.trim(), r.trim());
    let n = |s: &str, c: char| s.chars().filter(|x| *x == c).count() as u8;
    if r.ends_with('+') {
        return Ok(Arg::Inc(reg(r.trim_end_matches('+')).ok_or("register")?, n(r, '+')));
    }
    if r.starts_with('-') {
        return Ok(Arg::Dec(reg(r.trim_start_matches('-')).ok_or("register")?, n(r, '-')));
    }
    let r = reg(r).ok_or(format!("register {r}"))?;
    if let Some(x @ (R::A | R::B | R::D)) = reg(o) {
        return Ok(if ind { Arg::IxRInd(r, x) } else { Arg::IxR(r, x) });
    }
    let (s, v) = if o.is_empty() { (None, 0) } else { value(o)? };
    Ok(match (s, ind) {
        (None, false) => Arg::Ix(r, v),
        (None, true) => Arg::IxInd(r, v),
        (Some(s), false) => Arg::IxSym(r, Sym::Name(s), v),
        _ => return Err(format!("operand {a}")),
    })
}
/// `1:` ... `1b`, `1f` become unique names; `scope` keeps routines apart.
pub fn parse(src: &str, scope: &str) -> Result<Vec<Item>, String> {
    let mut out = Vec::new();
    let mut seen: HashMap<String, usize> = HashMap::new();
    for (n, line) in src.lines().enumerate() {
        let line = line.split(';').next().unwrap();
        if line.trim().is_empty() || line.starts_with('*') || line.trim().starts_with('*') || line.starts_with('#') {
            continue;
        }
        let fail = |e: String| format!("line {}: {}: {e}", n + 1, line.trim());
        let mut rest = line;
        let head = line.split(|c: char| c.is_whitespace() || c == ':').next().unwrap_or("");
        if !line.starts_with(char::is_whitespace) && !head.is_empty() {
            rest = line[head.len()..].trim_start_matches(':');
            let l = rest.trim().to_ascii_lowercase();
            if let Some(v) = l.strip_prefix("equ") {
                let v = rest.trim()[rest.trim().len() - v.len()..].trim();
                if v.starts_with('*') { out.push(Item::Label(head.into())) } else { out.push(Item::Equ(head.into(), v.into())) }
                continue;
            }
            if l.starts_with("export") || l.starts_with("import") {
                continue;
            }
            if head.bytes().all(|b| b.is_ascii_digit()) {
                let k = seen.entry(head.into()).or_default();
                *k += 1;
                out.push(Item::Label(format!("{scope}.{head}.{k}")))
            } else {
                out.push(Item::Label(head.into()))
            }
        }
        let rest = rest.trim();
        if rest.is_empty() {
            continue;
        }
        let (op, a) = rest.split_once(char::is_whitespace).unwrap_or((rest, ""));
        let op = op.to_ascii_lowercase();
        if op.starts_with('.') || matches!(op.as_str(), "section" | "endsection" | "export" | "import") {
            continue;
        }
        // Long branches relax like the rest; so do the other spellings.
        let op = match op.as_str() {
            "lbsr" | "jbsr" => "bsr".into(),
            "jbra" | "jmp" if !a.contains([',', '[']) => "bra".into(),
            "jsr" if !a.contains([',', '[']) => "jsr".to_string(),
            o if o.starts_with("lb") && o != "lbsr" => o[1..].to_string(),
            o if o.starts_with("jb") => o[1..].to_string(),
            o => o.to_string(),
        };
        // A call of OS-9: swi2 and its number.
        if op == "os9" {
            out.push(Item::Ins(Ins::new("swi2", Arg::No)));
            out.push(Item::Ins(Ins::new("fcb", operand("fcb", a.trim()).map_err(&fail)?)));
            continue;
        }
        let name = intern(&op).ok_or_else(|| fail("unknown instruction".into()))?;
        // The operand ends at a blank, except in LLVM's "a, b".
        let a = a.trim();
        let mut a = a.replace(", ", ",");
        if let Some(k) = a.find(char::is_whitespace) {
            a.truncate(k)
        }
        if let Some((d, dir)) = a.split_at_checked(a.len().saturating_sub(1))
            && !d.is_empty()
            && d.bytes().all(|b| b.is_ascii_digit())
            && (dir == "f" || dir == "b")
        {
            let k = seen.get(d).copied().unwrap_or(0) + (dir == "f") as usize;
            out.push(Item::Ins(Ins::new(name, Arg::To(Sym::Name(format!("{scope}.{d}.{k}"))))));
            continue;
        }
        if op == "rmb" {
            out.push(Item::Skip(value(&a).map_err(&fail)?.1 as usize));
            continue;
        }
        if op == "fcb" || op == "fdb" {
            for x in a.split(',') {
                out.push(Item::Ins(Ins::new(name, operand(name, x).map_err(&fail)?)))
            }
            continue;
        }
        out.push(Item::Ins(Ins::new(name, operand(name, &a).map_err(&fail)?)))
    }
    Ok(out)
}
#[derive(Debug, Clone, Default)]
pub struct Obj {
    pub code: Vec<u8>,
    pub syms: HashMap<String, i32>,
    /// Address, bytes, text.
    pub lines: Vec<(u16, Vec<u8>, String)>,
}
/// Lay out and encode; branches take the short form when it reaches.
pub fn assemble(items: &[Item], org: u16, given: &HashMap<String, i32>) -> Result<Obj, String> {
    // Which branches are long so far.
    let mut long = vec![false; items.len()];
    let mut size = vec![0usize; items.len()];
    let mut syms = given.clone();
    for pass in 0..200 {
        let mut at = org as i32;
        let mut new = given.clone();
        // Where everything was in the layout that the symbols are from.
        let mut was = vec![0; items.len()];
        for (n, i) in items.iter().enumerate() {
            was[n] = at;
            match i {
                Item::Label(l) => {
                    new.insert(l.clone(), at);
                }
                Item::Equ(l, v) => {
                    if let Ok((s, v)) = value(v) {
                        let b = s.map_or(Some(0), |s| new.get(&s).copied());
                        if let Some(b) = b {
                            new.insert(l.clone(), b + v);
                        }
                    }
                }
                _ => (),
            }
            at += size[n] as i32
        }
        let done = pass > 2 && new == syms;
        syms = new;
        let missing = std::cell::RefCell::new(None);
        let rs = |s: &Sym| match s {
            Sym::Name(n) if n.contains('-') && !syms.contains_key(n) => {
                let (x, y) = n.split_once('-').unwrap();
                match (syms.get(x), syms.get(y)) {
                    (Some(x), Some(y)) => x - y,
                    _ => {
                        *missing.borrow_mut() = Some(n.clone());
                        0
                    }
                }
            }
            Sym::Name(n) => {
                let (b, o) = match n.rsplit_once('+') { Some((b, o)) => (b, o.parse().unwrap_or(0)), None => (n.as_str(), 0) };
                syms.get(b).copied().map(|v| v + o).unwrap_or_else(|| {
                    *missing.borrow_mut() = Some(n.clone());
                    org as i32
                })
            }
            _ => 0,
        };
        let mut obj = Obj::default();
        let mut at = org as i32;
        let mut changed = false;
        for (n, i) in items.iter().enumerate() {
            let bytes = match i {
                Item::Label(_) | Item::Equ(..) => vec![],
                Item::Skip(k) => vec![0; *k],
                Item::Ins(i) => {
                    if (i.is_branch() || i.op == "bsr" || i.op == "tail") && let Arg::To(s) = &i.arg {
                        let t = rs(s);
                        let d = t - (at + 2);
                        if pass > 1 && !(-128..128).contains(&(t - (was[n] + 2))) {
                            changed |= !long[n];
                            long[n] = true
                        }
                        let cond = crate::asm::CONDS.iter().find(|c| c.0 == i.op).map(|c| c.1);
                        if long[n] {
                            let mut v = match i.op { "bra" | "tail" => vec![0x16], "bsr" => vec![0x17], _ => vec![0x10, cond.unwrap()] };
                            let d = t - (at + v.len() as i32 + 2);
                            v.extend((d as u16).to_be_bytes());
                            v
                        } else {
                            vec![match i.op { "bra" | "tail" => 0x20, "bsr" => 0x8d, _ => cond.unwrap() }, d as u8]
                        }
                    } else {
                        let mut i = i.clone();
                        match i.arg {
                            // <symbol: direct page
                            Arg::IxSym(R::Dp, ref s, o) => i.arg = Arg::Dir(rs(s) + o),
                            // symbol,s with a constant symbol; symbol,pcr
                            Arg::IxSym(R::Pc, ref s, o) => {
                                let s = s.clone();
                                i.arg = Arg::ExtInd(s.clone(), o);
                                let (mut v, _) = encode(&i, &rs).ok_or(format!("cannot encode {}", crate::asm::text(&i)))?;
                                // [ext] and n,pcr have the same length; patch the postbyte.
                                let k = v.len() - 3;
                                v[k] = 0x8d;
                                let d = rs(&s) + o - (at + v.len() as i32);
                                let [h, l] = (d as u16).to_be_bytes();
                                v[k + 1] = h;
                                v[k + 2] = l;
                                at += v.len() as i32;
                                changed |= size[n] != v.len();
                                size[n] = v.len();
                                o_push(&mut obj.code, &mut obj.lines, at - v.len() as i32, v, crate::asm::text(&i));
                                continue;
                            }
                            Arg::IxSym(r, ref s, o) => i.arg = Arg::Ix(r, rs(s) + o),
                            _ => (),
                        }
                        encode(&i, &rs).ok_or(format!("cannot encode {}", crate::asm::text(&i)))?.0
                    }
                }
            };
            changed |= size[n] != bytes.len();
            size[n] = bytes.len();
            let l = bytes.len() as i32;
            if let Item::Ins(i) = i {
                o_push(&mut obj.code, &mut obj.lines, at, bytes, crate::asm::text(i));
            } else {
                if let Item::Label(l) = i {
                    obj.lines.push((at as u16, vec![], format!("{l}:")))
                }
                obj.code.extend(bytes);
            }
            at += l
        }
        if done && !changed {
            if let Some(m) = missing.into_inner() {
                return Err(format!("undefined symbol {m}"));
            }
            obj.syms = syms;
            return Ok(obj);
        }
    }
    Err("layout does not settle".into())
}
fn o_push(code: &mut Vec<u8>, lines: &mut Vec<(u16, Vec<u8>, String)>, at: i32, b: Vec<u8>, t: String) {
    code.extend(&b);
    lines.push((at as u16, b, t))
}
