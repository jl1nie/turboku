//! The parts written in assembly that the compiler written in ku puts into programs, as
//! one file for each target. ku-asm writes the same form for the functions that a program has
//! in assembly (self/asm), and ku-link reads both (self/link/src/parts.ku).
//!
//!     how many parts there are
//!     where a program begins, and where it must end (words); how many bytes it has at least;
//!     where in the first part a program stops (a word)
//!     and for each part: its name, how many bytes it has and how many addresses are in these
//!     (words), for each of them where it is (a word) and of what (a byte), and the bytes
//!
//! Of what: a part, counted from 1; 255 is main. 240 and more are the names the linker makes, in the
//! order of `MADE`, and 224 and more the same, from behind the address on, and then one that is 0. What is to be added to an
//! address is in its place. The first part runs before main; for FUZIX it is the header, too.
use crate::asm::{Arg, Ins, Sym};
use crate::project::{Target, target};
use crate::text::{self, Item, MADE};
use std::collections::HashMap;
use std::rc::Rc;

const TEXT: &str = include_str!("../self/parts.s");
const ABSOLUTE: u8 = 240;
const FROM_HERE: u8 = 224;
const MAIN: u8 = 255;
/// What an interrupt calls, behind those of `MADE` and the 0.
const CALLED: [(&str, u8); 2] = [("irq!", ABSOLUTE + 8), ("firq!", ABSOLUTE + 9)];

/// What the compiler itself uses of other files: `os.sys`, and `catch` of the stages.
pub fn ours() -> Vec<(String, Rc<str>)> {
    let c = include_str!("../self/common/src/catch.s");
    let mut all = of_target(target("fuzix").unwrap());
    all.extend(functions("catch", c));
    all
}
/// The functions in assembly of the files that come with a target.
pub fn of_target(t: &Target) -> Vec<(String, Rc<str>)> {
    t.files.iter().filter_map(|f| f.0.strip_suffix(".s").map(|n| functions(n, f.1))).flatten().collect()
}
fn functions(file: &str, text: &str) -> Vec<(String, Rc<str>)> {
    text.lines().filter_map(crate::modules::label).map(|l| (format!("{file}.{l}"), crate::modules::part(text, &l).unwrap().into())).collect()
}
/// For FUZIX. `more`: functions written in assembly, by name.
pub fn file(more: &[(String, Rc<str>)]) -> Vec<u8> {
    file_for(target("fuzix").unwrap(), more)
}
pub fn file_for(t: &Target, more: &[(String, Rc<str>)]) -> Vec<u8> {
    let own = |n: &str| (n.to_string(), crate::modules::part(TEXT, n.trim_end_matches('.')).unwrap());
    let mut all = match t.name {
        "fuzix" => vec![own("start"), own("panic."), own("copy"), own("args"), own("over.")],
        // Here main may always be given no arguments: one that wants none does not look.
        _ => vec![("start".into(), plain(t.start)), ("panic.".into(), plain(&t.panic.replace("any?", ""))), own("copy"), own("irq."), own("firq."), own("over.")],
    };
    all.extend(crate::runtime::HELPERS.iter().map(|h| (h.0.to_string(), h.1.to_string())));
    all.extend(more.iter().map(|m| (m.0.clone(), m.1.to_string())));
    let names: Vec<&str> = all.iter().map(|a| a.0.as_str()).collect();
    let mut halt = 0;
    let parts: Vec<u8> = all.iter().enumerate().flat_map(|(i, (n, t))| {
        let items = text::parse(t, n).unwrap_or_else(|e| panic!("{n}: {e}"));
        let (p, stops) = part(n, items, &names);
        if i == 0 {
            halt = stops.unwrap()
        }
        p
    }).collect();
    let mut out = vec![all.len() as u8];
    for w in [t.org, t.top] { out.extend(w.to_be_bytes()) }
    out.push(t.least as u8);
    out.extend(halt.to_be_bytes());
    out.extend(parts);
    out
}
/// Of the lines that are there only for some programs (a word and `?` in front), those that
/// every program of the ku version has.
fn plain(text: &str) -> String {
    text.lines().filter_map(|l| match l.split_once('?') {
        Some(("args", l)) => Some(format!("{l}\n")),
        Some((k, _)) if !k.is_empty() && k.bytes().all(|b| b.is_ascii_lowercase()) => None,
        _ => Some(format!("{l}\n")),
    }).collect()
}
/// One part, and where `halt.` is in it. `names`: all of them.
pub fn part(name: &str, mut items: Vec<Item>, names: &[&str]) -> (Vec<u8>, Option<u16>) {
    for i in &mut items {
        // The other parts may be anywhere.
        if let Item::Ins(i @ Ins { op: "bsr" | "jsr", .. }) = i
            && let Arg::To(Sym::Name(s)) = &i.arg
            && (s == "main" || names.contains(&s.as_str()) || CALLED.iter().any(|c| c.0 == s.as_str()))
        {
            i.op = "jsr";
            i.arg = Arg::Ext(Sym::Name(s.clone()), 0)
        }
    }
    // Where the addresses are shows when what they are of moves by 256: then the high byte
    // changes, and no other. All else is so far away that no jump is a short one.
    const HERE: u16 = 0x2000;
    const THERE: i32 = 0x6000;
    let (bytes, syms) = made(name, &items, HERE, |_| THERE, names);
    let moved = |org: u16, of: Option<&str>| -> Vec<(usize, bool)> {
        let m = made(name, &items, org, |n| THERE + if Some(n) == of { 256 } else { 0 }, names).0;
        (0..bytes.len()).filter(|p| bytes[*p] != m[*p]).map(|p| (p, m[p] == bytes[p].wrapping_add(1))).collect()
    };
    let word = |p: usize| u16::from_be_bytes([bytes[p], bytes[p + 1]]);
    // With the place itself: what moves up is of this part, what moves down is counted from there.
    let itself = moved(HERE + 256, None);
    let mut open: Vec<(usize, u8, u16)> = itself.iter().filter(|m| m.1).map(|m| (m.0, names.iter().position(|n| *n == name).map_or(1, |p| p as u8 + 1), word(m.0) - HERE)).collect();
    let of = MADE.iter().enumerate().map(|(i, n)| (*n, i as u8 | ABSOLUTE)).chain([("main", MAIN)]).chain(CALLED).chain(names.iter().enumerate().map(|(i, n)| (*n, i as u8 + 1)));
    for (n, k) in of {
        for (p, _) in moved(HERE, Some(n)) {
            if itself.contains(&(p, false)) {
                assert!(k >= ABSOLUTE && k != MAIN, "{name}: {n} is too far away for this");
                open.push((p, k - ABSOLUTE + FROM_HERE, word(p).wrapping_sub(THERE as u16).wrapping_add(HERE + p as u16 + 2)))
            } else { open.push((p, k, word(p).wrapping_sub(THERE as u16))) }
        }
    }
    // A place outside of the program, from here.
    for (p, up) in itself {
        if !up && !open.iter().any(|o| o.0 == p) {
            open.push((p, FROM_HERE + MADE.len() as u8, word(p).wrapping_add(HERE + p as u16 + 2)))
        }
    }
    open.sort();
    let mut code = bytes.clone();
    for (p, _, v) in &open { code[*p..p + 2].copy_from_slice(&v.to_be_bytes()) }
    let mut out = vec![name.len() as u8];
    out.extend(name.as_bytes());
    out.extend((code.len() as u16).to_be_bytes());
    out.extend((open.len() as u16).to_be_bytes());
    for (p, k, _) in open {
        out.extend((p as u16).to_be_bytes());
        out.push(k)
    }
    out.extend(code);
    (out, syms.get("halt.").filter(|a| **a != THERE).map(|a| *a as u16 - HERE))
}
fn made(name: &str, items: &[Item], org: u16, at: impl Fn(&str) -> i32, names: &[&str]) -> (Vec<u8>, HashMap<String, i32>) {
    let given = names.iter().chain(&["main"]).chain(&MADE).chain(CALLED.iter().map(|c| &c.0)).map(|n| (n.to_string(), at(n))).collect();
    let o = text::assemble(items, org, &given).unwrap_or_else(|e| panic!("{name}: {e}"));
    (o.code, o.syms)
}
