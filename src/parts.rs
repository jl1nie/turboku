//! The parts written in assembly that the compiler written in ku puts into programs, as
//! one file: see self/src/out.ku for its form.
use crate::asm::{Arg, Ins, Sym};
use crate::text::{self, Item};
use std::collections::HashMap;

const TEXT: &str = include_str!("../self/parts.s");

/// What the compiler itself uses of other files: `os.sys`, and `catch` of the stages.
pub fn ours() -> Vec<(String, std::rc::Rc<str>)> {
    let part = |t: &str, n: &str| crate::modules::part(t, n).unwrap().into();
    let (os, c) = (include_str!("../targets/fuzix/os.s"), include_str!("../self/common/src/catch.s"));
    vec![("os.need".into(), "".into()), ("os.floor".into(), "".into()), ("os.sys".into(), part(os, "sys")), ("catch.keep".into(), part(c, "keep")), ("catch.back".into(), part(c, "back"))]
}
/// `more`: functions written in assembly, by name.
pub fn file(more: &[(String, std::rc::Rc<str>)]) -> Vec<u8> {
    let mut all: Vec<(String, String)> = vec![];
    for n in ["start", "panic.", "copy", "args"] {
        all.push((n.into(), crate::modules::part(TEXT, n.trim_end_matches('.')).unwrap()))
    }
    all.extend(crate::runtime::HELPERS.iter().map(|h| (h.0.to_string(), h.1.to_string())));
    // Programs of the compiler in ku do not look at the stack yet, and nothing is known of it: see stack.rs.
    all.extend(more.iter().map(|m| (m.0.clone(), match m.0.as_str() {
        "os.need" => " clra\n clrb\n rts".into(),
        "os.floor" => " rts".into(),
        _ => m.1.to_string()
    })));
    let mut out = vec![all.len() as u8];
    let names: Vec<&str> = all.iter().map(|a| a.0.as_str()).collect();
    for (n, t) in &all {
        out.push(n.len() as u8);
        out.extend(n.as_bytes());
        let mut items = text::parse(t, n).unwrap_or_else(|e| panic!("{n}: {e}"));
        let mut to: Vec<String> = vec![];
        for i in &mut items {
            if let Item::Ins(i @ Ins { op: "bsr" | "jsr", .. }) = i
                && let Arg::To(Sym::Name(s)) = &i.arg
                && (s == "main" || names.contains(&s.as_str()))
            {
                to.push(s.clone());
                i.op = "jsr";
                i.arg = Arg::Ext(Sym::Name(s.clone()), 0)
            }
        }
        // Where the addresses are shows when they change.
        let code = |a: i32| {
            let given: HashMap<String, i32> = names.iter().chain(&["main"]).map(|n| (n.to_string(), a)).collect();
            text::assemble(&items, 0, &given).unwrap_or_else(|e| panic!("{n}: {e}")).code
        };
        let (zero, other) = (code(0), code(0x7f7f));
        let at: Vec<usize> = (0..zero.len() - 1).filter(|p| zero[*p] != other[*p] && other[*p] == 0x7f).step_by(2).collect();
        assert_eq!(at.len(), to.len(), "{n}");
        out.extend((zero.len() as u16).to_be_bytes());
        out.push(at.len() as u8);
        for (a, t) in at.iter().zip(&to) {
            out.extend((*a as u16).to_be_bytes());
            out.push(names.iter().position(|n| n == t).map_or(255, |p| p as u8 + 1))
        }
        out.extend(zero)
    }
    out
}
