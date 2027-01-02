//! What is written in assembly and the compiler written in ku puts into programs for NetBSD, as one file:
//! how many there are, and for each its name, how long it is (4 bytes), its bytes, and how many addresses are
//! in it; for each of these where it is (4 bytes) and the name of what is there. Names and numbers of things
//! are as in the files between the stages (self/common/src/save.ku).
use super::asm::{self, Item};
use super::build::routines;
use super::elf::RelKind;
use super::text;
use crate::project;

fn num(out: &mut Vec<u8>, n: usize) {
    if n < 128 { out.push(n as u8) } else { out.extend((n as u16 | 0x8000).to_be_bytes()) }
}
fn name(out: &mut Vec<u8>, n: &str) {
    num(out, n.len());
    out.extend(n.as_bytes())
}
pub fn file() -> Vec<u8> {
    let t = project::target("netbsd").unwrap();
    let mut all: Vec<(String, Vec<Item>)> = vec![];
    // The start of a program, by what main gives (1) and gets (2).
    for k in 0..4 {
        let lines: Vec<&str> = t.start.lines().filter_map(|l| match l.split_once('?') {
            Some(("args", l)) => (k & 2 != 0).then_some(l),
            Some(("code", l)) => (k & 1 != 0).then_some(l),
            Some(("none", l)) => (k & 1 == 0).then_some(l),
            _ => Some(l),
        }).collect();
        all.push((format!("start.{k}"), text::parse(&lines.join("\n"), "start").unwrap()))
    }
    for r in [include_str!("rt.s"), t.panic] { all.extend(routines(text::parse(r, "rt").unwrap())) }
    for (file, t) in [("os", include_str!("../../targets/netbsd/os.s")), ("catch", include_str!("../../self/common/src/catch.m68k.s"))] {
        // A routine begins with its name, which is no number.
        for l in t.lines().filter_map(|l| l.split_once(':')).map(|l| l.0).filter(|l| l.starts_with(|c: char| c.is_ascii_alphabetic()) && l.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')) {
            let n = format!("{file}.{l}");
            all.push((n.clone(), text::parse(&crate::modules::part(t, l).unwrap(), &n).unwrap()))
        }
    }
    let mut out = vec![];
    num(&mut out, all.len());
    for (n, items) in &all {
        let code = asm::assemble(items).unwrap_or_else(|e| panic!("{n}: {}", e.msg));
        name(&mut out, n);
        let mut bytes = code.bytes.clone();
        assert!(code.relocs.iter().all(|r| r.kind == RelKind::Abs32), "{n}");
        for r in &code.relocs { bytes[r.at as usize..][..4].copy_from_slice(&r.add.to_be_bytes()) }
        out.extend((bytes.len() as u32).to_be_bytes());
        out.extend(bytes);
        num(&mut out, code.relocs.len());
        for r in &code.relocs {
            out.extend(r.at.to_be_bytes());
            name(&mut out, &r.sym)
        }
    }
    out
}
