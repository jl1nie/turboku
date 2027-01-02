//! A program for NetBSD/m68k out of its functions: only what the start reaches is put in. Each
//! function, routine and variable is an object of its own, and `elf` puts them together.
use super::asm::{self, Item};
use super::code::{Func, text_name};
use super::elf::{self, Link, Object, RelKind, Reloc, Sect, Symbol};
use super::text;
use crate::ir::{Datum, Program};
use crate::project::Target;
use crate::{Res, err};
use std::collections::{BTreeMap, HashMap, HashSet};

/// A finished executable.
#[derive(Debug, Clone)]
pub struct Image {
    pub elf: Vec<u8>,
    /// Bytes of code of each function and routine.
    pub sizes: Vec<(String, usize)>,
    /// The code as a text for `as`, each branch with the length it got.
    pub listing: String,
    /// Bytes of constants, of variables with a value, and of those without.
    pub data: [usize; 3],
}
/// Starts at a function: `main`, or a test, whose answer is what the program ends with.
pub fn build(p: &Program, funcs: &[Func], t: &'static Target, main: &str) -> Res<Image> {
    let Some(m) = p.funcs.iter().find(|f| f.name == main) else { return err(0, format!("there is no fn '{main}'")) };
    let start: Vec<String> = t.start.lines().filter_map(|l| match l.split_once('?') {
        Some(("args", l)) => (!m.params.is_empty()).then_some(l),
        Some(("code", l)) => (m.ret_w != 0).then_some(l),
        Some(("none", l)) => (m.ret_w == 0).then_some(l),
        _ => Some(l),
    }).map(|l| l.to_string()).collect();
    // Everything with a name.
    let mut code: HashMap<String, Vec<Item>> = funcs.iter().map(|f| (f.name.clone(), f.items.clone())).collect();
    for f in &p.funcs {
        if let Some(t) = &f.text {
            let bad = |e: String| crate::Error { line: 0, msg: format!("the assembly text of {}: {e}", f.name), file: None, more: vec![], rule: None };
            code.insert(f.name.clone(), text::parse(t, &f.name).map_err(bad)?);
        }
    }
    for t in [include_str!("rt.s"), t.panic] {
        code.extend(routines(text::parse(t, "rt").map_err(|e| crate::Error { line: 0, msg: format!("internal: {e}"), file: None, more: vec![], rule: None })?))
    }
    let mut first = text::parse(&start.join("\n"), "start").unwrap();
    for i in &mut first {
        if let Item::Ins(i) = i {
            for a in &mut i.args {
                if let asm::Arg::Sym(s, _) = a && s == "main" { *s = main.into() }
            }
        }
    }
    code.insert("_start".into(), first);
    let strs: HashMap<String, usize> = (0..p.strs.len()).map(|n| (text_name(n), n)).collect();
    let vars: HashMap<&str, usize> = p.globals.iter().enumerate().map(|(n, g)| (g.name.as_str(), n)).collect();

    let (mut out, mut sizes, mut listing) = (vec![], vec![], String::new());
    let mut seen: HashSet<String> = HashSet::new();
    let mut todo = vec!["_start".to_string()];
    let mut data: BTreeMap<(u8, usize), Object> = BTreeMap::new();
    while let Some(n) = todo.pop() {
        if !seen.insert(n.clone()) {
            continue;
        }
        if let Some(items) = code.get(&n) {
            let mut all = vec![Item::Label(n.clone())];
            all.extend_from_slice(items);
            let done = asm::assemble(&all).map_err(|e| crate::Error { msg: format!("internal: {n}: {}", e.msg), ..e })?;
            todo.extend(done.relocs.iter().rev().filter(|r| !done.labels.contains_key(&r.sym)).map(|r| r.sym.clone()));
            sizes.push((n.clone(), done.bytes.len()));
            listing += &asm::text(&done.items);
            out.push(Object::from_code(&done, &[&n]))
        } else if let Some(&s) = strs.get(&n) {
            let bytes: Vec<u8> = p.strs[s].iter().copied().chain([0]).collect();
            data.insert((0, s), one(&n, Sect::Rodata, bytes.len()).with(bytes, vec![]));
        } else if let Some(&g) = vars.get(n.as_str()) {
            let g_ = &p.globals[g];
            let o = one(&n, if g_.init.is_some() { Sect::Data } else { Sect::Bss }, g_.size as usize);
            data.insert((1, g), match &g_.init {
                None => o,
                Some(v) => {
                    let (mut bytes, mut relocs) = (vec![], vec![]);
                    for d in v {
                        let sym = match d {
                            Datum::Byte(b) => {
                                bytes.push(*b);
                                continue;
                            }
                            Datum::Str(s) => text_name(*s),
                            Datum::Func(f) => p.funcs[*f].name.clone(),
                        };
                        todo.push(sym.clone());
                        relocs.push(Reloc { at: bytes.len() as u32, kind: RelKind::Abs32, sym, add: 0 });
                        bytes.extend([0; 4])
                    }
                    o.with(bytes, relocs)
                }
            });
        } else if !matches!(n.as_str(), "_etext" | "_edata" | "_end" | "end") {
            return err(0, format!("'{n}' is not known, and the assembly text of a function asks for it"));
        }
    }
    let code: usize = sizes.iter().map(|s| s.1).sum();
    out.extend(data.into_values());
    let size = |f: fn(&Object) -> usize| out.iter().map(f).sum();
    let data = [size(|o| o.rodata.len()), size(|o| o.data.len()), size(|o| o.bss as usize)];
    if code + data.iter().sum::<usize>() > 0x7000_0000 {
        return err(0, "the program is larger than the memory");
    }
    Ok(Image { elf: elf::executable(&out, &Link::default())?, sizes, listing, data })
}
fn one(name: &str, sect: Sect, size: usize) -> Object {
    let symbols = vec![Symbol { name: name.into(), sect, value: 0, size: size as u32, global: true, func: false }];
    Object { bss: if sect == Sect::Bss { size as u32 } else { 0 }, symbols, ..Default::default() }
}
impl Object {
    fn with(mut self, bytes: Vec<u8>, relocs: Vec<Reloc>) -> Object {
        if self.symbols[0].sect == Sect::Data {
            (self.data, self.relocs[2]) = (bytes, relocs)
        } else {
            (self.rodata, self.relocs[1]) = (bytes, relocs)
        }
        self
    }
}
/// A text with more than one routine. A name with a dot at the end begins one.
pub fn routines(items: Vec<Item>) -> Vec<(String, Vec<Item>)> {
    let mut out: Vec<(String, Vec<Item>)> = vec![];
    for i in items {
        match i {
            Item::Label(l) if l.ends_with('.') => out.push((l, vec![])),
            i => out.last_mut().unwrap().1.push(i),
        }
    }
    out
}
