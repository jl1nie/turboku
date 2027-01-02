//! Put functions, routines and data together: a flat image at a fixed address.
use crate::asm::{Arg, Ins, Sym};
use crate::codegen::{self, Options, Pass};
use crate::ir::{Base, Datum, K, Program, S, each_ex, each_s};
use crate::project::{STOP, Target};
use crate::text::{self, Item, Obj};
use crate::{Res, err, peephole, runtime};
use std::collections::HashMap;

#[derive(Debug, Clone)]
pub struct Image {
    pub org: u16,
    /// Start-up code (only with main), functions, routines, constants, variables with a value.
    pub code: Vec<u8>,
    pub syms: HashMap<String, u16>,
    /// Zeroed variables follow the code.
    pub bss: (u16, u16),
    pub listing: Vec<(u16, Vec<u8>, String)>,
    /// Bytes of each function and routine.
    pub sizes: Vec<(String, usize)>,
    pub abis: HashMap<String, codegen::Abi>,
    pub stack: crate::stack::Need,
}
/// What runs first, and the functions to start from: only what they reach is put in.
pub struct Start<'a> {
    pub target: &'static Target,
    /// The target's own start, or STOP. Lines that begin with `args?`, `code?` or `none?`
    /// are there only when main takes arguments, gives a number, or gives none.
    pub code: &'static str,
    pub roots: &'a [String],
}
/// A program; without `main` every function is kept and nothing is started.
pub fn build(p: &Program, o: &Options, t: &'static Target) -> Res<Image> {
    if p.funcs.iter().any(|f| f.name == "main") {
        return build_for(p, o, &Start { target: t, code: t.start, roots: &["main".into()] });
    }
    build_for(p, o, &Start { target: t, code: STOP, roots: &p.funcs.iter().map(|f| f.name.clone()).collect::<Vec<_>>() })
}
/// Functions, variables and strings that the roots reach.
pub fn reach(p: &Program, roots: &[String]) -> [Vec<bool>; 3] {
    let mut on = [vec![false; p.funcs.len()], vec![false; p.globals.len()], vec![false; p.strs.len()]];
    let mut todo: Vec<(usize, usize)> = p.funcs.iter().enumerate().filter(|f| roots.contains(&f.1.name)).map(|f| (0, f.0)).collect();
    while let Some((k, n)) = todo.pop() {
        if std::mem::replace(&mut on[k][n], true) {
            continue;
        }
        if k == 1 {
            todo.extend(p.globals[n].init.iter().flatten().filter_map(|d| match d {
                Datum::Str(s) => Some((2, *s)),
                Datum::Func(f) => Some((0, *f)),
                Datum::Byte(_) => None,
            }))
        }
        if k != 0 {
            continue;
        }
        let b = &p.funcs[n].body;
        each_ex(b, &mut |e| {
            e.any(&mut |e| {
                match &e.k {
                    K::Call(f, _) if *f < p.funcs.len() => todo.push((0, *f)),
                    K::Addr(Base::Func(f), _) => todo.push((0, *f)),
                    K::Addr(Base::Global(g), _) => todo.push((1, *g)),
                    K::Addr(Base::Str(s), _) => todo.push((2, *s)),
                    _ => (),
                }
                false
            });
        });
        each_s(b, &mut |s| {
            if let S::CallE(f, ..) = s
                && *f < p.funcs.len()
            {
                todo.push((0, *f))
            }
        })
    }
    on
}
pub fn build_for(p: &Program, o: &Options, start: &Start) -> Res<Image> {
    // What is started is also called by interrupts.
    let main = start.roots.iter().any(|r| r == "main");
    let roots: Vec<String> = start.roots.iter().chain(p.handlers.iter().filter(|_| main).map(|h| &h.1)).cloned().collect();
    let inlined;
    let p = if o.inline != codegen::Inline::Off {
        inlined = crate::inline::program(p, &reach(p, &roots)[0], &roots, o);
        &inlined
    } else {
        p
    };
    let [funcs, globals, strs] = reach(p, &roots);
    // Those that an interrupt calls, in a program that is started.
    let handler = |n: &str| p.handlers.iter().find(|h| h.1 == n).map(|h| h.0.as_str());
    let has = |k: &str| p.handlers.iter().any(|h| h.0 == k);
    // Lines for some programs only.
    let lines = |text: &'static str| -> String {
        text.lines().filter_map(|l| match l.split_once('?') {
            Some((k @ ("irq" | "firq"), l)) => p.handlers.iter().find(|h| h.0 == k).map(|h| format!("{}\n", l.replace("HANDLER", &h.1))),
            Some(("any", l)) => (!p.handlers.is_empty()).then(|| format!("{l}\n")),
            _ => Some(format!("{l}\n")),
        }).collect()
    };
    let abis: Vec<_> = p.funcs.iter().map(codegen::abi).chain(p.sigs.iter().map(codegen::abi_of)).collect();
    let name = |s: &Sym| -> Sym {
        Sym::Name(match s {
            Sym::Global(g) => p.globals[*g].name.clone(),
            Sym::Str(n) => format!("str.{n}"),
            Sym::Func(f) => p.funcs[*f].name.clone(),
            Sym::Help(n) => n.to_string(),
            s => return s.clone(),
        })
    };
    let org = o.org.unwrap_or(start.target.org);
    let main = p.funcs.iter().find(|f| f.name == "main");
    let code = lines(start.code);
    let begin: Vec<&str> = code.lines().filter_map(|l| match l.split_once('?') {
        Some(("args", l)) => main.is_some_and(|m| !m.params.is_empty()).then_some(l),
        Some(("code", l)) => main.is_some_and(|m| m.ret_w != 0).then_some(l),
        Some(("none", l)) => main.is_some_and(|m| m.ret_w == 0).then_some(l),
        _ => Some(l),
    }).collect();
    let mut items: Vec<Item> = text::parse(&begin.join("\n"), "start").unwrap();
    let mut help: Vec<&'static str> = Vec::new();
    let mut names = Vec::new();
    for (n, f) in p.funcs.iter().enumerate().filter(|f| funcs[f.0]) {
        if let Some(t) = &f.text {
            if f.name.starts_with(crate::modules::ATOMIC) {
                continue;
            }
            let bad = |e: String| Err(crate::Error { line: 0, msg: format!("the assembly text of {}: {e}", f.name), file: None, more: vec![], rule: None });
            let t = match text::parse(t, &f.name) {
                Ok(t) => t,
                Err(e) => return bad(e),
            };
            // It stands alone, but for the names the linker makes.
            for i in &t {
                if let Item::Ins(i) = i
                    && let Arg::To(Sym::Name(s)) | Arg::ImmSym(Sym::Name(s), _) | Arg::Ext(Sym::Name(s), _) | Arg::ExtInd(Sym::Name(s), _) | Arg::IxSym(_, Sym::Name(s), _) = &i.arg
                    && !t.iter().any(|x| matches!(x, Item::Label(l) | Item::Equ(l, _) if l == s))
                    && !["start.", "halt.", "bss.", "end.", "need.", "asks.", "limit."].contains(&s.as_str())
                {
                    return bad(format!("'{s}' is not known there"));
                }
            }
            items.push(Item::Label(f.name.clone()));
            names.push(f.name.clone());
            items.extend(t);
            continue;
        }
        let c = codegen::function(p, &abis, n, o);
        let ins = peephole::finish(&c, &|f| abis[f].args.iter().any(|a| a.1 == Pass::Stack));
        let ins = if let Some(h) = handler(&f.name) { interrupt(ins, h, has("firq")) } else { ins };
        items.push(Item::Label(f.name.clone()));
        names.push(f.name.clone());
        for mut i in ins {
            // So short that they stand where they are called.
            if let ("bsr" | "jsr" | "tail", Arg::To(Sym::Func(g))) = (i.op, &i.arg)
                && p.funcs[*g].name.starts_with(crate::modules::ATOMIC)
            {
                let back = i.op == "tail";
                items.extend(text::parse(p.funcs[*g].text.as_ref().unwrap(), "atomic").unwrap().into_iter().filter(|x| back || !matches!(x, Item::Ins(i) if i.op == "rts")));
                continue;
            }
            if let Arg::To(Sym::Help(h)) = &i.arg
                && !help.contains(h)
            {
                help.push(h)
            }
            let local = |s: &Sym| match s {
                Sym::Label(l) => Sym::Name(format!("{}.{l}", f.name)),
                s => name(s),
            };
            i.arg = match i.arg {
                Arg::To(s) => Arg::To(local(&s)),
                Arg::ImmSym(s, o) => Arg::ImmSym(local(&s), o),
                Arg::Ext(s, o) if s != Sym::Abs => Arg::Ext(local(&s), o),
                Arg::ExtInd(s, o) if s != Sym::Abs => Arg::ExtInd(local(&s), o),
                a => a,
            };
            if i.op == "label" {
                let Arg::To(Sym::Name(l)) = i.arg else { unreachable!() };
                items.push(Item::Label(l))
            } else {
                items.push(Item::Ins(i))
            }
        }
    }
    // Routines that other routines call.
    let panic = lines(start.target.panic);
    let text_of = |h: &str| if h == "panic." { panic.as_str() } else { runtime::HELPERS.iter().find(|x| x.0 == h).unwrap().1 };
    let mut k = 0;
    while k < help.len() {
        let t = text_of(help[k]);
        for n in runtime::HELPERS.iter().map(|h| &h.0).chain(&["panic."]) {
            if t.split_whitespace().any(|w| w == *n) && !help.contains(n) {
                help.push(n)
            }
        }
        k += 1
    }
    for h in &help {
        let t = text_of(h);
        if *h != "panic." {
            items.push(Item::Label(h.to_string()))
        }
        names.push(h.to_string());
        items.extend(text::parse(t, h).unwrap_or_else(|e| panic!("{h}: {e}")))
    }
    // Functions that variables hold, and how much comes behind the code.
    let used = || p.globals.iter().enumerate().filter(|g| globals[g.0]).map(|g| g.1);
    let values: Vec<&str> = used().flat_map(|g| g.init.iter().flatten()).filter_map(|d| if let Datum::Func(f) = d { Some(p.funcs[*f].name.as_str()) } else { None }).collect();
    let rest = used().map(|g| g.size as u32).sum::<u32>() + p.strs.iter().enumerate().filter(|s| strs[s.0]).map(|s| s.1.len() as u32 + 1).sum::<u32>();
    let hit = |k: &str| p.handlers.iter().filter(|_| main.is_some()).find(|h| h.0 == k).map(|h| h.1.as_str());
    let hits = crate::stack::Hits { irq: hit("irq"), firq: hit("firq") };
    let stack = crate::stack::guard(&mut items, &mut names, &values, &hits, &panic, start.target, rest);
    // Names with a dot at the end cannot be a program's own.
    names.push("const.".into());
    items.push(Item::Label("const.".into()));
    for (n, s) in p.strs.iter().enumerate().filter(|s| strs[s.0]) {
        items.push(Item::Label(format!("str.{n}")));
        for b in s.iter().chain(&[0]) {
            items.push(Item::Ins(Ins::new("fcb", Arg::Imm(*b as i32))))
        }
    }
    for (_, g) in p.globals.iter().enumerate().filter(|g| globals[g.0]) {
        if let Some(v) = &g.init {
            items.push(Item::Label(g.name.clone()));
            for d in v {
                items.push(Item::Ins(match d {
                    Datum::Byte(b) => Ins::new("fcb", Arg::Imm(*b as i32)),
                    Datum::Str(s) => Ins::new("fdb", Arg::To(Sym::Name(format!("str.{s}")))),
                    Datum::Func(f) => Ins::new("fdb", Arg::To(Sym::Name(p.funcs[*f].name.clone()))),
                }))
            }
        }
    }
    let last = items.len();
    items.push(Item::Label("bss.".into()));
    // Zeroed variables take addresses, not bytes.
    let mut off = 0;
    for (_, g) in p.globals.iter().enumerate().filter(|g| globals[g.0]) {
        if g.init.is_none() {
            items.push(Item::Equ(g.name.clone(), format!("bss.+{off}")));
            off += g.size
        }
    }
    items.push(Item::Equ("end.".into(), format!("bss.+{off}")));
    let mut made = text::assemble(&items, org, &HashMap::new());
    if let Ok(m) = &made
        && m.code.len() < start.target.least
    {
        items.insert(last, Item::Skip(start.target.least - m.code.len()));
        made = text::assemble(&items, org, &HashMap::new())
    }
    let Obj { code, syms, lines } = match made {
        Ok(o) => o,
        Err(e) => return err(0, format!("internal: {e}")),
    };
    let end = org as u32 + code.len() as u32 + off;
    if end > start.target.top as u32 {
        return err(0, format!("the program needs memory up to ${end:x}, and there is room up to ${:x}", start.target.top));
    }
    if end + stack.main as u32 > start.target.high as u32 {
        return err(0, format!("the program needs memory up to ${end:x} and {} bytes of stack, and there is room up to ${:x}", stack.main, start.target.high));
    }
    let at = |n: &str| syms[n] as usize;
    let sizes = names.windows(2).map(|w| (w[0].clone(), at(&w[1]) - at(&w[0]))).collect();
    let b = syms["bss."] as u16;
    Ok(Image {
        org, code, bss: (b, off as u16), listing: lines, sizes, stack,
        syms: syms.into_iter().map(|(k, v)| (k, v as u16)).collect(),
        abis: p.funcs.iter().map(|f| f.name.clone()).zip(abis).collect(),
    })
}
/// A function that an interrupt calls goes back with `rti`. For an IRQ the processor has put all registers away, for a
/// FIRQ only where it was and CC: the others that a function may change are put away here. An IRQ leaves a FIRQ on.
fn interrupt(ins: Vec<Ins>, word: &str, firq: bool) -> Vec<Ins> {
    const DX: u8 = 2 | 4 | 16;
    let fast = word == "firq";
    let mut out = vec![];
    if fast {
        out.push(Ins::new("pshs", Arg::Regs(DX)))
    } else if firq {
        out.push(Ins::new("orcc", Arg::Imm(0x40)))
    }
    for mut i in ins {
        let ends = match (i.op, &i.arg) {
            ("rts", _) => true,
            ("puls", Arg::Regs(m)) if m & 128 != 0 => {
                out.push(Ins { arg: Arg::Regs(m & 127), ..i.clone() });
                true
            }
            ("tail", _) => {
                i.op = "bsr";
                out.push(i.clone());
                true
            }
            _ => false,
        };
        if !ends {
            out.push(i);
            continue;
        }
        if fast {
            out.push(Ins::new("puls", Arg::Regs(DX)))
        }
        out.push(Ins::new("rti", Arg::No))
    }
    out
}
impl Image {
    /// A finished FUZIX program, as its file has it.
    pub fn fuzix(code: Vec<u8>) -> Image {
        let org = (code.get(4).copied().unwrap_or(1) as u16) << 8;
        Image { org, bss: (org + code.len() as u16, 0), code, syms: HashMap::new(), listing: vec![], sizes: vec![], abis: HashMap::new(), stack: Default::default() }
    }
    /// Bytes of code, without constants and variables.
    pub fn code_bytes(&self) -> usize {
        self.sizes.iter().map(|s| s.1).sum()
    }
    pub fn list(&self) -> String {
        let mut s = String::new();
        for (a, b, t) in &self.listing {
            let h: String = b.iter().map(|b| format!("{b:02x}")).collect();
            if b.is_empty() { s += &format!("{a:04x}            {t}\n") } else { s += &format!("{a:04x} {h:<10} {t}\n") }
        }
        s
    }
}
