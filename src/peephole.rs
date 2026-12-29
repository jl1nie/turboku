//! Clean-up on instructions: unused results, pointer steps, jumps. Then the stack frame.
use crate::asm::{self, Arg, Ins, MemUse, NZV, R, Sym, X, Y, U, fx};
use crate::codegen::Code;
use std::collections::HashMap;

/// Slots beyond this count as always needed.
const SLOTS: usize = 256;
#[derive(Clone, Copy, PartialEq, Default)]
struct Live {
    regs: u16,
    slots: [u64; SLOTS / 64],
}
impl Live {
    fn has(&self, s: usize) -> bool {
        s >= SLOTS || self.slots[s / 64] >> (s % 64) & 1 != 0
    }
    fn join(&mut self, o: &Live) {
        self.regs |= o.regs;
        for (a, b) in self.slots.iter_mut().zip(&o.slots) {
            *a |= b
        }
    }
}
fn slot_of(i: &Ins) -> Option<(usize, i32)> {
    match i.arg {
        Arg::Slot(s, o) | Arg::SlotInd(s, o) => Some((s, o)),
        _ => None,
    }
}
fn width(i: &Ins) -> u32 {
    if matches!(i.op, "std" | "stx" | "sty" | "stu" | "sts") { 2 } else { 1 }
}
/// What one instruction does to the set of live things.
#[derive(Clone, Copy)]
struct Step {
    defs: u16,
    uses: u16,
    /// Slot and whether it is needed (or overwritten).
    slot: Option<(u16, bool)>,
    ends: bool,
    /// Position of a branch target.
    to: Option<u32>,
}
fn step(c: &Code, i: &Ins, pos: &HashMap<usize, usize>) -> Step {
    let f = fx(i);
    // Calls and exits carry the registers they need.
    let uses = if matches!(i.op, "ret" | "bsr" | "jsr" | "tail") { i.succ[0] as u16 } else { f.uses };
    let slot = slot_of(i).filter(|(s, _)| *s < SLOTS && !c.slots[*s].taken).and_then(|(s, o)| {
        if matches!(i.arg, Arg::SlotInd(..)) || i.op.starts_with("lea") || matches!(f.mem, MemUse::Read | MemUse::Both) {
            Some((s as u16, true))
        } else if f.mem == MemUse::Write && o == 0 && (c.slots[s].name == "tmp" || width(i) == c.slots[s].size) {
            Some((s as u16, false))
        } else {
            None
        }
    });
    let to = if i.is_branch() { i.target().map(|t| pos[&t] as u32) } else { None };
    Step { defs: f.defs, uses, slot, ends: i.ends(), to }
}
/// Registers and slots needed after each instruction.
fn liveness(c: &Code) -> Vec<Live> {
    let n = c.ins.len();
    let pos: HashMap<usize, usize> = c.ins.iter().enumerate().filter_map(|(k, i)| i.is_label().map(|l| (l, k))).collect();
    let steps: Vec<Step> = c.ins.iter().map(|i| step(c, i, &pos)).collect();
    let mut inn = vec![Live::default(); n + 1];
    let mut out = vec![Live::default(); n];
    loop {
        let mut again = false;
        for k in (0..n).rev() {
            let s = &steps[k];
            let mut l = if s.ends { Live::default() } else { inn[k + 1] };
            if let Some(t) = s.to {
                l.join(&inn[t as usize])
            }
            if c.ins[k].op == "jmp" {
                for t in &c.ins[k].succ {
                    l.join(&inn[pos[t]])
                }
            }
            out[k] = l;
            l.regs = l.regs & !s.defs | s.uses;
            if let Some((s, on)) = s.slot {
                let (w, b) = (s as usize / 64, 1u64 << (s % 64));
                if on { l.slots[w] |= b } else { l.slots[w] &= !b }
            }
            if l != inn[k] {
                inn[k] = l;
                again = true
            }
        }
        if !again {
            return out;
        }
    }
}
pub fn run(c: &mut Code) {
    for _ in 0..12 {
        while jumps(c) | dead(c) {}
        if !zeros(c) && !steps(c) && !indirect(c) {
            break;
        }
    }
}
fn dead(c: &mut Code) -> bool {
    let live = liveness(c);
    let mut keep = vec![true; c.ins.len()];
    for (k, i) in c.ins.iter().enumerate() {
        let f = fx(i);
        if f.keep || i.op == "fdb" {
            continue;
        }
        let l = &live[k];
        if f.defs & l.regs != 0 {
            continue;
        }
        let gone = match f.mem {
            MemUse::None => true,
            // Behind a pointer there may be a device.
            MemUse::Read => !matches!(i.arg, Arg::Ix(r, _) | Arg::IxR(r, _) if r != R::S) && !matches!(i.arg, Arg::IxInd(..) | Arg::IxRInd(..) | Arg::ExtInd(..) | Arg::SlotInd(..)),
            MemUse::Write | MemUse::Both => match i.arg {
                Arg::Slot(s, _) => !c.slots[s].taken && !l.has(s),
                _ => false,
            },
        };
        if gone {
            keep[k] = false
        }
    }
    // A store that only served to set the flags.
    let mut hit = false;
    for k in 0..c.ins.len() {
        if keep[k]
            && let Arg::Slot(s, _) = c.ins[k].arg
            && !c.slots[s].taken
            && !live[k].has(s)
            && live[k].regs & asm::C == 0
        {
            let new = match c.ins[k].op { "stb" => ("tstb", Arg::No), "std" => ("subd", Arg::Imm(0)), _ => continue };
            (c.ins[k].op, c.ins[k].arg) = new;
            hit = true
        }
    }
    // A reload of what was just stored, or a store of what was just loaded.
    for k in 1..c.ins.len() {
        let (a, b) = (&c.ins[k - 1], &c.ins[k]);
        if keep[k] && keep[k - 1] && a.op.starts_with("st") && b.op.starts_with("ld") && a.op[2..] == b.op[2..] && a.arg == b.arg && matches!(a.arg, Arg::Slot(..)) {
            keep[k] = false
        }
    }
    let n = c.ins.len();
    let mut it = keep.iter();
    c.ins.retain(|_| *it.next().unwrap());
    hit || c.ins.len() != n
}
/// A pointer that is compared with 0: loading it has told that already, and `leax ,r` does too.
fn zeros(c: &mut Code) -> bool {
    let live = liveness(c);
    let mut gone = vec![false; c.ins.len()];
    let mut hit = false;
    for k in 1..c.ins.len().saturating_sub(1) {
        let i = &c.ins[k];
        let (r, two) = match (i.op, &i.arg) {
            ("tfr", Arg::Pair(r @ (R::X | R::Y | R::U), R::D)) if c.ins[k + 1].op == "subd" && c.ins[k + 1].arg == Arg::Imm(0) => (*r, true),
            ("cmpx", Arg::Imm(0)) => (R::X, false),
            ("cmpy", Arg::Imm(0)) => (R::Y, false),
            ("cmpu", Arg::Imm(0)) => (R::U, false),
            _ => continue,
        };
        let j = k + 1 + two as usize;
        // Only whether it is 0 may be asked.
        if j >= c.ins.len() || !matches!(c.ins[j].op, "beq" | "bne") || live[j].regs & (NZV | asm::C) != 0 || two && live[j].regs & asm::bits(R::D) != 0 {
            continue;
        }
        let p = &c.ins[k - 1];
        let known = p.op.len() == 3 && p.op.starts_with("ld") && p.op.ends_with(r.name()) || r != R::U && p.op.starts_with("lea") && p.op.ends_with(r.name());
        let from = if r == R::X || p.op == "leau" && r == R::U && p.arg == Arg::Ix(R::X, 0) { Some(R::X) } else if live[j].regs & X == 0 { Some(r) } else { None };
        if known {
            gone[k] = true
        } else if let Some(q) = from {
            c.ins[k].op = "leax";
            c.ins[k].arg = Arg::Ix(q, 0)
        } else if r == R::Y {
            c.ins[k].op = "leay";
            c.ins[k].arg = Arg::Ix(r, 0)
        } else if two {
            c.ins[k].op = "cmpu";
            c.ins[k].arg = Arg::Imm(0)
        } else {
            continue;
        }
        gone[k + 1] = two;
        hit = true
    }
    let mut it = gone.iter();
    c.ins.retain(|_| !*it.next().unwrap());
    hit
}
/// `op ,r` ... `lear n,r`  ->  `op ,r+`; `lear -n,r` ... `op ,r`  ->  `op ,-r`.
fn steps(c: &mut Code) -> bool {
    let live = liveness(c);
    let mut gone = vec![false; c.ins.len()];
    for j in 0..c.ins.len() {
        let r = match c.ins[j].op { "leax" => R::X, "leay" => R::Y, "leau" => R::U, _ => continue };
        let Arg::Ix(q, n) = c.ins[j].arg else { continue };
        if q != r || r != R::U && live[j].regs & NZV != 0 {
            continue;
        }
        let size = |i: &Ins| -> u8 {
            // Autoincrement works for any access; the step decides.
            if i.op.starts_with("lea") || i.op == "jmp" { 0 } else { 1 }
        };
        if n == 1 || n == 2 || n == -1 || n == -2 {
            // Back to the earliest use in this block that has the right offset.
            let want = if n > 0 { 0 } else { n };
            let mut uses = Vec::new();
            let mut k = j;
            while k > 0 {
                k -= 1;
                if gone[k] {
                    continue;
                }
                let i = &c.ins[k];
                let f = fx(i);
                if i.is_label().is_some() || i.is_branch() || i.ends() || matches!(i.op, "bsr" | "jsr") || f.defs & asm::bits(r) != 0 {
                    break;
                }
                if f.uses & asm::bits(r) != 0 {
                    if let Arg::Ix(q, o) = i.arg
                        && q == r
                        && !i.op.starts_with("lea")
                        && !(i.op.starts_with("st") && i.op.ends_with(r.name()))
                        && !(i.op.starts_with("cmp") && i.op.ends_with(r.name()))
                    {
                        uses.push((k, o))
                    } else {
                        uses.push((k, i32::MAX));
                        break;
                    }
                }
            }
            // The step may move up to a use only if every later use can be adjusted.
            let mut best = None;
            for (m, (k, o)) in uses.iter().enumerate() {
                if *o == i32::MAX {
                    break;
                }
                if *o == want && size(&c.ins[*k]) == 1 {
                    best = Some(m)
                }
            }
            if let Some(m) = best {
                let k = uses[m].0;
                for (k2, o) in &uses[..m] {
                    c.ins[*k2].arg = Arg::Ix(r, o - n)
                }
                c.ins[k].arg = if n > 0 { Arg::Inc(r, n as u8) } else { Arg::Dec(r, -n as u8) };
                gone[j] = true;
                continue;
            }
        }
        if n == -1 || n == -2 {
            // Forward to the next use at offset 0.
            let mut k = j + 1;
            while k < c.ins.len() {
                let i = &c.ins[k];
                let f = fx(i);
                if i.is_label().is_some() || i.is_branch() || i.ends() || matches!(i.op, "bsr" | "jsr") {
                    break;
                }
                if (f.uses | f.defs) & asm::bits(r) != 0 {
                    if i.arg == Arg::Ix(r, 0) && size(i) == 1 && f.defs & asm::bits(r) == 0 && !(i.op.ends_with(r.name()) && i.op.len() == 3) {
                        c.ins[k].arg = Arg::Dec(r, -n as u8);
                        gone[j] = true
                    }
                    break;
                }
                k += 1
            }
        }
    }
    let mut it = gone.iter();
    c.ins.retain(|_| !*it.next().unwrap());
    gone.contains(&true)
}
/// `ldx slot` / `op ,x` with X unused afterwards  ->  `op [slot]`.
fn indirect(c: &mut Code) -> bool {
    let live = liveness(c);
    let mut gone = vec![false; c.ins.len()];
    for j in 0..c.ins.len().saturating_sub(1) {
        if c.ins[j].op == "ldx"
            && let Arg::Slot(s, o) = c.ins[j].arg
            && c.ins[j + 1].arg == Arg::Ix(R::X, 0)
            && (live[j + 1].regs & X == 0 || c.ins[j + 1].op == "ldx")
            && !c.ins[j + 1].op.starts_with("lea")
            && fx(&c.ins[j + 1]).uses & X != 0
            && c.ins[j + 1].op != "stx"
        {
            c.ins[j + 1].arg = Arg::SlotInd(s, o);
            gone[j] = true
        }
    }
    let mut it = gone.iter();
    c.ins.retain(|_| !*it.next().unwrap());
    gone.contains(&true)
}
fn jumps(c: &mut Code) -> bool {
    let mut hit = false;
    // Labels that stand together or before a jump mean its target.
    let pos: HashMap<usize, usize> = c.ins.iter().enumerate().filter_map(|(k, i)| i.is_label().map(|l| (l, k))).collect();
    let real = |mut l: usize| {
        for _ in 0..8 {
            let mut k = pos[&l];
            while k < c.ins.len() && c.ins[k].is_label().is_some() {
                k += 1
            }
            match c.ins.get(k) {
                Some(i) if i.op == "bra" && i.target() != Some(l) => l = i.target().unwrap(),
                _ => {
                    // The last label of a group stands for all.
                    return (c.ins[k - 1].is_label().unwrap(), c.ins.get(k).map(|i| i.op) == Some("ret"));
                }
            }
        }
        (l, false)
    };
    let mut new = c.ins.clone();
    for i in &mut new {
        if (i.is_branch() || i.op == "fdb")
            && let Some(t) = i.target()
        {
            let (r, ret) = real(t);
            if i.op == "bra" && ret {
                let k = pos[&r] + 1;
                let mut q = c.ins[k].clone();
                q.w = i.w;
                *i = q;
                hit = true
            } else if r != t {
                i.arg = Arg::To(Sym::Label(r));
                hit = true
            }
        }
        if i.op == "jmp" {
            for t in &mut i.succ {
                *t = real(*t).0
            }
        }
    }
    c.ins = new;
    // Jump over a jump.
    let mut k = 0;
    while k + 2 < c.ins.len() {
        if c.ins[k].is_cond() && c.ins[k + 1].op == "bra" && c.ins[k + 2].is_label() == c.ins[k].target() {
            let inv = asm::CONDS.iter().find(|x| x.0 == c.ins[k].op).unwrap().2;
            c.ins[k].op = inv;
            c.ins[k].arg = c.ins[k + 1].arg.clone();
            c.ins.remove(k + 1);
            hit = true
        }
        k += 1
    }
    // Code after a jump, and jumps to the next instruction.
    let mut out: Vec<Ins> = Vec::with_capacity(c.ins.len());
    let mut dead = false;
    for (k, i) in c.ins.iter().enumerate() {
        if i.is_label().is_some() {
            dead = false
        }
        if dead {
            // Tables stay: they are reached through their label only.
            hit = true;
            continue;
        }
        if i.is_branch() {
            let mut n = k + 1;
            let mut next = false;
            while n < c.ins.len()
                && let Some(l) = c.ins[n].is_label()
            {
                next |= Some(l) == i.target();
                n += 1
            }
            if next {
                hit = true;
                continue;
            }
        }
        dead = i.ends();
        out.push(i.clone())
    }
    c.ins = out;
    // Labels nobody uses.
    let mut used: Vec<usize> = Vec::new();
    for i in &c.ins {
        if i.op != "label" {
            if let Some(t) = i.target() {
                used.push(t)
            }
            if i.op == "jmp" {
                used.extend(&i.succ)
            }
            if let Arg::ImmSym(Sym::Label(l), _) = i.arg {
                used.push(l)
            }
        }
    }
    let n = c.ins.len();
    c.ins.retain(|i| i.is_label().is_none_or(|l| used.contains(&l)));
    // A table that lost its label is unreachable data.
    let mut out: Vec<Ins> = Vec::with_capacity(c.ins.len());
    for i in &c.ins {
        if i.op == "fdb" && !matches!(out.last().map(|p: &Ins| p.op), Some("fdb" | "label")) {
            continue;
        }
        out.push(i.clone())
    }
    c.ins = out;
    hit || c.ins.len() != n
}
/// Everything the frame needs to know.
pub struct Frame {
    /// Registers pushed on entry, arguments included.
    push: u8,
    /// Bytes below them.
    locals: i32,
    /// Bytes of pushed arguments.
    args: i32,
    off: Vec<Option<i32>>,
    /// Stores done by the push.
    drop: Vec<usize>,
}
fn frame(c: &Code) -> Frame {
    let live = liveness(c);
    let mut push = 0u8;
    let (mut y, mut u) = (false, false);
    for i in &c.ins {
        let f = fx(i);
        if !matches!(i.op, "ret" | "tail" | "bsr" | "jsr") {
            // A closure only reads Y; its caller put the place of the outer variables there.
            y |= f.defs & Y != 0;
            u |= (f.defs | f.uses) & U != 0
        }
    }
    if y {
        push |= R::Y.bit()
    }
    if u {
        push |= R::U.bit()
    }
    let mut n = vec![0.0f32; c.slots.len()];
    let mut used = vec![false; c.slots.len()];
    for i in &c.ins {
        if let Some((s, _)) = slot_of(i) {
            n[s] += i.w;
            used[s] = true
        }
    }
    // Arguments saved first thing are pushed together with the registers.
    let (mut drop, mut off) = (Vec::new(), vec![None; c.slots.len()]);
    let mut pushed: Vec<(usize, u8, i32)> = Vec::new();
    let mut touched = 0u16;
    for (k, i) in c.ins.iter().enumerate().skip(1) {
        let f = fx(i);
        if i.is_label().is_some() || i.is_branch() || matches!(i.op, "bsr" | "jsr") || i.ends() {
            break;
        }
        if let Arg::Slot(s, 0) = i.arg
            && matches!(i.op, "std" | "stb" | "stx")
            && c.slots[s].param.is_none()
            && width(i) == c.slots[s].size
            && !pushed.iter().any(|p| p.0 == s)
        {
            let r = match i.op { "std" => R::D, "stb" => R::B, _ => R::X };
            let free = push & r.bit() == 0 && touched & asm::bits(r) == 0 && !pushed.iter().any(|p| p.1 & r.bit() != 0);
            if free && live[k].regs & NZV == 0 {
                pushed.push((s, r.bit(), width(i) as i32));
                drop.push(k);
                continue;
            }
        }
        if f.mem != MemUse::None || i.op == "leas" || i.op == "pshs" {
            break;
        }
        touched |= f.defs
    }
    let args: i32 = pushed.iter().map(|p| p.2).sum();
    // Most used scalars nearest the stack pointer, arrays last.
    let mut order: Vec<usize> = (0..c.slots.len()).filter(|s| used[*s] && c.slots[*s].param.is_none() && !pushed.iter().any(|p| p.0 == *s)).collect();
    order.sort_by(|a, b| (c.slots[*a].size > 2).cmp(&(c.slots[*b].size > 2)).then(n[*b].total_cmp(&n[*a])));
    let mut at = 0;
    for s in order {
        off[s] = Some(at);
        at += c.slots[s].size as i32
    }
    let locals = at;
    pushed.sort_by_key(|p| p.1);
    for (s, m, w) in &pushed {
        off[*s] = Some(at);
        at += w;
        push |= m
    }
    let saved = (y as i32 + u as i32) * 2;
    for (s, x) in c.slots.iter().enumerate() {
        if let Some(p) = x.param {
            off[s] = Some(at + saved + 2 + p)
        }
    }
    Frame { push, locals, args, off, drop }
}
fn saved(f: &Frame) -> u8 {
    f.push & (R::Y.bit() | R::U.bit())
}
/// The instructions that leave the function.
/// `more`: what the last call was given on the stack.
fn leave(f: &Frame, ret: u16, more: i32) -> Vec<Ins> {
    let n = f.locals + f.args + more;
    let mut m = saved(f);
    let mut v = Vec::new();
    let x = ret & X == 0;
    match n {
        0 => (),
        2 if x => m |= R::X.bit(),
        1 if ret & asm::A == 0 => m |= R::A.bit(),
        3 if x && ret & asm::A == 0 => m |= R::A.bit() | R::X.bit(),
        4 if x && ret & 3 == 0 => m |= R::D.bit() | R::X.bit(),
        _ => v.push(Ins::new("leas", Arg::Ix(R::S, n))),
    }
    v.push(if m != 0 { Ins::new("puls", Arg::Regs(m | 128)) } else { Ins::new("rts", Arg::No) });
    v
}
pub fn frame_cost(c: &Code, size: f32) -> f32 {
    let f = frame(c);
    let mut t = 0.0;
    let mut add = |i: &Ins, w: f32| {
        let (cy, b) = asm::estimate(i);
        t += cy * w + b as f32 * size
    };
    if f.push != 0 {
        add(&Ins::new("pshs", Arg::Regs(f.push)), 1.0)
    }
    if f.locals != 0 {
        add(&Ins::new("leas", Arg::Ix(R::S, -f.locals)), 1.0)
    }
    for i in &c.ins {
        if i.op == "ret" {
            for j in leave(&f, i.succ[0] as u16, 0) {
                add(&j, i.w)
            }
        }
    }
    for k in &f.drop {
        let (cy, b) = asm::estimate(&c.ins[*k]);
        t -= cy + b as f32 * size
    }
    t
}
/// Final instructions, slots replaced by stack offsets.
pub fn finish(c: &Code, stack_args: &dyn Fn(usize) -> bool) -> Vec<Ins> {
    let f = frame(c);
    let mut out = Vec::new();
    let bare = f.push == 0 && f.locals == 0;
    let mut k = 0;
    while k < c.ins.len() {
        let i = &c.ins[k];
        k += 1;
        if f.drop.contains(&(k - 1)) {
            continue;
        }
        match i.op {
            "enter" => {
                if f.push != 0 {
                    out.push(Ins::new("pshs", Arg::Regs(f.push)))
                }
                if f.locals != 0 {
                    out.push(Ins::new("leas", Arg::Ix(R::S, -f.locals)))
                }
                continue;
            }
            "ret" => {
                let more = match out.last() {
                    Some(Ins { op: "leas", arg: Arg::Ix(R::S, n), .. }) if c.ins[k - 2].op == "leas" => *n,
                    _ => 0,
                };
                if more != 0 {
                    out.pop();
                }
                out.extend(leave(&f, i.succ[0] as u16, more));
                continue;
            }
            // The last call can take over our return address.
            "bsr" if bare && c.ins.get(k).map(|i| i.op) == Some("ret") => {
                let ok = match &i.arg {
                    Arg::To(Sym::Func(f)) => !stack_args(*f),
                    _ => true,
                };
                if ok {
                    let mut j = i.clone();
                    j.op = "tail";
                    out.push(j);
                    k += 1;
                    continue;
                }
            }
            _ => (),
        }
        let mut j = i.clone();
        match i.arg {
            Arg::Slot(s, o) => j.arg = Arg::Ix(R::S, f.off[s].unwrap() + o + i.push),
            Arg::SlotInd(s, o) => j.arg = Arg::IxInd(R::S, f.off[s].unwrap() + o + i.push),
            _ => (),
        }
        out.push(j)
    }
    out
}
