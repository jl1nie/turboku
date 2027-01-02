//! 6809 instructions, their encoding, cycle counts and register effects.
//! Cycle counts are those of rs6809 (and of the data sheet).
use std::fmt::Write;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum R { A, B, D, X, Y, U, S, Pc, Cc, Dp }
impl R {
    pub fn name(self) -> &'static str {
        match self {
            R::A => "a", R::B => "b", R::D => "d", R::X => "x", R::Y => "y", R::U => "u",
            R::S => "s", R::Pc => "pc", R::Cc => "cc", R::Dp => "dp",
        }
    }
    fn tfr(self) -> u8 {
        match self {
            R::D => 0, R::X => 1, R::Y => 2, R::U => 3, R::S => 4, R::Pc => 5,
            R::A => 8, R::B => 9, R::Cc => 10, R::Dp => 11,
        }
    }
    /// Bit in a pshs/puls mask.
    pub fn bit(self) -> u8 {
        match self {
            R::Cc => 1, R::A => 2, R::B => 4, R::D => 6, R::Dp => 8, R::X => 16, R::Y => 32, R::U | R::S => 64, R::Pc => 128,
        }
    }
    fn ix(self) -> u8 {
        match self { R::X => 0, R::Y => 1, R::U => 2, R::S => 3, _ => panic!("not an index register") }
    }
}
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Sym {
    /// A fixed address written in the source: a device.
    Abs,
    Global(usize),
    Str(usize),
    Func(usize),
    Help(&'static str),
    Label(usize),
    /// Only in assembled text.
    Name(String),
}
#[derive(Debug, Clone, PartialEq)]
pub enum Arg {
    No,
    Imm(i32),
    ImmSym(Sym, i32),
    Ext(Sym, i32),
    /// Direct page, only in assembled text.
    Dir(i32),
    /// Compiler slot (variable or temporary) plus offset.
    Slot(usize, i32),
    /// [slot]
    SlotInd(usize, i32),
    Ix(R, i32),
    IxSym(R, Sym, i32),
    IxR(R, R),
    IxInd(R, i32),
    IxRInd(R, R),
    ExtInd(Sym, i32),
    Inc(R, u8),
    Dec(R, u8),
    /// [,r++] and [,--r], only in assembled text.
    IncInd(R),
    DecInd(R),
    Regs(u8),
    Pair(R, R),
    To(Sym),
}
#[derive(Debug, Clone, PartialEq)]
pub struct Ins {
    pub op: &'static str,
    pub arg: Arg,
    /// Estimated number of executions.
    pub w: f32,
    /// Bytes pushed since the frame was set up.
    pub push: i32,
    /// Targets of a jump through a table.
    pub succ: Vec<usize>,
}
impl Ins {
    pub fn new(op: &'static str, arg: Arg) -> Ins {
        Ins { op, arg, w: 1.0, push: 0, succ: vec![] }
    }
    pub fn label(l: usize) -> Ins {
        Ins::new("label", Arg::To(Sym::Label(l)))
    }
    pub fn is_label(&self) -> Option<usize> {
        if self.op == "label" { self.target() } else { None }
    }
    pub fn target(&self) -> Option<usize> {
        if let Arg::To(Sym::Label(l)) = self.arg { Some(l) } else { None }
    }
    pub fn is_branch(&self) -> bool {
        self.op == "bra" || self.is_cond()
    }
    pub fn is_cond(&self) -> bool {
        CONDS.iter().any(|c| c.0 == self.op)
    }
    /// Control does not continue to the next instruction.
    pub fn ends(&self) -> bool {
        matches!(self.op, "bra" | "rts" | "ret" | "jmp" | "tail") || self.op == "puls" && matches!(self.arg, Arg::Regs(m) if m & 128 != 0)
    }
}
pub const CONDS: &[(&str, u8, &str)] = &[
    ("bhi", 0x22, "bls"), ("bls", 0x23, "bhi"), ("bcc", 0x24, "bcs"), ("bcs", 0x25, "bcc"),
    ("bhs", 0x24, "blo"), ("blo", 0x25, "bhs"), ("bne", 0x26, "beq"), ("beq", 0x27, "bne"),
    ("bvc", 0x28, "bvs"), ("bvs", 0x29, "bvc"), ("bpl", 0x2a, "bmi"), ("bmi", 0x2b, "bpl"),
    ("bge", 0x2c, "blt"), ("blt", 0x2d, "bge"), ("bgt", 0x2e, "ble"), ("ble", 0x2f, "bgt"),
];
/// Register-only operations: opcode, cycles.
const INH: &[(&str, u8, u8)] = &[
    ("nop", 0x12, 2), ("sync", 0x13, 4), ("daa", 0x19, 2), ("sex", 0x1d, 2), ("rts", 0x39, 5),
    ("abx", 0x3a, 3), ("mul", 0x3d, 11), ("rti", 0x3b, 15), ("swi", 0x3f, 19),
];
/// Operations on a memory byte, A or B: low digit of the opcode.
const UN: &[(&str, u8)] = &[
    ("neg", 0), ("com", 3), ("lsr", 4), ("ror", 6), ("asr", 7), ("asl", 8), ("lsl", 8), ("rol", 9),
    ("dec", 10), ("inc", 12), ("tst", 13), ("clr", 15),
];
/// Opcode of the immediate form, prefix, operand bytes, cycles of the direct form.
const MEM: &[(&str, u8, u8, u8, u8)] = &[
    ("suba", 0x80, 0, 1, 4), ("cmpa", 0x81, 0, 1, 4), ("sbca", 0x82, 0, 1, 4), ("subd", 0x83, 0, 2, 6),
    ("anda", 0x84, 0, 1, 4), ("bita", 0x85, 0, 1, 4), ("lda", 0x86, 0, 1, 4), ("sta", 0x87, 0, 1, 4),
    ("eora", 0x88, 0, 1, 4), ("adca", 0x89, 0, 1, 4), ("ora", 0x8a, 0, 1, 4), ("adda", 0x8b, 0, 1, 4),
    ("cmpx", 0x8c, 0, 2, 6), ("ldx", 0x8e, 0, 2, 5), ("stx", 0x8f, 0, 2, 5),
    ("subb", 0xc0, 0, 1, 4), ("cmpb", 0xc1, 0, 1, 4), ("sbcb", 0xc2, 0, 1, 4), ("addd", 0xc3, 0, 2, 6),
    ("andb", 0xc4, 0, 1, 4), ("bitb", 0xc5, 0, 1, 4), ("ldb", 0xc6, 0, 1, 4), ("stb", 0xc7, 0, 1, 4),
    ("eorb", 0xc8, 0, 1, 4), ("adcb", 0xc9, 0, 1, 4), ("orb", 0xca, 0, 1, 4), ("addb", 0xcb, 0, 1, 4),
    ("ldd", 0xcc, 0, 2, 5), ("std", 0xcd, 0, 2, 5), ("ldu", 0xce, 0, 2, 5), ("stu", 0xcf, 0, 2, 5),
    ("cmpd", 0x83, 0x10, 2, 7), ("cmpy", 0x8c, 0x10, 2, 7), ("ldy", 0x8e, 0x10, 2, 6), ("sty", 0x8f, 0x10, 2, 6),
    ("lds", 0xce, 0x10, 2, 6), ("sts", 0xcf, 0x10, 2, 6), ("cmpu", 0x83, 0x11, 2, 7), ("cmps", 0x8c, 0x11, 2, 7),
];
const LEA: &[(&str, u8)] = &[("leax", 0x30), ("leay", 0x31), ("leas", 0x32), ("leau", 0x33)];
/// The static name of a mnemonic, for the text assembler.
pub fn intern(s: &str) -> Option<&'static str> {
    const REST: &[&str] = &["bra", "bsr", "jsr", "jmp", "tfr", "exg", "pshs", "puls", "pshu", "pulu", "andcc", "orcc", "swi2", "swi3", "fdb", "fcb", "rmb", "label"];
    MEM.iter().map(|m| m.0).chain(LEA.iter().map(|m| m.0)).chain(INH.iter().map(|m| m.0))
        .chain(CONDS.iter().map(|m| m.0)).chain(REST.iter().copied()).chain(UN_NAMES.iter().copied()).find(|n| *n == s)
}
const UN_NAMES: &[&str] = &[
    "neg", "com", "lsr", "ror", "asr", "asl", "lsl", "rol", "dec", "inc", "tst", "clr",
    "nega", "coma", "lsra", "rora", "asra", "asla", "lsla", "rola", "deca", "inca", "tsta", "clra",
    "negb", "comb", "lsrb", "rorb", "asrb", "aslb", "lslb", "rolb", "decb", "incb", "tstb", "clrb",
];
fn find<T>(t: &'static [T], f: impl Fn(&T) -> bool) -> Option<&'static T> {
    t.iter().find(|x| f(x))
}
/// Addressing bytes and extra cycles for a resolved memory operand.
struct Ea {
    /// 1 direct, 2 indexed, 3 extended
    mode: u8,
    bytes: Vec<u8>,
    extra: u32,
}
fn w16(v: i32) -> [u8; 2] {
    (v as u16).to_be_bytes()
}
fn off(r: R, o: i32, ind: bool) -> (Vec<u8>, u32) {
    let rr = r.ix() << 5;
    let i = if ind { 0x10 } else { 0 };
    let o = o as i16 as i32;
    let (v, c) = if o == 0 {
        (vec![0x84 | rr | i], 0)
    } else if !ind && (-16..16).contains(&o) {
        (vec![rr | (o as u8 & 31)], 1)
    } else if (-128..128).contains(&o) {
        (vec![0x88 | rr | i, o as u8], 1)
    } else {
        let [h, l] = w16(o);
        (vec![0x89 | rr | i, h, l], 4)
    };
    (v, c + if ind { 3 } else { 0 })
}
pub type Resolve<'a> = &'a dyn Fn(&Sym) -> i32;
fn ea(a: &Arg, rs: Resolve) -> Option<Ea> {
    let ix = |(bytes, extra): (Vec<u8>, u32)| Some(Ea { mode: 2, bytes, extra });
    let acc = |r: R| match r { R::A => (6, 1), R::B => (5, 1), R::D => (11, 4), _ => panic!("bad index") };
    match a {
        Arg::Ext(s, o) => Some(Ea { mode: 3, bytes: w16(rs(s) + o).to_vec(), extra: 0 }),
        Arg::Dir(o) => Some(Ea { mode: 1, bytes: vec![*o as u8], extra: 0 }),
        Arg::Ix(r, o) => ix(off(*r, *o, false)),
        Arg::IxSym(r, s, o) => {
            let [h, l] = w16(rs(s) + o);
            ix((vec![0x89 | r.ix() << 5, h, l], 4))
        }
        Arg::IxInd(r, o) => ix(off(*r, *o, true)),
        Arg::ExtInd(s, o) => {
            let [h, l] = w16(rs(s) + o);
            ix((vec![0x9f, h, l], 5))
        }
        Arg::IxR(r, i) => ix((vec![0x80 | r.ix() << 5 | acc(*i).0], acc(*i).1)),
        Arg::IxRInd(r, i) => ix((vec![0x90 | r.ix() << 5 | acc(*i).0], acc(*i).1 + 3)),
        Arg::Inc(r, n) => ix((vec![0x80 | r.ix() << 5 | (n - 1)], 1 + *n as u32)),
        Arg::Dec(r, n) => ix((vec![0x82 | r.ix() << 5 | (n - 1)], 1 + *n as u32)),
        Arg::IncInd(r) => ix((vec![0x91 | r.ix() << 5], 6)),
        Arg::DecInd(r) => ix((vec![0x93 | r.ix() << 5], 6)),
        _ => None,
    }
}
/// Encode one instruction except branches; None when the form does not exist.
pub fn encode(i: &Ins, rs: Resolve) -> Option<(Vec<u8>, u32)> {
    if let Some((_, op, c)) = find(INH, |m| m.0 == i.op) {
        return Some((vec![*op], *c as u32));
    }
    if let Some((_, op, pre, n, c)) = find(MEM, |m| m.0 == i.op) {
        let mut v = if *pre != 0 { vec![*pre] } else { vec![] };
        let store = i.op.starts_with("st");
        let imm = match &i.arg {
            Arg::Imm(x) => Some(*x),
            Arg::ImmSym(s, o) => Some(rs(s) + o),
            _ => None,
        };
        if let Some(x) = imm {
            if store {
                return None;
            }
            v.push(*op);
            if *n == 1 { v.push(x as u8) } else { v.extend(w16(x)) }
            return Some((v, (*c - 2) as u32));
        }
        let e = ea(&i.arg, rs)?;
        v.push(op + (e.mode << 4));
        v.extend(e.bytes);
        return Some((v, *c as u32 + e.extra + (e.mode == 3) as u32));
    }
    if let Some((_, op)) = find(LEA, |m| m.0 == i.op) {
        let e = ea(&i.arg, rs).filter(|e| e.mode == 2)?;
        let mut v = vec![*op];
        v.extend(e.bytes);
        return Some((v, 4 + e.extra));
    }
    for (n, op) in UN {
        if let Some(r) = i.op.strip_prefix(n) {
            match r {
                "a" => return Some((vec![0x40 | op], 2)),
                "b" => return Some((vec![0x50 | op], 2)),
                "" => {
                    let e = ea(&i.arg, rs)?;
                    let mut v = vec![[0, 0x00, 0x60, 0x70][e.mode as usize] | op];
                    v.extend(e.bytes);
                    return Some((v, 6 + e.extra + (e.mode == 3) as u32));
                }
                _ => (),
            }
        }
    }
    let regs = |op: u8, m: u8| {
        let n = (0..8).filter(|b| m & (1 << b) != 0).map(|b| if b >= 4 { 2 } else { 1 }).sum::<u32>();
        Some((vec![op, m], 5 + n))
    };
    match (i.op, &i.arg) {
        ("pshs", Arg::Regs(m)) => regs(0x34, *m),
        ("puls", Arg::Regs(m)) => regs(0x35, *m),
        ("pshu", Arg::Regs(m)) => regs(0x36, *m),
        ("pulu", Arg::Regs(m)) => regs(0x37, *m),
        ("tfr", Arg::Pair(a, b)) => Some((vec![0x1f, a.tfr() << 4 | b.tfr()], 6)),
        ("exg", Arg::Pair(a, b)) => Some((vec![0x1e, a.tfr() << 4 | b.tfr()], 8)),
        ("andcc", Arg::Imm(v)) => Some((vec![0x1c, *v as u8], 3)),
        ("orcc", Arg::Imm(v)) => Some((vec![0x1a, *v as u8], 3)),
        ("swi2", _) => Some((vec![0x10, 0x3f], 20)),
        ("swi3", _) => Some((vec![0x11, 0x3f], 20)),
        ("andcc", Arg::ImmSym(s, o)) => Some((vec![0x1c, (rs(s) + o) as u8], 3)),
        ("orcc", Arg::ImmSym(s, o)) => Some((vec![0x1a, (rs(s) + o) as u8], 3)),
        ("fcb", Arg::ImmSym(s, o)) => Some((vec![(rs(s) + o) as u8], 0)),
        ("fcb", Arg::Imm(v)) => Some((vec![*v as u8], 0)),
        ("fdb", Arg::Imm(v)) => Some((w16(*v).to_vec(), 0)),
        ("fdb", Arg::To(s)) => Some((w16(rs(s)).to_vec(), 0)),
        ("jsr" | "jmp", a) => {
            if let Arg::To(s) = a {
                let [h, l] = w16(rs(s));
                return Some(if i.op == "jsr" { (vec![0xbd, h, l], 8) } else { (vec![0x7e, h, l], 4) });
            }
            let e = ea(a, rs)?;
            let mut v = vec![if i.op == "jsr" { [0, 0x9d, 0xad, 0xbd] } else { [0, 0x0e, 0x6e, 0x7e] }[e.mode as usize]];
            v.extend(e.bytes);
            let c = if i.op == "jsr" { 7 } else { 3 } + (e.mode == 3) as u32;
            Some((v, c + e.extra))
        }
        _ => None,
    }
}
/// Whether there is such an instruction, as it is written in assembly.
pub fn exists(i: &Ins) -> bool {
    let index = |r: R| matches!(r, R::X | R::Y | R::U | R::S);
    if find(INH, |m| m.0 == i.op).is_some() || matches!(i.op, "swi2" | "swi3") || UN.iter().any(|(n, _)| matches!(i.op.strip_prefix(n), Some("a" | "b"))) {
        return i.arg == Arg::No;
    }
    if i.is_branch() || i.op == "bsr" {
        return matches!(i.arg, Arg::To(_));
    }
    match &i.arg {
        Arg::IxSym(R::Pc | R::Dp, ..) => encode(&Ins::new(i.op, if matches!(i.arg, Arg::IxSym(R::Pc, ..)) { Arg::Ix(R::X, 0) } else { Arg::Dir(0) }), &|_| 0).is_some(),
        Arg::Ix(r, _) | Arg::IxSym(r, ..) | Arg::IxR(r, _) | Arg::IxInd(r, _) | Arg::IxRInd(r, _) | Arg::IncInd(r) | Arg::DecInd(r) if !index(*r) => false,
        Arg::Inc(r, n) | Arg::Dec(r, n) if !index(*r) || *n > 2 => false,
        _ => encode(i, &|_| 0x4000).is_some(),
    }
}
/// Whether the number behind # is a byte.
pub fn takes_a_byte(op: &str) -> bool {
    matches!(op, "fcb" | "andcc" | "orcc") || find(MEM, |m| m.0 == op).is_some_and(|m| m.3 == 1)
}
/// Estimated cycles and bytes, before addresses are known. Slots count as short offsets.
pub fn estimate(i: &Ins) -> (f32, u32) {
    if i.op == "label" {
        return (0.0, 0);
    }
    if i.is_branch() {
        return (3.0, 2);
    }
    match i.op {
        "bsr" => return (8.0, 3),
        "jsr" if matches!(i.arg, Arg::SlotInd(..)) => return (11.0, 3),
        "tail" => return (4.0, 3),
        "ret" => return (5.0, 1),
        "enter" => return (0.0, 0),
        _ => (),
    }
    let mut j = i.clone();
    match i.arg {
        Arg::Slot(s, o) => j.arg = Arg::Ix(R::S, if o == 0 && s == 0 { 0 } else { 2 }),
        Arg::SlotInd(..) => j.arg = Arg::IxInd(R::S, 2),
        _ => (),
    }
    let (b, c) = encode(&j, &|_| 0x4000).unwrap_or_else(|| panic!("cannot encode {}", text(i)));
    (c as f32, b.len() as u32)
}
fn sym(s: &Sym, o: i32) -> String {
    let n = match s {
        Sym::Abs => return format!("${:04x}", o as u16),
        Sym::Global(i) => format!("g{i}"),
        Sym::Str(i) => format!("s{i}"),
        Sym::Func(i) => format!("f{i}"),
        Sym::Help(n) => n.to_string(),
        Sym::Label(l) => format!("L{l}"),
        Sym::Name(n) => n.clone(),
    };
    if o == 0 { n } else { format!("{n}{o:+}") }
}
pub fn text(i: &Ins) -> String {
    if let Some(l) = i.is_label() {
        return format!("L{l}:");
    }
    let sz = |n: u8| if n == 1 { "+" } else { "++" };
    let ix = |r: R, o: i32| if o == 0 { format!(",{}", r.name()) } else { format!("{o},{}", r.name()) };
    let a = match &i.arg {
        Arg::No => String::new(),
        Arg::Imm(v) => if (0..=255).contains(v) { format!("#{v}") } else { format!("#${:x}", *v as u16) },
        Arg::ImmSym(s, o) => format!("#{}", sym(s, *o)),
        Arg::Ext(s, o) => sym(s, *o),
        Arg::Dir(o) => format!("<${o:02x}"),
        Arg::Slot(s, o) => format!("slot{s}+{o}"),
        Arg::SlotInd(s, o) => format!("[slot{s}+{o}]"),
        Arg::Ix(r, o) => ix(*r, *o),
        Arg::IxSym(r, s, o) => format!("{},{}", sym(s, *o), r.name()),
        Arg::IxR(r, x) => format!("{},{}", x.name(), r.name()),
        Arg::IxInd(r, o) => format!("[{}]", ix(*r, *o)),
        Arg::IxRInd(r, x) => format!("[{},{}]", x.name(), r.name()),
        Arg::ExtInd(s, o) => format!("[{}]", sym(s, *o)),
        Arg::Inc(r, n) => format!(",{}{}", r.name(), sz(*n)),
        Arg::Dec(r, n) => format!(",{}{}", if *n == 1 { "-" } else { "--" }, r.name()),
        Arg::IncInd(r) => format!("[,{}++]", r.name()),
        Arg::DecInd(r) => format!("[,--{}]", r.name()),
        Arg::Regs(m) => {
            let mut s = String::new();
            for (b, n) in ["cc", "a", "b", "dp", "x", "y", "u", "pc"].iter().enumerate() {
                if m & (1 << b) != 0 {
                    write!(s, "{}{n}", if s.is_empty() { "" } else { "," }).unwrap()
                }
            }
            s
        }
        Arg::Pair(a, b) => format!("{},{}", a.name(), b.name()),
        Arg::To(s) => sym(s, 0),
    };
    format!("        {:<6}{a}", i.op).trim_end().into()
}
// ---- effects ----
pub const A: u16 = 1;
pub const B: u16 = 2;
pub const X: u16 = 4;
pub const Y: u16 = 8;
pub const U: u16 = 16;
pub const NZV: u16 = 32;
pub const C: u16 = 64;
pub fn bits(r: R) -> u16 {
    match r {
        R::A => A, R::B => B, R::D => A | B, R::X => X, R::Y => Y, R::U => U,
        R::Cc => NZV | C, _ => 0,
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MemUse { None, Read, Write, Both }
pub struct Fx {
    pub uses: u16,
    pub defs: u16,
    pub mem: MemUse,
    /// Cannot be removed even when its results are unused.
    pub keep: bool,
}
fn acc_of(op: &str) -> u16 {
    match op.as_bytes()[op.len() - 1] {
        b'a' => A, b'b' => B, b'd' => A | B, b'x' => X, b'y' => Y, b'u' => U, _ => 0,
    }
}
/// Registers read and written, flags included.
pub fn fx(i: &Ins) -> Fx {
    let mut f = Fx { uses: 0, defs: 0, mem: MemUse::None, keep: false };
    // Registers of the operand.
    match &i.arg {
        Arg::Ix(r, _) | Arg::IxInd(r, _) | Arg::IxSym(r, ..) => f.uses |= bits(*r),
        Arg::IxR(r, x) | Arg::IxRInd(r, x) => f.uses |= bits(*r) | bits(*x),
        Arg::Inc(r, _) | Arg::Dec(r, _) | Arg::IncInd(r) | Arg::DecInd(r) => {
            f.uses |= bits(*r);
            f.defs |= bits(*r)
        }
        Arg::Ext(Sym::Abs, _) => f.keep = true,
        _ => (),
    }
    let mem = !matches!(i.arg, Arg::No | Arg::Imm(_) | Arg::ImmSym(..) | Arg::Regs(_) | Arg::Pair(..) | Arg::To(_));
    let op = i.op;
    if find(MEM, |m| m.0 == op).is_some() {
        let r = acc_of(op);
        if mem {
            f.mem = MemUse::Read
        }
        f.defs |= NZV;
        if op.starts_with("ld") {
            f.defs |= r
        } else if op.starts_with("st") {
            f.uses |= r;
            f.mem = MemUse::Write
        } else {
            f.uses |= r;
            if !op.starts_with("cmp") && !op.starts_with("bit") {
                f.defs |= r
            }
            if op.starts_with("adc") || op.starts_with("sbc") {
                f.uses |= C
            }
            if !op.starts_with("and") && !op.starts_with("or") && !op.starts_with("eor") && !op.starts_with("bit") {
                f.defs |= C
            }
        }
        return f;
    }
    if find(LEA, |m| m.0 == op).is_some() {
        match op {
            "leax" => f.defs |= X | NZV,
            "leay" => f.defs |= Y | NZV,
            "leau" => f.defs |= U,
            _ => f.keep = true,
        }
        // The other flags survive leax/leay.
        return f;
    }
    for (n, _) in UN {
        if let Some(r) = op.strip_prefix(n)
            && r.len() < 2
        {
            let r = match r { "a" => A, "b" => B, _ => 0 };
            let clr = *n == "clr";
            f.defs |= NZV;
            if !matches!(*n, "inc" | "dec" | "tst") {
                f.defs |= C
            }
            if matches!(*n, "rol" | "ror") {
                f.uses |= C
            }
            if !clr {
                f.uses |= r
            }
            if *n != "tst" {
                f.defs |= r
            }
            if r == 0 {
                f.mem = if clr { MemUse::Write } else if *n == "tst" { MemUse::Read } else { MemUse::Both }
            }
            return f;
        }
    }
    let all = A | B | X | Y | U;
    match op {
        "abx" => {
            f.uses |= X | B;
            f.defs |= X
        }
        "mul" => {
            f.uses |= A | B;
            f.defs |= A | B | NZV | C
        }
        "sex" => {
            f.uses |= B;
            f.defs |= A | NZV
        }
        "tfr" => {
            if let Arg::Pair(a, b) = i.arg {
                f.uses |= bits(a);
                f.defs |= bits(b)
            }
        }
        "exg" => {
            if let Arg::Pair(a, b) = i.arg {
                f.uses |= bits(a) | bits(b);
                f.defs |= bits(a) | bits(b)
            }
        }
        "pshs" | "puls" => {
            f.keep = true;
            if let Arg::Regs(m) = i.arg {
                let mut r = 0;
                for (b, v) in [(1, NZV | C), (2, A), (4, B), (16, X), (32, Y), (64, U)] {
                    if m & b != 0 {
                        r |= v
                    }
                }
                if op == "pshs" { f.uses |= r } else { f.defs |= r }
                if m & 128 != 0 && op == "puls" {
                    f.uses |= all
                }
            }
        }
        // The callee keeps Y and U. Arguments are named by a use mask put in succ.
        "bsr" | "jsr" => {
            f.keep = true;
            f.uses |= i.succ.first().map_or(all, |m| *m as u16);
            f.defs |= A | B | X | NZV | C;
            f.mem = MemUse::Both
        }
        "tail" => {
            f.keep = true;
            f.uses |= i.succ.first().map_or(all, |m| *m as u16) | Y | U
        }
        "ret" => {
            f.keep = true;
            f.uses |= i.succ.first().map_or(all, |m| *m as u16) | Y | U
        }
        "enter" => f.keep = true,
        "bra" | "label" | "nop" => f.keep = true,
        _ if i.is_cond() => {
            f.keep = true;
            f.uses |= match op {
                "bcc" | "bcs" | "bhs" | "blo" => C,
                "bhi" | "bls" => C | NZV,
                _ => NZV,
            }
        }
        "jmp" => {
            f.keep = true;
            f.mem = MemUse::Read
        }
        _ => {
            f.keep = true;
            f.uses |= all | NZV | C
        }
    }
    f
}
