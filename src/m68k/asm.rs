//! Instructions of the 68020 with FPU that a 68040 has in hardware, their encoding and their
//! text in the syntax of GNU `as`.
//!
//! The encoder is the table `TABLE`: a row is a mnemonic, its sizes, the kinds of its operands
//! and the words it starts from. The first row that takes the operands wins; the order of
//! the rows gives the same short forms as `as` picks (`add.l #1` is `addq`, `move.l #5,%d0` is
//! `moveq`). What traps on a 68040 is not there: FINT, FINTRZ, FMOVECR and the transcendental
//! functions, packed decimals (M68040 User's Manual, table 9-10), CALLM, RTM. MOVEP is left
//! out only because a compiler has no use for it.
use super::elf::{Reloc, RelKind};
use crate::{Res, err};
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Size { B, W, L, S, D, X }
impl Size {
    pub fn letter(self) -> char {
        ['b', 'w', 'l', 's', 'd', 'x'][self as usize]
    }
}
/// An index register: 0 to 7 are d0 to d7, 8 to 15 are a0 to a7.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Index { pub reg: u8, pub long: bool, pub scale: u8 }
/// Offset or width of a bit field: a number or a data register.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Part { Imm(u8), D(u8) }

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Arg {
    D(u8),
    A(u8),
    Fp(u8),
    /// (an)
    Ind(u8),
    /// (an)+
    Post(u8),
    /// -(an)
    Pre(u8),
    /// (d,an)
    Disp(u8, i32),
    /// (d,an,xn*s), without an when None.
    Idx(Option<u8>, i32, Index),
    /// An address as a number: short when it fits in 16 signed bits.
    Abs(i32),
    /// The address of a symbol plus a number: always long, with a relocation.
    Sym(String, i32),
    /// (d,pc) with the displacement as a number.
    Pc(i32),
    PcIdx(i32, Index),
    /// A symbol plus a number, reached relative to the PC.
    PcRel(String, i32),
    PcRelIdx(String, i32, Index),
    Imm(i64),
    ImmSym(String, i32),
    /// The bits of a floating-point constant of size s, d or x.
    Float(u128),
    /// Integer registers: bit 0 is d0, bit 15 is a7.
    Regs(u16),
    /// Floating-point registers: bit 0 is fp0.
    Fregs(u8),
    /// Floating-point control registers: fpcr 4, fpsr 2, fpiar 1.
    Ctl(u8),
    Ccr,
    /// dh:dl or dr:dq
    Pair(u8, u8),
    /// {offset:width}, width 1 to 32.
    Field(Part, Part),
    /// Where a branch goes: a symbol plus a number.
    Label(String, i32),
    /// Where a branch goes, counted from the start of the instruction.
    Rel(i32),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ins {
    pub op: &'static str,
    /// None where the instruction has one size only, and for a branch whose length is chosen.
    pub size: Option<Size>,
    pub args: Vec<Arg>,
}

// Addressing modes, as bits of a set.
pub const DN: u16 = 1;
pub const AN: u16 = 2;
pub const IND: u16 = 4;
pub const POST: u16 = 8;
pub const PRE: u16 = 16;
pub const DISP: u16 = 32;
pub const IDX: u16 = 64;
pub const ABS: u16 = 128;
pub const PCD: u16 = 256;
pub const PCI: u16 = 512;
pub const IMM: u16 = 1024;
pub const ALL: u16 = 2047;
const PC: u16 = PCD | PCI;
pub const DATA: u16 = ALL & !AN;
pub const ALTER: u16 = ALL & !PC & !IMM;
pub const DALT: u16 = DATA & ALTER;
pub const MALT: u16 = DALT & !DN;
pub const CONTROL: u16 = IND | DISP | IDX | ABS | PC;

/// What an operand may be and where it goes. `w` is 0 for the first word, 1 for the second.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum K {
    /// Effective address in the low 6 bits of the first word.
    Ea(u16),
    /// The destination of a move: bits 6 to 11, register and mode the other way round.
    Dest(u16),
    Dn { w: u8, at: u8 },
    An { w: u8, at: u8 },
    Post { at: u8 },
    Pre { at: u8 },
    Fp { at: u8 },
    /// One register as source and destination of a floating-point operation.
    FpBoth,
    /// 1 to 8, in bits 9 to 11.
    Quick,
    /// moveq.
    Moveq,
    /// `move.l` that fits in moveq, written as a 32-bit value.
    MoveqAlias,
    /// An immediate of the size of the instruction, in words that follow.
    Imm,
    /// A signed 16 or 32-bit immediate.
    Imm16,
    Imm32,
    /// 0 to 15, in the first word.
    Vector,
    /// Bit number of a static bit operation.
    BitNo,
    /// List of movem, in the second word.
    List,
    FList,
    /// One control register of the FPU, or several.
    Ctl { one: bool },
    Ccr,
    /// Displacement of a branch: 8, 16 or 32 bits.
    Branch,
    /// Displacement of fbcc: 16 or 32 bits.
    FBranch,
    /// 16-bit displacement of dbcc, and of fdbcc.
    Loop,
    /// dh:dl in the second word: dl at 12, dh at 0.
    Pair,
    /// One register of the second word at 12 and at 0.
    DnTwice,
    Field,
}

/// How the size goes into the words.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sz {
    No,
    /// b, w, l as 0, 1, 2 at this bit of the first word.
    At(u8),
    /// b, w, l as 1, 3, 2 at bit 12.
    Move,
    /// w as 0, l as 1.
    Wl(u8),
    /// b, w, l as 1, 2, 3 at bit 9.
    Cas,
    /// Source or destination format of the FPU, in the second word.
    Fpu,
}

/// Which conditions follow the name, and where their number goes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Cc {
    No,
    /// All 16, at bit 8 of the first word.
    Int,
    /// Without t and f.
    Branch,
    /// The 32 of the FPU, in the first word or in the second.
    F0,
    F1,
}
pub const CONDITIONS: [&str; 16] = ["t", "f", "hi", "ls", "cc", "cs", "ne", "eq", "vc", "vs", "pl", "mi", "ge", "lt", "gt", "le"];
pub const FCONDITIONS: [&str; 32] = [
    "f", "eq", "ogt", "oge", "olt", "ole", "ogl", "or", "un", "ueq", "ugt", "uge", "ult", "ule", "ne", "t",
    "sf", "seq", "gt", "ge", "lt", "le", "gl", "gle", "ngle", "ngl", "nle", "nlt", "nge", "ngt", "sne", "st",
];

#[derive(Debug, Clone, Copy)]
pub struct Row {
    /// The mnemonic; for conditions what comes before them.
    pub name: &'static str,
    pub cc: Cc,
    /// Letters of the sizes, empty for an instruction without one.
    pub sizes: &'static str,
    pub args: &'static [K],
    pub op: u16,
    pub ext: Option<u16>,
    pub sz: Sz,
}
const fn r(name: &'static str, sizes: &'static str, args: &'static [K], op: u16, sz: Sz) -> Row {
    Row { name, cc: Cc::No, sizes, args, op, ext: None, sz }
}
const fn x(name: &'static str, sizes: &'static str, args: &'static [K], op: u16, ext: u16, sz: Sz) -> Row {
    Row { name, cc: Cc::No, sizes, args, op, ext: Some(ext), sz }
}
const fn c(cc: Cc, row: Row) -> Row {
    Row { cc, ..row }
}

use K::{BitNo, Branch, Ccr, Dest, Ea, FBranch, FList, Field, Imm, List, Loop, Moveq, Quick};
use Sz::{At, Move, No, Wl};
const D0: K = K::Dn { w: 0, at: 0 };
const D9: K = K::Dn { w: 0, at: 9 };
const A0: K = K::An { w: 0, at: 0 };
const A9: K = K::An { w: 0, at: 9 };
const E12: K = K::Dn { w: 1, at: 12 };
const E6: K = K::Dn { w: 1, at: 6 };
const E0: K = K::Dn { w: 1, at: 0 };
const FS: K = K::Fp { at: 10 };
const FD: K = K::Fp { at: 7 };

// The families of integer instructions that share their shapes.
macro_rules! addsub {
    ($n:literal, $a:literal, $i:literal, $q:literal, $x:literal, $op:literal, $iop:literal, $qop:literal) => {
        [
            r($n, "bwl", &[Quick, Ea(ALTER)], $qop, At(6)),
            r($n, "wl", &[Ea(ALL), A9], $op | 0xc0, Wl(8)),
            r($n, "bwl", &[Imm, Ea(DALT)], $iop, At(6)),
            r($n, "bwl", &[Ea(ALL), D9], $op, At(6)),
            r($n, "bwl", &[D9, Ea(MALT)], $op | 0x100, At(6)),
            r($a, "wl", &[Ea(ALL), A9], $op | 0xc0, Wl(8)),
            r($i, "bwl", &[Imm, Ea(DALT)], $iop, At(6)),
            r($q, "bwl", &[Quick, Ea(ALTER)], $qop, At(6)),
            r($x, "bwl", &[D0, D9], $op | 0x100, At(6)),
            r($x, "bwl", &[K::Pre { at: 0 }, K::Pre { at: 9 }], $op | 0x108, At(6)),
        ]
    };
}
macro_rules! logic {
    ($n:literal, $i:literal, $op:literal, $iop:literal) => {
        [
            r($n, "bwl", &[Imm, Ea(DALT)], $iop, At(6)),
            r($n, "bwl", &[Ea(DATA), D9], $op, At(6)),
            r($n, "bwl", &[D9, Ea(MALT)], $op | 0x100, At(6)),
            r($i, "bwl", &[Imm, Ea(DALT)], $iop, At(6)),
            r($i, "b", &[Imm, Ccr], $iop | 0x3c, No),
        ]
    };
}
macro_rules! shift {
    ($l:literal, $r:literal, $t:literal) => {
        [
            r($r, "bwl", &[Quick, D0], 0xe000 | $t << 3, At(6)),
            r($r, "bwl", &[D9, D0], 0xe020 | $t << 3, At(6)),
            r($r, "w", &[Ea(MALT)], 0xe0c0 | $t << 9, No),
            r($l, "bwl", &[Quick, D0], 0xe100 | $t << 3, At(6)),
            r($l, "bwl", &[D9, D0], 0xe120 | $t << 3, At(6)),
            r($l, "w", &[Ea(MALT)], 0xe1c0 | $t << 9, No),
        ]
    };
}
macro_rules! bit {
    ($n:literal, $t:literal, $dyn:expr, $sta:expr) => {
        [
            r($n, "", &[D9, Ea($dyn)], 0x0100 | $t << 6, No),
            x($n, "", &[BitNo, Ea($sta)], 0x0800 | $t << 6, 0, No),
        ]
    };
}
macro_rules! fpu {
    ($n:literal, $m:literal) => {
        [
            x($n, "x", &[FS, FD], 0xf200, $m, No),
            x($n, "bwlsdx", &[Ea(DATA), FD], 0xf200, 0x4000 | $m, Sz::Fpu),
        ]
    };
}
macro_rules! monadic {
    ($n:literal, $m:literal) => {
        [x($n, "x", &[K::FpBoth], 0xf200, $m, No)]
    };
}

const FIRST: &[Row] = &[
    // move
    r("move", "l", &[K::MoveqAlias, D9], 0x7000, No),
    r("move", "wl", &[Ea(ALL), A9], 0x0040, Move),
    r("move", "bwl", &[Ea(ALL), Dest(DALT)], 0x0000, Move),
    r("move", "w", &[Ccr, Ea(DALT)], 0x42c0, No),
    r("move", "w", &[Ea(DATA), Ccr], 0x44c0, No),
    r("movea", "wl", &[Ea(ALL), A9], 0x0040, Move),
    r("moveq", "l", &[Moveq, D9], 0x7000, No),
    x("movem", "wl", &[List, Ea(CONTROL & !PC | PRE)], 0x4880, 0, Wl(6)),
    x("movem", "wl", &[Ea(CONTROL | POST), List], 0x4c80, 0, Wl(6)),
    r("lea", "l", &[Ea(CONTROL), A9], 0x41c0, No),
    r("pea", "l", &[Ea(CONTROL)], 0x4840, No),
    // compare
    r("cmp", "bwl", &[K::Post { at: 0 }, K::Post { at: 9 }], 0xb108, At(6)),
    r("cmp", "wl", &[Ea(ALL), A9], 0xb0c0, Wl(8)),
    r("cmp", "bwl", &[Imm, Ea(DATA & !IMM)], 0x0c00, At(6)),
    r("cmp", "bwl", &[Ea(ALL), D9], 0xb000, At(6)),
    r("cmpa", "wl", &[Ea(ALL), A9], 0xb0c0, Wl(8)),
    r("cmpi", "bwl", &[Imm, Ea(DATA & !IMM)], 0x0c00, At(6)),
    r("cmpm", "bwl", &[K::Post { at: 0 }, K::Post { at: 9 }], 0xb108, At(6)),
    r("tst", "bwl", &[Ea(ALL)], 0x4a00, At(6)),
    // one operand
    r("clr", "bwl", &[Ea(DALT)], 0x4200, At(6)),
    r("neg", "bwl", &[Ea(DALT)], 0x4400, At(6)),
    r("negx", "bwl", &[Ea(DALT)], 0x4000, At(6)),
    r("not", "bwl", &[Ea(DALT)], 0x4600, At(6)),
    r("tas", "b", &[Ea(DALT)], 0x4ac0, No),
    r("swap", "w", &[D0], 0x4840, No),
    r("ext", "wl", &[D0], 0x4880, Wl(6)),
    r("extb", "l", &[D0], 0x49c0, No),
    r("exg", "", &[D9, D0], 0xc140, No),
    r("exg", "", &[A9, A0], 0xc148, No),
    r("exg", "", &[D9, A0], 0xc188, No),
    r("exg", "", &[A0, D9], 0xc188, No),
    // multiply and divide
    r("muls", "w", &[Ea(DATA), D9], 0xc1c0, No),
    r("mulu", "w", &[Ea(DATA), D9], 0xc0c0, No),
    r("divs", "w", &[Ea(DATA), D9], 0x81c0, No),
    r("divu", "w", &[Ea(DATA), D9], 0x80c0, No),
    x("muls", "l", &[Ea(DATA), E12], 0x4c00, 0x0800, No),
    x("muls", "l", &[Ea(DATA), K::Pair], 0x4c00, 0x0c00, No),
    x("mulu", "l", &[Ea(DATA), E12], 0x4c00, 0x0000, No),
    x("mulu", "l", &[Ea(DATA), K::Pair], 0x4c00, 0x0400, No),
    x("divs", "l", &[Ea(DATA), K::DnTwice], 0x4c40, 0x0800, No),
    x("divs", "l", &[Ea(DATA), K::Pair], 0x4c40, 0x0c00, No),
    x("divu", "l", &[Ea(DATA), K::DnTwice], 0x4c40, 0x0000, No),
    x("divu", "l", &[Ea(DATA), K::Pair], 0x4c40, 0x0400, No),
    x("divsl", "l", &[Ea(DATA), K::Pair], 0x4c40, 0x0800, No),
    x("divul", "l", &[Ea(DATA), K::Pair], 0x4c40, 0x0000, No),
    // bit fields
    x("bftst", "", &[Ea(DN | CONTROL), Field], 0xe8c0, 0, No),
    x("bfextu", "", &[Ea(DN | CONTROL), Field, E12], 0xe9c0, 0, No),
    x("bfexts", "", &[Ea(DN | CONTROL), Field, E12], 0xebc0, 0, No),
    x("bfffo", "", &[Ea(DN | CONTROL), Field, E12], 0xedc0, 0, No),
    x("bfchg", "", &[Ea(DN | CONTROL & !PC), Field], 0xeac0, 0, No),
    x("bfclr", "", &[Ea(DN | CONTROL & !PC), Field], 0xecc0, 0, No),
    x("bfset", "", &[Ea(DN | CONTROL & !PC), Field], 0xeec0, 0, No),
    x("bfins", "", &[E12, Ea(DN | CONTROL & !PC), Field], 0xefc0, 0, No),
    // control
    x("cas", "bwl", &[E0, E6, Ea(MALT)], 0x08c0, 0, Sz::Cas),
    r("chk", "w", &[Ea(DATA), D9], 0x4180, No),
    r("chk", "l", &[Ea(DATA), D9], 0x4100, No),
    r("trap", "", &[K::Vector], 0x4e40, No),
    r("trapv", "", &[], 0x4e76, No),
    r("illegal", "", &[], 0x4afc, No),
    r("nop", "", &[], 0x4e71, No),
    r("rts", "", &[], 0x4e75, No),
    r("rtr", "", &[], 0x4e77, No),
    r("rtd", "", &[K::Imm16], 0x4e74, No),
    r("link", "w", &[A0, K::Imm16], 0x4e50, No),
    r("link", "l", &[A0, K::Imm32], 0x4808, No),
    r("unlk", "", &[A0], 0x4e58, No),
    r("jmp", "", &[Ea(CONTROL)], 0x4ec0, No),
    r("jsr", "", &[Ea(CONTROL)], 0x4e80, No),
    r("bra", "bwl", &[Branch], 0x6000, No),
    r("bsr", "bwl", &[Branch], 0x6100, No),
    c(Cc::Branch, r("b", "bwl", &[Branch], 0x6000, No)),
    r("dbra", "w", &[D0, Loop], 0x51c8, No),
    c(Cc::Int, r("db", "w", &[D0, Loop], 0x50c8, No)),
    c(Cc::Int, r("s", "b", &[Ea(DALT)], 0x50c0, No)),
    c(Cc::Int, r("trap", "", &[], 0x50fc, No)),
    c(Cc::Int, r("trap", "w", &[Imm], 0x50fa, No)),
    c(Cc::Int, r("trap", "l", &[Imm], 0x50fb, No)),
    // floating point: moves, branches, conditions
    x("fmove", "x", &[FS, FD], 0xf200, 0x0000, No),
    x("fmove", "bwlsdx", &[Ea(DATA), FD], 0xf200, 0x4000, Sz::Fpu),
    x("fmove", "bwlsdx", &[FD, Ea(DALT)], 0xf200, 0x6000, Sz::Fpu),
    x("fmove", "l", &[K::Ctl { one: true }, Ea(ALTER)], 0xf200, 0xa000, No),
    x("fmove", "l", &[Ea(ALL), K::Ctl { one: true }], 0xf200, 0x8000, No),
    x("fmovem", "l", &[K::Ctl { one: false }, Ea(ALTER)], 0xf200, 0xa000, No),
    x("fmovem", "l", &[Ea(ALL), K::Ctl { one: false }], 0xf200, 0x8000, No),
    x("fmovem", "x", &[FList, Ea(CONTROL & !PC | PRE)], 0xf200, 0xf000, No),
    x("fmovem", "x", &[Ea(CONTROL & !PC | POST), FList], 0xf200, 0xd000, No),
    x("ftst", "x", &[FS], 0xf200, 0x003a, No),
    x("ftst", "bwlsdx", &[Ea(DATA)], 0xf200, 0x403a, Sz::Fpu),
    x("fnop", "", &[], 0xf280, 0, No),
    c(Cc::F0, r("fb", "wl", &[FBranch], 0xf280, No)),
    c(Cc::F1, x("fdb", "", &[D0, Loop], 0xf248, 0, No)),
    c(Cc::F1, x("fs", "", &[Ea(DALT)], 0xf240, 0, No)),
    c(Cc::F1, x("ftrap", "", &[], 0xf27c, 0, No)),
    c(Cc::F1, x("ftrap", "w", &[Imm], 0xf27a, 0, No)),
    c(Cc::F1, x("ftrap", "l", &[Imm], 0xf27b, 0, No)),
];

const GROUPS: &[&[Row]] = &[
    FIRST,
    &addsub!("add", "adda", "addi", "addq", "addx", 0xd000, 0x0600, 0x5000),
    &addsub!("sub", "suba", "subi", "subq", "subx", 0x9000, 0x0400, 0x5100),
    &logic!("and", "andi", 0xc000, 0x0200),
    &logic!("or", "ori", 0x8000, 0x0000),
    &[
        r("eor", "bwl", &[Imm, Ea(DALT)], 0x0a00, At(6)),
        r("eor", "bwl", &[D9, Ea(DALT)], 0xb100, At(6)),
        r("eori", "bwl", &[Imm, Ea(DALT)], 0x0a00, At(6)),
        r("eori", "b", &[Imm, Ccr], 0x0a3c, No),
    ],
    &shift!("asl", "asr", 0),
    &shift!("lsl", "lsr", 1),
    &shift!("roxl", "roxr", 2),
    &shift!("rol", "ror", 3),
    &bit!("btst", 0, DATA, DATA & !IMM),
    &bit!("bchg", 1, DALT, DALT),
    &bit!("bclr", 2, DALT, DALT),
    &bit!("bset", 3, DALT, DALT),
    &fpu!("fadd", 0x22),
    &fpu!("fsub", 0x28),
    &fpu!("fmul", 0x23),
    &fpu!("fdiv", 0x20),
    &fpu!("fsglmul", 0x27),
    &fpu!("fsgldiv", 0x24),
    &fpu!("fcmp", 0x38),
    &fpu!("fsqrt", 0x04),
    &monadic!("fsqrt", 0x04),
    &fpu!("fabs", 0x18),
    &monadic!("fabs", 0x18),
    &fpu!("fneg", 0x1a),
    &monadic!("fneg", 0x1a),
];

/// All rows, in the order in which they are tried.
pub fn table() -> impl Iterator<Item = &'static Row> {
    GROUPS.iter().flat_map(|g| g.iter())
}
impl Row {
    /// The mnemonics of this row, each with the number of its condition.
    pub fn names(&self) -> Vec<(String, u16)> {
        let with = |l: &[&str], skip: usize| l.iter().enumerate().skip(skip).map(|(n, c)| (format!("{}{c}", self.name), n as u16)).collect();
        match self.cc {
            Cc::No => vec![(self.name.into(), 0)],
            Cc::Int => with(&CONDITIONS, 0),
            Cc::Branch => with(&CONDITIONS, 2),
            Cc::F0 | Cc::F1 => with(&FCONDITIONS, 0),
        }
    }
    fn condition(&self, op: &str) -> Option<u16> {
        if self.cc == Cc::No {
            return (op == self.name).then_some(0);
        }
        let c = op.strip_prefix(self.name)?;
        let (list, from): (&[&str], usize) = match self.cc {
            Cc::Int => (&CONDITIONS, 0),
            Cc::Branch => (&CONDITIONS, 2),
            _ => (&FCONDITIONS, 0),
        };
        list.iter().position(|x| *x == c).filter(|n| *n >= from).map(|n| n as u16)
    }
}
/// The static name of a mnemonic.
pub fn intern(op: &str) -> Option<&'static str> {
    static NAMES: std::sync::OnceLock<HashMap<String, &'static str>> = std::sync::OnceLock::new();
    NAMES.get_or_init(|| table().flat_map(|r| r.names()).map(|(n, _)| (n.clone(), &*n.leak())).collect()).get(op).copied()
}

// ---- encoding ----
/// Where an instruction is put, and what is known there.
struct Env<'a> {
    at: u32,
    labels: &'a HashMap<&'a str, u32>,
    /// How long a reference to a label is made: 0 the shortest.
    level: u8,
}
struct Out {
    bytes: Vec<u8>,
    /// Relocations, `at` counted from the start of the instruction.
    relocs: Vec<Reloc>,
    /// False when a label is too far for the level.
    fits: bool,
    /// The distance that was found for a PC-relative label.
    pc: Option<i32>,
}
impl Out {
    fn word(&mut self, w: u16) {
        self.bytes.extend(w.to_be_bytes())
    }
    fn long(&mut self, l: u32) {
        self.bytes.extend(l.to_be_bytes())
    }
    fn reloc(&mut self, kind: RelKind, sym: &str, add: i32) {
        self.relocs.push(Reloc { at: self.bytes.len() as u32, kind, sym: sym.into(), add })
    }
}
fn fit16(v: i64) -> bool {
    i16::try_from(v).is_ok()
}
fn fit8(v: i64) -> bool {
    i8::try_from(v).is_ok()
}
/// The first extension word of an indexed mode without its displacement.
fn index(i: Index) -> Option<u16> {
    let s = match i.scale { 1 => 0, 2 => 1, 4 => 2, 8 => 3, _ => return None };
    (i.reg < 16).then(|| (i.reg as u16) << 12 | (i.long as u16) << 11 | s << 9)
}
/// The full format: base and index suppressed or not, displacement of 0, 2 or 4 bytes.
fn full(o: &mut Out, w: u16, bs: bool, d: i32, len: u8) {
    o.word(w | 0x100 | (bs as u16) << 7 | [0x10, 0, 0x20, 0, 0x30][len as usize]);
    match len {
        2 => o.word(d as u16),
        4 => o.long(d as u32),
        _ => (),
    }
}
fn shortest(d: i32) -> u8 {
    if d == 0 { 0 } else if fit16(d as i64) { 2 } else { 4 }
}
/// An immediate of a size, as words that follow.
fn immediate(o: &mut Out, a: &Arg, size: Size) -> Option<()> {
    match (a, size) {
        (Arg::Imm(v), Size::B) => o.word((-128..256).contains(v).then_some(*v as u16)?),
        (Arg::Imm(v), Size::W) => o.word((-32768..65536).contains(v).then_some(*v as u16)?),
        (Arg::Imm(v), Size::L) => o.long((-(1i64 << 31)..1 << 32).contains(v).then_some(*v as u32)?),
        (Arg::ImmSym(s, add), Size::B) => {
            o.bytes.push(0);
            o.reloc(RelKind::Abs8, s, *add);
            o.bytes.push(0)
        }
        (Arg::ImmSym(s, add), Size::W) => {
            o.reloc(RelKind::Abs16, s, *add);
            o.word(0)
        }
        (Arg::ImmSym(s, add), Size::L) => {
            o.reloc(RelKind::Abs32, s, *add);
            o.long(0)
        }
        (Arg::Float(b), Size::S) => o.long(u32::try_from(*b).ok()?),
        (Arg::Float(b), Size::D) => o.bytes.extend(u64::try_from(*b).ok()?.to_be_bytes()),
        (Arg::Float(b), Size::X) if *b >> 96 == 0 => o.bytes.extend(&b.to_be_bytes()[4..]),
        _ => return None,
    }
    Some(())
}
/// The 6 bits of an effective address; its extension goes to the end of `o`.
fn ea(o: &mut Out, a: &Arg, set: u16, size: Option<Size>, env: &Env) -> Option<u16> {
    let reg = |n: u8| (n < 8).then_some(n as u16);
    let allow = |m: u16| (set & m != 0).then_some(());
    let reg_mode = |m: u16, mode: u16, n: u8| {
        allow(m)?;
        Some(mode << 3 | reg(n)?)
    };
    let here = env.at + o.bytes.len() as u32;
    // The distance to a label, and whether it is in this file at all.
    let near = |s: &str, add: i32| env.labels.get(s).map(|t| (*t as i32).wrapping_add(add).wrapping_sub(here as i32));
    match a {
        // The FPU takes only what fits in 32 bits from a data register.
        Arg::D(n) if !matches!(size, Some(Size::D | Size::X)) => reg_mode(DN, 0, *n),
        Arg::A(n) if size != Some(Size::B) => reg_mode(AN, 1, *n),
        Arg::Ind(n) => reg_mode(IND, 2, *n),
        Arg::Post(n) => reg_mode(POST, 3, *n),
        Arg::Pre(n) => reg_mode(PRE, 4, *n),
        Arg::Disp(n, 0) if set & IND != 0 => reg_mode(IND, 2, *n),
        Arg::Disp(n, d) => {
            if fit16(*d as i64) {
                o.word(*d as u16);
                reg_mode(DISP, 5, *n)
            } else {
                full(o, 0x40, false, *d, 4);
                reg_mode(DISP, 6, *n)
            }
        }
        Arg::Idx(b, d, i) => {
            allow(IDX)?;
            let w = index(*i)?;
            match b {
                Some(_) if fit8(*d as i64) => o.word(w | *d as u8 as u16),
                Some(_) => full(o, w, false, *d, shortest(*d)),
                None => full(o, w, true, *d, shortest(*d)),
            }
            Some(6 << 3 | reg(b.unwrap_or(0))?)
        }
        Arg::Abs(v) => {
            allow(ABS)?;
            if fit16(*v as i64) {
                o.word(*v as u16);
                Some(0x38)
            } else {
                o.long(*v as u32);
                Some(0x39)
            }
        }
        Arg::Sym(s, add) => {
            allow(ABS)?;
            o.reloc(RelKind::Abs32, s, *add);
            o.long(0);
            Some(0x39)
        }
        Arg::Pc(d) => {
            allow(PCD)?;
            if fit16(*d as i64) {
                o.word(*d as u16);
                Some(0x3a)
            } else {
                full(o, 0x40, false, *d, 4);
                Some(0x3b)
            }
        }
        Arg::PcIdx(d, i) => {
            allow(PCI)?;
            let w = index(*i)?;
            if fit8(*d as i64) { o.word(w | *d as u8 as u16) } else { full(o, w, false, *d, if fit16(*d as i64) { 2 } else { 4 }) }
            Some(0x3b)
        }
        Arg::PcRel(s, add) => {
            allow(PCD)?;
            o.pc = near(s, *add);
            match o.pc {
                Some(d) if env.level == 0 => {
                    o.fits = fit16(d as i64);
                    o.word(d as u16);
                    Some(0x3a)
                }
                Some(d) => {
                    full(o, 0x40, false, d, 4);
                    Some(0x3b)
                }
                None => {
                    // The PC counts from the extension word, the linker from the displacement.
                    o.word(0x170);
                    o.reloc(RelKind::Pc32, s, add.wrapping_add(2));
                    o.long(0);
                    Some(0x3b)
                }
            }
        }
        Arg::PcRelIdx(s, add, i) => {
            allow(PCI)?;
            let w = index(*i)?;
            o.pc = near(s, *add);
            match o.pc {
                Some(d) if env.level == 0 => {
                    o.fits = fit8(d as i64);
                    o.word(w | d as u8 as u16)
                }
                Some(d) if env.level == 1 => {
                    o.fits = fit16(d as i64);
                    full(o, w, false, d, 2)
                }
                Some(d) => full(o, w, false, d, 4),
                None => {
                    o.word(w | 0x130);
                    o.reloc(RelKind::Pc32, s, add.wrapping_add(2));
                    o.long(0)
                }
            }
            Some(0x3b)
        }
        Arg::Imm(_) | Arg::ImmSym(..) | Arg::Float(_) => {
            allow(IMM)?;
            // A float constant is given as bits; an integer one converts from b, w or l.
            immediate(o, a, size?)?;
            Some(0x3c)
        }
        _ => None,
    }
}
/// The displacement of a branch: width 1, 2 or 4 bytes, `rel` from the start of the instruction.
struct Target<'a> {
    rel: Option<i32>,
    sym: Option<(&'a str, i32)>,
}
fn target<'a>(a: &'a Arg, env: &Env) -> Option<Target<'a>> {
    match a {
        Arg::Rel(d) => (d & 1 == 0).then_some(Target { rel: Some(*d), sym: None }),
        Arg::Label(s, add) => Some(match env.labels.get(s.as_str()) {
            Some(t) => Target { rel: Some((*t as i32).wrapping_add(*add).wrapping_sub(env.at as i32)), sym: None },
            None => Target { rel: None, sym: Some((s, *add)) },
        }),
        _ => None,
    }
}
fn short_branch(d: i32) -> bool {
    // 0 and -1 in the byte mean that a longer displacement follows.
    fit8(d as i64) && d != 0 && d != -1
}
/// Encode by one row; None when the row does not take these operands.
fn by_row(row: &Row, cc: u16, i: &Ins, env: &Env) -> Option<Out> {
    let size = match i.size {
        Some(s) => Some(Some(s).filter(|s| row.sizes.contains(s.letter()))?),
        // A branch without a size gets one from the distance.
        None if row.args.iter().any(|k| matches!(k, Branch | FBranch)) => None,
        // `move` needs its size said, though the moveq row has one only.
        None if row.args.first() == Some(&K::MoveqAlias) => return None,
        None => match row.sizes {
            "" => None,
            "b" => Some(Size::B),
            "w" => Some(Size::W),
            "l" => Some(Size::L),
            "x" => Some(Size::X),
            _ => return None,
        },
    };
    if i.args.len() != row.args.len() {
        return None;
    }
    let mut w = [row.op, row.ext.unwrap_or(0)];
    match row.cc {
        Cc::No => (),
        Cc::Int | Cc::Branch => w[0] |= cc << 8,
        Cc::F0 => w[0] |= cc,
        Cc::F1 => w[1] |= cc,
    }
    let n = size.map_or(0, |s| s as u16);
    match row.sz {
        Sz::No => (),
        At(at) => w[0] |= n << at,
        Move => w[0] |= [1, 3, 2][n as usize] << 12,
        Wl(at) => w[0] |= ((size == Some(Size::L)) as u16) << at,
        Sz::Cas => w[0] |= (n + 1) << 9,
        Sz::Fpu => w[1] |= [6, 4, 0, 1, 5, 2][n as usize] << 10,
    }
    let words = 2 + 2 * row.ext.is_some() as usize;
    let mut o = Out { bytes: vec![0; words], relocs: vec![], fits: true, pc: None };
    let reg = |n: &u8| (*n < 8).then_some(*n as u16);
    let imm = |a: &Arg, lo: i64, hi: i64| match a {
        Arg::Imm(v) if (lo..=hi).contains(v) => Some(*v),
        _ => None,
    };
    for (k, a) in row.args.iter().zip(&i.args) {
        match (k, a) {
            (Ea(set), _) => w[0] |= ea(&mut o, a, *set, size, env)?,
            (Dest(set), _) => {
                let m = ea(&mut o, a, *set, size, env)?;
                w[0] |= (m & 7) << 9 | (m >> 3) << 6
            }
            (K::Dn { w: x, at }, Arg::D(n)) | (K::An { w: x, at }, Arg::A(n)) => w[*x as usize] |= reg(n)? << at,
            (K::Post { at }, Arg::Post(n)) | (K::Pre { at }, Arg::Pre(n)) => w[0] |= reg(n)? << at,
            (K::Fp { at }, Arg::Fp(n)) => w[1] |= reg(n)? << at,
            (K::FpBoth, Arg::Fp(n)) => w[1] |= reg(n)? << 10 | reg(n)? << 7,
            (Quick, _) => w[0] |= (imm(a, 1, 8)? as u16 & 7) << 9,
            (Moveq, _) => w[0] |= imm(a, -128, 127)? as u16 & 0xff,
            (K::MoveqAlias, _) => {
                let v = imm(a, -(1 << 31), (1 << 32) - 1)? as u32 as i32;
                w[0] |= fit8(v as i64).then_some(v as u16 & 0xff)?
            }
            (Imm, _) => immediate(&mut o, a, size?)?,
            (K::Imm16, _) => o.word(imm(a, -32768, 32767)? as u16),
            (K::Imm32, _) => o.long(imm(a, i32::MIN as i64, i32::MAX as i64)? as u32),
            (K::Vector, _) => w[0] |= imm(a, 0, 15)? as u16,
            (BitNo, _) => w[1] |= imm(a, 0, if matches!(i.args[1], Arg::D(_)) { 31 } else { 7 })? as u16,
            (List, Arg::Regs(m)) if *m != 0 => w[1] |= if matches!(i.args[1], Arg::Pre(_)) { m.reverse_bits() } else { *m },
            (FList, Arg::Fregs(m)) if *m != 0 => {
                // Below -(an) the other mode and the other order.
                let pre = matches!(i.args[1], Arg::Pre(_));
                if pre {
                    w[1] &= !0x1000
                }
                w[1] |= if pre { *m } else { m.reverse_bits() } as u16
            }
            (K::Ctl { one }, Arg::Ctl(m)) if *m > 0 && *m < 8 && (m.count_ones() == 1) == *one => {
                // An data register holds one of them, an address register only fpiar.
                let other = &i.args[if w[1] & 0x2000 != 0 { 1 } else { 0 }];
                if matches!(other, Arg::A(_)) && *m != 1 || !*one && matches!(other, Arg::D(_) | Arg::A(_) | Arg::Imm(_) | Arg::ImmSym(..)) {
                    return None;
                }
                w[1] |= (*m as u16) << 10
            }
            (Ccr, Arg::Ccr) => (),
            (Branch, _) => {
                let t = target(a, env)?;
                let width = match (size, t.rel) {
                    (Some(Size::B), _) => 1,
                    (Some(Size::W), _) => 2,
                    (Some(_), _) => 4,
                    (None, None) => 4,
                    (None, Some(d)) if matches!(a, Arg::Rel(_)) => if short_branch(d.wrapping_sub(2)) { 1 } else if fit16(d as i64 - 2) { 2 } else { 4 },
                    (None, Some(_)) => [1, 2, 4][env.level.min(2) as usize],
                };
                let d = t.rel.map_or(0, |d| d.wrapping_sub(2));
                if t.rel.is_some() {
                    o.fits = match width { 1 => short_branch(d), 2 => fit16(d as i64), _ => true };
                }
                match width {
                    1 => {
                        if let Some((s, add)) = t.sym {
                            o.relocs.push(Reloc { at: 1, kind: RelKind::Pc8, sym: s.into(), add: add.wrapping_sub(1) })
                        }
                        w[0] |= d as u16 & 0xff
                    }
                    2 => {
                        if let Some((s, add)) = t.sym {
                            o.reloc(RelKind::Pc16, s, add)
                        }
                        o.word(d as u16)
                    }
                    _ => {
                        w[0] |= 0xff;
                        if let Some((s, add)) = t.sym {
                            o.reloc(RelKind::Pc32, s, add)
                        }
                        o.long(d as u32)
                    }
                }
            }
            (FBranch, _) => {
                let t = target(a, env)?;
                let d = t.rel.map_or(0, |d| d.wrapping_sub(2));
                let long = match (size, t.rel) {
                    (Some(s), _) => s == Size::L,
                    (None, None) => true,
                    (None, Some(_)) if matches!(a, Arg::Rel(_)) => !fit16(d as i64),
                    (None, Some(_)) => env.level > 0,
                };
                if long {
                    w[0] |= 0x40;
                    if let Some((s, add)) = t.sym {
                        o.reloc(RelKind::Pc32, s, add)
                    }
                    o.long(d as u32)
                } else {
                    o.fits = fit16(d as i64);
                    if let Some((s, add)) = t.sym {
                        o.reloc(RelKind::Pc16, s, add)
                    }
                    o.word(d as u16)
                }
            }
            (Loop, _) => {
                // A loop stays in its file: `as` makes a long jump of one that does not.
                let d = target(a, env)?.rel?.wrapping_sub(o.bytes.len() as i32);
                o.fits = fit16(d as i64);
                o.word(d as u16)
            }
            (K::Pair, Arg::Pair(h, l)) => w[1] |= reg(l)? << 12 | reg(h)?,
            (K::DnTwice, Arg::D(n)) => w[1] |= reg(n)? << 12 | reg(n)?,
            (Field, Arg::Field(off, width)) => {
                w[1] |= match off {
                    Part::Imm(v) => (*v < 32).then_some((*v as u16) << 6)?,
                    Part::D(n) => 0x800 | reg(n)? << 6,
                };
                w[1] |= match width {
                    Part::Imm(v) => (1..=32).contains(v).then_some(*v as u16 & 31)?,
                    Part::D(n) => 0x20 | reg(n)?,
                }
            }
            _ => return None,
        }
    }
    o.bytes[..2].copy_from_slice(&w[0].to_be_bytes());
    if row.ext.is_some() {
        o.bytes[2..4].copy_from_slice(&w[1].to_be_bytes());
    }
    Some(o)
}
fn encode_in(rows: &[(&Row, u16)], i: &Ins, env: &Env) -> Res<Out> {
    match rows.iter().find_map(|(r, cc)| by_row(r, *cc, i, env)) {
        Some(o) => Ok(o),
        None => err(0, format!("m68k: no such instruction: {i}")),
    }
}
fn rows_of(op: &str) -> Vec<(&'static Row, u16)> {
    table().filter_map(|r| r.condition(op).map(|c| (r, c))).collect()
}
fn too_far<T>(i: &Ins) -> Res<T> {
    err(0, format!("m68k: too far: {i}"))
}
/// One instruction at address 0, where no label is known: symbols get relocations.
pub fn encode(i: &Ins) -> Res<(Vec<u8>, Vec<Reloc>)> {
    let o = encode_in(&rows_of(i.op), i, &Env { at: 0, labels: &HashMap::new(), level: 0 })?;
    if !o.fits {
        return too_far(i);
    }
    Ok((o.bytes, o.relocs))
}

// ---- programs ----
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Item {
    Label(String),
    Ins(Ins),
    /// To a multiple of a power of two from 2 on, filled with nop.
    Align(u32),
    /// Data among the code, an even number of bytes.
    Bytes(Vec<u8>),
}
#[derive(Debug, Clone)]
pub struct Code {
    pub bytes: Vec<u8>,
    pub labels: BTreeMap<String, u32>,
    pub relocs: Vec<Reloc>,
    /// The items with the lengths that were chosen written into them; `text` gives them to `as`.
    pub items: Vec<Item>,
}
/// Put a piece of code together. Every reference to a label starts as short as there is and
/// only grows, until all fit; so the result does not depend on any order among the labels.
pub fn assemble(items: &[Item]) -> Res<Code> {
    let rows: HashMap<&str, Vec<_>> = items.iter().filter_map(|i| match i { Item::Ins(i) => Some((i.op, rows_of(i.op))), _ => None }).collect();
    let mut labels: HashMap<&str, u32> = HashMap::new();
    for i in items {
        match i {
            Item::Label(l) => {
                if labels.insert(l, 0).is_some() {
                    return err(0, format!("m68k: label '{l}' twice"));
                }
            }
            Item::Align(n) if *n < 2 || !n.is_power_of_two() => return err(0, format!("m68k: alignment {n}")),
            Item::Bytes(b) if b.len() % 2 != 0 => return err(0, "m68k: an odd number of bytes among the code"),
            _ => (),
        }
    }
    let pad = |at: u32, n: u32| at.next_multiple_of(n) - at;
    let mut level = vec![0u8; items.len()];
    let mut len = vec![0u32; items.len()];
    let mut first = true;
    loop {
        let mut at = 0;
        for (k, i) in items.iter().enumerate() {
            match i {
                Item::Label(l) => *labels.get_mut(l.as_str()).unwrap() = at,
                Item::Align(n) => len[k] = pad(at, *n),
                Item::Bytes(b) => len[k] = b.len() as u32,
                Item::Ins(_) => (),
            }
            at += len[k];
        }
        let (mut at, mut changed) = (0, first);
        for (k, i) in items.iter().enumerate() {
            if let Item::Ins(i) = i {
                let o = encode_in(&rows[i.op], i, &Env { at, labels: &labels, level: level[k] })?;
                // The first round only measures: labels further on are not placed yet.
                if !o.fits && !first {
                    if level[k] == 2 {
                        return too_far(i);
                    }
                    level[k] += 1;
                    changed = true;
                }
                changed |= len[k] != o.bytes.len() as u32;
                len[k] = o.bytes.len() as u32;
            }
            at += if let Item::Align(n) = i { pad(at, *n) } else { len[k] };
        }
        first = false;
        if !changed {
            break;
        }
    }
    let mut code = Code { bytes: vec![], labels: labels.iter().map(|(n, a)| (n.to_string(), *a)).collect(), relocs: vec![], items: vec![] };
    for (k, i) in items.iter().enumerate() {
        let at = code.bytes.len() as u32;
        let mut done = i.clone();
        match i {
            Item::Label(_) => (),
            Item::Align(n) => (0..pad(at, *n) / 2).for_each(|_| code.bytes.extend([0x4e, 0x71])),
            Item::Bytes(b) => code.bytes.extend(b),
            Item::Ins(i) => {
                let o = encode_in(&rows[i.op], i, &Env { at, labels: &labels, level: level[k] })?;
                if !o.fits {
                    return too_far(i);
                }
                done = Item::Ins(resolved(i, &o));
                code.relocs.extend(o.relocs.into_iter().map(|r| Reloc { at: at + r.at, ..r }));
                code.bytes.extend(o.bytes);
            }
        }
        code.items.push(done);
    }
    Ok(code)
}
/// The instruction with its lengths fixed: sizes on branches, numbers for what is near the PC.
fn resolved(i: &Ins, o: &Out) -> Ins {
    let mut r = i.clone();
    if let Some(d) = o.pc {
        for a in &mut r.args {
            match a {
                Arg::PcRel(..) => *a = Arg::Pc(d),
                Arg::PcRelIdx(_, _, x) => *a = Arg::PcIdx(d, *x),
                _ => (),
            }
        }
    }
    let branch = matches!(i.args.last(), Some(Arg::Label(..) | Arg::Rel(_)));
    if branch && (i.op.starts_with('b') || i.op.starts_with("fb")) {
        r.size = Some(match o.bytes.len() {
            2 => Size::B,
            6 => Size::L,
            _ => Size::W,
        });
    }
    r
}

// ---- text ----
fn an(n: u8) -> String {
    if n == 7 { "%sp".into() } else { format!("%a{n}") }
}
fn rn(n: u8) -> String {
    if n < 8 { format!("%d{n}") } else { an(n - 8) }
}
fn xn(i: &Index) -> String {
    format!("{}.{}*{}", rn(i.reg), if i.long { 'l' } else { 'w' }, i.scale)
}
fn plus(s: &str, add: i32) -> String {
    if add == 0 { s.into() } else { format!("{s}{add:+}") }
}
fn list(m: u16, name: impl Fn(u8) -> String) -> String {
    (0..16).filter(|b| m >> b & 1 != 0).map(name).collect::<Vec<_>>().join("/")
}
impl std::fmt::Display for Arg {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let s = match self {
            Arg::D(n) => format!("%d{n}"),
            Arg::A(n) => an(*n),
            Arg::Fp(n) => format!("%fp{n}"),
            Arg::Ind(n) => format!("({})", an(*n)),
            Arg::Post(n) => format!("({})+", an(*n)),
            Arg::Pre(n) => format!("-({})", an(*n)),
            Arg::Disp(n, d) => format!("({d},{})", an(*n)),
            // Without a base register a zero one is named, or an address register as index would be the base.
            Arg::Idx(b, d, i) => format!("({d},{},{})", b.map_or("%za0".into(), an), xn(i)),
            Arg::Abs(v) => format!("({v}).{}", if fit16(*v as i64) { 'w' } else { 'l' }),
            Arg::Sym(s, o) => format!("({}).l", plus(s, *o)),
            Arg::Pc(d) => format!("({d},%pc)"),
            Arg::PcIdx(d, i) => format!("({d},%pc,{})", xn(i)),
            Arg::PcRel(s, o) => format!("({},%pc)", plus(s, *o)),
            Arg::PcRelIdx(s, o, i) => format!("({},%pc,{})", plus(s, *o), xn(i)),
            Arg::Imm(v) => format!("#{v}"),
            Arg::ImmSym(s, o) => format!("#{}", plus(s, *o)),
            // `as` takes a number given to a float instruction as its bits.
            Arg::Float(b) => format!("#{b:#x}"),
            Arg::Regs(m) => list(*m, rn),
            Arg::Fregs(m) => list(*m as u16, |n| format!("%fp{n}")),
            Arg::Ctl(m) => [(4, "%fpcr"), (2, "%fpsr"), (1, "%fpiar")].iter().filter(|x| m & x.0 != 0).map(|x| x.1).collect::<Vec<_>>().join("/"),
            Arg::Ccr => "%ccr".into(),
            Arg::Pair(h, l) => format!("%d{h}:%d{l}"),
            Arg::Field(o, w) => {
                let p = |p: &Part| match p { Part::Imm(v) => format!("#{v}"), Part::D(n) => format!("%d{n}") };
                format!("{{{}:{}}}", p(o), p(w))
            }
            Arg::Label(s, o) => plus(s, *o),
            Arg::Rel(d) => format!(".{d:+}"),
        };
        f.write_str(&s)
    }
}
impl std::fmt::Display for Ins {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.op)?;
        match self.size {
            Some(Size::B) if matches!(self.args.last(), Some(Arg::Label(..) | Arg::Rel(_))) => f.write_str(".s")?,
            // `as` has no `.w` for fbcc.
            Some(Size::W) if self.op.starts_with("fb") => (),
            Some(s) => write!(f, ".{}", s.letter())?,
            None => (),
        }
        for (n, a) in self.args.iter().enumerate() {
            // A bit field belongs to the operand before it.
            let sep = if n == 0 { " " } else if matches!(a, Arg::Field(..)) { "" } else { "," };
            write!(f, "{sep}{a}")?
        }
        Ok(())
    }
}
/// A piece of code as a file for `as`.
pub fn text(items: &[Item]) -> String {
    let mut s = String::new();
    for i in items {
        match i {
            Item::Label(l) => writeln!(s, "{l}:"),
            Item::Ins(i) => writeln!(s, "        {i}"),
            Item::Align(n) => writeln!(s, "        .balignw {n},0x4e71"),
            Item::Bytes(b) => writeln!(s, "        .byte {}", b.iter().map(|b| b.to_string()).collect::<Vec<_>>().join(",")),
        }
        .unwrap()
    }
    s
}
