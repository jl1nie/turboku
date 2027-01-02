//! Point 1 of M68K.md. `tests/m68k/forms.txt` holds, one to a line, the bytes, the relocations
//! and the text of every form, made from the table of the encoder: any other encoder can be
//! checked against it. With GNU `as` for the m68k the text of every form is assembled for the
//! 68040 and has to give the same. `KU_M68K_BLESS=1` writes the file anew after that.
use ku::m68k::asm::*;
use ku::m68k::elf::{Reloc, RelKind};
use std::collections::HashSet;
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

const AS: &str = "/usr/bin/m68k-linux-gnu-as";
const OBJCOPY: &str = "/usr/bin/m68k-linux-gnu-objcopy";
const READELF: &str = "/usr/bin/m68k-linux-gnu-readelf";

fn idx(reg: u8, long: bool, scale: u8) -> Index {
    Index { reg, long, scale }
}
/// The operands of one addressing mode, at the limits of their fields.
fn mode(m: u16, size: Option<Size>) -> Vec<Arg> {
    use Arg::*;
    let (a, b, c) = (idx(0, false, 1), idx(15, true, 8), idx(7, false, 2));
    let sym = || "ext".to_string();
    match m {
        DN => vec![D(0), D(7)],
        AN => vec![A(0), A(7)],
        IND => vec![Ind(0), Ind(7)],
        POST => vec![Post(0), Post(7)],
        PRE => vec![Pre(0), Pre(7)],
        DISP => vec![Disp(0, -32768), Disp(7, 32767), Disp(1, 0), Disp(2, 32768), Disp(3, -32769), Disp(4, i32::MIN), Disp(5, i32::MAX)],
        IDX => vec![
            Idx(Some(0), 0, a), Idx(Some(7), 127, b), Idx(Some(1), -128, c), Idx(Some(2), 128, a), Idx(Some(3), -129, b),
            Idx(Some(4), 32767, c), Idx(Some(5), -32768, a), Idx(Some(6), 32768, idx(9, true, 4)), Idx(Some(0), -32769, a),
            Idx(Some(0), i32::MAX, a), Idx(None, 0, a), Idx(None, 0, b), Idx(None, -32768, idx(8, false, 1)), Idx(None, 32767, c), Idx(None, 32768, a),
        ],
        ABS => vec![Abs(0), Abs(32767), Abs(-32768), Abs(32768), Abs(-32769), Abs(i32::MAX), Sym(sym(), 0), Sym(sym(), -4)],
        PCD => vec![Pc(0), Pc(32767), Pc(-32768), Pc(32768), Pc(-32769), PcRel(sym(), 0), PcRel(sym(), 8)],
        PCI => vec![PcIdx(0, a), PcIdx(127, b), PcIdx(-128, c), PcIdx(128, a), PcIdx(-129, b), PcIdx(32767, c), PcIdx(-32769, a), PcRelIdx(sym(), 4, a)],
        _ => immediates(size),
    }
}
fn immediates(size: Option<Size>) -> Vec<Arg> {
    use Arg::*;
    let v: &[i64] = match size {
        Some(Size::B) => &[-128, 255, 0, 1, 8],
        Some(Size::W) => &[-32768, 65535, 0, 1, 8, 9, 255],
        Some(Size::L) => &[-(1 << 31), (1 << 32) - 1, 0, 1, 8, 9, 127, 128, -128, -129, 32768],
        Some(Size::S) => return [0, 1, 0x3fc0_0000, 0xffff_ffff].map(Float).to_vec(),
        Some(Size::D) => return [0, 1, 0x3ff8_0000_0000_0000, u64::MAX as u128].map(Float).to_vec(),
        Some(Size::X) => return [0, 1, 0x3fff_0000_8000_0000_0000_0000, 0xffff_0000_ffff_ffff_ffff_ffff].map(Float).to_vec(),
        None => return vec![Imm(1)],
    };
    let mut r: Vec<Arg> = v.iter().map(|v| Imm(*v)).collect();
    if size.is_some() {
        r.push(ImmSym("ext".into(), 2));
    }
    r
}
/// What to try for one operand. `all`: every limit of every mode, not only one of each.
fn samples(k: K, size: Option<Size>, all: bool, turn: &mut usize) -> Vec<Arg> {
    use Arg::*;
    let imm = |v: &[i64]| v.iter().map(|v| Imm(*v)).collect::<Vec<_>>();
    match k {
        K::Ea(set) | K::Dest(set) => {
            let mut r = vec![];
            for b in 0..11 {
                if set & 1 << b != 0 {
                    let l = mode(1 << b, size);
                    if all {
                        r.extend(l)
                    } else {
                        // One of each, another one in the next row.
                        *turn += 1;
                        r.push(l[*turn % l.len()].clone())
                    }
                }
            }
            r
        }
        K::Dn { .. } => vec![D(0), D(7)],
        K::An { .. } => vec![A(0), A(7)],
        K::Post { .. } => vec![Post(0), Post(7)],
        K::Pre { .. } => vec![Pre(0), Pre(7)],
        K::Fp { .. } | K::FpBoth => vec![Fp(0), Fp(7)],
        K::Quick => imm(&[1, 8]),
        K::Moveq => imm(&[-128, 127, 0]),
        K::MoveqAlias => imm(&[-128, 127, 0, -1, 0xffff_ffff, 0xffff_ff80]),
        K::Imm => immediates(size),
        K::Imm16 => imm(&[-32768, 32767, 0]),
        K::Imm32 => imm(&[i32::MIN as i64, i32::MAX as i64, -32769, 32768]),
        K::Vector => imm(&[0, 15]),
        K::BitNo => imm(&[0, 7, 31]),
        K::List => [1, 0x8000, 0xffff, 0x0f0f, 0x0100].map(Regs).to_vec(),
        K::FList => [1, 0x80, 0xff, 0x3c].map(Fregs).to_vec(),
        K::Ctl { one: true } => [4, 2, 1].map(Ctl).to_vec(),
        K::Ctl { one: false } => [6, 5, 3, 7].map(Ctl).to_vec(),
        K::Ccr => vec![Ccr],
        K::Branch | K::FBranch => {
            let r: &[i32] = match size {
                Some(Size::B) => &[-126, 0, 4, 128],
                Some(Size::W) => &[-32766, 32768, 2, 0, 130],
                _ => &[-1048576, 1048576, 2, 0],
            };
            r.iter().map(|d| Rel(*d)).chain([Label("ext".into(), 0)]).collect()
        }
        K::Loop => [0, -32766, 32768, 4].map(Rel).to_vec(),
        K::Pair => vec![Pair(0, 1), Pair(7, 0), Pair(1, 7), Pair(3, 3)],
        K::DnTwice => vec![D(0), D(7)],
        K::Field => [(Part::Imm(0), Part::Imm(1)), (Part::Imm(31), Part::Imm(32)), (Part::D(0), Part::D(7)), (Part::D(7), Part::Imm(5)), (Part::Imm(3), Part::D(2))].map(|f| Field(f.0, f.1)).to_vec(),
    }
}
/// Every form: each row, each of its names and sizes, each operand at its limits while the
/// others stay.
fn forms() -> Vec<Ins> {
    let mut out = vec![];
    let mut seen = HashSet::new();
    let mut turn = 0;
    for row in table() {
        let mut sizes: Vec<Option<Size>> = [Size::B, Size::W, Size::L, Size::S, Size::D, Size::X].into_iter().filter(|s| row.sizes.contains(s.letter())).map(Some).collect();
        if sizes.is_empty() {
            sizes.push(None);
        }
        // The rows that stand for all others with the same kinds of operand.
        let all = matches!(row.name, "move" | "lea") || row.name == "fmove" && row.sz == Sz::Fpu;
        for (n, (name, _)) in row.names().into_iter().enumerate() {
            let op = intern(&name).unwrap();
            for &size in &sizes {
                let lists: Vec<Vec<Arg>> = row.args.iter().map(|k| samples(*k, size, all, &mut turn)).collect();
                let first: Vec<usize> = vec![0; lists.len()];
                let last: Vec<usize> = lists.iter().map(|l| l.len() - 1).collect();
                let mut picks = vec![first.clone(), last];
                // Conditions after the first only show where their number goes.
                if n == 0 {
                    for (p, l) in lists.iter().enumerate() {
                        for v in 0..l.len() {
                            // With a register in the other places, so that every mode is taken.
                            let mut pick = first.clone();
                            pick[p] = v;
                            picks.push(pick);
                        }
                    }
                }
                for pick in picks {
                    let args: Vec<Arg> = pick.iter().zip(&lists).map(|(v, l)| l[*v].clone()).collect();
                    let i = Ins { op, size, args };
                    if encode(&i).is_ok() && seen.insert(i.to_string()) {
                        out.push(i)
                    }
                }
            }
        }
    }
    out
}
fn hex(b: &[u8]) -> String {
    b.iter().fold(String::new(), |mut s, b| {
        write!(s, "{b:02x}").unwrap();
        s
    })
}
fn kind(k: RelKind) -> &'static str {
    match k { RelKind::Abs32 => "32", RelKind::Abs16 => "16", RelKind::Abs8 => "8", RelKind::Pc32 => "PC32", RelKind::Pc16 => "PC16", RelKind::Pc8 => "PC8" }
}
fn reloc(at: u32, k: &str, sym: &str, add: i32) -> String {
    format!("R_68K_{k}@{at}:{sym}{add:+}")
}
fn relocs(l: &[Reloc]) -> Vec<String> {
    l.iter().map(|r| reloc(r.at, kind(r.kind), &r.sym, r.add)).collect()
}
/// `bytes [relocations]<tab>text`
fn line(i: &Ins) -> String {
    let (b, r) = encode(i).unwrap();
    let r = relocs(&r).iter().fold(String::new(), |s, r| s + " " + r);
    format!("{}{r}\t{i}", hex(&b))
}
fn work(name: &str) -> PathBuf {
    let d = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::create_dir_all(&d).unwrap();
    d
}
/// The text section and its relocations as `as` makes them; None without `as`.
fn gas(name: &str, src: &str) -> Option<(Vec<u8>, Vec<(u32, String, String, i32)>)> {
    if !Path::new(AS).exists() {
        eprintln!("skipped: no {AS}");
        return None;
    }
    let d = work(name);
    let [s, o, bin] = ["a.s", "a.o", "a.bin"].map(|f| d.join(f));
    std::fs::write(&s, src).unwrap();
    let run = |c: &mut Command| {
        let r = c.output().unwrap();
        assert!(r.status.success(), "{c:?}\n{}", String::from_utf8_lossy(&r.stderr).chars().take(3000).collect::<String>());
        String::from_utf8(r.stdout).unwrap()
    };
    run(Command::new(AS).arg("-m68040").arg("-o").arg(&o).arg(&s));
    run(Command::new(OBJCOPY).args(["-O", "binary", "-j", ".text"]).arg(&o).arg(&bin));
    // offset info type value name + addend; a symbol of this file stands for its section.
    let r = run(Command::new(READELF).arg("-rW").arg(&o));
    let r = r.lines().filter_map(|l| {
        let w: Vec<&str> = l.split_whitespace().collect();
        let k = w.get(2)?.strip_prefix("R_68K_")?;
        let add = i64::from_str_radix(w[6], 16).unwrap() as i32;
        Some((u32::from_str_radix(w[0], 16).unwrap(), k.into(), w[4].into(), if w[5] == "-" { -add } else { add }))
    }).collect();
    Some((std::fs::read(bin).unwrap(), r))
}

#[test]
fn every_form_is_as_the_assembler_makes_it() {
    let forms = forms();
    let lines: Vec<String> = forms.iter().map(line).collect();
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/m68k/forms.txt");
    // Each form in its own block of 32 bytes. A short branch to a symbol elsewhere only goes
    // through `as` near the start of a file, so each of those has a file of its own.
    const FILL: u8 = 0xa5;
    let alone = |i: &Ins| encode(i).unwrap().1.iter().any(|r| matches!(r.kind, RelKind::Pc8 | RelKind::Pc16));
    let (single, block): (Vec<usize>, Vec<usize>) = (0..forms.len()).partition(|n| alone(&forms[*n]));
    let mut groups = vec![("forms".to_string(), block)];
    groups.extend(single.iter().map(|n| (format!("form{n}"), vec![*n])));
    if Path::new(AS).exists() {
        let mut wrong = vec![];
        for (name, group) in groups {
            let mut src = String::new();
            for n in &group {
                writeln!(src, "        {}\n        .balign 32,{FILL}", forms[*n]).unwrap();
            }
            let (text, found) = gas(&name, &src).unwrap();
            assert_eq!(text.len(), group.len() * 32);
            for (k, n) in group.iter().enumerate() {
                let (b, r) = encode(&forms[*n]).unwrap();
                let block = &text[k * 32..k * 32 + 32];
                let there: Vec<String> = found.iter().filter(|r| r.0 as usize / 32 == k).map(|r| reloc(r.0 % 32, &r.1, &r.2, r.3)).collect();
                if block[..b.len()] != b[..] || block[b.len()..].iter().any(|x| *x != FILL) || there != relocs(&r) {
                    wrong.push(format!("{}\n    as: {} {there:?}", lines[*n], hex(block).trim_end_matches("a5")));
                }
            }
        }
        assert!(wrong.is_empty(), "{} of {} forms differ:\n{}", wrong.len(), forms.len(), wrong.iter().take(40).cloned().collect::<Vec<_>>().join("\n"));
        println!("{} forms are as `as` makes them", forms.len());
        if std::env::var_os("KU_M68K_BLESS").is_some() {
            std::fs::write(&file, lines.iter().map(|l| format!("{l}\n")).collect::<String>()).unwrap();
        }
    } else {
        eprintln!("skipped: no {AS}; only the stored forms are compared");
    }
    let stored = std::fs::read_to_string(&file).expect("tests/m68k/forms.txt: make it with KU_M68K_BLESS=1");
    let stored: Vec<&str> = stored.lines().collect();
    for (a, b) in lines.iter().zip(&stored) {
        assert_eq!(a, b, "not what is stored");
    }
    assert_eq!(lines.len(), stored.len());
}

#[test]
fn every_row_has_a_form() {
    let forms = forms();
    for row in table() {
        for (name, _) in row.names() {
            assert!(forms.iter().any(|i| i.op == name), "{name}");
        }
    }
}

fn ins(op: &str, size: Option<Size>, args: &[Arg]) -> Ins {
    Ins { op: intern(op).unwrap_or_else(|| panic!("{op}")), size, args: args.to_vec() }
}

#[test]
fn what_cannot_be_encoded_is_refused() {
    use Arg::*;
    let (b, w, l) = (Some(Size::B), Some(Size::W), Some(Size::L));
    let (s, d, x) = (Some(Size::S), Some(Size::D), Some(Size::X));
    let i1 = idx(0, false, 1);
    let lab = || Label("ext".into(), 0);
    let bad = [
        ins("move", b, &[A(0), D(0)]),
        ins("move", b, &[D(0), A(0)]),
        ins("move", None, &[D(0), D(1)]),
        ins("move", l, &[D(0), Imm(1)]),
        ins("move", l, &[D(0), Pc(0)]),
        ins("move", b, &[Imm(256), D(0)]),
        ins("move", b, &[Imm(-129), D(0)]),
        ins("move", w, &[Imm(65536), D(0)]),
        ins("move", l, &[Imm(1 << 32), D(0)]),
        ins("move", l, &[D(8), D(0)]),
        ins("move", l, &[Ind(8), D(0)]),
        ins("move", l, &[Idx(Some(0), 0, idx(0, false, 3)), D(0)]),
        ins("move", l, &[Idx(Some(0), 0, idx(16, false, 1)), D(0)]),
        ins("moveq", l, &[Imm(128), D(0)]),
        ins("moveq", l, &[Imm(-129), D(0)]),
        ins("addq", l, &[Imm(0), D(0)]),
        ins("addq", l, &[Imm(9), D(0)]),
        ins("addq", b, &[Imm(1), A(0)]),
        ins("add", b, &[A(0), D(0)]),
        ins("add", l, &[D(0), Pc(0)]),
        ins("and", l, &[A(0), D(0)]),
        ins("eor", l, &[Ind(0), D(0)]),
        ins("lea", l, &[D(0), A(0)]),
        ins("lea", l, &[Post(0), A(0)]),
        ins("jmp", None, &[Pre(0)]),
        ins("clr", l, &[A(0)]),
        ins("clr", l, &[Pc(0)]),
        ins("tst", b, &[A(0)]),
        ins("asl", l, &[Imm(9), D(0)]),
        ins("asl", l, &[Ind(0)]),
        ins("asl", w, &[D(0)]),
        ins("btst", None, &[Imm(32), D(0)]),
        ins("btst", None, &[Imm(8), Ind(0)]),
        ins("bset", None, &[Imm(0), Pc(0)]),
        ins("bfextu", None, &[Ind(0), Field(Part::Imm(32), Part::Imm(1)), D(0)]),
        ins("bfextu", None, &[Ind(0), Field(Part::Imm(0), Part::Imm(0)), D(0)]),
        ins("bfextu", None, &[Ind(0), Field(Part::Imm(0), Part::Imm(33)), D(0)]),
        ins("bfins", None, &[D(0), Pc(0), Field(Part::Imm(0), Part::Imm(1))]),
        ins("bftst", None, &[Post(0), Field(Part::Imm(0), Part::Imm(1))]),
        ins("trap", None, &[Imm(16)]),
        ins("rtd", None, &[Imm(32768)]),
        ins("link", w, &[A(6), Imm(-32769)]),
        ins("movem", l, &[Regs(0), Pre(7)]),
        ins("movem", l, &[Regs(1), Post(7)]),
        ins("movem", l, &[Pre(7), Regs(1)]),
        ins("cas", l, &[D(0), D(1), D(2)]),
        ins("bra", b, &[Rel(2)]),
        ins("bra", b, &[Rel(1)]),
        ins("bra", b, &[Rel(130)]),
        ins("bra", b, &[Rel(-128)]),
        ins("bra", w, &[Rel(32770)]),
        ins("bra", w, &[Rel(-32768)]),
        ins("bra", w, &[Rel(3)]),
        ins("dbf", w, &[D(0), Rel(32770)]),
        ins("fbeq", w, &[Rel(32770)]),
        ins("fdbeq", w, &[D(0), Rel(32772)]),
        ins("fmove", d, &[D(0), Fp(0)]),
        ins("fmove", x, &[D(0), Fp(0)]),
        ins("fmove", d, &[Fp(0), D(0)]),
        ins("fmove", l, &[A(0), Fp(0)]),
        ins("fmove", x, &[Fp(0), Fp(8)]),
        ins("fmove", s, &[Imm(1), Fp(0)]),
        ins("fmove", l, &[Float(1), Fp(0)]),
        ins("fmove", s, &[Float(1 << 32), Fp(0)]),
        ins("fmove", d, &[Float(1 << 64), Fp(0)]),
        ins("fmove", x, &[Float(1 << 96), Fp(0)]),
        ins("fmove", l, &[Ctl(6), D(0)]),
        ins("fmove", l, &[Ctl(4), A(0)]),
        ins("fmovem", l, &[Ctl(6), D(0)]),
        ins("fmovem", x, &[Fregs(1), Post(0)]),
        ins("fmovem", x, &[Pre(0), Fregs(1)]),
        ins("fadd", w, &[Fp(0), Fp(1)]),
        ins("fseq", b, &[A(0)]),
        ins("bra", None, &[D(0)]),
        ins("jsr", None, &[lab()]),
        ins("dbf", w, &[D(0), lab()]),
        ins("move", l, &[Idx(None, 0, i1), Pc(0)]),
    ];
    for i in &bad {
        assert!(encode(i).is_err(), "{i} was taken: {}", hex(&encode(i).unwrap().0));
    }
    // What traps on a 68040, and what is left out, has no name.
    for op in ["fint", "fintrz", "fmovecr", "fsin", "fgetexp", "fscale", "fmod", "frem", "callm", "rtm", "movep"] {
        assert_eq!(intern(op), None, "{op}");
    }
}

/// A piece of code with references at `gap` bytes, forwards and back.
fn reach(gap: usize) -> Vec<Item> {
    let mut v = vec![];
    let l = |n: &str| Arg::Label(n.into(), 0);
    let x = idx(0, true, 1);
    let refs = [
        ("bra", None, vec![l("far")]),
        ("bsr", None, vec![l("far")]),
        ("beq", None, vec![l("far")]),
        ("fbne", None, vec![l("far")]),
        ("lea", None, vec![Arg::PcRel("far".into(), 0), Arg::A(0)]),
        ("move", Some(Size::L), vec![Arg::PcRelIdx("far".into(), 2, x), Arg::D(1)]),
        ("jsr", None, vec![Arg::PcRel("far".into(), 0)]),
    ];
    for (op, size, args) in &refs {
        v.push(Item::Ins(ins(op, *size, args)));
    }
    v.push(Item::Bytes(vec![0; gap]));
    v.push(Item::Label("far".into()));
    v.push(Item::Ins(ins("nop", None, &[])));
    v.push(Item::Bytes(vec![0; gap]));
    for (op, size, args) in &refs {
        v.push(Item::Ins(ins(op, *size, args)));
    }
    if gap < 32000 {
        v.push(Item::Ins(ins("dbf", None, &[Arg::D(2), l("far")])));
    }
    v.push(Item::Ins(ins("jsr", None, &[Arg::Sym("outside".into(), 0)])));
    v.push(Item::Ins(ins("bra", None, &[l("outside")])));
    v.push(Item::Ins(ins("fbeq", None, &[l("outside")])));
    v.push(Item::Ins(ins("lea", None, &[Arg::PcRel("outside".into(), 4), Arg::A(1)])));
    v.push(Item::Ins(ins("move", Some(Size::L), &[Arg::Sym("far".into(), 0), Arg::D(0)])));
    v
}
/// Pseudo-random code: many branches over each other, where growing one makes others grow.
fn tangle(seed: u64) -> Vec<Item> {
    let mut s = seed;
    let mut next = |n: u64| {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s % n
    };
    let n = 60;
    let mut v = vec![];
    for k in 0..n {
        v.push(Item::Label(format!("l{k}")));
        for _ in 0..next(4) {
            let to = (k as i64 + next(9) as i64 - 4).clamp(0, n - 1);
            let l = Arg::Label(format!("l{to}"), 0);
            let p = format!("l{to}");
            v.push(Item::Ins(match next(5) {
                0 => ins("bne", None, &[l]),
                1 => ins("fbgt", None, &[l]),
                2 => ins("lea", None, &[Arg::PcRel(p, 0), Arg::A(2)]),
                3 => ins("move", Some(Size::W), &[Arg::PcRelIdx(p, 0, idx(3, false, 2)), Arg::D(0)]),
                _ => ins("bra", None, &[l]),
            }));
        }
        v.push(Item::Bytes(vec![0; 2 * next(24) as usize]));
        if next(10) == 0 {
            v.push(Item::Align(4));
        }
    }
    v
}
/// The chosen lengths are written out, and `as` has to give the same from that.
fn as_agrees(name: &str, items: &[Item]) {
    let code = assemble(items).unwrap();
    let Some((bin, found)) = gas(name, &text(&code.items)) else { return };
    let diff = bin.iter().zip(&code.bytes).position(|(a, b)| a != b);
    assert_eq!((diff, bin.len()), (None, code.bytes.len()), "{name}");
    // For a symbol of this file `as` names its section.
    let there: Vec<String> = found.iter().map(|r| reloc(r.0, &r.1, &r.2, r.3)).collect();
    let ours: Vec<String> = code.relocs.iter().map(|r| match code.labels.get(&r.sym) {
        Some(at) => reloc(r.at, kind(r.kind), ".text", r.add + *at as i32),
        None => reloc(r.at, kind(r.kind), &r.sym, r.add),
    }).collect();
    let sorted = |mut v: Vec<String>| {
        v.sort();
        v
    };
    assert_eq!(sorted(ours), sorted(there), "{name}");
}

#[test]
fn references_are_as_short_as_they_can_be() {
    // Bytes of the first branch: 2 at the shortest, 4 and 6 further on.
    for (gap, len) in [(0, 2), (2, 2), (80, 2), (126, 4), (200, 4), (32000, 4), (32766, 6), (40000, 6)] {
        let items = reach(gap);
        let code = assemble(&items).unwrap();
        let Item::Ins(first) = &code.items[0] else { panic!() };
        assert_eq!(encode(first).unwrap().0.len(), len, "gap {gap}: {first}");
        as_agrees(&format!("reach{gap}"), &items);
    }
    // A branch to what follows cannot be short.
    let next = [Item::Ins(ins("bra", None, &[Arg::Label("n".into(), 0)])), Item::Label("n".into())];
    assert_eq!(assemble(&next).unwrap().bytes, [0x60, 0, 0, 2]);
    as_agrees("next", &next);
    // The limits of a byte, both ways.
    for (gap, len) in [(126usize, 2), (128, 4)] {
        let fwd = [Item::Ins(ins("bra", None, &[Arg::Label("t".into(), 0)])), Item::Bytes(vec![0; gap]), Item::Label("t".into())];
        assert_eq!(assemble(&fwd).unwrap().bytes.len() - gap, len, "forward {gap}");
        let back = [Item::Label("t".into()), Item::Bytes(vec![0; gap]), Item::Ins(ins("bra", None, &[Arg::Label("t".into(), 0)]))];
        assert_eq!(assemble(&back).unwrap().bytes.len() - gap, len, "back {gap}");
    }
}

#[test]
fn labels_in_any_order_and_every_run_give_the_same() {
    for seed in 1..=40 {
        let items = tangle(seed);
        let a = assemble(&items).unwrap();
        assert_eq!(a.bytes, assemble(&items).unwrap().bytes);
        // Other names for the labels, sorting the other way round.
        let renamed = |n: &str| format!("z{:03}", 999 - n[1..].parse::<u32>().unwrap());
        let other: Vec<Item> = items.iter().map(|i| match i {
            Item::Label(l) => Item::Label(renamed(l)),
            Item::Ins(i) => Item::Ins(Ins { args: i.args.iter().map(|a| match a {
                Arg::Label(l, o) => Arg::Label(renamed(l), *o),
                Arg::PcRel(l, o) => Arg::PcRel(renamed(l), *o),
                Arg::PcRelIdx(l, o, x) => Arg::PcRelIdx(renamed(l), *o, *x),
                a => a.clone(),
            }).collect(), ..i.clone() }),
            i => i.clone(),
        }).collect();
        assert_eq!(a.bytes, assemble(&other).unwrap().bytes, "seed {seed}");
        if seed <= 8 {
            as_agrees(&format!("tangle{seed}"), &items);
        }
    }
}

#[test]
fn mistakes_in_code_are_said() {
    let label = |n: &str| Item::Label(n.into());
    assert!(assemble(&[label("a"), label("a")]).unwrap_err().msg.contains("twice"));
    assert!(assemble(&[Item::Bytes(vec![0])]).is_err());
    assert!(assemble(&[Item::Align(3)]).is_err());
    let far = [label("t"), Item::Bytes(vec![0; 40000]), Item::Ins(ins("dbf", None, &[Arg::D(0), Arg::Label("t".into(), 0)]))];
    let e = assemble(&far).unwrap_err();
    assert!(e.msg.contains("too far") && e.msg.contains("dbf %d0,t"), "{e}");
    let e = assemble(&[Item::Ins(ins("lea", None, &[Arg::D(0), Arg::A(0)]))]).unwrap_err();
    assert!(e.msg.contains("lea %d0,%a0"), "{e}");
}
