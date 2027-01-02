//! Relocatable ELF32 objects of the m68k, and static NetBSD executables made without a
//! linker. Nothing but the input goes into a file: no time, path or host name.
use crate::{Res, err};
use std::collections::{BTreeMap, HashMap};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RelKind { Abs32 = 1, Abs16, Abs8, Pc32, Pc16, Pc8 }
impl RelKind {
    pub fn size(self) -> u32 {
        match self { RelKind::Abs32 | RelKind::Pc32 => 4, RelKind::Abs16 | RelKind::Pc16 => 2, _ => 1 }
    }
}
/// The field at `at` gets the address of `sym` plus `add`, less its own for a PC kind.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reloc { pub at: u32, pub kind: RelKind, pub sym: String, pub add: i32 }

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sect { Text, Rodata, Data, Bss }
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Symbol {
    pub name: String,
    pub sect: Sect,
    pub value: u32,
    pub size: u32,
    pub global: bool,
    pub func: bool,
}
/// One object file. Names that are used and not defined here are the undefined symbols.
#[derive(Debug, Clone, Default)]
pub struct Object {
    pub text: Vec<u8>,
    pub rodata: Vec<u8>,
    pub data: Vec<u8>,
    /// Bytes of zeroed variables.
    pub bss: u32,
    pub symbols: Vec<Symbol>,
    /// Of text, rodata and data.
    pub relocs: [Vec<Reloc>; 3],
}
const SECTIONS: [&str; 4] = [".text", ".rodata", ".data", ".bss"];
const ALIGN: u32 = 4;

impl Object {
    /// Assembled code as the text of an object; of its labels those in `global` are seen outside.
    pub fn from_code(code: &super::asm::Code, global: &[&str]) -> Object {
        let symbols = code.labels.iter().map(|(n, a)| {
            let global = global.contains(&n.as_str());
            Symbol { name: n.clone(), sect: Sect::Text, value: *a, size: 0, global, func: global }
        }).collect();
        Object { text: code.bytes.clone(), relocs: [code.relocs.clone(), vec![], vec![]], symbols, ..Default::default() }
    }
    fn contents(&self, s: usize) -> &[u8] {
        [&self.text, &self.rodata, &self.data][s]
    }
    fn len(&self, s: usize) -> u32 {
        if s == 3 { self.bss } else { self.contents(s).len() as u32 }
    }
    fn check(&self) -> Res<()> {
        let mut seen = std::collections::HashSet::new();
        for s in &self.symbols {
            if !seen.insert(&s.name) {
                return err(0, format!("elf: symbol '{}' twice", s.name));
            }
            if s.value > self.len(s.sect as usize) {
                return err(0, format!("elf: symbol '{}' outside its section", s.name));
            }
        }
        for (k, l) in self.relocs.iter().enumerate() {
            if let Some(r) = l.iter().find(|r| r.at.checked_add(r.kind.size()).is_none_or(|e| e > self.len(k))) {
                return err(0, format!("elf: relocation of '{}' outside {}", r.sym, SECTIONS[k]));
            }
        }
        Ok(())
    }
}

fn be16(v: &mut Vec<u8>, x: u16) {
    v.extend(x.to_be_bytes())
}
fn be32(v: &mut Vec<u8>, x: u32) {
    v.extend(x.to_be_bytes())
}
/// A table of strings, starting with the empty one.
struct Strings(Vec<u8>);
impl Strings {
    fn new() -> Strings {
        Strings(vec![0])
    }
    fn add(&mut self, s: &str) -> u32 {
        if s.is_empty() {
            return 0;
        }
        let at = self.0.len() as u32;
        self.0.extend(s.bytes());
        self.0.push(0);
        at
    }
}
#[derive(Default)]
struct Head {
    name: &'static str,
    kind: u32,
    flags: u32,
    addr: u32,
    offset: u32,
    size: u32,
    link: u32,
    info: u32,
    align: u32,
    entsize: u32,
}
const PROGBITS: u32 = 1;
const SYMTAB: u32 = 2;
const STRTAB: u32 = 3;
const RELA: u32 = 4;
const NOTE: u32 = 7;
const NOBITS: u32 = 8;
const WRITE: u32 = 1;
const ALLOC: u32 = 2;
const EXEC: u32 = 4;
const INFO: u32 = 0x40;
const FLAGS: [u32; 4] = [ALLOC | EXEC, ALLOC, ALLOC | WRITE, ALLOC | WRITE];

/// Append `bytes` at a multiple of `align`; where they are.
fn put(file: &mut Vec<u8>, bytes: &[u8], align: u32) -> u32 {
    file.resize(file.len().next_multiple_of(align as usize), 0);
    let at = file.len() as u32;
    file.extend(bytes);
    at
}
fn symbol(tab: &mut Vec<u8>, name: u32, value: u32, size: u32, info: u8, shndx: u16) {
    be32(tab, name);
    be32(tab, value);
    be32(tab, size);
    tab.extend([info, 0]);
    be16(tab, shndx);
}
/// The section headers, their names last, and the file header.
fn finish(mut file: Vec<u8>, mut heads: Vec<Head>, kind: u16, entry: u32, phnum: u16) -> Vec<u8> {
    let mut names = Strings::new();
    let mut at: Vec<u32> = heads.iter().map(|h| names.add(h.name)).collect();
    at.push(names.add(".shstrtab"));
    let offset = put(&mut file, &names.0, 1);
    heads.push(Head { name: ".shstrtab", kind: STRTAB, offset, size: names.0.len() as u32, align: 1, ..Default::default() });
    let shoff = put(&mut file, &[], 4);
    for (h, n) in heads.iter().zip(at) {
        for v in [n, h.kind, h.flags, h.addr, h.offset, h.size, h.link, h.info, h.align, h.entsize] {
            be32(&mut file, v)
        }
    }
    let mut e = vec![0x7f, b'E', b'L', b'F', 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    be16(&mut e, kind);
    be16(&mut e, 4); // EM_68K
    be32(&mut e, 1);
    be32(&mut e, entry);
    be32(&mut e, if phnum > 0 { 52 } else { 0 });
    be32(&mut e, shoff);
    be32(&mut e, 0);
    for v in [52, if phnum > 0 { 32 } else { 0 }, phnum, 40, heads.len() as u16, heads.len() as u16 - 1] {
        be16(&mut e, v)
    }
    file[..52].copy_from_slice(&e);
    file
}

/// A relocatable object.
pub fn object(o: &Object) -> Res<Vec<u8>> {
    o.check()?;
    // Locals come first in the symbol table, then the globals, then what is not defined here.
    let mut syms: Vec<&Symbol> = o.symbols.iter().collect();
    syms.sort_by_key(|s| s.global);
    let mut undefined: Vec<&str> = o.relocs.iter().flatten().map(|r| r.sym.as_str()).filter(|n| !o.symbols.iter().any(|s| s.name == *n)).collect();
    undefined.sort();
    undefined.dedup();
    let number: HashMap<&str, u32> = syms.iter().map(|s| s.name.as_str()).chain(undefined.iter().copied()).zip(1..).collect();

    let mut file = vec![0; 52];
    let mut heads = vec![Head::default()];
    let mut place = [0u16; 4];
    for s in 0..4 {
        place[s] = heads.len() as u16;
        let (kind, bytes): (u32, &[u8]) = if s == 3 { (NOBITS, &[]) } else { (PROGBITS, o.contents(s)) };
        let offset = put(&mut file, bytes, ALIGN);
        heads.push(Head { name: SECTIONS[s], kind, flags: FLAGS[s], offset, size: o.len(s), align: ALIGN, ..Default::default() });
    }
    // The symbol table follows the relocation sections.
    let symtab = heads.len() as u32 + o.relocs.iter().filter(|r| !r.is_empty()).count() as u32;
    for (s, relocs) in o.relocs.iter().enumerate().filter(|r| !r.1.is_empty()) {
        let mut sorted: Vec<&Reloc> = relocs.iter().collect();
        sorted.sort_by_key(|r| r.at);
        let mut t = vec![];
        for r in sorted {
            be32(&mut t, r.at);
            be32(&mut t, number[r.sym.as_str()] << 8 | r.kind as u32);
            be32(&mut t, r.add as u32);
        }
        let offset = put(&mut file, &t, 4);
        let name = [".rela.text", ".rela.rodata", ".rela.data"][s];
        heads.push(Head { name, kind: RELA, flags: INFO, offset, size: t.len() as u32, link: symtab, info: place[s] as u32, align: 4, entsize: 12, ..Default::default() });
    }
    let mut names = Strings::new();
    let mut tab = vec![0; 16];
    for s in &syms {
        let info = (s.global as u8) << 4 | if s.func { 2 } else if s.sect != Sect::Text { 1 } else { 0 };
        symbol(&mut tab, names.add(&s.name), s.value, s.size, info, place[s.sect as usize]);
    }
    for n in &undefined {
        symbol(&mut tab, names.add(n), 0, 0, 0x10, 0);
    }
    let offset = put(&mut file, &tab, 4);
    let locals = 1 + syms.iter().filter(|s| !s.global).count() as u32;
    heads.push(Head { name: ".symtab", kind: SYMTAB, offset, size: tab.len() as u32, link: symtab + 1, info: locals, align: 4, entsize: 16, ..Default::default() });
    let offset = put(&mut file, &names.0, 1);
    heads.push(Head { name: ".strtab", kind: STRTAB, offset, size: names.0.len() as u32, align: 1, ..Default::default() });
    Ok(finish(file, heads, 1, 0, 0))
}

// ---- executables ----
/// Where NetBSD programs of the m68k lie, as `ld` of 1.6.2 puts them.
pub const BASE: u32 = 0x2000;
/// The distance between text and data: a multiple of every page size of the m68k ports.
pub const PAGE: u32 = 0x2000;
/// The version in the note of NetBSD 1.6.2, the `NetBSD` of its sys/param.h.
const NETBSD: u32 = 199905;

#[derive(Debug, Clone, Copy)]
pub struct Link<'a> {
    /// The symbol where the program starts.
    pub entry: &'a str,
    /// Keep a symbol table.
    pub symbols: bool,
}
impl Default for Link<'_> {
    fn default() -> Self {
        Link { entry: "_start", symbols: true }
    }
}
/// A static executable. Text and rodata form one segment that cannot be written, data and bss
/// the other. `_etext`, `_edata`, `_end` and `end` are made unless an object defines them.
pub fn executable(objects: &[Object], how: &Link) -> Res<Vec<u8>> {
    let mut note = vec![];
    for v in [7, 4, 1] {
        be32(&mut note, v)
    }
    note.extend(b"NetBSD\0\0");
    be32(&mut note, NETBSD);

    // Lay the sections of all objects one after the other.
    let mut at = vec![[0u32; 4]; objects.len()];
    let mut sections: [Vec<u8>; 3] = Default::default();
    let mut bss = 0u32;
    for (n, o) in objects.iter().enumerate() {
        o.check()?;
        for s in 0..3 {
            put(&mut sections[s], &[], ALIGN);
            at[n][s] = put(&mut sections[s], o.contents(s), 1);
        }
        bss = bss.next_multiple_of(ALIGN);
        at[n][3] = bss;
        bss += o.bss;
    }
    let [text, rodata, data] = &sections;
    let note_at = 52 + 2 * 32 + 32;
    let text_at = (note_at + note.len() as u32).next_multiple_of(ALIGN);
    let rodata_at = (text_at + text.len() as u32).next_multiple_of(ALIGN);
    let text_end = rodata_at + rodata.len() as u32;
    // The data follows in the file; in memory it is a page further, at the same place in it.
    let data_at = text_end.next_multiple_of(ALIGN);
    let data_addr = (BASE + text_end).next_multiple_of(PAGE) + data_at % PAGE;
    let bss_addr = (data_addr + data.len() as u32).next_multiple_of(ALIGN);
    let end = bss_addr + bss;
    let base = [BASE + text_at, BASE + rodata_at, data_addr, bss_addr];

    // Addresses of the symbols.
    let mut global: BTreeMap<&str, (u32, u32, Sect, bool)> = BTreeMap::new();
    let mut local: Vec<HashMap<&str, u32>> = vec![HashMap::new(); objects.len()];
    for (n, o) in objects.iter().enumerate() {
        for s in &o.symbols {
            let v = base[s.sect as usize] + at[n][s.sect as usize] + s.value;
            if !s.global {
                local[n].insert(&s.name, v);
            } else if global.insert(&s.name, (v, s.size, s.sect, s.func)).is_some() {
                return err(0, format!("elf: symbol '{}' defined twice", s.name));
            }
        }
    }
    for (name, v, sect) in [("_etext", BASE + text_end, Sect::Rodata), ("_edata", data_addr + data.len() as u32, Sect::Data), ("_end", end, Sect::Bss), ("end", end, Sect::Bss)] {
        global.entry(name).or_insert((v, 0, sect, false));
    }

    for (n, o) in objects.iter().enumerate() {
        for (s, relocs) in o.relocs.iter().enumerate() {
            for r in relocs {
                let Some(v) = local[n].get(r.sym.as_str()).copied().or_else(|| global.get(r.sym.as_str()).map(|g| g.0)) else {
                    return err(0, format!("elf: undefined symbol '{}'", r.sym));
                };
                let offset = at[n][s] + r.at;
                let mut v = v as i64 + r.add as i64;
                let pc = matches!(r.kind, RelKind::Pc32 | RelKind::Pc16 | RelKind::Pc8);
                if pc {
                    v -= (base[s] + offset) as i64;
                }
                let bits = r.kind.size() * 8;
                // A displacement is signed; an address may be meant either way.
                let max = if pc { 1i64 << (bits - 1) } else { 1 << bits };
                if bits < 32 && !(-(1i64 << (bits - 1))..max).contains(&v) {
                    return err(0, format!("elf: '{}' does not fit in {bits} bits", r.sym));
                }
                let field = &v.to_be_bytes()[8 - r.kind.size() as usize..];
                sections[s][offset as usize..][..field.len()].copy_from_slice(field);
            }
        }
    }
    let Some(entry) = global.get(how.entry).filter(|e| e.2 == Sect::Text).map(|e| e.0) else {
        return err(0, format!("elf: no '{}' in the text to start at", how.entry));
    };

    let [text, rodata, data] = &sections;
    let mut file = vec![0; 52];
    // type, offset, address, bytes in the file, in memory, flags, alignment
    let segments = [
        [1, 0, BASE, text_end, text_end, 5, PAGE],
        [1, data_at, data_addr, data.len() as u32, end - data_addr, 6, PAGE],
        [4, note_at, BASE + note_at, note.len() as u32, note.len() as u32, 4, 4],
    ];
    for [kind, offset, addr, filesz, memsz, flags, align] in segments {
        for v in [kind, offset, addr, addr, filesz, memsz, flags, align] {
            be32(&mut file, v)
        }
    }
    debug_assert_eq!(file.len() as u32, note_at);
    let mut heads = vec![Head::default()];
    let mut section = |file: &mut Vec<u8>, name, kind, flags, offset: u32, addr, bytes: &[u8], size| {
        file.resize(offset as usize, 0);
        file.extend(bytes);
        heads.push(Head { name, kind, flags, addr, offset, size, align: ALIGN, ..Default::default() });
    };
    section(&mut file, ".note.netbsd.ident", NOTE, ALLOC, note_at, BASE + note_at, &note, note.len() as u32);
    section(&mut file, ".text", PROGBITS, FLAGS[0], text_at, base[0], text, text.len() as u32);
    section(&mut file, ".rodata", PROGBITS, FLAGS[1], rodata_at, base[1], rodata, rodata.len() as u32);
    section(&mut file, ".data", PROGBITS, FLAGS[2], data_at, base[2], data, data.len() as u32);
    section(&mut file, ".bss", NOBITS, FLAGS[3], data_at + data.len() as u32, base[3], &[], bss);
    if how.symbols {
        let mut names = Strings::new();
        let mut tab = vec![0; 16];
        // Section numbers of text, rodata, data, bss.
        let shndx = |s: Sect| 2 + s as u16;
        let mut locals = 1;
        for (n, o) in objects.iter().enumerate() {
            for s in o.symbols.iter().filter(|s| !s.global) {
                symbol(&mut tab, names.add(&s.name), local[n][s.name.as_str()], s.size, s.func as u8 * 2, shndx(s.sect));
                locals += 1;
            }
        }
        for (name, (v, size, sect, func)) in &global {
            symbol(&mut tab, names.add(name), *v, *size, 0x10 | *func as u8 * 2, shndx(*sect));
        }
        let link = heads.len() as u32 + 1;
        let offset = put(&mut file, &tab, 4);
        heads.push(Head { name: ".symtab", kind: SYMTAB, offset, size: tab.len() as u32, link, info: locals, align: 4, entsize: 16, ..Default::default() });
        let offset = put(&mut file, &names.0, 1);
        heads.push(Head { name: ".strtab", kind: STRTAB, offset, size: names.0.len() as u32, align: 1, ..Default::default() });
    }
    Ok(finish(file, heads, 2, entry, 3))
}
