//! What is in a program for FUZIX, instruction by instruction: to look at what the stages
//! written in ku make.  dis FILE [FROM [TO]]  with addresses in hex
const ONE: [&str; 256] = {
    let mut t = [""; 256];
    let names: [(usize, [&str; 16]); 9] = [
        (0x00, ["neg", "", "", "com", "lsr", "", "ror", "asr", "asl", "rol", "dec", "", "inc", "tst", "jmp", "clr"]),
        (0x10, ["", "", "nop", "sync", "", "", "lbra", "lbsr", "", "daa", "orcc", "", "andcc", "sex", "exg", "tfr"]),
        (0x20, ["bra", "brn", "bhi", "bls", "bcc", "bcs", "bne", "beq", "bvc", "bvs", "bpl", "bmi", "bge", "blt", "bgt", "ble"]),
        (0x30, ["leax", "leay", "leas", "leau", "pshs", "puls", "pshu", "pulu", "", "rts", "abx", "rti", "cwai", "mul", "", "swi"]),
        (0x40, ["nega", "", "", "coma", "lsra", "", "rora", "asra", "asla", "rola", "deca", "", "inca", "tsta", "", "clra"]),
        (0x50, ["negb", "", "", "comb", "lsrb", "", "rorb", "asrb", "aslb", "rolb", "decb", "", "incb", "tstb", "", "clrb"]),
        (0x60, ["neg", "", "", "com", "lsr", "", "ror", "asr", "asl", "rol", "dec", "", "inc", "tst", "jmp", "clr"]),
        (0x80, ["suba", "cmpa", "sbca", "subd", "anda", "bita", "lda", "sta", "eora", "adca", "ora", "adda", "cmpx", "jsr", "ldx", "stx"]),
        (0xc0, ["subb", "cmpb", "sbcb", "addd", "andb", "bitb", "ldb", "stb", "eorb", "adcb", "orb", "addb", "ldd", "std", "ldu", "stu"]),
    ];
    let mut i = 0;
    while i < 9 {
        let mut k = 0;
        while k < 16 {
            let (at, n) = (names[i].0 + k, names[i].1[k]);
            t[at] = n;
            if at >= 0x60 && at < 0x70 {
                t[at + 16] = n
            }
            if at >= 0x80 {
                t[at + 0x10] = n;
                t[at + 0x20] = n;
                t[at + 0x30] = n
            }
            k += 1
        }
        i += 1
    }
    t[0x8d] = "bsr";
    t
};
struct R<'a> {
    b: &'a [u8],
    pc: usize,
}
impl R<'_> {
    fn byte(&mut self) -> usize {
        self.pc += 1;
        self.b.get(self.pc - 1).copied().unwrap_or(0) as usize
    }
    fn word(&mut self) -> usize {
        self.byte() << 8 | self.byte()
    }
    fn index(&mut self) -> String {
        let p = self.byte();
        let r = ["x", "y", "u", "s"][p >> 5 & 3];
        if p < 128 {
            let o = if p & 16 != 0 { (p & 31) as i32 - 32 } else { (p & 31) as i32 };
            return if o == 0 { format!(",{r}") } else { format!("{o},{r}") };
        }
        let s = match p & 15 {
            0 => format!(",{r}+"),
            1 => format!(",{r}++"),
            2 => format!(",-{r}"),
            3 => format!(",--{r}"),
            4 => format!(",{r}"),
            5 => format!("b,{r}"),
            6 => format!("a,{r}"),
            8 => format!("{},{r}", self.byte() as u8 as i8),
            9 => format!("{},{r}", self.word() as u16 as i16),
            11 => format!("d,{r}"),
            12 => {
                let o = self.byte() as u8 as i8 as isize;
                format!("${:04x},pcr", (self.pc as isize + o) as u16)
            }
            13 => {
                let o = self.word();
                format!("${:04x},pcr", (self.pc + o) as u16)
            }
            _ => format!("${:04x}", self.word()),
        };
        if p & 16 != 0 { format!("[{s}]") } else { s }
    }
    fn one(&mut self) -> String {
        let mut op = self.byte();
        let mut page = 0;
        while matches!(op, 0x10 | 0x11) {
            page = op;
            op = self.byte()
        }
        let mut n = ONE[op].to_string();
        if page == 0x10 {
            n = match op {
                0x3f => "swi2".into(),
                0x21..0x30 => format!("l{n}"),
                _ => n.replace("subd", "cmpd").replace("cmpx", "cmpy").replace("ldx", "ldy").replace("stx", "sty").replace("ldu", "lds").replace("stu", "sts"),
            }
        } else if page == 0x11 {
            n = n.replace("subd", "cmpu").replace("cmpx", "cmps")
        }
        if n.is_empty() {
            return format!("fcb ${op:02x}");
        }
        let a = match op {
            0x16 | 0x17 => {
                let o = self.word();
                format!("${:04x}", (self.pc + o) as u16)
            }
            0x20..0x30 if page != 0 => {
                let o = self.word();
                format!("${:04x}", (self.pc + o) as u16)
            }
            0x20..0x30 | 0x8d => {
                let o = self.byte() as u8 as i8 as isize;
                format!("${:04x}", (self.pc as isize + o) as u16)
            }
            0x30..0x34 | 0x60..0x70 | 0xa0..0xb0 | 0xe0..0xf0 => self.index(),
            0x34..0x38 => {
                let m = self.byte();
                let other = if op < 0x36 { "u" } else { "s" };
                (0..8).filter(|i| m >> i & 1 != 0).map(|i| ["cc", "a", "b", "dp", "x", "y", other, "pc"][i]).collect::<Vec<_>>().join(",")
            }
            0x1e | 0x1f => {
                let m = self.byte();
                let r = ["d", "x", "y", "u", "s", "pc", "?", "?", "a", "b", "cc", "dp", "?", "?", "?", "?"];
                format!("{},{}", r[m >> 4], r[m & 15])
            }
            0x1a | 0x1c | 0x3c => format!("#${:02x}", self.byte()),
            0x83 | 0x8c | 0x8e | 0xc3 | 0xcc | 0xce => format!("#${:04x}", self.word()),
            0x80..0x90 | 0xc0..0xd0 => format!("#{}", self.byte()),
            0x00..0x10 | 0x90..0xa0 | 0xd0..0xe0 => format!("<${:02x}", self.byte()),
            0x70..0x80 | 0xb0..0xc0 | 0xf0..=0xff => format!("${:04x}", self.word()),
            _ => String::new(),
        };
        format!("{n:<6}{a}")
    }
}
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let hex = |i: usize, d: usize| a.get(i).map(|s| usize::from_str_radix(s, 16).expect("an address in hex")).unwrap_or(d);
    let b = std::fs::read(a.first().expect("dis FILE [FROM [TO]]")).expect("cannot read it");
    let mut m = vec![0u8; 0x100];
    m.extend(b);
    let end = hex(2, m.len());
    let mut r = R { pc: hex(1, 0x110), b: &m };
    while r.pc < end {
        let at = r.pc;
        let t = r.one();
        let bytes: String = m[at..r.pc.min(m.len())].iter().map(|b| format!("{b:02x}")).collect();
        println!("{at:04x} {bytes:<10} {t}")
    }
}
