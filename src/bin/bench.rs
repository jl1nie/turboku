//! Compare with C compilers on the same programs.
//!
//!   bench                         this compiler only
//!   bench RESULTS.json            also the C compilers of DrPitre/6809-c-benchmarks: their
//!                                 published numbers, and cycles of their published assembly
use ku::codegen::Options;
use rs6809::Cpu;
use std::collections::HashMap;

const SEEDS: [u16; 4] = [0, 1, 0x1234, 0xffff];
const KR16: [&str; 12] = [
    "crc16", "insertion_sort", "mix16", "mul16", "div16", "copy16", "search16", "switch16", "calls16", "gcd16", "signed16", "list16",
];
/// Published: rogerboesch/vectreC bench/README.md. Cycles and bytes of cmoc 0.1.67, vbcc 0.9g, gcc 4.3.6.
/// 0: not published (gcc 4.3.6 calls a library for fixmul's multiplication).
const GAME: [(&str, [u32; 3], [u32; 3], usize); 11] = [
    ("objmove", [3648, 4300, 1509], [148, 119, 80], 1),
    ("collide", [20873, 12110, 7644], [206, 203, 131], 1),
    ("fixmul", [15096, 44611, 0], [112, 116, 89], 1),
    ("rng", [7360, 6068, 3583], [118, 93, 64], 1),
    ("memops", [4152, 2434, 1726], [58, 56, 41], 2),
    ("strupr", [1810, 1197, 1444], [54, 49, 46], 1),
    ("checksum", [9316, 9090, 3657], [90, 101, 59], 1),
    ("isort", [17329, 8703, 6553], [117, 111, 59], 1),
    ("statem", [178, 88, 115], [149, 132, 132], 1),
    ("bcdscore", [650, 354, 342], [159, 105, 108], 1),
    ("clamp", [2695, 1665, 1473], [122, 103, 139], 2),
];
fn dir() -> String {
    format!("{}/bench", env!("CARGO_MANIFEST_DIR"))
}
fn ours(n: &str, o: &Options) -> (u64, u64, usize, Vec<u16>) {
    let s = std::fs::read_to_string(format!("{}/kr16/{n}.ku", dir())).unwrap();
    let i = ku::compile(&s, o).unwrap_or_else(|e| panic!("{n}: {e}"));
    let (mut cy, mut ins, mut r) = (0, 0, vec![]);
    for s in SEEDS {
        let mut m = ku::run::load(&i);
        let x = ku::run::call(&i, &mut m, "bench_run", &[s]).unwrap_or_else(|e| panic!("{n}: {e}\n{}", i.list()));
        cy += x.cycles;
        ins += x.instructions;
        r.push(x.ret)
    }
    (cy, ins, i.code_bytes(), r)
}
fn geo(v: &[f64]) -> f64 {
    (v.iter().map(|x| x.ln()).sum::<f64>() / v.len() as f64).exp()
}
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut o = Options::default();
    if args.iter().any(|a| a == "--size") {
        o.size = 30.0
    }
    if args.iter().any(|a| a == "--plain") {
        o.search = false
    }
    if args.iter().any(|a| a == "--no-inline") {
        o.inline = ku::codegen::Inline::Off
    }
    println!("== passing and returning: cycles of a call and its use, bytes of callee + caller");
    for f in ["enum_return", "struct_pass", "calls", "long", "collections"] {
        let i = ku::compile(&std::fs::read_to_string(format!("{}/abi/{f}.ku", dir())).unwrap(), &o).unwrap();
        for (n, by) in &i.sizes {
            if n.starts_with("t_") {
                let own = i.sizes.iter().find(|s| s.0 == n[2..]).map_or(0, |s| s.1);
                let c = ku::run::call(&i, &mut ku::run::load(&i), n, &[]).unwrap();
                println!("{:<10} {:>7}   {own:>3} + {by}", &n[2..], c.cycles)
            }
        }
    }
    println!();
    println!("== game kernels: cycles, bytes (kernel only)\n{:<10} {:>7} {:>7} {:>7} {:>7}   {:>5} {:>5} {:>5} {:>5}", "", "ku", "cmoc", "vbcc", "gcc", "ku", "cmoc", "vbcc", "gcc");
    let mut q = [vec![], vec![], vec![]];
    let mut t = [0u32; 8];
    for (n, c, b, k) in GAME {
        let s = std::fs::read_to_string(format!("{}/game/{n}.ku", dir())).unwrap();
        let i = ku::compile(&s, &o).unwrap_or_else(|e| panic!("{n}: {e}"));
        let mut m = ku::run::load(&i);
        ku::run::call(&i, &mut m, "init", &[]).unwrap_or_else(|e| panic!("{n}: {e}\n{}", i.list()));
        let x = ku::run::call(&i, &mut m, "run", &[]).unwrap_or_else(|e| panic!("{n}: {e}\n{}", i.list()));
        let by: usize = i.sizes[..k].iter().map(|s| s.1).sum();
        println!("{n:<10} {:>7} {:>7} {:>7} {:>7}   {by:>5} {:>5} {:>5} {:>5}", x.cycles, c[0], c[1], c[2], b[0], b[1], b[2]);
        for j in 0..3 {
            if c[j] != 0 {
                q[j].push(c[j] as f64 / x.cycles as f64)
            }
            t[j + 1] += c[j];
            t[j + 5] += b[j]
        }
        t[0] += x.cycles as u32;
        t[4] += by as u32
    }
    println!("{:<10} {:>7} {:>7} {:>7} {:>7}   {:>5} {:>5} {:>5} {:>5}", "total", t[0], t[1], t[2], t[3], t[4], t[5], t[6], t[7]);
    println!("times as many cycles as ku (geometric mean): cmoc {:.2}, vbcc {:.2}, gcc {:.2}", geo(&q[0]), geo(&q[1]), geo(&q[2]));
    println!("\n== kr16, four seeds: cycles, instructions, bytes with routines");
    let mut mine = HashMap::new();
    let all = std::thread::scope(|s| {
        let o = &o;
        let t: Vec<_> = KR16.iter().map(|n| s.spawn(move || ours(n, o))).collect();
        t.into_iter().map(|t| t.join().unwrap()).collect::<Vec<_>>()
    });
    for (n, r) in KR16.into_iter().zip(all) {
        println!("{n:<15} {:>9} {:>8} {:>5}  {:04x?}", r.0, r.1, r.2, r.3);
        mine.insert(n, r);
    }
    if let Some(f) = args.iter().find(|a| a.ends_with(".json")) {
        theirs(f, &mine)
    }
}
// ---- the C compilers ----
#[derive(Debug, Clone)]
enum J {
    Null,
    Num(f64),
    Str(String),
    Arr(Vec<J>),
    Obj(Vec<(String, J)>),
}
impl J {
    fn get(&self, k: &str) -> &J {
        if let J::Obj(v) = self { v.iter().find(|x| x.0 == k).map_or(&J::Null, |x| &x.1) } else { &J::Null }
    }
    fn s(&self) -> &str {
        if let J::Str(s) = self { s } else { "" }
    }
    fn n(&self) -> f64 {
        if let J::Num(n) = self { *n } else { f64::NAN }
    }
    fn a(&self) -> &[J] {
        if let J::Arr(v) = self { v } else { &[] }
    }
}
fn json(s: &[u8], i: &mut usize) -> J {
    let ws = |i: &mut usize| while *i < s.len() && s[*i].is_ascii_whitespace() { *i += 1 };
    ws(i);
    match s[*i] {
        b'{' => {
            *i += 1;
            let mut v = vec![];
            loop {
                ws(i);
                match s[*i] {
                    b'}' => { *i += 1; return J::Obj(v) }
                    b',' => *i += 1,
                    _ => {
                        let k = json(s, i).s().to_string();
                        ws(i);
                        *i += 1;
                        v.push((k, json(s, i)))
                    }
                }
            }
        }
        b'[' => {
            *i += 1;
            let mut v = vec![];
            loop {
                ws(i);
                match s[*i] {
                    b']' => { *i += 1; return J::Arr(v) }
                    b',' => *i += 1,
                    _ => v.push(json(s, i)),
                }
            }
        }
        b'"' => {
            *i += 1;
            let mut o = Vec::new();
            while s[*i] != b'"' {
                if s[*i] == b'\\' {
                    *i += 1;
                    match s[*i] {
                        b'n' => o.push(b'\n'),
                        b't' => o.push(b'\t'),
                        b'r' => o.push(b'\r'),
                        b'u' => {
                            let c = u32::from_str_radix(std::str::from_utf8(&s[*i + 1..*i + 5]).unwrap(), 16).unwrap();
                            o.extend(char::from_u32(c).unwrap_or('?').to_string().bytes());
                            *i += 4
                        }
                        c => o.push(c),
                    }
                } else {
                    o.push(s[*i])
                }
                *i += 1
            }
            *i += 1;
            J::Str(String::from_utf8_lossy(&o).into())
        }
        b't' | b'n' => { *i += 4; J::Null }
        b'f' => { *i += 5; J::Null }
        _ => {
            let st = *i;
            while *i < s.len() && matches!(s[*i], b'0'..=b'9' | b'-' | b'.' | b'e' | b'E' | b'+') { *i += 1 }
            J::Num(std::str::from_utf8(&s[st..*i]).unwrap().parse().unwrap())
        }
    }
}
/// Assemble a compiler's published output and time it. Err when it needs that compiler's library.
fn time(c: &str, row: &J, want: &[u16]) -> Result<(u64, u64), String> {
    let J::Obj(files) = row.get("assembly") else { return Err("no assembly".into()) };
    let mut items = Vec::new();
    for (n, (_, t)) in files.iter().enumerate() {
        items.extend(ku::text::parse(&spell(c, t.s()), &format!("f{n}")).map_err(|e| format!("{n}: {e}"))?)
    }
    let mut given = HashMap::new();
    for (i, r) in ["__rs0", "__rs1", "__rs2", "__rs3", "__rs4", "__rs5", "__rs6", "__rs7"].iter().enumerate() {
        given.insert(r.to_string(), 2 * i as i32);
        given.insert(format!("{r}hi"), 2 * i as i32);
        given.insert(format!("{r}lo"), 2 * i as i32 + 1);
    }
    for i in 0..24 {
        given.insert(format!("__rc{i}"), i);
    }
    let o = ku::text::assemble(&items, 0x2800, &given)?;
    let entry = ["bench_run", "_bench_run", "bench_ru"].iter().find_map(|n| o.syms.get(*n)).ok_or("no entry")?;
    let (mut cy, mut ins) = (0, 0);
    for (s, w) in SEEDS.iter().zip(want) {
        let mut m = ku::run::Ram::default();
        m.0[0x2800..0x2800 + o.code.len()].copy_from_slice(&o.code);
        let mut cpu = Cpu::default();
        cpu.s = 0xfdfe;
        [m.0[0xfdfe], m.0[0xfdff]] = s.to_be_bytes();
        cpu.set_d(*s);
        cpu.x = *s;
        let r = ku::run::run_at(&mut m, &mut cpu, *entry as u16)?;
        let got = if c == "LLVM" { cpu.x } else { cpu.d() };
        if got != *w {
            return Err(format!("wrong result {got:04x} for {s:04x}"));
        }
        cy += r.0;
        ins += r.1
    }
    Ok((cy, ins))
}
/// Spellings of the different assemblers.
fn spell(c: &str, t: &str) -> String {
    let mut o = String::new();
    for l in t.lines() {
        let mut l = l.trim_end().to_string();
        let w = l.trim_start().to_ascii_lowercase();
        // Constants gcc keeps in memory; signs it extends too far.
        for (d, x) in [(".short", "fdb"), (".word", "fdb"), (".byte", "fcb")] {
            if let Some(v) = w.strip_prefix(d) {
                l = format!("\t{x} {}", v.trim())
            }
        }
        l = l.replace("$ffffffffffff", "$").replace("b,a;ga", "b,a");
        let w = l.trim_start();
        if w.starts_with('.') && !l.starts_with(".L") && !l.starts_with(".l") {
            continue;
        }
        let first = w.split_whitespace().next().unwrap_or("").to_ascii_lowercase();
        if matches!(first.as_str(), "psect" | "nam" | "ttl" | "endsect" | "end") {
            continue;
        }
        if c == "C3" && !l.starts_with(char::is_whitespace) && !l.is_empty() {
            // "label instruction" on one line; a comment may follow the operand.
            let (h, r) = l.split_once(char::is_whitespace).unwrap_or((&l, ""));
            l = if r.trim_start().starts_with("equ") { format!("{h} {r}") } else { format!("{h}\n {r}") }
        }
        o += &l;
        o.push('\n')
    }
    if c == "C3" {
        // Their bare-metal harness gives the stack check an empty routine.
        o += "_stkcheck:\n rts\n"
    }
    o
}
fn theirs(f: &str, mine: &HashMap<&str, (u64, u64, usize, Vec<u16>)>) {
    let s = std::fs::read(f).unwrap();
    let j = json(&s, &mut 0);
    let sets: Vec<&J> = j.a().iter().filter(|r| r.get("suite").s() == "kr16" && !matches!(r.get("flags").s(), "-O0" | "optimizer off")).collect();
    let name = |r: &J| format!("{} {}", r.get("compiler").s(), r.get("flags").s().replace("optimizer on", ""));
    for (what, key) in [("instructions (published)", "instructions"), ("bytes with routines (published)", "code_bytes")] {
        println!("\n== kr16, {what}");
        print!("{:<15} {:>9}", "", "ku");
        sets.iter().for_each(|r| print!(" {:>12}", name(r)));
        println!();
        let mut q = vec![vec![]; sets.len()];
        for n in KR16 {
            let me = if key == "instructions" { mine[n].1 as f64 } else { mine[n].2 as f64 };
            print!("{n:<15} {me:>9}");
            for (k, r) in sets.iter().enumerate() {
                let row = r.get("rows").a().iter().find(|x| x.get("benchmark").s() == n).unwrap();
                let v = row.get(key).n();
                q[k].push(v / me);
                print!(" {v:>12}")
            }
            println!()
        }
        print!("{:<15} {:>9}", "geo. mean / ku", "1.00");
        q.iter().for_each(|v| print!(" {:>12.2}", geo(v)));
        println!()
    }
    println!("\n== kr16, cycles in rs6809 of the published assembly (- : needs the compiler's own library)");
    print!("{:<15} {:>9}", "", "ku");
    sets.iter().for_each(|r| print!(" {:>12}", name(r)));
    println!();
    let mut q = vec![vec![]; sets.len()];
    let mut notes = Vec::new();
    for n in KR16 {
        let me = mine[n].0;
        print!("{n:<15} {me:>9}");
        for (k, r) in sets.iter().enumerate() {
            let row = r.get("rows").a().iter().find(|x| x.get("benchmark").s() == n).unwrap();
            match time(r.get("compiler").s(), row, &mine[n].3) {
                Ok((cy, ins)) => {
                    let p = row.get("instructions").n() as u64;
                    // Their count includes the call and, for LLVM, two transfers.
                    let extra = ins.abs_diff(p);
                    if extra > 16 {
                        notes.push(format!("{} {n}: {ins} instructions here, {p} published", name(r)))
                    }
                    q[k].push(cy as f64 / me as f64);
                    print!(" {cy:>12}")
                }
                Err(e) => {
                    if !e.contains("undefined symbol") {
                        notes.push(format!("{} {n}: {e}", name(r)))
                    }
                    print!(" {:>12}", "-")
                }
            }
        }
        println!()
    }
    print!("{:<15} {:>9}", "geo. mean / ku", "1.00");
    q.iter().for_each(|v| if v.is_empty() { print!(" {:>12}", "-") } else { print!(" {:>8.2} ({:>1})", geo(v), v.len()) });
    println!();
    for n in notes {
        println!("note: {n}")
    }
}
