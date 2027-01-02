//! ku-asm, the stage of the ku version for functions in assembly, next to the assembler of the Rust version: the
//! same bytes, and the same functions refused.
use ku::codegen::{Inline, Options};
use ku::fuzix::{Disk, World};
use ku::link::Image;
use ku::project::Project;
use ku::{modules, parts, text};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::OnceLock;

type Files = BTreeMap<String, Vec<u8>>;
fn home() -> PathBuf { PathBuf::from(env!("CARGO_MANIFEST_DIR")) }
fn stage(n: &str) -> &'static Image {
    static C: OnceLock<[Image; 2]> = OnceLock::new();
    let o = || Options { inline: Inline::Small, size: 30.0, ..Options::default() };
    let all = C.get_or_init(|| ["lex", "asm"].map(|n| Image::fuzix(Project::open(&home().join("self").join(n)).unwrap().build(&o()).unwrap().code)));
    &all[(n == "asm") as usize]
}
fn step(n: &str, d: Files, args: &[&str]) -> Result<Files, String> {
    let mut w = World::new(Disk::Memory(d), b"");
    let e = w.run(stage(n), None, args, 8_000_000_000)?;
    let Disk::Memory(d) = w.disk else { unreachable!() };
    if e.b != 0 { Err(String::from_utf8_lossy(&e.said).into_owned()) } else { Ok(d) }
}
/// What ku-asm makes of the functions in low.s: for each what comes behind its name, or what is wrong.
fn theirs(source: &str, names: &[String]) -> Result<Vec<Result<Vec<u8>, String>>, String> {
    let mut d = Files::new();
    for f in std::fs::read_dir(home().join("self/lib")).unwrap() {
        let p = f.unwrap().path();
        d.insert(format!("lib/{}", p.file_name().unwrap().to_str().unwrap()), std::fs::read(&p).unwrap());
    }
    d.insert("src/main.ku".into(), b"use low\nfn main() {}\n".to_vec());
    d.insert("src/low.ku".into(), names.iter().map(|n| format!("pub unsafe extern fn {n}()\n")).collect::<String>().into());
    d.insert("src/low.s".into(), source.into());
    let d = step("lex", d, &["ku-lex", "out.j", "main", "src", "lib"])?;
    let d = step("asm", d, &["ku-asm", "out.j", "main", "src", "lib"])?;
    let b = &d["out.a"];
    assert_eq!(b[0] as usize, names.len());
    let word = |p: usize| u16::from_be_bytes([b[p], b[p + 1]]) as usize;
    let mut p = 8;
    let mut all = BTreeMap::new();
    for _ in names {
        let n = String::from_utf8(b[p + 1..p + 1 + b[p] as usize].to_vec()).unwrap();
        p += 1 + b[p] as usize;
        let bad = word(p + 2) == 0xffff;
        let end = p + 4 + word(p) + if bad { 0 } else { 3 * word(p + 2) };
        // Numbers of parts are in the order of the file, which is that of the source.
        all.insert(n, if bad { Err(String::from_utf8(b[p + 4..end].to_vec()).unwrap()) } else { Ok(b[p..end].to_vec()) });
        p = end
    }
    assert_eq!(p, b.len());
    Ok(names.iter().map(|n| all.remove(&format!("low.{n}")).unwrap()).collect())
}
fn ours(source: &str, names: &[String]) -> Vec<Result<Vec<u8>, String>> {
    let full: Vec<String> = names.iter().map(|n| format!("low.{n}")).collect();
    let full: Vec<&str> = full.iter().map(|n| n.as_str()).collect();
    names.iter().zip(&full).map(|(n, f)| {
        let items = text::function(&modules::part(source, n).unwrap(), f)?;
        let given = text::MADE.iter().map(|n| (n.to_string(), 0x6000)).collect();
        text::assemble(&items, 0x2000, &given)?;
        Ok(parts::part(f, items, &full).0[1 + f.len()..].to_vec())
    }).collect()
}
/// Gives how many of them are right.
fn compare(bodies: &[String]) -> usize {
    if std::env::var("KU_SHOW").is_ok() { for b in bodies { eprintln!("{b}\n====") } }
    let names: Vec<String> = (0..bodies.len()).map(|n| format!("f{n}")).collect();
    let source: String = names.iter().zip(bodies).map(|(n, b)| format!("{n}:{b}\n")).collect();
    let a = theirs(&source, &names).unwrap_or_else(|e| panic!("{e}\n{source}"));
    let mut wrong = vec![];
    for ((a, b), t) in a.iter().zip(ours(&source, &names)).zip(bodies) {
        match (a, &b) {
            (Ok(a), Ok(b)) if a == b => (),
            (Err(_), Err(_)) => (),
            _ => wrong.push(format!("{t}\nku-asm: {a:02x?}\nthe Rust version: {b:02x?}")),
        }
    }
    assert!(wrong.is_empty(), "{} of them differ:\n{}", wrong.len(), wrong[..wrong.len().min(20)].join("\n\n"));
    a.iter().filter(|a| a.is_ok()).count()
}
/// Every instruction with every kind of operand.
#[test]
fn every_instruction() {
    let (ops, args) = all();
    let bodies: Vec<String> = ops.iter().map(|o| args.iter().map(move |a| format!(" {o} {a}\n nop"))).flatten().map(|b| format!("{b}\nlab. rts\nfive. equ 5\nfar. equ $e123")).collect();
    // 200 go into one program.
    let n = bodies.len();
    let right: usize = std::thread::scope(|s| bodies.chunks(n.div_ceil(4)).map(|c| s.spawn(move || c.chunks(200).map(compare).sum::<usize>())).collect::<Vec<_>>().into_iter().map(|t| t.join().unwrap()).sum());
    eprintln!("{right} of {n} are instructions");
    assert!(right > n / 5)
}
/// Functions with jumps of all lengths, names, tables and addresses, by chance.
#[test]
fn by_chance() {
    let env = |n: &str, d: u64| std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let (many, seed) = (env("KU_ASM", 200), env("KU_SEED", 1));
    let right: usize = std::thread::scope(|s| (0..4).map(|t| s.spawn(move || (t..many.div_ceil(10)).step_by(4).map(|k| {
        let mut r = seed.wrapping_add(k).wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
        compare(&(0..10).map(|_| function(&mut r)).collect::<Vec<_>>())
    }).sum::<usize>())).collect::<Vec<_>>().into_iter().map(|t| t.join().unwrap()).sum());
    eprintln!("{right} of {many} are right");
    assert!(right as u64 > many / 3)
}
fn function(r: &mut u64) -> String {
    let mut get = |n: usize| {
        *r ^= *r << 13;
        *r ^= *r >> 7;
        *r ^= *r << 17;
        (*r >> 20) as usize % n
    };
    let lines = 1 + get(120);
    let labels = 1 + get(8);
    let mut all = vec![vec![]; lines + 1];
    for l in 0..labels { all[get(lines + 1)].push(format!("l{l}.{}", [" ", ":", ": equ *"][get(3)])) }
    // Most have one before and one behind all.
    for i in [0, lines] { for n in 1..3 { if get(20) != 0 { all[i].push(format!("{n}:")) } } }
    for _ in 0..get(12) { all[get(lines + 1)].push(format!("{}:", 1 + get(2))) }
    let mut t = String::from("\nc0. equ 7\nc1. equ c0.+$20\nc2.: equ c1.+$1200\nc3. EQU end.\n");
    for (i, l) in all.iter().enumerate() {
        for l in l { t += &format!("{l}\n") }
        if i == lines { break }
        let (to, c) = (format!("l{}.", get(labels)), format!("c{}.", get(3)));
        t += &match get(24) {
            0..=5 => format!(" {} {to}", ["bra", "lbne", "beq", "bsr", "lbsr", "jmp", "jbhi", "jsr"][get(8)]),
            6 | 7 => format!(" {} {}{}", ["bra", "bne", "lbcs", "ldx #0 ;"][get(4)], 1 + get(2), ["f", "b"][get(2)]),
            8 => format!(" leax {to}+{},pcr", get(9)),
            9 => format!(" ldx #{to}-{}", get(9)),
            10 => format!(" fdb {to},{c},{to}"),
            11 => format!(" lda {to},x"),
            12 => format!(" ldd {c},{}", ["x", "y", "u", "s"][get(4)]),
            13 => format!(" rmb {}", get(90)),
            14 => format!(" fcb {},{},$ff", get(256), get(256)),
            15 => format!("\tleau {},pcr ; what it is", ["bss.", "end.", "start.", "halt.", "c3."][get(5)]),
            16 => format!(" std {}+{}", ["bss.", "end.", "start.", "halt.", "c3."][get(5)], get(300)),
            17 => format!(" stb {},{}", get(600) as i32 - 300, ["x", "y", "u", "s"][get(4)]),
            18 => "* a remark".into(),
            _ => format!(" {}", ["rts", "pshs d,x,u", "puls d,x,u", "clra", "sta ,x+", "ldd [,y++]", "tfr d,x", "leas 2,s", "cmpx #5"][get(9)]),
        };
        t.push('\n')
    }
    t + " rts"
}
fn all() -> (Vec<&'static str>, Vec<&'static str>) {
    let ops = "nop sync daa sex rts abx mul rti swi swi2 swi3 neg com lsr ror asr asl lsl rol dec inc tst clr nega clrb rolb suba cmpa sbca subd anda bita lda sta adca cmpx ldx stx addb ldb stb ldd std ldu stu addd cmpd cmpy ldy sty lds sts cmpu cmps leax leay leas leau bhi bls bcc bcs bhs blo bne beq bvc bvs bpl bmi bge blt bgt ble bra bsr lbra lbsr lbne jbsr jbra jbeq jsr jmp tfr exg pshs puls pshu pulu andcc orcc fcb fdb rmb os9 LDA frob label .text";
    let args = ["", "#5", "#-1", "#$1234", "#0x10", "#five.", "#five.+1", "#lab.", "#lab.+2", "#end.", "5", "$1234", ">$12", "<5", "<five.", "<lab.", "lab.", "lab.+1", "five.", "far.", "bss.", "halt.", "start.+1", ",x", "0,y", "5,u", "-16,s", "15,x", "16,x", "-17,x", "127,x", "128,y", "-128,x", "-129,x", "$7fff,x", "a,x", "b,y", "d,u", "D,S", ",x+", ",y++", ",-u", ",--s", ",x+++", "2,x+", "[,x]", "[5,x]", "[200,y]", "[2000,y]", "[,x++]", "[,--y]", "[,x+]", "[a,x]", "[$1234]", "[lab.]", "[end.+2]", "[5,pcr]", "[lab.,pcr]", "lab.,pcr", "lab.+3,pcr", "end.,pcr", "five.,pcr", "5,pcr", "lab.,x", "five.,x", "[five.,x]", "five.+20,x", "bss.,y", "5,dp", "x,y", "a,b", "d,x", "x,d,y", "a,b,x,u,pc", "cc,dp", "pcr", "q", "1,2,3", "1, 2", "$ff,five.", "lab.,lab.", "1,,2", "nowhere.", "(5)", "5-2", "-five.", "lab.-lab.", "1f", "1b", "5 what follows", "# 5", "[<5]", "''"];
    (ops.split(' ').collect(), args.to_vec())
}
