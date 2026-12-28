//! The bigger examples: reversi and CHIP-8, by themselves and on an imitated terminal.
use ku::codegen::{Inline, Options};
use ku::fuzix::{Disk, LAST_KEY, Tty, World};
use ku::link::Image;
use std::collections::BTreeMap;
use std::path::PathBuf;

fn made(name: &str, inline: Inline) -> Image {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples").join(name);
    let o = Options { inline, ..Options::default() };
    ku::compile_for(&std::fs::read_to_string(p).unwrap(), &o, ku::project::target("fuzix").unwrap()).unwrap()
}
fn says(i: &Image, args: &[&str], files: &[(&str, Vec<u8>)]) -> (String, u8) {
    let d: BTreeMap<_, _> = files.iter().map(|(n, b)| (n.to_string(), b.clone())).collect();
    let mut w = World::new(Disk::Memory(d), b"");
    let e = w.run(i, None, args, 3_000_000_000).unwrap();
    (String::from_utf8(e.said).unwrap(), e.b)
}
/// What the screen showed each time before a key, and the number it ended with.
fn play(i: &Image, args: &[&str], keys: &[&str]) -> (Vec<String>, Option<u8>) {
    let mut w = World::new(Disk::Memory(BTreeMap::new()), b"");
    w.tty = Some(Tty::new(&keys.iter().map(|k| k.as_bytes()).collect::<Vec<_>>()));
    let code = match w.run(i, None, args, 6_000_000_000) {
        Ok(e) => Some(e.b),
        Err(e) if e == LAST_KEY => None,
        Err(e) => panic!("{e}\n{}", w.tty.unwrap().screen.text(true)),
    };
    let t = w.tty.unwrap();
    assert!(t.screen.wrong.is_empty(), "{:?}", t.screen.wrong);
    let shots: Vec<String> = t.shots.iter().map(|s| s.text(true)).collect();
    if std::env::var("KU_SHOW").is_ok() {
        for (i, s) in shots.iter().enumerate() {
            eprintln!("---- {i}\n{s}")
        }
    }
    (shots, code)
}
/// The rules once more: puts a stone and says how many it turned.
fn put(b: &mut [[u8; 8]; 8], x: i32, y: i32, me: u8, really: bool) -> usize {
    let get = |b: &[[u8; 8]; 8], x: i32, y: i32| if (0..8).contains(&x) && (0..8).contains(&y) { b[y as usize][x as usize] } else { 9 };
    if get(b, x, y) != 0 {
        return 0;
    }
    let mut all = vec![];
    for (dx, dy) in [(-1, -1), (0, -1), (1, -1), (-1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)] {
        let n = (1..).take_while(|k| get(b, x + dx * k, y + dy * k) == 3 - me).count() as i32;
        if get(b, x + dx * (n + 1), y + dy * (n + 1)) == me {
            all.extend((1..=n).map(|k| (x + dx * k, y + dy * k)))
        }
    }
    if really && !all.is_empty() {
        b[y as usize][x as usize] = me;
        all.iter().for_each(|(x, y)| b[*y as usize][*x as usize] = me)
    }
    all.len()
}
#[test]
fn reversi_keeps_to_the_rules() {
    let i = made("reversi.ku", Inline::Off);
    for depth in ["1", "2", "3"] {
        let (said, code) = says(&i, &["reversi", depth, "60"], &[]);
        assert_eq!(code, 0);
        let mut b = [[0; 8]; 8];
        (b[3][3], b[4][4], b[3][4], b[4][3]) = (2, 2, 1, 1);
        let mut me = 1;
        let can = |b: &mut [[u8; 8]; 8], me| (0..64).any(|k| put(b, k % 8, k / 8, me, false) > 0);
        for m in said.lines().next().unwrap().split_whitespace() {
            if !can(&mut b, me) {
                me = 3 - me
            }
            let m = m.as_bytes();
            assert!(put(&mut b, (m[0] - b'a') as i32, (m[1] - b'1') as i32, me, true) > 0, "{said}");
            me = 3 - me
        }
        // Nobody can move any more.
        assert!(!can(&mut b, 1) && !can(&mut b, 2), "{said}");
        let n = |c| b.iter().flatten().filter(|x| **x == c).count();
        assert!(said.contains(&format!("positions, black {}, white {}\n", n(1), n(2))), "{said}");
    }
}
/// The same as reversi.b09 says under NitrOS-9.
#[test]
fn reversi_counts_as_in_basic09() {
    let want = "d3 c3 b3 e3 f3 f4 f6 c6 f5 d2 c5 a3 c1 g3 f2 d6 d7 f1 h3 c4 b4 c2 b5 a5 e6 d8 c8 g6 e8 c7 a4 a6 h6 e7 g5 b6 e1 h4 h5 d1 g1 e2 g4 f7 f8 g2 b1 h2 h1 g7 b8 b2 a1 b7 a8 a2 a7 h8 h7 g8 \n2070 positions, black 48, white 16\n";
    for inline in [Inline::Off, Options::default().inline] {
        let (said, _) = says(&made("reversi.ku", inline), &["reversi", "2", "60"], &[]);
        assert!(said.starts_with(want), "{said}")
    }
}
#[test]
fn reversi_on_the_screen() {
    let i = made("reversi.ku", Inline::Off);
    // The first square is d3: black may go there, and the computer answers.
    let (s, code) = play(&i, &["reversi"], &["+", "-", "\r", "n", "q"]);
    assert_eq!(code, Some(0));
    assert!(s[0].contains("you 2   computer 2") && s[0].contains("looks 3 moves ahead"), "{}", s[0]);
    assert_eq!(s[0].matches('·').count(), 4 - 1 + 1, "{}", s[0]);
    assert!(s[1].contains("looks 4 moves ahead"));
    assert!(s[3].contains("its move: ") && s[3].contains("you 3   computer 3"), "{}", s[3]);
    assert!(s[4].contains("you 2   computer 2"), "{}", s[4]);
}
#[test]
fn chip8_does_each_instruction() {
    let i = made("chip8.ku", Inline::Off);
    let mut p: Vec<u16> = vec![];
    // What a register must be; if not, it goes on to 0000, which is no instruction.
    let is = |p: &mut Vec<u16>, x: u16, v: u16| p.extend([0x3000 | x << 8 | v, 0x0000]);
    // V1 op V2 and the flag.
    for (op, a, b, r, f) in [
        (0, 7, 9, 9, None), (1, 0x0c, 0x0a, 0x0e, None), (2, 0x0c, 0x0a, 0x08, None), (3, 0x0c, 0x0a, 0x06, None),
        (4, 200, 100, 44, Some(1)), (4, 100, 100, 200, Some(0)), (5, 5, 3, 2, Some(1)), (5, 3, 5, 254, Some(0)), (5, 3, 3, 0, Some(1)),
        (6, 5, 0, 2, Some(1)), (6, 4, 0, 2, Some(0)), (7, 3, 5, 2, Some(1)), (7, 5, 3, 254, Some(0)), (14, 0x81, 0, 2, Some(1)), (14, 1, 0, 2, Some(0)),
    ] {
        p.extend([0x6100 | a, 0x6200 | b, 0x8120 | op]);
        is(&mut p, 1, r);
        if let Some(f) = f { is(&mut p, 15, f) }
    }
    // Skips: each of them must happen.
    p.extend([0x6107, 0x6207, 0x5120, 0x0000, 0x4108, 0x0000, 0x6208, 0x9120, 0x0000]);
    // 7: no carry. The digits of a number, and registers to memory and back.
    p.extend([0x6f05, 0x61ff, 0x7102]);
    is(&mut p, 1, 1);
    is(&mut p, 15, 5);
    p.extend([0x63ea, 0xa800, 0xf333, 0xf265]);
    (0..3).for_each(|k| is(&mut p, k, [2, 3, 4][k as usize]));
    p.extend([0x6005, 0xa800, 0xf01e, 0xf255, 0x6000, 0x6200, 0xa805, 0xf265]);
    is(&mut p, 0, 5);
    is(&mut p, 2, 4);
    // The timer, a call, and a jump with V0.
    p.extend([0x6109, 0xf115, 0xf207]);
    is(&mut p, 2, 9);
    let here = |p: &Vec<u16>| 0x200 + p.len() as u16 * 2;
    let at = here(&p);
    p.extend([0x2000 | (at + 4), 0x1000 | (at + 8), 0x6133, 0x00ee]);
    is(&mut p, 1, 0x33);
    let at = here(&p);
    p.extend([0x6004, 0xb000 | (at + 2), 0x0000]);
    // The digit 8, once at the right edge, twice in one place, and one across two bytes.
    p.extend([0x00e0, 0x6008, 0xf029, 0x613e, 0x621e, 0xd125]);
    is(&mut p, 15, 0);
    p.extend([0x6105, 0x6205, 0xd125, 0xd125]);
    is(&mut p, 15, 1);
    p.extend([0x6106, 0xd125]);
    is(&mut p, 15, 0);
    let end = here(&p);
    p.push(0x1000 | end);
    let code: Vec<u8> = p.iter().flat_map(|w| w.to_be_bytes()).collect();
    let (said, b) = says(&i, &["chip8", "-t", "all"], &[("all", code)]);
    // The corner has two columns of two lines, 11 and 10; the whole digit has 4+2+4+2+4.
    assert_eq!((b, said.contains("\n19 points are on\n")), (0, true), "{said}");
    let (said, b) = says(&i, &["chip8", "-t", "bad"], &[("bad", vec![0x60, 1, 0xff, 0xff])]);
    assert!(b == 1 && said.contains("no instruction of CHIP-8 at"), "{said}");
    let (_, b) = says(&i, &["chip8", "none"], &[]);
    assert_ne!(b, 0);
}
#[test]
fn chip8_plays_the_bricks() {
    let i = made("chip8.ku", Inline::Off);
    // It never waits, so a key comes after every second look for one.
    let mut keys = vec![""; 60];
    keys.extend(["\x1b[D"; 10]);
    keys.extend(["e"; 20]);    // the 6 of a CHIP-8
    keys.push("\x1b");
    let (s, code) = play(&i, &["chip8"], &keys);
    assert_eq!(code, Some(0));
    let bat = |s: &String| s.lines().nth(18).unwrap().chars().position(|c| c == '▀').unwrap();
    assert!(s[30].contains("BRICKS"), "{}", s[30]);
    assert_eq!(bat(&s[59]), 8 + 28, "{}", s[59]);
    assert!(bat(&s[69]) < bat(&s[59]), "{}", s[69]);
    assert!(bat(&s[89]) > bat(&s[69]), "{}", s[89]);
}
