//! The IDE (tku/), on an imitated terminal: what the screen shows after some keys.
use ku::codegen::{Inline, Options};
use ku::fuzix::{Disk, LAST_KEY, Tty, World};
use ku::link::Image;
use ku::project::Project;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::OnceLock;

fn home() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}
fn tku() -> &'static Image {
    static I: OnceLock<Image> = OnceLock::new();
    I.get_or_init(|| {
        // KU_TKU: another build of it, such as one by the compiler written in ku.
        if let Ok(f) = std::env::var("KU_TKU") {
            return Image::fuzix(std::fs::read(f).unwrap());
        }
        let o = Options { inline: Inline::Off, size: 30.0, ..Options::default() };
        Image::fuzix(Project::open(&home().join("tku")).unwrap().build(&o).unwrap().code)
    })
}
type Files = BTreeMap<String, Vec<u8>>;
struct End {
    shots: Vec<String>,
    files: Files,
    /// The number it ended with; none when it still waits for a key.
    code: Option<u8>,
    bytes: usize,
    /// Until it ended.
    cycles: u64,
}
/// Each of the keys comes when everything before it is done.
fn play(files: &[(&str, &str)], args: &[&str], keys: &[&str]) -> End {
    let mut d: Files = files.iter().map(|(n, t)| (n.to_string(), t.as_bytes().to_vec())).collect();
    d.insert("tku".into(), tku().code.clone());
    play_on(d, args, keys, None)
}
/// With the compiler for FUZIX in the folder "L".
fn play_all(files: &[(&str, &str)], args: &[&str], keys: &[&str]) -> End {
    static KIT: OnceLock<Files> = OnceLock::new();
    fn add(d: &mut Files, at: &std::path::Path, name: &str) {
        for f in std::fs::read_dir(at).unwrap() {
            let f = f.unwrap();
            let name = format!("{name}/{}", f.file_name().to_str().unwrap());
            if f.path().is_dir() { add(d, &f.path(), &name) } else { d.insert(name, std::fs::read(f.path()).unwrap()); }
        }
    }
    let mut d = KIT
        .get_or_init(|| {
            let to = std::env::temp_dir().join(format!("tku-kit-{}", std::process::id()));
            ku::kit(&to).unwrap();
            let mut d = Files::new();
            add(&mut d, &to, "L");
            d
        })
        .clone();
    d.extend(files.iter().map(|(n, t)| (n.to_string(), t.as_bytes().to_vec())));
    d.insert("tku".into(), tku().code.clone());
    let mut a = vec!["-L", "L"];
    a.extend(args);
    play_on(d, &a, keys, None)
}
fn play_on(d: Files, args: &[&str], keys: &[&str], room: Option<usize>) -> End {
    let mut w = World::new(Disk::Memory(d), b"");
    w.room = room;
    // Code page 437 is written as Latin-1 here: one byte a character.
    let keys: Vec<Vec<u8>> = keys.iter().map(|k| k.chars().map(|c| c as u8).collect()).collect();
    let mut t = Tty::new(&keys.iter().map(|k| &k[..]).collect::<Vec<_>>());
    t.erase(ERASE.get());
    w.tty = Some(t);
    let mut a = vec!["tku"];
    a.extend(args);
    let (code, cycles) = match w.run(tku(), None, &a, 30_000_000_000) {
        Ok(e) => (Some(e.b), e.cycles),
        Err(e) if e == LAST_KEY => (None, 0),
        Err(e) => panic!("{e}\n{}", w.tty.unwrap().screen.text(true)),
    };
    let t = w.tty.unwrap();
    assert!(t.screen.wrong.is_empty(), "{:?}", t.screen.wrong);
    let mut shots: Vec<String> = t.shots.iter().map(|s| s.text(true)).collect();
    if code.is_some() {
        shots.push(t.screen.text(true))
    }
    if std::env::var("KU_SHOW").is_ok() {
        for (i, s) in shots.iter().enumerate() {
            eprintln!("---- {i}\n{s}")
        }
    }
    let Disk::Memory(files) = w.disk else { unreachable!() };
    End { shots, files, code, bytes: t.screen.bytes, cycles }
}
thread_local!(static ERASE: std::cell::Cell<u8> = const { std::cell::Cell::new(0x7f) });
const HELLO: &str = "use con\n\nfn main() {\n    con.write(\"Hello\\n\")\n}\n";
const ESC: &str = "\x1b";
const F2: &str = "\x1bOQ";
const F3: &str = "\x1bOR";
const F5: &str = "\x1b[15~";
const F6: &str = "\x1b[17~";
const F9: &str = "\x1b[20~";
const F4: &str = "\x1bOS";
const F7: &str = "\x1b[18~";
const F8: &str = "\x1b[19~";
const F12: &str = "\x1b[24~";
const F11: &str = "\x1b[23~";
const F10: &str = "\x1b[21~";
const RUN: &str = "\x1b[20;5~";
const SCREEN: &str = "\x1b[15;3~";
const EXIT: &str = "\x1bx";
const DOWN: &str = "\x1b[B";
const RIGHT: &str = "\x1b[C";

impl End {
    fn last(&self) -> &str {
        self.shots.last().unwrap()
    }
    fn file(&self, n: &str) -> &str {
        std::str::from_utf8(&self.files[n]).unwrap()
    }
    #[track_caller]
    fn shows(&self, what: &str) {
        assert!(self.last().contains(what), "'{what}' is not on the screen\n{}", self.last())
    }
}
#[test]
fn starts_and_ends() {
    let e = play(&[("hello.ku", HELLO)], &["hello.ku"], &[]);
    assert_eq!(e.code, None);
    e.shows("┌─ hello.ku ───");
    e.shows("─ 1:1 ─");
    assert_eq!(e.last().lines().count(), 24);
    // Who made it, until the first key, which does what it always does.
    e.shows("    TurboKu 0.2.0    ");
    e.shows("JL1NIE");
    let e = play(&[("hello.ku", HELLO)], &["hello.ku"], &["x"]);
    e.shows("│xuse con   ");
    e.shows("│    con.write(\"Hello\\n\")   ");
    assert!(!e.last().contains("JL1NIE"));
    // Help, About TurboKu shows it again; there the key only closes it.
    let about = "\x1bh\x1b[B\r";
    let e = play(&[("hello.ku", HELLO)], &["hello.ku"], &[about]);
    e.shows("    TurboKu 0.2.0    ");
    e.shows("JL1NIE");
    let e = play(&[("hello.ku", HELLO)], &["hello.ku"], &[about, "x"]);
    e.shows("│use con   ");
    assert!(!e.last().contains("JL1NIE"));
    // Without a change it ends at once, and with one it asks.
    assert_eq!(play(&[("hello.ku", HELLO)], &["hello.ku"], &[EXIT]).code, Some(0));
    let e = play(&[("hello.ku", HELLO)], &["hello.ku"], &["x", EXIT]);
    e.shows("The text was changed. Save it?");
    let e = play(&[("hello.ku", HELLO)], &["hello.ku"], &["x", EXIT, "n"]);
    assert_eq!((e.code, e.file("hello.ku")), (Some(0), HELLO));
    let e = play(&[("hello.ku", HELLO)], &["hello.ku"], &["x", EXIT, "y"]);
    assert_eq!((e.code, e.file("hello.ku")), (Some(0), &*format!("x{HELLO}")));
    let e = play(&[("hello.ku", HELLO)], &["hello.ku"], &["x", EXIT, ESC, F2]);
    assert_eq!((e.code, e.file("hello.ku")), (None, &*format!("x{HELLO}")));
    // A file that is not there.
    play(&[], &["no.ku"], &[]).shows("The file cannot be opened");
}
#[test]
fn compiles_and_runs() {
    let e = play_all(&[("hello.ku", HELLO)], &["hello.ku"], &[F9]);
    e.shows("bytes, memory up to");
    assert!(e.files.contains_key("hello"));
    let e = play_all(&[("hello.ku", HELLO)], &["hello.ku"], &[RUN]);
    assert!(e.last().starts_with("Hello\n\nPress a key for TurboKu"), "{}", e.last());
    let e = play_all(&[("hello.ku", HELLO)], &["hello.ku"], &[RUN, " "]);
    e.shows("hello ended with 0");
    e.shows("┌─ hello.ku");
    let e = play_all(&[("hello.ku", HELLO)], &["hello.ku"], &[RUN, " ", SCREEN]);
    assert!(e.last().starts_with("Hello\n"), "{}", e.last());
    let e = play_all(&[("hello.ku", HELLO)], &["hello.ku"], &[RUN, " ", SCREEN, " "]);
    e.shows("fn main() {");
}
/// What is there is not compiled again to run it, unless something is different.
#[test]
fn runs_what_is_there() {
    let long = |keys: &[&str]| {
        let mut k = keys.to_vec();
        k.push(EXIT);
        let e = play_all(&[("hello.ku", HELLO), ("other.ku", "fn main() { print(\"other\\n\") }\n")], &["hello.ku"], &k);
        assert_eq!(e.code, Some(0));
        (e.cycles, e.shots)
    };
    let ran = |s: &[String], what: &str| s.iter().filter(|s| s.starts_with(what)).count();
    let once = long(&[F9]).0;
    let (n, s) = long(&[F9, RUN, " ", RUN, " "]);
    assert!(n < once * 3 / 2, "{n} {once}");
    assert_eq!(ran(&s, "Hello\n"), 2);
    // F9 does it always; a change, another level and another file count.
    assert!(long(&[F9, F9]).0 > once * 3 / 2);
    let (n, s) = long(&[F9, " ", RUN, " "]);
    assert!(n > once * 3 / 2 && ran(&s, "Hello\n") == 1, "{n} {once}");
    let (n, s) = long(&[F9, " ", F2, RUN, " "]);
    assert!(n > once * 3 / 2 && ran(&s, "Hello\n") == 1, "{n} {once}");
    let (n, s) = long(&[F9, "\x1boi", RUN, " "]);
    assert!(n > once * 3 / 2 && ran(&s, "Hello\n") == 1, "{n} {once}");
    let (_, s) = long(&[RUN, " ", F3, "other.ku\r", RUN, " "]);
    assert_eq!((ran(&s, "Hello\n"), ran(&s, "other\n")), (1, 1));
}
#[test]
fn a_program_reads_keys_and_arguments() {
    let echo = "use con\nuse os\nfn main(args: [][]u8) -> u8 {\n    for a in args[1..] { print(\"[{a}]\") }\n    var b: [20]u8\n    let Ok(n) = (unsafe { os.sys(7, 0, (&mut b) as *[20]u8 as usize, 20) }) else { return 1 }\n    print(\"{n} bytes\\n\")\n    return 7\n}\n";
    // Run, Arguments, the words, then run it; it gets a line.
    let e = play_all(&[("echo.ku", echo)], &["echo.ku"], &["\x1br", DOWN, "\r", "one  two\r", RUN, "abc\r", " "]);
    let ran = &e.shots[e.shots.len() - 2];
    assert!(ran.contains("[one][two]") && ran.contains("4 bytes"), "{ran}");
    e.shows("echo ended with 7");
}
#[test]
fn goes_to_a_mistake() {
    // In the file of the window, that is saved first.
    let e = play_all(&[("hello.ku", HELLO)], &["hello.ku"], &["\x1b[B\x1b[B\x1b[B", "x y z", RIGHT, F9]);
    e.shows("hello.ku:4: ");
    e.shows("─ 4:1 ─");
    assert!(e.file("hello.ku").contains("\nx y z    con"));
    // In another file; back to the first one with F6.
    let two = [("main.ku", "use part\n\nfn main() { part.go() }\n"), ("part.ku", "\n\npub fn go() { nowhere() }\n")];
    let e = play_all(&two, &["main.ku"], &[F9]);
    e.shows("┌─ part.ku ─");
    e.shows("─ 3:1 ─");
    e.shows("part.ku:3: ");
    let e = play_all(&two, &["main.ku"], &[F9, F6]);
    e.shows("┌─ main.ku ─");
}
#[test]
fn from_mistake_to_mistake() {
    // The line at the bottom says what F8 does now.
    let e = play_all(&[("a.ku", "fn main() { let x: u8 = true }\n")], &["a.ku"], &[F9]);
    e.shows("«F8» Next");
    let main = "use part\n\nfn a() { b(1) }\nfn b() { let x: u8 = true }\nfn c() { nowhere() }\nfn main() {\n    a()\n    b()\n    c()\n    part.go()\n}\n";
    let two = [("main.ku", main), ("part.ku", "\n\npub fn go() { here }\n")];
    // It starts with those of the file in the window; the ones of other files are above here.
    let e = play_all(&two, &["main.ku"], &[F9]);
    e.shows("│ part.ku:3: ");
    e.shows("« main.ku:3: ");
    e.shows("│ main.ku:4: ");
    e.shows("─ 3:1 ─");
    e.shows("┌─ main.ku ─");
    let e = play_all(&two, &["main.ku"], &[F9, F8, F8, F8]);
    e.shows("│ main.ku:4: ");
    e.shows("« main.ku:5: ");
    e.shows("─ 5:1 ─");
    // In the other file, and back.
    let e = play_all(&two, &["main.ku"], &[F9, F8, F7, F7]);
    e.shows("┌─ part.ku ─");
    e.shows("─ 3:1 ─");
    e.shows("« part.ku:3: ");
    let e = play_all(&two, &["main.ku"], &[F9, F7, F8, F8]);
    e.shows("┌─ main.ku ─");
    e.shows("─ 4:1 ─");
    // Lines that were added are counted: the second mistake is two lines further down.
    let e = play_all(&two, &["main.ku"], &[F9, "\r\r", F8]);
    e.shows(" 6:1 ─");
    e.shows("│fn b() ");
}
#[test]
fn a_level_and_a_primary_file() {
    let two = [("main.ku", "use part\n\nfn main() { part.go() }\n"), ("part.ku", "use con\npub fn go() { con.write(\"part\") }\n")];
    // The third of the levels, and main.ku as the file to compile while part.ku is in the window.
    let e = play_all(&two, &["part.ku"], &["\x1bo", DOWN, DOWN, "\r", "\x1bo", "p", "main.ku\r", RUN]);
    assert!(e.last().starts_with("part\nPress"), "{}", e.last());
    let small = e.files["main"].len();
    let e = play_all(&two, &["main.ku"], &[F9]);
    assert!(small < e.files["main"].len(), "{small} {}", e.files["main"].len());
}
const PROJECT: [(&str, &str); 6] = [
    ("ku.toml", "# all of it\nname = \"prog\"\ntarget = \"fuzix\"\n\n[deps]\nring = \"libs/ring\"\n"),
    ("src/main.ku", "use con\nuse part\nuse round\n\nfn main() {\n    part.go()\n    print(\"{round.up(5)}\\n\")\n}\n"),
    ("src/part.ku", "use con\npub fn go() { con.write(\"part \") }\n"),
    ("src/old/part.ku", "nothing"),
    ("libs/ring/ku.toml", "name = \"ring\"\ntarget = \"fuzix\"\n"),
    ("libs/ring/src/round.ku", "// a file of another project\npub fn up(n: u16) -> u16 { return n + 1 }\n"),
];
#[test]
fn a_project() {
    // Whatever is in the window: F9 is for all of it.
    let e = play_all(&PROJECT, &["src/part.ku"], &[RUN]);
    assert!(e.last().starts_with("part 6\n"), "{}", e.last());
    assert!(e.files.contains_key("build/prog"));
    let e = play_all(&PROJECT, &["src/part.ku"], &[RUN, " "]);
    e.shows("build/prog ended with 0");
    // Mistakes are found in the folder where they are, those of other projects too.
    let mut wrong = PROJECT;
    wrong[2].1 = "use con\npub fn go() { con.putn(true) }\n";
    wrong[5].1 = "\n\npub fn up(n: u16) -> u16 { return true }\n";
    let e = play_all(&wrong, &["src/main.ku"], &[F9]);
    let both = [e.last().contains("┌─ src/part.ku ─"), e.last().contains("┌─ libs/ring/src/round.ku ─")];
    assert!(both[0] != both[1], "{}", e.last());
    let e = play_all(&wrong, &["src/main.ku"], &[F9, F8, F9]);
    let other = [e.last().contains("┌─ libs/ring/src/round.ku ─"), e.last().contains("┌─ src/part.ku ─")];
    assert_eq!(both, other, "{}", e.last());
    let e = play_all(&wrong, &["src/main.ku"], &[F9, F8, F7]);
    assert_eq!(both, [e.last().contains("┌─ src/part.ku ─"), e.last().contains("┌─ libs/ring/src/round.ku ─")], "{}", e.last());
    // In the settings.
    let mut wrong = PROJECT;
    wrong[0].1 = "name = \"prog\"\ntarget = fuzix\n";
    let e = play_all(&wrong, &["src/main.ku"], &[F9]);
    e.shows("ku.toml:2: the value goes in");
    e.shows("┌─ ku.toml ─");
    e.shows("─ 2:1 ─");
    // One file on its own is still possible.
    let mut more = PROJECT.to_vec();
    more.push(("hello.ku", HELLO));
    let e = play_all(&more, &["src/main.ku"], &["\x1bop", "hello.ku\r", RUN]);
    assert!(e.last().starts_with("Hello\n"), "{}", e.last());
}
/// Every item of every menu does what it says.
#[test]
fn the_menus() {
    let two = [("a.ku", HELLO), ("b.ku", "b\n")];
    let m = |keys: &[&str]| {
        let mut k = vec!["\x1b"];
        k.clear();
        k.extend(keys);
        play_all(&two, &["a.ku"], &k)
    };
    // Its letter, and arrows and Enter.
    for (menu, items) in [
        ("f", vec!["New", "Open...", "Save", "Save as...", "File before", "Exit"]),
        ("e", vec!["Undo", "Indent block or line", "Block begin", "Block end", "Copy block", "Move block", "Delete block", "Hide block", "Read block...", "Write block..."]),
        ("s", vec!["Find...", "Find again", "Replace...", "Go to line..."]),
        ("r", vec!["Run", "Arguments...", "User screen", "Step into", "Step over", "Break here", "End program"]),
        ("c", vec!["Compile", "Next mistake", "Mistake before", "Instructions"]),
        ("o", vec!["Fast to compile", "In between", "Fast to run", "Primary file...", "Zoom", "Save options"]),
        ("h", vec!["Keys", "About TurboKu"]),
    ] {
        let e = m(&[&format!("\x1b{menu}")]);
        for (i, n) in items.iter().enumerate() {
            let r = e.last().lines().nth(2 + i).unwrap();
            assert!(r.contains(&format!("{}{n} ", if i == 0 { "«" } else { "│" }).replace("«", "« ").replace("│", "│ ")) || r.contains(&format!("*{n} ")), "{n}: {r}");
        }
        assert!(e.last().lines().nth(2 + items.len()).unwrap().contains("└─"));
    }
    let down = |n: usize| DOWN.repeat(n);
    let pick = |menu: &str, n: usize| format!("\x1b{menu}{}\r", down(n));
    m(&[&pick("f", 0)]).shows("NONAME.ku");
    m(&[&pick("c", 3)]).shows("─ Instructions ─");
    m(&["\x0bl"]).shows("─ Instructions ─");
    m(&[&pick("f", 1)]).shows("─ Open ─");
    m(&["x", &pick("f", 2)]).shows("─── 1:2 ─");
    m(&[&pick("f", 3)]).shows("─ Save as ─");
    m(&[&pick("f", 0), &pick("f", 4)]).shows("┌─ a.ku ─");
    assert_eq!(m(&[&pick("f", 5)]).code, Some(0));
    m(&["xy", &pick("e", 0)]).shows("│use con");
    m(&["  \x1b[H", &pick("e", 1)]).shows("│use con");
    m(&[&pick("e", 2), DOWN, &pick("e", 3)]).shows("│«use con»");
    let block = format!("{}{DOWN}{}", pick("e", 2), pick("e", 3));
    assert_eq!(m(&[&block, &pick("e", 4)]).last().matches("use con").count(), 2);
    assert_eq!(m(&[&block, DOWN, &pick("e", 5)]).last().matches("use con").count(), 1);
    assert!(!m(&[&block, &pick("e", 6)]).last().contains("use con"));
    m(&[&block, &pick("e", 7)]).shows("│use con ");
    m(&[&pick("e", 8)]).shows("─ Read block from file ─");
    m(&[&block, &pick("e", 9)]).shows("─ Write block to file ─");
    m(&[&pick("s", 0)]).shows("─ Find ─");
    m(&["\x11Fn\r", &pick("s", 1)]).shows("─── 3:2 ─");
    m(&[&pick("s", 2)]).shows("─ Find ─");
    m(&[&pick("s", 3)]).shows("─ Go to line ─");
    assert!(m(&[&pick("r", 0)]).last().starts_with("Hello\n"));
    m(&[&pick("r", 1)]).shows("─ Arguments for the program ─");
    assert!(m(&[RUN, " ", &pick("r", 2)]).last().starts_with("Hello\n"));
    assert!(m(&[&pick("c", 0)]).files.contains_key("a"));
    let e = play_all(&[("a.ku", "fn main() { let a: u8 = true }\n\nfn f() { let b: u8 = true }\nfn g() {}\n")], &["a.ku"], &[F9, &pick("c", 1), &pick("c", 2)]);
    e.shows("─── 1:1 ─");
    for (n, name) in ["Fast to compile", "In between", "Fast to run"].iter().enumerate() {
        m(&[&pick("o", n), "\x1bh\x1bo"]).shows(&format!("*{name} "));
    }
    m(&[&pick("o", 3)]).shows("─ Primary file");
    assert!(!m(&[&pick("o", 4)]).last().contains("Messages"));
    m(&[&pick("h", 0)]).shows("─ Keys ─");
    let e = m(&[&pick("h", 0)]);
    assert_eq!(e.last().lines().skip(3).take(16).filter(|l| l.chars().nth(5) == Some('│') && l.chars().nth(74) == Some('│')).count(), 16, "{}", e.last());
    let e = m(&[&pick("h", 1)]);
    e.shows("│   an editor and compiler for ku  │");
    e.shows("JL1NIE");
    // A letter that several items have goes from one to the next.
    m(&["\x1bob"]).shows("*Fast to compile");
    m(&["\x1bof"]).shows("« Fast to run");
    m(&["\x1boff"]).shows("«*Fast to compile");
    m(&["\x1bebb\r", "\x1b[C"]).shows("Hello");
    // Another menu from an open one.
    m(&["\x1bf\x1bh"]).shows("About TurboKu");
    // The text is there beside it, and again when it closes; the rest is not written again.
    let text: String = (0..14).map(|i| format!("// line {i} {}\n", "-".repeat(66))).collect();
    let go = |keys: &[&str]| play(&[("a.ku", &text)], &["a.ku"], keys);
    let clean = go(&[DOWN]);
    for keys in [&[DOWN, F10, RIGHT, RIGHT, ESC][..], &[DOWN, "\x1bh", RIGHT, RIGHT, RIGHT, "\x1be", ESC], &[DOWN, "\x1bf\x1b[C\x1b[C\x1b"]] {
        let e = go(keys);
        assert_eq!(e.last(), clean.last(), "{keys:?}");
    }
    let e = go(&[DOWN, F10, RIGHT]);
    for (i, l) in e.last().lines().enumerate().skip(2).take(14) {
        assert!(l.starts_with("│// li") && l.contains("----") && l.ends_with("│"), "{i}\n{}", e.last());
    }
}
/// They are there again the next time.
#[test]
fn keeps_the_options() {
    let files = [("a.ku", "fn main(a: [][]u8) {\n    print(\"{a[1]}\\n\")\n}\n"), ("b.ku", "b\n")];
    let e = play_all(&files, &["b.ku"], &["\x1bo\x1b[B\x1b[B\r", "\x1bop", "a.ku\r", "\x1bra", "one\r", "\x1bos", " ", RUN]);
    assert!(e.last().starts_with("one\n"), "{}", e.last());
    assert_eq!(e.file("tku.cfg"), "-O2\nprimary a.ku\narguments one\n");
    let size = e.files["a"].len();
    let mut again = files.to_vec();
    again.push(("tku.cfg", "-O2\nprimary a.ku\narguments one\n"));
    let e = play_all(&again, &["b.ku"], &[RUN]);
    assert!(e.last().starts_with("one\n"), "{}", e.last());
    assert_eq!(e.files["a"].len(), size);
    // Nonsense in it does no harm.
    let mut wrong = files.to_vec();
    wrong.push(("tku.cfg", "-O7\n\nx\n-\nprimary"));
    play_all(&wrong, &["b.ku"], &["\x1bo"]).shows("*Fast to compile");
}
/// A program that stops: `twice` is called three times.
const STEPS: &str = "use con\nfn twice(n: u16) -> u16 {\n    let r = n + n\n    return r\n}\nfn main() -> u8 {\n    var i: u16 = 0\n    while i < 3 {\n        con.putn(twice(i))\n        i += 1\n    }\n    con.write(\"!\\n\")\n    return 7\n}\n";
/// The lines that a program stopped at, one for each picture that is not the same as before.
fn stops(e: &End) -> Vec<u16> {
    let mut v = vec![];
    for s in &e.shots {
        if let Some((_, r)) = s.split_once("Stopped at a.ku, line ") {
            v.push(r.split_whitespace().next().unwrap().parse().unwrap())
        }
    }
    v
}
#[test]
fn steps_through_a_program() {
    // Into the function, and over it.
    let e = play_all(&[("a.ku", STEPS)], &["a.ku"], &[F7, F7, F7, F7, F7, F7, F7]);
    assert!(e.shots[0].contains("«F8» Step"), "{}", e.shots[0]);
    assert_eq!(stops(&e), [7, 8, 9, 3, 4, 10, 9], "{}", e.last());
    e.shows("«        con.putn(twice(i))»");
    e.shows("9:1");
    let e = play_all(&[("a.ku", STEPS)], &["a.ku"], &[F8; 12]);
    assert_eq!(stops(&e), [7, 8, 9, 10, 9, 10, 9, 10, 12, 13, 7], "{}", e.last());
    // Over from inside a function: it comes back to where that was called.
    let e = play_all(&[("a.ku", STEPS)], &["a.ku"], &[F7, F7, F7, F7, F8, F8, F12, F8]);
    assert_eq!(stops(&e)[..6], [7, 8, 9, 3, 4, 10]);
    // What it wrote until then.
    assert!(e.shots[e.shots.len() - 2].starts_with('0'), "{}", e.shots[e.shots.len() - 2]);
}
#[test]
fn stops_at_lines() {
    let down = |n: usize| DOWN.repeat(n);
    // At line 4, three times, and to its end.
    let e = play_all(&[("a.ku", STEPS)], &["a.ku"], &[&down(3), "\x0bp", F4, F4, F4, F4, " "]);
    assert_eq!(stops(&e), [4, 4, 4], "{}", e.last());
    assert!(e.shots.iter().any(|s| s.contains("024!") && s.contains("Press a key")), "{}", e.shots[e.shots.len() - 2]);
    e.shows("a ended with 7");
    e.shows("■    return r");
    // The line moves with the text: a new one above it, and that one goes again.
    let e = play_all(&[("a.ku", STEPS)], &["a.ku"], &[&down(3), "\x0bp", "\x1b[A\x1b[A\r", F4]);
    assert_eq!(stops(&e), [5], "{}", e.last());
    let e = play_all(&[("a.ku", STEPS)], &["a.ku"], &[&down(3), "\x0bp", "\x1b[A\x1b[A\r\x1b[A\x19", F4]);
    assert_eq!(stops(&e), [4], "{}", e.last());
    // Set and taken away while it waits.
    let e = play_all(&[("a.ku", STEPS)], &["a.ku"], &[F8, &down(5), "\x0bp", F4, "\x0bp", &down(1), F4, " "]);
    assert_eq!(e.shots.iter().filter(|s| s.contains("Stopped at a.ku, line 12")).count(), 3, "{}", e.last());
    e.shows("a ended with 7");
    // It ends when it has to, and then all is as before.
    let e = play_all(&[("a.ku", STEPS)], &["a.ku"], &[F8, F8, "\x0be", F8]);
    assert!(e.shots[e.shots.len() - 2].contains("a was stopped"), "{}", e.shots[e.shots.len() - 2]);
    assert_eq!(stops(&e), [7, 8, 7]);
    // Compiled anew in the middle: the old one ends first.
    let e = play_all(&[("a.ku", STEPS)], &["a.ku"], &[F8, "x", F9]);
    e.shows("a.ku:7:");
    // Out of tku while a program waits.
    assert_eq!(play_all(&[("a.ku", STEPS)], &["a.ku"], &[F8, F8, EXIT]).code, Some(0));
}
#[test]
fn stops_beside_the_instructions() {
    // The window at the right goes along.
    let e = play_all(&[("a.ku", STEPS)], &["a.ku"], &[F11, F7, F7, F7, F7]);
    e.shows("Stopped at a.ku, line 3");
    e.shows("«; a.ku:3 ");
    // Control-C ends a program that goes on for ever, also behind a stop.
    let text = "use con\nfn main() {\n    con.getc()\n    loop { con.getc() }\n}\n";
    let e = play_all(&[("a.ku", text)], &["a.ku"], &[&DOWN.repeat(2), "\x0bp", F4, F4, "\x03", " "]);
    assert_eq!(stops(&e), [3]);
    e.shows("a was stopped");
}
#[test]
fn stops_in_another_file() {
    let main = "use con\nuse more\nfn main() {\n    con.putn(more.twice(4))\n    con.write(\"\\n\")\n}\n";
    let more = "// one\n// two\npub fn twice(n: u16) -> u16 {\n    return n + n\n}\n";
    let e = play_all(&[("a.ku", main), ("more.ku", more)], &["a.ku"], &[F7, F7, F7]);
    let n = e.shots.len();
    assert!(e.shots[n - 2].contains("─ more.ku ─") && e.shots[n - 2].contains("Stopped at more.ku, line 4"), "{}", e.shots[n - 2]);
    e.shows("─ a.ku ─");
    e.shows("Stopped at a.ku, line 5");
}
/// The program reads keys as it always does, and one with a debugger runs by itself too.
#[test]
fn a_program_that_stops_reads_keys() {
    let text = "use con\nfn main() {\n    var c: u8 = 0\n    if let Some(k) = con.getc() { c = k }\n    con.putc(c)\n    con.putc(c + 1)\n}\n";
    let down = |n: usize| DOWN.repeat(n);
    let e = play_all(&[("a.ku", text)], &["a.ku"], &[&down(5), "\x0bp", F4, "k\r", F12, " ", F4, " "]);
    assert!(e.shots.iter().any(|s| s.contains("Stopped at a.ku, line 6")), "{}", e.last());
    assert!(e.shots.iter().any(|s| s.contains("kl") && s.contains("Press a key")), "{}", e.last());
}
/// The instructions beside the text go where the cursor goes, and stay right after a change.
#[test]
fn the_instructions_beside_the_text() {
    let text = "use con\n\nfn twice(n: u16) -> u16 {\n    return n + n\n}\nfn main() {\n    con.putn(twice(21))\n    con.write(\"!\\n\")\n}\n";
    let e = play_all(&[("a.ku", text)], &["a.ku"], &[F11, DOWN, DOWN, DOWN, DOWN, DOWN, DOWN, DOWN, F5, F5, F10, ESC, F11]);
    // Above the first function there is nothing to show.
    assert!(e.shots[2].contains("Instructions ─") && !e.shots[2].contains("; a.ku"), "{}", e.shots[2]);
    let row = |s: &str, r: usize| s.lines().nth(r).unwrap().to_string();
    let right = |s: &str| row(s, 2).chars().skip(40).filter(|c| !"│«»".contains(*c)).collect::<String>().trim_end().to_string();
    let at: Vec<String> = e.shots.iter().map(|s| right(s)).collect();
    let here = e.shots.iter().position(|s| s.contains("─ 4:1 ─")).unwrap();
    assert_eq!(at[here], "; a.ku:4", "{}", e.shots[here]);
    assert!(e.shots[here].contains("addd"), "{}", e.shots[here]);
    let here = e.shots.iter().position(|s| s.contains("─ 7:1 ─")).unwrap();
    assert_eq!(at[here], "; a.ku:7");
    assert!(e.shots[here].contains("jsr   twice") && e.shots[here].contains("    con.putn(twice(21))"), "{}", e.shots[here]);
    // After the zoom and a menu it is there again, and without it the text has the whole width.
    let n = e.shots.len();
    assert!(e.shots[n - 2].contains("; a.ku:8"), "{}", e.shots[n - 2]);
    assert!(!e.last().contains("Instructions ─") && row(e.last(), 1).ends_with("──┐"), "{}", e.last());
    assert!(e.files.contains_key("a.lst"));
    // With a mistake there are none, and the message is there.
    let e = play_all(&[("b.ku", "fn main() {\n    let a: u8 = true\n}\n")], &["b.ku"], &[F11]);
    e.shows("b.ku:2:");
    assert!(!e.last().contains("Instructions ─"), "{}", e.last());
    // A change, and F9: the lines are those of the new text.
    let e = play_all(&[("a.ku", text)], &["a.ku"], &[F11, DOWN, DOWN, "\r", DOWN, F9]);
    assert_eq!(right(e.last()), "; a.ku:5", "{}", e.last());
}
#[test]
fn one_file_with_kur() {
    let kur = String::from("\0");
    let files = [("a.ku", HELLO), ("L/kur", &kur)];
    play_all(&files, &["a.ku"], &["\x1bo"]).shows("*One file with kur");
    assert!(!play_all(&files[..1], &["a.ku"], &["\x1bo"]).last().contains("kur"));
    let e = play_all(&files, &["a.ku"], &["\x1boo", "\x1bos", " ", F9, "\x1bo"]);
    e.shows(" One file with kur");
    assert_eq!(e.file("tku.cfg"), "-O0\n-k\nprimary \narguments \n");
    assert_eq!(e.files["a"][..2], [0x80, 0xa8]);
    let again = [files[0], files[1], ("tku.cfg", "-O0\n-k\nprimary \narguments \n")];
    play_all(&again, &["a.ku"], &["\x1bo"]).shows(" One file with kur");
}
#[test]
fn goes_through_folders() {
    // It starts where the sources of a project are, or where the file in the window is.
    let e = play(&PROJECT, &[], &[F3]);
    e.shows("│ src/ ");
    for n in ["../", "old/", "main.ku", "part.ku"] {
        e.shows(&format!("│ {n:<32}"));
    }
    let l = e.last();
    assert!(l.find(" ../ ") < l.find(" old/ ") && l.find(" old/ ") < l.find(" main.ku ") && l.find(" main.ku ") < l.find(" part.ku "), "{l}");
    // Up, and into another one.
    let e = play(&PROJECT, &[], &[F3, "\x7f\x7f\x7f\x7flibs/ring/\r"]);
    e.shows("│ src/ ");
    e.shows("│ ku.toml ");
    let e = play(&PROJECT, &["src/old/part.ku"], &[F3, DOWN, "\r"]);
    e.shows("│ src/ ");
    let e = play(&PROJECT, &["src/old/part.ku"], &[F3, DOWN, "\r", DOWN, "\r"]);
    e.shows("│ ku.toml ");
    e.shows("│ libs/ ");
    let e = play(&PROJECT, &["src/old/part.ku"], &[F3, DOWN, "\r", "main.ku\r"]);
    e.shows("┌─ src/main.ku ─");
    e.shows("│use con ");
}
#[test]
fn opens_and_makes_files() {
    let two = [("one.ku", "first\n"), ("two.ku", "second\n"), ("three.txt", "third\n")];
    let e = play(&two, &[], &[F3]);
    e.shows("one.ku");
    e.shows("two.ku");
    assert!(!e.last().contains("three"));
    let e = play(&two, &[], &[F3, DOWN, DOWN, DOWN, "\r"]);
    e.shows("┌─ two.ku ─");
    e.shows("│second ");
    let e = play(&two, &["one.ku"], &[F3, "three.txt\r"]);
    e.shows("│third ");
    let e = play(&two, &["one.ku"], &[F3, "three.txt\r", F6]);
    e.shows("│first ");
    play(&two, &["one.ku"], &[F3, ESC]).shows("│first ");
    // New, and saved under a name.
    let e = play(&two, &["one.ku"], &["\x1bf", "\r", "new text", F2, "new.ku\r"]);
    assert_eq!(e.file("new.ku"), "new text");
    e.shows("┌─ new.ku ─");
    // Save as
    let e = play(&two, &["one.ku"], &[F10, DOWN, DOWN, DOWN, "\r", "four.ku\r"]);
    assert_eq!((e.file("four.ku"), e.file("one.ku")), ("first\n", "first\n"));
}
#[test]
fn types_and_indents() {
    let t = |keys: &str| {
        let e = play(&[("a.ku", "")], &["a.ku"], &[keys, F2]);
        e.file("a.ku").to_string()
    };
    assert_eq!(t("fn f() {\rif a {\rb()\r}\r}\r"), "fn f() {\n    if a {\n        b()\n    }\n}\n");
    assert_eq!(t("a\tb\t\tc"), "a   b       c");
    assert_eq!(t("\t\tab\x1b[D\x1b[D\x7f\x7f"), "ab");
    assert_eq!(t("abc\x1b[D\x1b[D\x7fx\x1b[3~"), "xc");
    // Writing over, and characters above 127 stay as they are.
    assert_eq!(t("abc\x1b[H\x1b[2~xy"), "xyc");
    let e = play(&[("a.ku", "\u{e9}t\u{e9}\tx")], &["a.ku"], &["b", F2]);
    assert_eq!(e.file("a.ku"), "b\u{e9}t\u{e9}\tx");
}
/// The sources of the IDE and of the compiler are as the IDE would have them. Not those of which it holds only a part at a time.
#[test]
fn indents_like_the_sources() {
    for d in ["tku/src", "self/common/src", "self/ku/src", "self/link/src", "lib", "targets/fuzix"] {
        for f in std::fs::read_dir(home().join(d)).unwrap() {
            let f = f.unwrap().path();
            let t = std::fs::read_to_string(&f).unwrap();
            if f.extension().unwrap() != "ku" || t.len() > 9_400 {
                continue;
            }
            let flat: String = t.lines().map(|l| format!("{}\n", l.trim_start())).collect();
            for from in [&t, &flat] {
                let e = play(&[("a.ku", from)], &["a.ku"], &["\x0bB\x11C\x0bK", "\x02", F2]);
                for (i, (a, b)) in t.lines().zip(e.file("a.ku").lines()).enumerate() {
                    assert_eq!(b, a, "{}:{}", f.display(), i + 1)
                }
                assert_eq!(e.file("a.ku").len(), t.len());
            }
        }
    }
}
#[test]
fn indents() {
    let t = |keys: &str| play(&[("a.ku", "")], &["a.ku"], &[keys, F2]).file("a.ku").to_string();
    assert_eq!(t("a = [\r1,\r2\r]\rb"), "a = [\n    1,\n    2\n]\nb");
    assert_eq!(t("f(a, {\rb\r})\rc"), "f(a, {\n    b\n})\nc");
    assert_eq!(t("if a {\rf(b,\rc)\rd"), "if a {\n    f(b,\n        c)\n    d");
    assert_eq!(t("p(\"{\")\rc = '{'\r// {\rd"), "p(\"{\")\nc = '{'\n// {\nd");
    assert_eq!(t("a {b}\x1b[D\r"), "a {b\n}");
    assert_eq!(t("a  b\x1b[D\x1b[D\x1b[D\r"), "a\nb");
    let e = play(&[("a.ku", "fn f() {\nif a {\nb()\n} else {\n      c()\n}\n  \n\td()\n}\n")], &["a.ku"], &["\x02\x02\x02\x02\x02\x02\x02\x02\x02", F2, "\x15\x15\x15\x15\x15\x15\x15\x15\x15", F2]);
    assert_eq!(e.file("a.ku"), "fn f() {\nif a {\nb()\n} else {\n      c()\n}\n  \n\td()\n}\n");
    let e = play(&[("a.ku", "fn f() {\nif a {\nb()\n} else {\n      c()\n}\n  \n\td()\n}\n")], &["a.ku"], &["\x02\x02\x02\x02\x02\x02\x02\x02\x02", F2]);
    assert_eq!(e.file("a.ku"), "fn f() {\n    if a {\n        b()\n    } else {\n        c()\n    }\n\n    d()\n}\n");
}
/// The keys as nano6809 sends them: 8 for Backspace, 127 for Del, and no Ctrl or Alt with
/// function keys.
#[test]
fn keys_of_the_board() {
    let e = play_all(&[("hello.ku", HELLO)], &["hello.ku"], &["\x1bOS"]);
    assert!(e.last().starts_with("Hello\n\nPress"), "{}", e.last());
    let e = play_all(&[("hello.ku", HELLO)], &["hello.ku"], &["\x1bOS", " ", "\x1b[24~"]);
    assert!(e.last().starts_with("Hello\n"), "{}", e.last());
    ERASE.set(8);
    let e = play(&[("a.ku", "abcd")], &["a.ku"], &["\x1b[C\x1b[C\x7f\x08", F2]);
    ERASE.set(0x7f);
    assert_eq!(e.file("a.ku"), "ad");
    let e = play(&[("a.ku", "abcd")], &["a.ku"], &["\x1b[C\x1b[C\x7f\x08", F2]);
    assert_eq!(e.file("a.ku"), "cd");
}
#[test]
fn moves_and_deletes() {
    let text = "one two three\nfour five\n    six\nseven";
    let t = |keys: &str| {
        let e = play(&[("a.ku", text)], &["a.ku"], &[keys, "@", F2]);
        e.file("a.ku").to_string()
    };
    for (keys, want) in [
        ("\x06", "one @two three\nfour five\n    six\nseven"),
        ("\x1b[1;5C\x1b[1;5C\x1b[1;5D", "one @two three\nfour five\n    six\nseven"),
        ("\x11D\x18", "one two three\nfour five@\n    six\nseven"),
        ("\x18\x18\x11S", "one two three\nfour five\n@    six\nseven"),
        ("\x18\x18\x1b[H", "one two three\nfour five\n    @six\nseven"),
        ("\x18\x18\x18\x18\x1b[F", "one two three\nfour five\n    six\nseven@"),
        ("\x11C\x11R", "@one two three\nfour five\n    six\nseven"),
        ("\x1b[6~\x1b[5~", "@one two three\nfour five\n    six\nseven"),
        ("\x14", "@two three\nfour five\n    six\nseven"),
        ("\x19\x19", "@    six\nseven"),
        ("\x18\x06\x11Y", "one two three\nfour @\n    six\nseven"),
        ("\x11D\x07", "one two three@four five\n    six\nseven"),
        ("\x11G3\r", "one two three\nfour five\n@    six\nseven"),
        ("\x11Fsix\r", "one two three\nfour five\n    @six\nseven"),
        ("\x11Fe\r\x0c\x0c", "one two thre@e\nfour five\n    six\nseven"),
    ] {
        assert_eq!(t(keys), want, "{keys:?}");
    }
}
#[test]
fn blocks() {
    let text = "a\nb\nc\nd\n";
    let t = |keys: &str| {
        let e = play(&[("a.ku", text), ("in.txt", "IN\n")], &["a.ku"], &[keys, F2]);
        e.file("a.ku").to_string()
    };
    // From b to c, that is lines 2 and 3.
    let two = "\x18\x0bB\x18\x18\x0bK";
    assert_eq!(t(&format!("{two}\x0bC")), "a\nb\nc\nb\nc\nd\n");
    assert_eq!(t(&format!("{two}\x18\x0bV")), "a\nd\nb\nc\n");
    assert_eq!(t(&format!("{two}\x11R\x0bV")), "b\nc\na\nd\n");
    assert_eq!(t(&format!("{two}\x11R\x0bC")), "b\nc\na\nb\nc\nd\n");
    assert_eq!(t(&format!("{two}\x0bY")), "a\nd\n");
    assert_eq!(t(&format!("{two}\x0bH\x0bY")), text);
    assert_eq!(t("\x18\x0bRin.txt\r"), "a\nIN\nb\nc\nd\n");
    let e = play(&[("a.ku", text)], &["a.ku"], &[&format!("{two}\x0bWout\r")]);
    assert_eq!(e.file("out"), "b\nc\n");
    e.shows("│«b»  ");
}
#[test]
fn replaces() {
    let t = |keys: &[&str]| {
        let mut k = vec!["\x11A", "a\r", "bb\r"];
        k.extend(keys);
        k.push(F2);
        let e = play(&[("a.ku", "a a\na a\n")], &["a.ku"], &k);
        e.file("a.ku").to_string()
    };
    assert_eq!(t(&["a"]), "bb bb\nbb bb\n");
    assert_eq!(t(&["y", "n", "y", ESC]), "bb a\nbb a\n");
    assert_eq!(t(&["a", "\x15"]), "a a\na a\n");
}
#[test]
fn zooms_and_helps() {
    let long: String = (1..=100).map(|i| format!("line {i}\n")).collect();
    let e = play(&[("a.ku", &long)], &["a.ku"], &[F5]);
    e.shows("│line 20 ");
    assert!(!e.last().contains("Messages"));
    let e = play(&[("a.ku", &long)], &["a.ku"], &[F5, F5]);
    assert!(e.last().contains("Messages") && !e.last().contains("line 16"));
    play(&[("a.ku", &long)], &["a.ku"], &["\x1bOP"]).shows("F9 compile");
    play(&[("a.ku", &long)], &["a.ku"], &["\x1bOP", " "]).shows("│line 15 ");
}
#[test]
fn stops_a_program() {
    // Control-C ends the program, and not the IDE.
    let e = play_all(&[("wait.ku", "use con\nfn main() { con.getc() }\n")], &["wait.ku"], &[RUN, "\x03", " "]);
    e.shows("wait was stopped");
    e.shows("┌─ wait.ku ─");
}
/// What a key costs in a long text, and in one that is longer than the memory.
#[test]
fn a_long_file() {
    let line = "    let x = some(value, 12)      // a line of forty-nine\n";
    let text = |bytes: usize| line.repeat(bytes / line.len());
    let cost = |text: &str, keys: &[&str]| {
        let run = |k: &[&str]| {
            let mut k = k.to_vec();
            k.extend(["\x1bx", "n"]);
            play(&[("a.ku", text)], &["a.ku"], &k)
        };
        let (a, b) = (run(&keys[..keys.len() - 1]), run(keys));
        (b.cycles - a.cycles, b.bytes - a.bytes)
    };
    let (long, longer) = (text(20_000), text(100_000));
    let source: String = std::fs::read_to_string(home().join("tku/src/main.ku")).unwrap().lines().take_while(|l| *l != "// ---- keys ----").map(|l| format!("{}\n", l.trim_start())).collect();
    for (what, t, keys) in [
        ("a letter", &long, vec!["\x11C", "x", "y", "z"]),
        ("the first letter at the start", &long, vec!["x\x11C ", "\x11R", "x"]),
        ("Enter", &long, vec!["\x18\x18", "\r", "\r"]),
        ("a line down", &long, vec!["x", DOWN]),
        ("a page down", &long, vec!["x", "\x03", "\x03"]),
        ("to the end", &long, vec!["x", "\x11C"]),
        ("^Y", &long, vec!["\x18", "\x19", "\x19"]),
        ("a source of 15 KB: ^B for all of it", &source, vec!["\x0bB\x11C\x0bK", "\x02"]),
        ("100 KB: a letter", &longer, vec!["\x11C", "x", "y", "z"]),
        ("100 KB: to the end", &longer, vec!["x", "\x11C"]),
    ] {
        let (c, b) = cost(t, &keys);
        println!("{what}: {c} cycles, {b} bytes to the screen");
        assert!(c < 20_000_000, "{what}")
    }
}
/// Mistakes in the parts of a file that are not in memory.
#[test]
fn mistakes_in_a_big_file() {
    let many = |a: u32, b: u32| (a..b).map(|i| format!("// line {i} says nothing at all, but it is there\n")).collect::<String>();
    let text = format!("use con\nfn one() -> u8 {{ return true }}\n{}fn two() {{ con.putn(true) }}\n{}fn main() {{\n    one()\n    two()\n}}\n", many(3, 1500), many(1501, 2000));
    let e = play_all(&[("a.ku", &text)], &["a.ku"], &[F9]);
    e.shows("a.ku:2: expected u8, found bool");
    e.shows("─ 2:1 ─");
    let e = play_all(&[("a.ku", &text)], &["a.ku"], &[F9, F8]);
    e.shows("─ 1500:1 ─");
    e.shows("│fn two() ");
    let e = play_all(&[("a.ku", &text)], &["a.ku"], &["\x11C", F9, F8]);
    e.shows("│fn two() ");
    let e = play_all(&[("a.ku", &text)], &["a.ku"], &["\x11C", F9, F8, F7]);
    e.shows("─ 2:1 ─");
    e.shows("│fn one() ");
}
/// The disk is full: nothing is lost, and what can still be done is done.
#[test]
fn a_full_disk() {
    let text: String = (1..2001).map(|i| format!("line {i} of a text that is longer than the memory\n")).collect();
    let play = |room: usize, keys: &[&str]| {
        let d: Files = [("a.ku".to_string(), text.clone().into_bytes()), ("tku".into(), tku().code.clone())].into();
        let room = room + text.len() + tku().code.len();
        play_on(d, &["a.ku"], keys, Some(room))
    };
    // No way to the end.
    let e = play(20_000, &["\x11C"]);
    e.shows("The disk is full");
    let e = play(20_000, &["\x11C", " ", "\x11R", "\x1bx", "n"]);
    assert_eq!((e.code, e.file("a.ku"), e.files.len()), (Some(0), &text[..], 2));
    // No room for a second copy.
    let e = play(120_000, &["x\x11Cy", "\x0bS"]);
    e.shows("The disk is full");
    assert_eq!(e.file("a.ku"), text);
    let e = play(250_000, &["x\x11Cy", "\x0bS", "\x1bx"]);
    assert_eq!((e.code, e.file("a.ku"), e.files.len()), (Some(0), &format!("x{text}y")[..], 2));
}
/// The text as the editor should have it.
struct Model {
    t: Vec<u8>,
    at: usize,
    want: usize,
    /// Bytes that undo needs, at most.
    log: usize,
}
impl Model {
    fn begin(&self, p: usize) -> usize {
        self.t[..p].iter().rposition(|c| *c == b'\n').map_or(0, |i| i + 1)
    }
    fn end(&self, p: usize) -> usize {
        self.t[p..].iter().position(|c| *c == b'\n').map_or(self.t.len(), |i| p + i)
    }
    fn blank(&self) -> bool {
        let b = self.begin(self.at);
        b != self.at && self.t[b..self.at].iter().all(|c| *c == b' ')
    }
    /// How deep the lines are that opened what is open at p.
    fn open(&self, p: usize) -> Vec<usize> {
        let mut v = vec![];
        let mut from = 0;
        for l in self.t[..p].split(|c| *c == b'\n') {
            let deep = self.deep(from);
            let mut i = 0;
            while i < l.len() {
                match l[i] {
                    b'{' | b'(' | b'[' => v.push(deep),
                    b'}' | b')' | b']' => drop(v.pop()),
                    b'/' if l.get(i + 1) == Some(&b'/') => break,
                    q @ (b'"' | b'\'') => {
                        i += 1;
                        while i < l.len() && l[i] != q {
                            i += if l[i] == b'\\' { 2 } else { 1 }
                        }
                    }
                    _ => {}
                }
                i += 1
            }
            from += l.len() + 1
        }
        v
    }
    fn deep(&self, p: usize) -> usize {
        self.t[p..].iter().take_while(|c| **c == b' ').count()
    }
    /// The line that starts at b gets as many blanks as it should have.
    fn indent(&mut self, b: usize) {
        let d = self.deep(b);
        let e = self.end(b);
        let mut v = self.open(b);
        let first = self.t[b + d..e].iter().take_while(|c| b"})]".contains(c)).count();
        let want = if b + d == e { 0 } else if first == 0 { v.last().map_or(0, |n| n + 4) } else {
            v.reverse();
            v.get(first - 1).copied().unwrap_or(0)
        };
        self.t.splice(b..b + d, vec![b' '; want]);
    }
    fn put(&mut self, s: &[u8]) {
        self.t.splice(self.at..self.at, s.iter().copied());
        self.at += s.len();
    }
    fn key(&mut self, k: &str) {
        let col = self.at - self.begin(self.at);
        let (b, e) = (self.begin(self.at), self.end(self.at));
        let mut keeps = k == "\x7f" && self.at == 0 || k == "\x07" && self.at == self.t.len();
        self.log += 12;
        if k == "\x19" {
            self.log += e - b
        }
        match k {
            "\r" => {
                let mut n = self.t[b..self.at].iter().take_while(|c| **c == b' ').count();
                if b + n < self.at {
                    let k = self.deep(self.at);
                    self.t.drain(self.at..self.at + k);
                    // Of this line: what it leaves open, and what it closes beyond its start.
                    let (was, now) = (self.open(b), self.open(self.at));
                    let kept = (b..=self.at).map(|p| self.open(p).len()).min().unwrap();
                    let first = self.t[b + n..self.at].iter().take_while(|c| b"})]".contains(c)).count();
                    let short = (b..self.at).any(|p| b"})]".contains(&self.t[p]) && self.open(p).is_empty() && self.open(p + 1).is_empty());
                    let closes = self.t.get(self.at).is_some_and(|c| b"})]".contains(c));
                    n = if closes {
                        now.last().copied().unwrap_or(n)
                    } else if now.len() > kept {
                        n + 4
                    } else if short || was.len() - kept == first {
                        n
                    } else {
                        was[kept]
                    };
                }
                self.put(b"\n");
                self.put(&vec![b' '; n]);
            }
            "\t" => self.put(&vec![b' '; 4 - col % 4]),
            "\x7f" if self.at > 0 => {
                let n = if self.blank() { (col - 1) % 4 + 1 } else { 1 };
                self.t.drain(self.at - n..self.at);
                self.at -= n;
            }
            "\x07" if self.at < self.t.len() => drop(self.t.remove(self.at)),
            "\x19" => {
                self.t.drain(b..(e + 1).min(self.t.len()));
                self.at = b;
            }
            "\x1b[C" => self.at = (self.at + 1).min(self.t.len()),
            "\x1b[D" => self.at = self.at.saturating_sub(1),
            "\x11C" => self.at = self.t.len(),
            "\x11R" => self.at = 0,
            "\x0bS" => {}
            _ if k.starts_with("\x11G") => {
                let n: usize = k[2..].trim_end().parse().unwrap();
                self.at = 0;
                for _ in 1..n {
                    let e = self.end(self.at);
                    if e == self.t.len() {
                        break;
                    }
                    self.at = e + 1;
                }
            }
            _ if k.starts_with("\x11F") => {
                let w = k[2..].split('\r').next().unwrap().as_bytes();
                self.at += self.t[self.at..].windows(w.len()).position(|x| x == w).unwrap();
            }
            "\x11D" => self.at = e,
            "\x11S" => self.at = b,
            "\x1b[A" | "\x1b[B" | "\x1b[5~" | "\x1b[6~" => {
                keeps = true;
                let n = if k.ends_with('~') { 14 } else { 1 };
                for _ in 0..n {
                    let (b, e) = (self.begin(self.at), self.end(self.at));
                    let to = if matches!(k, "\x1b[A" | "\x1b[5~") {
                        if b == 0 {
                            break;
                        }
                        self.begin(b - 1)
                    } else {
                        if e == self.t.len() {
                            break;
                        }
                        e + 1
                    };
                    self.at = to;
                }
                let b = self.begin(self.at);
                self.at = (b + self.want).min(self.end(b));
            }
            "}" | ")" => {
                if let Some(n) = self.open(b).last().copied()
                    && (col == 0 || self.blank())
                {
                    self.t.splice(b..self.at, vec![b' '; n]);
                    self.at = b + n;
                }
                self.put(k.as_bytes());
            }
            "\x02" => {
                self.indent(b);
                let e = self.end(b);
                self.at = if e == self.t.len() { b } else { e + 1 };
                self.log += 80;
            }
            _ if k.len() == 1 && (b' '..127).contains(&k.as_bytes()[0]) => self.put(k.as_bytes()),
            _ => {}
        }
        if !keeps {
            self.want = self.at - self.begin(self.at)
        }
    }
}
/// Random keys: the text, the cursor and each line of the window are as they should be.
/// The big ones are longer than the memory.
fn random(seed: u64, single: bool, big: bool) {
    let mut r = seed.wrapping_mul(0x9e3779b97f4a7c15) | 1;
    let mut next = |n: usize| {
        r ^= r << 13;
        r ^= r >> 7;
        r ^= r << 17;
        (r >> 20) as usize % n
    };
    let mut text = String::new();
    for i in 0..if big { 900 + next(1500) } else { next(60) } {
        let n = next(8) * next(14);
        text += &" ".repeat(next(4) * 4);
        text += &format!("{i}").repeat(n);
        text += "\n"
    }
    let mut kinds = vec!["a", "b", " ", "{", "}", "(", ")", "\"", "\x02", "\r", "\r", "\t", "\x7f", "\x7f", "\x07", "\x19", "\x1b[C", "\x1b[D", "\x1b[A", "\x1b[B", "\x1b[A", "\x1b[B", "\x1b[5~", "\x1b[6~", "\x11D", "\x11S"];
    let mut m = Model { t: text.clone().into_bytes(), at: 0, want: 0, log: 0 };
    let mut keys = vec![];
    if big {
        // The brackets that belong together must be in memory both.
        kinds.retain(|k| !["}", ")", "\x02"].contains(k));
        kinds.extend(["\x11C", "\x11R", "\x0bS", "\x1b[5~", "\x1b[6~", "\x1b[6~", "find", "line", "find", "line"]);
    }
    let mut before = vec![m.t.clone()];
    for _ in 0..if single { 30 } else { 25 } {
        let k = kinds[next(kinds.len())];
        let n = if next(3) == 0 { 1 + next(20) } else { 1 };
        if k == "find" || k == "line" {
            // A word that comes later, and its block does not show.
            let p = m.at + next(m.t.len() - m.at + 1);
            let w: String = m.t[p..].iter().take(9).take_while(|c| c.is_ascii_alphanumeric()).map(|c| *c as char).collect();
            let k = if k == "line" { format!("\x11G{}\r", 1 + next(3000)) } else if w.is_empty() { continue } else { format!("\x11F{w}\r\x0bH") };
            m.key(&k);
            keys.push(k);
            continue;
        }
        if single {
            for _ in 0..n.min(4) {
                m.key(k);
                keys.push(k.to_string());
                before.push(m.t.clone());
            }
        } else {
            let mut s = String::new();
            for _ in 0..n {
                m.key(k);
                before.push(m.t.clone());
                s += k
            }
            keys.push(s);
        }
    }
    keys.push("\x0bS".into());
    let k: Vec<&str> = keys.iter().map(|s| &s[..]).collect();
    let e = play(&[("a.ku", &text)], &["a.ku"], &k);
    let got = &e.files["a.ku"];
    assert!(*got == m.t, "seed {seed}: {}\nthe text\n{}\n---- should be\n{}\n{keys:?}", e.last(), String::from_utf8_lossy(got).replace("\n", "$\n"), String::from_utf8_lossy(&m.t).replace("\n", "$\n"));
    let begin = m.begin(m.at);
    let line = m.t[..m.at].iter().filter(|c| **c == b'\n').count();
    let place = format!(" {}:{} ", line + 1, m.at - begin + 1);
    assert!(e.last().contains(&place), "seed {seed}: {place}\n{}\n{keys:?}", e.last());
    let lines: Vec<&str> = std::str::from_utf8(&m.t).unwrap().split('\n').collect();
    let rows: Vec<&str> = e.last().lines().skip(2).take(15).collect();
    let fits = |top: usize, left: usize| {
        line >= top && line < top + 15 && rows.iter().enumerate().all(|(i, r)| {
            let l = lines.get(top + i).copied().unwrap_or("").get(left..).unwrap_or("");
            *r == format!("│{:<78}│", &l[..l.len().min(78)])
        })
    };
    assert!((0..=line).any(|t| (0..200).any(|l| fits(t, l * 16))), "seed {seed}: the window\n{}", e.last());
    if big {
        // As far as that is possible, and no temporary file stays.
        keys.push("\x15".repeat(200));
        keys.push("\x0bS".into());
        keys.push("\x1bx".into());
        let k: Vec<&str> = keys.iter().map(|s| &s[..]).collect();
        let e = play(&[("a.ku", &text)], &["a.ku"], &k);
        assert_eq!(e.code, Some(0));
        assert!(before.contains(&e.files["a.ku"]), "seed {seed}: undo");
        assert_eq!(e.files.keys().collect::<Vec<_>>(), ["a.ku", "tku"]);
        return;
    }
    // Everything is taken back, if there is not too much.
    if m.log > 1000 {
        return;
    }
    keys.push("\x15".repeat(200));
    keys.push("\x0bS".into());
    let k: Vec<&str> = keys.iter().map(|s| &s[..]).collect();
    let e = play(&[("a.ku", &text)], &["a.ku"], &k);
    assert_eq!(e.file("a.ku"), text, "seed {seed}: undo");
}
/// KU_SEED starts them elsewhere.
fn from() -> u64 {
    std::env::var("KU_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1)
}
#[test]
fn random_keys() {
    (from()..from() + 400).for_each(|s| random(s, false, false))
}
#[test]
fn random_keys_one_by_one() {
    (from() + 1000..from() + 1200).for_each(|s| random(s, true, false))
}
#[test]
fn random_keys_in_a_big_file() {
    (from() + 2000..from() + 2020).for_each(|s| random(s, false, true))
}
#[test]
fn keys_by_hand() {
    // KU_KEYS: parts separated by |, with ^[ for escape and ^A for control-A.
    let Ok(k) = std::env::var("KU_KEYS") else { return };
    let file = std::env::var("KU_FILE").map(|f| std::fs::read_to_string(f).unwrap()).unwrap_or(HELLO.into());
    let mut parts = vec![String::new()];
    let mut c = k.chars();
    while let Some(x) = c.next() {
        match x {
            '|' => parts.push(String::new()),
            '^' => {
                let n = c.next().unwrap() as u8;
                parts.last_mut().unwrap().push((n & 31) as char)
            }
            x => parts.last_mut().unwrap().push(x),
        }
    }
    let e = play_all(&[("hello.ku", &file)], &["hello.ku"], &parts.iter().map(|s| &s[..]).collect::<Vec<_>>());
    let all = std::env::var("KU_ALL").is_ok();
    for s in e.shots.iter().skip(if all { 0 } else { e.shots.len() - 1 }) {
        println!("{s}")
    }
    println!("code {:?}, {} bytes to the screen\n{}", e.code, e.bytes, e.files.iter().filter(|f| f.0.ends_with(".ku") && !f.0.starts_with("L/")).map(|f| format!("== {}\n{}", f.0, String::from_utf8_lossy(f.1))).collect::<String>())
}
