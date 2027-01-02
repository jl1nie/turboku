//! The runner: what ends a program, what it refuses, and sh, cat, ls and awk of NetBSD
//! 1.6.2 running tests/m68k_board/script.sh, the script that is also run on the board.
use ku::m68k::run::{self, Disk, End, World};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

const TEXT: u32 = 0x2000;

/// Where the code of `program` starts: behind the headers and the note.
const START: u32 = TEXT + 140;
/// A static executable of one segment, not writable, with the note of NetBSD.
fn program(code: &[u16]) -> Vec<u8> {
    let mut f = b"\x7fELF\x01\x02\x01\0\0\0\0\0\0\0\0\0".to_vec();
    let size = 2 * code.len() as u32;
    for v in [2u16, 4] {
        f.extend(v.to_be_bytes());
    }
    for v in [1, START, 52, 0, 0] {
        f.extend(u32::to_be_bytes(v));
    }
    for v in [52u16, 32, 2, 0, 0, 0] {
        f.extend(v.to_be_bytes());
    }
    for v in [1, 0, TEXT, TEXT, 140 + size, 140 + size, 5, 0x2000, 4, 116, TEXT + 116, TEXT + 116, 24, 24, 4, 4, 7, 4, 1] {
        f.extend(u32::to_be_bytes(v));
    }
    f.extend(b"NetBSD\0\0\0\x03\x0c\xe1");
    assert_eq!(f.len(), 140);
    f.extend(code.iter().flat_map(|w| w.to_be_bytes()));
    f
}
/// `clr.l -(sp)` or `move.l d2,-(sp)`, the slot of the return address, and exit.
const EXIT_D2: [u16; 4] = [0x2f02, 0x42a7, 0x7001, 0x4e40];

fn have_qemu() -> bool {
    let have = run::available();
    if !have {
        eprintln!("skipped: no {}", run::qemu());
    }
    have
}
fn memory() -> World {
    World::new(Disk::Memory(Default::default()), b"")
}
fn end(code: &[u16]) -> Result<End, String> {
    memory().run(&program(code), &["t"], &[])
}

/// The kernel of 1.6.2 refuses a program without its note (seen on the board), so must we.
#[test]
fn a_program_without_the_note_is_refused() {
    let code = [&[0x7407][..], &EXIT_D2].concat();
    for (at, byte) in [(128, b'n'), (127, 2), (52 + 32 + 3, 5)] {
        let mut f = program(&code);
        assert_ne!(f[at], byte);
        f[at] = byte;
        let e = memory().run(&f, &["t"], &[]).unwrap_err();
        assert!(e.contains("errno 8"), "{e}");
    }
}
#[test]
fn exit_status_by_patched_and_by_breakpoint() {
    if !have_qemu() {
        return;
    }
    // moveq #7,d2; exit(d2): `trap #0` after moveq is made into `trap #15`.
    assert_eq!(end(&[&[0x7407][..], &EXIT_D2].concat()), Ok(End::Exit(7)));
    // The number through d1: this `trap #0` has a breakpoint.
    assert_eq!(end(&[0x4878, 9, 0x42a7, 0x7201, 0x2001, 0x4e40]), Ok(End::Exit(9)));
}
#[test]
fn data_that_looks_like_a_call_is_left_alone() {
    if !have_qemu() {
        return;
    }
    // move.w constant(pc),d2; exit(d2), which is its low byte; constant: .word 0x4e40
    let code = [&[0x343a, 0x000a][..], &EXIT_D2, &[0x4e40]].concat();
    assert_eq!(end(&code), Ok(End::Exit(0x40)));
}
#[test]
fn faults_with_their_address() {
    if !have_qemu() {
        return;
    }
    let at = START + 2;
    // nop; clr.l 0: nothing is mapped at 0.
    assert_eq!(end(&[0x4e71, 0x42b9, 0, 0]), Ok(End::Signal { signal: 11, pc: at }));
    // nop; illegal
    assert_eq!(end(&[0x4e71, 0x4afc]), Ok(End::Signal { signal: 4, pc: at }));
    // nop; clr.l 0x2000: the text is not writable.
    assert_eq!(end(&[0x4e71, 0x42b9, 0, 0x2000]), Ok(End::Signal { signal: 11, pc: at }));
    // moveq #0,d0; divu.w d0,d1
    assert!(matches!(end(&[0x7000, 0x82c0]), Ok(End::Signal { signal: 8, .. })));
}
#[test]
fn what_is_not_imitated_stops_it() {
    if !have_qemu() {
        return;
    }
    // move.l #999,d0; trap #0
    let e = end(&[0x203c, 0, 999, 0x4e40]).unwrap_err();
    assert!(e.contains("system call 999 is not imitated"), "{e}");
    let mut w = memory();
    w.timeout = Duration::from_millis(500);
    let e = w.run(&program(&[0x60fe]), &["t"], &[]).unwrap_err();
    assert!(e.contains("out of time"), "{e}");
}
#[test]
fn a_folder_keeps_what_is_outside_it() {
    if !have_qemu() {
        return;
    }
    let top = std::env::temp_dir().join(format!("ku68k-folder-{}", std::process::id()));
    let root = top.join("root");
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(top.join("secret"), "x").unwrap();
    std::fs::write(root.join("here"), "x").unwrap();
    let _ = std::os::unix::fs::symlink(&top, root.join("out"));
    let _ = std::os::unix::fs::symlink(top.join("new"), root.join("nowhere"));
    // open(name, flags) and exit with 0 or the errno.
    let open_as = |name: &str, flags: u16| {
        // pea flags; pea name(pc); clr.l; open; bcs over moveq #0; exit(d0).
        let mut code = vec![0x4878, flags, 0x487a, 0x0016, 0x42a7, 0x7005, 0x4e40, 0x6502, 0x7000, 0x2400];
        code.extend(EXIT_D2);
        let mut bytes = name.as_bytes().to_vec();
        bytes.resize(bytes.len() + 2 - bytes.len() % 2, 0);
        code.extend(bytes.chunks(2).map(|c| u16::from_be_bytes([c[0], c[1]])));
        World::new(Disk::Folder(root.clone()), b"").run(&program(&code), &["t"], &[]).unwrap()
    };
    let open = |name: &str| open_as(name, 0);
    assert_eq!(open("here"), End::Exit(0));
    assert_eq!(open("../secret"), End::Exit(2));
    assert_eq!(open("out/secret"), End::Exit(13));
    // To write, and to make it if it is not there.
    assert_eq!(open_as("made", 0x201), End::Exit(0));
    assert!(root.join("made").exists());
    assert_eq!(open_as("nowhere", 0x201), End::Exit(2));
    assert!(!top.join("new").exists());
    std::fs::remove_dir_all(top).unwrap();
}

/// The base set of 1.6.2, out of a nano68k tree; none of it is in this repository.
fn base() -> Option<PathBuf> {
    let tree = std::env::var("KU_NANO68K").map(PathBuf::from).ok()
        .or_else(|| Some(PathBuf::from(std::env::var_os("HOME")?).join("src/nano68k")))?;
    Some(tree.join("build/netbsd/bin162/base.tgz")).filter(|p| p.exists())
}
fn gather(files: &mut BTreeMap<String, Vec<u8>>, root: &Path, dir: &Path) {
    for e in std::fs::read_dir(dir).unwrap() {
        let p = e.unwrap().path();
        if p.is_dir() {
            gather(files, root, &p);
        } else if let Ok(d) = std::fs::read(&p) {
            files.insert(p.strip_prefix(root).unwrap().to_str().unwrap().into(), d);
        }
    }
}
#[test]
fn sh_cat_ls_awk_of_netbsd() {
    let Some(sets) = base() else { return eprintln!("skipped: no build/netbsd/bin162/base.tgz (KU_NANO68K)") };
    if !have_qemu() {
        return;
    }
    let dir = std::env::temp_dir().join(format!("ku68k-base-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let tar = std::process::Command::new("tar").arg("xzf").arg(sets).arg("-C").arg(&dir)
        .args(["--wildcards", "./bin", "./usr/libexec/ld.elf_so", "./usr/lib/libc.so*", "./usr/lib/libm.so*", "./usr/bin/awk"])
        .status().unwrap();
    assert!(tar.success());
    let mut files = BTreeMap::new();
    gather(&mut files, &dir, &dir);
    std::fs::remove_dir_all(&dir).unwrap();
    let here = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/m68k_board");
    files.insert("tmp/script.sh".into(), std::fs::read(here.join("script.sh")).unwrap());
    let sh = files["bin/sh"].clone();
    let mut w = World::new(Disk::Memory(files), b"");
    w.timeout = Duration::from_secs(120);
    let end = w.run(&sh, &["sh", "/tmp/script.sh"], &[]).unwrap();
    assert!(w.err.is_empty(), "{}", String::from_utf8_lossy(&w.err));
    let want = std::fs::read_to_string(here.join("expected.txt")).unwrap();
    assert_eq!(String::from_utf8_lossy(&w.out), want);
    assert_eq!(end, End::Exit(0));
}
