//! Every rule of ABI-M68K.md that a program can show. The probes in tests/m68k_abi are
//! our code alone, made by GCC 2.95.3 of NetBSD 1.6.2 (build.sh there); what each says is
//! kept beside it and is the same on the board (board.sh). What is about calls is the
//! compiler's doing; what is about the kernel is here only the runner's copy of it until
//! the probes have run on NetBSD itself.
use ku::m68k::run::{self, Disk, End, World};
use std::path::{Path, PathBuf};

fn dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/m68k_abi")
}
fn probe(from: &Path, name: &str, status: u8) {
    let image = std::fs::read(from.join(format!("{name}.elf"))).unwrap();
    let mut w = World::new(Disk::Memory(Default::default()), b"");
    let end = w.run(&image, &[&format!("./{name}.elf"), "one", "two"], &["KU=1"]).unwrap();
    let want = std::fs::read_to_string(dir().join(format!("{name}.out"))).unwrap();
    assert_eq!(String::from_utf8_lossy(&w.out), want, "{name}");
    assert_eq!(end, End::Exit(status), "{name}");
}
fn have_qemu() -> bool {
    let have = run::available();
    if !have {
        eprintln!("skipped: no {}", run::qemu());
    }
    have
}

#[test]
fn state_at_start() {
    if have_qemu() {
        probe(&dir(), "start", 7);
    }
}
#[test]
fn calls() {
    if have_qemu() {
        probe(&dir(), "call", 0);
    }
}
#[test]
fn system_calls_and_signals() {
    if have_qemu() {
        probe(&dir(), "sys", 0);
    }
}
/// The stored binaries are what the sources give: with KU_NANO68K set to a nano68k tree
/// that has built NetBSD 1.6.2, and Docker, they are made anew and say the same.
#[test]
fn sources_give_the_same() {
    let Ok(tree) = std::env::var("KU_NANO68K") else { return eprintln!("skipped: KU_NANO68K is not set") };
    let out = std::env::temp_dir().join(format!("ku68k-abi-{}", std::process::id()));
    std::fs::create_dir_all(&out).unwrap();
    let built = std::process::Command::new("sh").arg(dir().join("build.sh")).arg(tree).arg(&out).status().unwrap();
    assert!(built.success());
    for (name, status) in [("start", 7), ("call", 0), ("sys", 0)] {
        probe(&out, name, status);
    }
    std::fs::remove_dir_all(out).unwrap();
}
