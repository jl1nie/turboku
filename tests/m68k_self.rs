//! The compiler written in ku makes itself on the m68k, and what comes out does so again: every stage is the same
//! then, byte by byte. It takes some minutes. QEMU_M68K_CPU says for which processor, as for the other tests.
//!   cargo test --release --test m68k_self -- --nocapture
use ku::m68k::run;
use std::path::{Path, PathBuf};

const STAGES: [&str; 9] = ["ku", "lex", "decl", "parse", "tree", "borrow", "code", "elf", "list"];
fn called(stage: &str) -> String { if stage == "ku" { "ku".into() } else { format!("ku-{stage}") } }
fn copy(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for e in std::fs::read_dir(from).unwrap() {
        let p = e.unwrap().path();
        let q = to.join(p.file_name().unwrap());
        // What is a link here is a file there.
        if p.is_dir() { if !p.ends_with("build") { copy(&p, &q) } } else { std::fs::copy(&p, &q).map(|_| ()).unwrap() }
    }
}
/// The stages that the compiler in `kit` makes of self/, in a folder that can be one too.
fn made_by(kit: &Path, to: &Path) {
    copy(kit, to);
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| for _ in 0..4 {
        s.spawn(|| while let Some(n) = STAGES.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
            let root = to.with_extension(n);
            // The kit has the sources too.
            copy(kit, &root.join("kit"));
            std::fs::rename(root.join("kit/self"), root.join("self")).unwrap();
            let mut w = run::World::new(run::Disk::Folder(root.clone()), b"");
            w.timeout = std::time::Duration::from_secs(900);
            let end = w.run(&std::fs::read(kit.join("ku")).unwrap(), &["/kit/ku", "-L", "/kit", &format!("/self/{n}")], &[]);
            let said = String::from_utf8_lossy(&[w.out, w.err].concat()).into_owned();
            assert!(matches!(end, Ok(run::End::Exit(0))), "{n}: {end:?} {said}");
            std::fs::copy(root.join("self").join(n).join("build").join(called(n)), to.join(called(n))).unwrap();
            std::fs::remove_dir_all(root).unwrap();
        });
    })
}
#[test]
fn makes_itself() {
    if !run::available() {
        println!("no qemu-m68k: nothing is tested");
        return;
    }
    let dir: PathBuf = std::env::temp_dir().join(format!("ku-self68-{}", std::process::id()));
    let (first, second, third) = (dir.join("1"), dir.join("2"), dir.join("3"));
    std::fs::create_dir_all(&dir).unwrap();
    ku::kit68(&first).unwrap();
    made_by(&first, &second);
    made_by(&second, &third);
    for n in STAGES.map(called) {
        let (a, b) = (std::fs::read(second.join(&n)).unwrap(), std::fs::read(third.join(&n)).unwrap());
        assert!(a == b, "{n}");
        println!("{n}: {} bytes", a.len())
    }
    std::fs::remove_dir_all(dir).unwrap()
}
