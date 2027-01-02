//! Programs of ku on the m68k: what they write and end with, for tests that hold that against
//! something else.
use ku::codegen::Range;
use ku::m68k::{build, run};
use ku::machine::M68K;
use ku::modules::{self, Places};
use ku::project;
use std::path::PathBuf;

/// The first file is the program. What it writes, the error output last, or its first mistake.
pub fn says(files: &[(String, String)], args: &[&str]) -> Result<(u8, String), String> {
    let t = project::target("netbsd").unwrap();
    let dir = folder(files);
    let p = modules::load("main.ku", &files[0].1, &Places { dirs: dir.iter().cloned().collect(), target: t.files, ..Default::default() })
        .and_then(|m| ku::check_for(&m, Range::Open, &M68K)).map_err(named);
    if let Some(d) = dir { std::fs::remove_dir_all(d).unwrap() }
    let (p, code) = p?;
    let i = build::build(&p, &code, t, "main").map_err(|e| e.to_string())?;
    ran(&i.elf, args)
}
pub fn ran(elf: &[u8], args: &[&str]) -> Result<(u8, String), String> {
    let mut w = run::World::new(run::Disk::Memory(Default::default()), b"");
    let end = w.run(elf, args, &[])?;
    let said = String::from_utf8_lossy(&[w.out, w.err].concat()).into_owned();
    match end {
        run::End::Exit(n) => Ok((n, said)),
        run::End::Signal { signal, pc } => Err(format!("signal {signal} at {pc:#x} behind {said:?}")),
    }
}
/// The other files in a folder of their own, if there are some.
pub fn folder(files: &[(String, String)]) -> Option<PathBuf> {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    if files.len() == 1 { return None }
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("ku-m68k-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (n, t) in &files[1..] { std::fs::write(dir.join(format!("{n}.ku")), t).unwrap() }
    Some(dir)
}
pub fn named(e: ku::Error) -> String {
    let e = e.in_file("main.ku");
    format!("{}:{}: {}", e.file.as_ref().unwrap().rsplit('/').next().unwrap(), e.line, e.msg)
}
/// Each job by itself, four at a time; the answers in the order of the jobs.
pub fn each<T: Sync, R: Send>(jobs: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let out = std::sync::Mutex::new(vec![]);
    std::thread::scope(|s| for _ in 0..4 {
        s.spawn(|| while let n = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed) && let Some(j) = jobs.get(n) {
            let r = f(j);
            out.lock().unwrap().push((n, r))
        });
    });
    let mut out = out.into_inner().unwrap();
    out.sort_by_key(|x| x.0);
    out.into_iter().map(|x| x.1).collect()
}
