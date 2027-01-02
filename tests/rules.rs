//! What SPEC says, with our compiler; tests/selfhost.rs does the same with the one written in ku.
use ku::codegen::{Inline, Options};
use ku::fuzix::World;
use ku::modules::{self, Places};
use ku::project;
#[path = "common/device.rs"]
mod device;
#[path = "common/rules.rs"]
mod rules;

/// What a program writes, or its first mistake.
fn ours(k: usize, files: &[(String, String)], o: &Options) -> Result<(u8, String), String> {
    let bare = rules::bare(files);
    let t = project::target(if bare { "multicomp" } else { "fuzix" }).unwrap();
    let dir = std::env::temp_dir().join(format!("ku-rules-{}-{k}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (n, t) in &files[1..] {
        std::fs::write(dir.join(format!("{n}.ku")), t).unwrap()
    }
    let name = |e: ku::Error| {
        let e = e.in_file("main.ku");
        let f = e.file.as_ref().unwrap().rsplit('/').next().unwrap().to_string();
        format!("{f}:{}: {}", e.line, e.msg)
    };
    let p = modules::load("main.ku", &files[0].1, &Places { dirs: vec![dir.clone()], target: t.files, ..Default::default() }).and_then(|m| ku::check(&m)).map_err(name);
    std::fs::remove_dir_all(&dir).unwrap();
    let i = ku::link::build(&p?, o, t).map_err(|e| e.to_string())?;
    if bare {
        return ku::run::machine_at(&i, None, 5_000_000).map(|e| (0, String::from_utf8_lossy(&e.said).into_owned()));
    }
    World::default().run(&i, None, &["x"], 5_000_000).map(|e| (e.b, String::from_utf8_lossy(&e.said).into_owned()))
}
fn sets() -> [Options; 5] {
    let small = Options { inline: Inline::Off, size: 30.0, ..Options::default() };
    [Options::default(), Options { search: false, ..Options::default() }, Options { inline: Inline::All, ..Options::default() }, Options { inline: Inline::Small, size: 30.0, ..Options::default() }, small]
}
#[test]
fn devices() {
    for (n, o) in sets().iter().enumerate() {
        device::check(&format!("set {n}"), |s| ku::compile_for(s, o, ku::project::target("fuzix").unwrap()).map_err(|e| e.to_string()))
    }
}
#[test]
fn what_the_spec_says() {
    let sets = sets();
    let all = rules::all();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let bad = std::sync::Mutex::new(vec![]);
    std::thread::scope(|s| {
        for _ in 0..8 {
            s.spawn(|| {
                loop {
                    let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(c) = all.get(k) else { break };
                    for (n, o) in sets.iter().enumerate() {
                        if let Some(b) = rules::judge(c, &ours(k, &c.files, o)) {
                            bad.lock().unwrap().push(format!("[set {n}] {b}"));
                            break;
                        }
                    }
                }
            });
        }
    });
    let mut bad = bad.into_inner().unwrap();
    bad.sort();
    assert!(bad.is_empty(), "{} of {}\n{}", bad.len(), all.len(), bad.join("\n"))
}
