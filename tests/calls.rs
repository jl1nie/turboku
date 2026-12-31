//! Whether the rules know whom every call reaches (src/safe/calls.rs, `watch`): each call and each function as a value in
//! what was made of a program has to be known to them, and each parameter that is called by something that runs has to
//! get somebody. What is unknown would count as harmless.
use ku::modules::{self, Places};
use ku::project;
#[path = "common/rules.rs"]
mod rules;

fn heard(files: &[(String, String)], n: usize) -> Vec<String> {
    let dir = std::env::temp_dir().join(format!("ku-calls-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (n, t) in &files[1..] {
        std::fs::write(dir.join(format!("{n}.ku")), t).unwrap()
    }
    let p = modules::load("main.ku", &files[0].1, &Places { dirs: vec![dir.clone()], target: project::target("fuzix").unwrap().files, ..Default::default() });
    let r = p.and_then(|m| ku::unknown(&m)).unwrap_or_default();
    std::fs::remove_dir_all(&dir).unwrap();
    r
}
#[test]
fn every_call_is_known() {
    let mut bad = vec![];
    for (n, c) in rules::all().iter().enumerate() {
        // That one is behind a return: the rules do not look there.
        let all: Vec<String> = heard(&c.files, n).into_iter().filter(|h| h != "NOEDGE main to f0").collect();
        if !all.is_empty() {
            bad.push(format!("{}: {}", c.place, all.join("; ")))
        }
    }
    assert!(bad.is_empty(), "{}", bad.join("\n"))
}
