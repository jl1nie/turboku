//! Where the bytes of a program go: sizes PROJECT
use ku::codegen::{Inline, Options};
fn main() {
    let p = ku::project::Project::open(std::path::Path::new(&std::env::args().nth(1).unwrap())).unwrap();
    let i = p.build(&Options { inline: Inline::Off, size: 30.0, ..Options::default() }).unwrap();
    let mut v: Vec<(u16, &String)> = i.syms.iter().map(|(n, a)| (*a, n)).filter(|x| x.0 < i.org + i.code.len() as u16).collect();
    v.sort();
    v.dedup_by_key(|x| x.0);
    let end = i.org + i.code.len() as u16;
    let mut s: Vec<(u16, &String)> = v.iter().enumerate().map(|(k, x)| (v.get(k + 1).map_or(end, |n| n.0) - x.0, x.1)).collect();
    let mut by = std::collections::BTreeMap::new();
    for (n, f) in &s { let mut k: Vec<&str> = f.split('.').collect(); if k.len() > 2 { k.pop(); } *by.entry(k.join(".")).or_insert(0u32) += *n as u32 }
    let mut by: Vec<_> = by.into_iter().map(|(a, b)| (b, a)).collect();
    by.sort();
    by.reverse();
    for (n, f) in by.iter().take(140) { print!("{f} {n}, ") }
    println!();
    s.sort();
    s.reverse();
    let mut files = std::collections::BTreeMap::new();
    for (n, f) in &s { *files.entry(f.split('.').next().unwrap()).or_insert(0u32) += *n as u32 }
    println!("{files:?}");
}
