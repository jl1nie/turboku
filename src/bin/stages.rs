//! How fast programs of the compiler written in ku (self/) are, next to those of ours and
//! to gcc 4.3.6 where that is published.  stages [LEVEL...]  with levels 0, 1 and 2
use ku::codegen::{Inline, Options};
use ku::fuzix::{Disk, World};
use ku::link::Image;
use ku::project::{self, Project};
use std::collections::BTreeMap;

const GCC: [(&str, u32); 10] = [
    ("objmove", 1509), ("collide", 7644), ("rng", 3583), ("memops", 1726), ("strupr", 1444), ("checksum", 3657), ("isort", 6553), ("statem", 115), ("bcdscore", 342), ("clamp", 1473),
];
type Files = BTreeMap<String, Vec<u8>>;
fn step(i: &Image, d: Files, args: &[&str]) -> Result<Files, String> {
    let mut w = World::new(Disk::Memory(d), b"");
    let e = w.run(i, None, args, 20_000_000_000)?;
    let Disk::Memory(d) = w.disk else { unreachable!() };
    if e.b != 0 { Err(String::from_utf8_lossy(&e.said).trim().to_string()) } else { Ok(d) }
}
fn cycles(i: &Image) -> Result<u64, String> {
    World::default().run(i, None, &["x"], 50_000_000).map(|e| e.cycles)
}
fn main() {
    let home = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut levels: Vec<String> = std::env::args().skip(1).collect();
    if levels.is_empty() {
        levels = vec!["0".into()]
    }
    let t = project::target("fuzix").unwrap();
    let small = Options { inline: Inline::Off, size: 30.0, ..Options::default() };
    let stage = |n: &str| Project::open(&home.join("self").join(n)).ok().map(|p| Image::fuzix(p.build(&small).unwrap().code));
    let (lex, parse, borrow, gen1, link) = (stage("lex").unwrap(), stage("parse").unwrap(), stage("borrow").unwrap(), stage("gen").unwrap(), stage("link").unwrap());
    let (lower, decl, tree) = (stage("lower").unwrap(), stage("decl").unwrap(), stage("tree").unwrap());
    let (opt, gen2) = (stage("opt"), stage("gen2"));
    let mut d = Files::new();
    d.insert("lib/prelude.ku".into(), std::fs::read(home.join("self/lib/prelude.ku")).unwrap());
    d.insert("lib/parts".into(), ku::parts::file(&[]));
    // ku-decl looks how large they are.
    d.insert("ku-parse".into(), parse.code.clone());
    d.insert("ku-tree".into(), tree.code.clone());
    println!("{:<16} {:>8} {:>8}   {}", "cycles", "ours", "gcc", levels.iter().map(|l| format!("{:>8}", format!("-O{l}"))).collect::<String>());
    let mut sums = vec![[0f64; 4]; levels.len()];
    let mut list: Vec<(&str, String)> = GCC.iter().map(|g| ("game", g.0.to_string())).collect();
    list.push(("game", "fixmul".into()));
    let mut kr: Vec<String> = std::fs::read_dir(home.join("bench/kr16")).unwrap().map(|e| e.unwrap().path().file_stem().unwrap().to_string_lossy().into_owned()).collect();
    kr.sort();
    list.extend(kr.into_iter().map(|k| ("kr16", k)));
    let rows: Vec<_> = std::thread::scope(|s| {
        let all: Vec<_> = list.iter().map(|(dir, n)| {
            let (lex, decl, tree, lower, d, levels, parse, borrow, gen1, link, opt, gen2) = (&lex, &decl, &tree, &lower, &d, &levels, &parse, &borrow, &gen1, &link, &opt, &gen2);
            s.spawn(move || {
                let src = std::fs::read_to_string(home.join(format!("bench/{dir}/{n}.ku"))).unwrap();
                let (first, then) = if *dir == "game" { ("init()", "run()") } else { ("", "bench_run(0)\n bench_run(1)\n bench_run(0x1234)\n bench_run(0xffff)") };
                let with = [format!("{src}\nfn main() {{\n {first}\n {then}\n}}\n"), format!("{src}\nfn main() {{\n {first}\n}}\n")];
                let both = |f: &dyn Fn(&str) -> Result<Image, String>| -> Result<(u64, usize), String> {
                    let (a, b) = (f(&with[0])?, f(&with[1])?);
                    Ok((cycles(&a)? - cycles(&b)?, a.code.len()))
                };
                let ours = both(&|s| ku::compile_for(s, &Options::default(), t).map_err(|e| e.to_string()));
                let theirs: Vec<_> = levels.iter().map(|l| {
                    both(&|s| {
                        let mut d = d.clone();
                        d.insert("src/a.ku".into(), s.as_bytes().to_vec());
                        let mut d = match step(lex, d.clone(), &["ku-lex", "j", "a", "src", "lib"]).and_then(|d| step(decl, d, &["ku-decl", "j", "k0", "said"])).and_then(|d| step(parse, d, &["ku-parse", "k0", "j", "kr", "said"])).and_then(|d| step(tree, d, &["ku-tree", "kr", "j", "k0", "said"])).and_then(|d| step(borrow, d, &["ku-borrow", "kr", "j", "k0", "said"])).and_then(|d| step(lower, d, &["ku-lower", "k0", "k"])) {
                            Ok(d) => d,
                            Err(_) => {
                                d.insert("k".into(), ku::irfile::write(&ku::front_for(s, t).unwrap(), &["main".into()]));
                                d
                            }
                        };
                        // How far our own middle and end get with these stages.
                        if l.len() > 1 {
                            let o = Options::default();
                            let mut p = ku::front_for(s, t).unwrap();
                            let roots = ["main".to_string()];
                            if l.contains('i') {
                                p = ku::inline::program(&p, &ku::link::reach(&p, &roots)[0], &roots, &o);
                            }
                            if l.contains('c') {
                                let a = ku::codegen::abis(&p);
                                for n in 0..p.funcs.len() {
                                    if p.funcs[n].text.is_none() {
                                        p.funcs[n] = ku::codegen::tuned(&p, &a, n, &o).1
                                    }
                                }
                            }
                            if l.contains('f') {
                                for f in &mut p.funcs {
                                    let v = f.vars.clone();
                                    ku::opt::map_body(&mut f.body, &mut |e| ku::opt::finish(ku::opt::simplify(e), &v))
                                }
                            }
                            if l.contains('s') {
                                for f in &mut p.funcs { *f = ku::opt::share(f) }
                            }
                            d.insert("k".into(), ku::irfile::write(&p, &roots));
                            let o = Options { inline: Inline::Off, search: l.contains('R'), ..o };
                            if l.contains('r') || l.contains('R') {
                                return ku::link::build(&p, &o, t).map_err(|e| e.to_string());
                            }
                        } else if l != "0" {
                            d = step(opt.as_ref().unwrap(), d, &["ku-opt", "k", "k2"])?;
                            d.insert("k".into(), d["k2"].clone());
                        }
                        let b = if l == "2" { gen2.as_ref().unwrap() } else { gen1 };
                        Ok(Image::fuzix(step(link, step(b, d, &["ku-gen", "k", "out"])?, &["ku-link", "out", "lib/parts"])?.remove("out").unwrap()))
                    })
                }).collect();
                (n.clone(), *dir, ours, theirs)
            })
        }).collect();
        all.into_iter().map(|h| h.join().unwrap()).collect()
    });
    for (n, dir, ours, theirs) in rows {
        let gcc = GCC.iter().find(|g| dir == "game" && g.0 == n).map(|g| g.1);
        print!("{n:<16} {:>8} {:>8}   ", ours.as_ref().map_or(0, |o| o.0), gcc.map_or("-".into(), |g| g.to_string()));
        for (r, s) in theirs.iter().zip(&mut sums) {
            match (r, &ours) {
                (Ok(r), Ok(o)) => {
                    print!("{:>8}", r.0);
                    s[0] += (r.0 as f64 / o.0 as f64).ln();
                    s[1] += 1.0;
                    if let Some(g) = gcc {
                        s[2] += (r.0 as f64 / g as f64).ln();
                        s[3] += 1.0
                    }
                }
                (e, o) => print!(" {:?} {:?}", e.as_ref().err(), o.as_ref().err()),
            }
        }
        println!()
    }
    for (l, s) in levels.iter().zip(&sums) {
        println!("-O{l}: {:.2} times the cycles of ours, {:.2} times those of gcc", (s[0] / s[1]).exp(), (s[2] / s[3]).exp())
    }
}
