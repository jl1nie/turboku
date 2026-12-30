//! Indexes outside stop the program, and checks go away only where they never fail: programs
//! made by chance do the same with all checks and with those that are left.
use ku::codegen::{Options, Range};
use ku::fuzix::World;
use ku::project;
#[path = "common/ranges.rs"]
mod ranges;
#[path = "common/touch.rs"]
mod touch;
use ranges::{GONE, STOP, calling, checks, program, small};

/// What it writes, without the address where it stopped.
fn run(src: &str, o: &Options) -> Result<String, String> {
    let i = ku::compile_for(src, o, project::target("fuzix").unwrap()).map_err(|e| e.to_string())?;
    let e = World::default().run(&i, None, &["x"], 20_000_000)?;
    Ok(String::from_utf8_lossy(&e.said).split('$').next().unwrap().to_string())
}
#[test]
fn checks_go_away_only_where_they_never_fail() {
    by_chance(program)
}
#[test]
fn what_calls_give_is_known_and_no_more() {
    by_chance(calling)
}
fn by_chance(program: fn(u64) -> String) {
    let count: u64 = std::env::var("KU_RANGES").ok().and_then(|n| n.parse().ok()).unwrap_or(1500);
    let part = |k: u64| {
        let (mut stopped, mut fine) = (0, 0);
        for seed in (k..count).step_by(8) {
            let src = program(seed + 1);
            let o = |range| Options { range, search: false, ..Options::default() };
            let first = run(&src, &o(Range::All));
            if first.as_ref().is_err_and(|e| e.contains("is outside the") || e.contains("is more than the")) {
                continue;
            }
            let all = first.unwrap_or_else(|e| panic!("seed {seed}: {e}\n{src}"));
            let open = run(&src, &o(Range::Open)).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{src}"));
            assert_eq!(all, open, "seed {seed}\n{src}");
            if all.contains("range") {
                stopped += 1
            } else {
                fine += 1;
                assert_eq!(all, run(&src, &o(Range::None)).unwrap(), "seed {seed} without checks\n{src}")
            }
        }
        (stopped, fine)
    };
    let got: Vec<_> = std::thread::scope(|s| (0..8).map(|k| s.spawn(move || part(k))).collect::<Vec<_>>().into_iter().map(|t| t.join().unwrap()).collect());
    let (stopped, fine) = got.iter().fold((0, 0), |a, b| (a.0 + b.0, a.1 + b.1));
    eprintln!("{stopped} stopped, {fine} did not");
    assert!(stopped > count / 10 && fine > count / 10)
}
#[test]
fn outside_stops_and_inside_costs_nothing() {
    let fuzix = project::target("fuzix").unwrap();
    let sets = [Options::default(), Options { search: false, ..Options::default() }, Options { inline: ku::codegen::Inline::All, ..Options::default() }, Options { inline: ku::codegen::Inline::Off, size: 30.0, ..Options::default() }];
    let run = |src: &str, o: &Options| {
        let i = ku::compile_for(src, o, fuzix).unwrap_or_else(|e| panic!("{e}\n{src}"));
        let e = World::default().run(&i, None, &["x"], 2_000_000).unwrap_or_else(|e| panic!("{e}\n{src}"));
        (checks(&i.code), e.b, String::from_utf8_lossy(&e.said).to_string())
    };
    for o in &sets {
        for b in STOP {
            let (_, n, said) = run(&small(b), o);
            assert!(n == 255 && said.starts_with("index out of range at $"), "{b}: {n} {said}");
            // Files that begin with `unsafe`, and all with the option, have none.
            for (src, range) in [(format!("unsafe\n{}", small(b)), Range::Open), (small(b), Range::None)] {
                let i = ku::compile_for(&src, &Options { range, ..*o }, fuzix).unwrap();
                assert!(!checks(&i.code), "{b}")
            }
        }
        for (b, want) in GONE {
            assert_eq!(run(&small(b), o), (false, *want, String::new()), "{b}")
        }
    }
}
/// What is outside for sure is a mistake; it is one in every file.
#[test]
fn known_ones_are_mistakes() {
    for (b, why) in [("return a[8]", "index 8 is outside"), ("return a[..9][0]", "a part up to 9 is more than the 8 there are"), ("return \"abc\"[3]", "outside the text"), ("return a[5..3][0]", "runs backwards")] {
        let e = ku::front_for(&small(b), project::target("fuzix").unwrap()).err().unwrap_or_else(|| panic!("accepted: {b}"));
        assert!(e.msg.contains(why), "{b}: {}", e.msg)
    }
}
/// Whatever is done with an element, an index outside stops the program, and one inside does not.
#[test]
fn no_way_to_an_element_goes_without_a_check() {
    let plain = || Options { search: false, ..Options::default() };
    let sets = [plain(), Options { range: Range::All, ..plain() }, Options { inline: ku::codegen::Inline::All, ..plain() }, Options { inline: ku::codegen::Inline::Off, size: 30.0, ..plain() }];
    let all = touch::all();
    let wrong = std::sync::Mutex::new(vec![]);
    std::thread::scope(|s| {
        for part in 0..8 {
            let (all, sets, wrong) = (&all, &sets, &wrong);
            s.spawn(move || {
                for (m, t) in all.iter().enumerate().skip(part).step_by(8) {
                    for (n, o) in sets.iter().enumerate().filter(|(n, _)| touch::every() || (m / 16 + m) % 4 == *n) {
                        let i = match ku::compile_for(&t.src, o, project::target("fuzix").unwrap()) {
                            Ok(i) => i,
                            Err(e) => {
                                wrong.lock().unwrap().push(format!("{}: {e}\n{}", t.name, t.src.lines().nth(e.line as usize - 1).unwrap_or("")));
                                break;
                            }
                        };
                        for (k, w) in t.ways.iter().enumerate() {
                            for inside in [false, true] {
                                let r = World::default().run(&i, None, &touch::args(k, inside), 200_000);
                                let fine = r.as_ref().is_ok_and(|e| touch::fine(e.b, &String::from_utf8_lossy(&e.said), inside));
                                if !fine {
                                    wrong.lock().unwrap().push(format!("[set {n}] {}, inside: {inside}: {w}\n  {:?}", t.name, r.map(|e| (e.b, String::from_utf8_lossy(&e.said).into_owned()))))
                                }
                            }
                        }
                    }
                }
            });
        }
    });
    let wrong = wrong.into_inner().unwrap();
    assert!(wrong.is_empty(), "{} wrong\n{}", wrong.len(), wrong.iter().take(400).cloned().collect::<Vec<_>>().join("\n"))
}
