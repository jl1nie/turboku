//! Marks of an arena: nobody uses a Shared when its memory went.
use ku::project::TARGETS;
#[path = "common/all.rs"]
mod all;
#[path = "common/marks.rs"]
mod marks;

fn whole(body: &str) -> String {
    format!("{}{body}{}", marks::HEAD, marks::MAIN)
}
#[test]
fn right() {
    for (name, body, want) in marks::RIGHT {
        let i = ku::compile(&whole(body), &Default::default()).unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(String::from_utf8(ku::run::machine(&i, 1_000_000).unwrap().0).unwrap(), want.to_string(), "{name}")
    }
}
#[test]
fn wrong() {
    all::each(marks::WRONG, |(name, who, mark, body)| {
        let e = ku::front_for(&whole(body), &TARGETS[0]).err().unwrap_or_else(|| panic!("accepted: {name}")).to_string();
        let who = if who.is_empty() { "a value on its way".into() } else { format!("'{who}'") };
        assert!(e.contains(&format!("'{mark}' gives back what {who} leads to")), "{name}: {e}")
    })
}
/// Of more than eight marks in one function the first eight are followed.
#[test]
fn the_first_eight() {
    let late = |more| marks::holding(" let m = here()\n let a = cons(4, None)\n arena.back(m)\n if a.v == 9 { return 2 }\n", more);
    assert!(ku::front_for(&whole(&late(7)), &TARGETS[0]).err().is_some_and(|e| e.to_string().contains("'m' gives back what 'a' leads to")));
    for (name, b, n) in marks::HOLDS {
        assert_eq!(ku::front_for(&whole(&marks::holding(b, 9 - n)), &TARGETS[0]).err().map(|e| e.to_string()), None, "{name}")
    }
    assert_eq!(ku::front_for(&whole(&late(8)), &TARGETS[0]).err().map(|e| e.to_string()), None)
}
