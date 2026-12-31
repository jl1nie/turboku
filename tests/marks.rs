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
#[test]
fn eight_and_no_more() {
    let body = |b: &str, more| ku::front_for(&whole(&marks::holding(b, more)), &TARGETS[0]).err().map(|e| e.to_string());
    for (name, b, n) in marks::HOLDS {
        assert_eq!(body(b, 8 - n), None, "{name}");
        let e = body(b, 9 - n).unwrap_or_else(|| panic!("accepted: {name}"));
        assert!(e.ends_with("more than 8 marks in one function; split it"), "{name}: {e}")
    }
}
