//! What may not happen while a view is used (SPEC 27).
#[path = "common/views.rs"]
mod views;
use ku::project;

#[test]
fn finds_what_is_wrong_and_nothing_else() {
    let mut wrong = vec![];
    for (name, body, want) in views::ALL {
        let got = ku::front_for(&views::program(body), project::target("fuzix").unwrap()).err();
        if got.as_ref().map_or(!want.is_empty(), |e| want.is_empty() || !e.msg.contains(want)) {
            wrong.push(format!("{name}: wanted '{want}', got {got:?}"))
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"))
}
