//! Nodes: what `new` makes and a `Shared` leads to, in files that do not begin with `unsafe`.
use ku::codegen::{Inline, Options};
use ku::project;
#[path = "common/all.rs"]
mod all;
#[path = "common/nodes.rs"]
mod nodes;

#[test]
fn trees_without_unsafe() {
    all::each(nodes::RUNS, |(name, body, want)| {
        let p = nodes::checked(body, &project::TARGETS[0]).unwrap_or_else(|e| panic!("{name}: {e}"));
        for o in [Options::default(), Options { size: 30.0, ..Options::default() }, Options { inline: Inline::Off, search: false, ..Options::default() }, Options { inline: Inline::All, ..Options::default() }, Options { inline: Inline::Small, size: 30.0, ..Options::default() }] {
            let i = ku::link::build(&p, &o, &project::TARGETS[0]).unwrap();
            assert_eq!(ku::run::call(&i, &mut ku::run::load(&i), "f", &[]).unwrap().ret, *want, "{name}")
        }
    });
}
#[test]
fn mistakes_with_nodes() {
    all::each(nodes::WRONG, |(name, body, why)| {
        let e = nodes::checked(body, &project::TARGETS[0]).err().unwrap_or_else(|| panic!("accepted: {name}"));
        assert!(e.to_string().contains(why), "{name}: {e}")
    });
}
#[test]
fn right_with_nodes() {
    all::each(nodes::RIGHT, |(name, body)| {
        nodes::checked(body, &project::TARGETS[0]).unwrap_or_else(|e| panic!("{name}: {e}"));
    });
}
