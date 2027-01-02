//! What makes a program safe (LANGUAGE.md 26). `trace` turns the tree of a function into events and is the only
//! place that knows it; `own` says who has each value and who cleans it up; `rules` are the eight rules, which ask
//! nothing but the types about who is called. `types` answers by the type alone.
//!
//! The others find mistakes that break no memory: `views`, `origin`, `lend`, `calls` and `who` for global variables
//! that change while somebody looks, `marks` for what is used after its mark.
//! No match here has a `_` that lets something pass: what is new in the tree has to be written here too.
#![deny(clippy::wildcard_enum_match_arm)]
pub(crate) mod calls;
pub(crate) mod judge;
pub(crate) mod lang;
pub(crate) mod unfold;
mod lend;
pub(crate) mod marks;
pub(crate) mod origin;
pub(crate) mod own;
pub(crate) mod rules;
pub(crate) mod shown;
pub(crate) mod trace;
pub mod asked;
pub(crate) mod trees;
pub(crate) mod types;
pub(crate) mod views;
mod who;
