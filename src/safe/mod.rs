//! What makes a program safe, one rule a function (docs/LANGUAGE.md 13, 26 and 28; the names are those of
//! the proofs). `types` answers by the type alone; `trace` is the only place that knows the tree.
//! No match here has a `_` that lets something pass: what is new in the tree has to be written here too.
#![deny(clippy::wildcard_enum_match_arm)]
pub(crate) mod calls;
mod lend;
mod life;
pub(crate) mod marks;
pub(crate) mod origin;
pub(crate) mod order;
pub(crate) mod own;
pub(crate) mod shown;
pub(crate) mod trace;
pub(crate) mod types;
pub(crate) mod views;
mod who;
