//! What makes a program safe, one rule a function (docs/LANGUAGE.md 13, 26 and 28; the names are those of
//! the proofs). `types` answers by the type alone; `trace` is the only place that knows the tree.
//! No match here has a `_` that lets something pass: what is new in the tree has to be written here too.
#![allow(dead_code)] // the rules begin to read the trace with `own`
#![deny(clippy::wildcard_enum_match_arm)]
pub(crate) mod calls;
mod lend;
mod life;
pub(crate) mod origin;
pub(crate) mod own;
pub(crate) mod trace;
pub(crate) mod types;
pub(crate) mod views;
/// Only while both are there: KU_SAFE=old asks the ones before.
pub(crate) fn old() -> bool {
    static OLD: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *OLD.get_or_init(|| std::env::var("KU_SAFE").is_ok_and(|v| v == "old"))
}
