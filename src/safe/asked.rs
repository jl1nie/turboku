//! What the judgement says, for programs that ask: an answer in a line, each mistake in a line of its own, and the program
//! in the core's form, as `verify/core/KuCore/Read.lean` reads it.
use super::unfold::Core;
use crate::{Error, Res};
use std::cell::RefCell;
use std::fmt::{Display, Formatter};

thread_local! { static CORE: RefCell<Option<Option<Result<String, String>>>> = const { RefCell::new(None) }; }

/// The answer of the eight rules to a program.
pub struct Judged {
    /// No mistake is against the eight rules, and nothing else stopped before they were asked.
    pub takes: bool,
    /// Something else is wrong, so that not all functions got to the rules.
    pub stops: bool,
    /// All mistakes that are told. `rule`: which of the eight it is against, or 0 if it cannot be told whether it is safe;
    /// nothing if it is against something else.
    pub mistakes: Vec<Error>,
    /// The program in the core's form, or why it has none.
    pub core: Result<String, String>,
}
/// Somebody wants all mistakes of each function.
pub(crate) fn on() -> bool {
    CORE.with_borrow(|c| c.is_some())
}
/// Keeps the program of this check, if somebody asked for it.
pub(crate) fn keep(p: &Core) {
    CORE.with_borrow_mut(|c| if let Some(c) = c && !p.early { *c = Some(super::lang::dump(&p.prog)) })
}
pub(crate) fn judged<T>(f: impl FnOnce() -> Res<T>) -> Judged {
    CORE.set(Some(None));
    let r = f();
    let core = CORE.take().unwrap();
    let mut mistakes: Vec<Error> = vec![];
    if let Err(mut e) = r {
        let more = std::mem::take(&mut e.more);
        mistakes.push(e);
        mistakes.extend(more)
    }
    let ruled = mistakes.iter().any(|e| e.rule.is_some());
    let asked = core.is_some();
    let core = core.unwrap_or_else(|| Err("something else is wrong before the rules are asked".into()));
    Judged { takes: !ruled && asked, stops: !ruled && !asked, mistakes, core }
}
impl Display for Judged {
    /// `takes`, `refuses` or `stops`; then for each mistake its rule or `-`, its file, its line and its text, with tabs
    /// between them.
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        writeln!(f, "{}", if self.takes { "takes" } else if self.stops { "stops" } else { "refuses" })?;
        for e in &self.mistakes {
            let rule = e.rule.map_or("-".into(), |r| r.to_string());
            writeln!(f, "{rule}\t{}\t{}\t{}", e.file.as_deref().unwrap_or("-"), e.line, e.msg.replace(['\n', '\t'], " "))?
        }
        Ok(())
    }
}
