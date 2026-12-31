//! All that is wrong is told, not only the first.
use std::panic::{AssertUnwindSafe, catch_unwind};
pub fn each<T>(l: impl IntoIterator<Item = T>, mut f: impl FnMut(T)) {
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let bad: Vec<String> = l.into_iter().filter_map(|x| catch_unwind(AssertUnwindSafe(|| f(x))).err()).map(|e| match e.downcast::<String>() {
        Ok(s) => *s,
        Err(e) => e.downcast_ref::<&str>().map_or("?".into(), |s| s.to_string()),
    }).collect();
    std::panic::set_hook(hook);
    assert!(bad.is_empty(), "{} wrong\n{}", bad.len(), bad.join("\n\n"))
}
