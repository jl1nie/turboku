//! Only in the counting copy: switches off one decision, and says which ones came up.
use std::{cell::{Cell, RefCell}, collections::BTreeMap};
thread_local! { static OFF: Cell<u32> = const { Cell::new(0) }; static UP: RefCell<BTreeMap<u32, u32>> = const { RefCell::new(BTreeMap::new()) }; }
pub fn off(n: u32) -> bool { UP.with(|u| *u.borrow_mut().entry(n).or_insert(0) += 1); OFF.with(|o| o.get()) == n }
pub fn set(n: u32) { OFF.with(|o| o.set(n)); UP.with(|u| u.borrow_mut().clear()) }
pub fn up() -> Vec<u32> { UP.with(|u| u.borrow().keys().copied().collect()) }
pub fn many() -> BTreeMap<u32, u32> { UP.with(|u| u.borrow().clone()) }
