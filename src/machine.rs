//! What differs between the processors as far as types are concerned: how wide an address is, where
//! values may lie, and how large one thing can be. Everything else of a type is the same on all.
use crate::sema::Ty;

#[derive(Debug, PartialEq, Eq)]
pub struct Machine {
    pub name: &'static str,
    /// Bytes of an address and of a `usize`.
    pub word: u32,
    /// Values of two bytes and more lie at multiples of this.
    pub even: u32,
    /// The largest type, and the most elements of an array or a list.
    pub most: u32,
}
pub static M6809: Machine = Machine { name: "6809", word: 2, even: 1, most: 0xffff };
pub static M68K: Machine = Machine { name: "m68k", word: 4, even: 2, most: 0x7fff_ffff };
/// Sizes of the 6809, of types of any size.
pub static PACKED: Machine = Machine { most: 0x7fff_ffff, ..M6809 };

impl Default for &'static Machine {
    fn default() -> Self {
        &M6809
    }
}
impl Machine {
    /// What is left of the value in this type.
    pub(crate) fn cut(&self, t: &Ty, v: i64) -> i64 {
        match t {
            Ty::U8 => v as u8 as i64,
            Ty::I8 => v as i8 as i64,
            Ty::U16 => v as u16 as i64,
            Ty::Usize if self.word == 2 => v as u16 as i64,
            Ty::I16 => v as i16 as i64,
            Ty::U32 | Ty::Usize => v as u32 as i64,
            Ty::I32 => v as i32 as i64,
            _ => v,
        }
    }
    pub(crate) fn range(&self, t: &Ty) -> (i64, i64) {
        match t {
            Ty::U8 => (0, 255),
            Ty::I8 => (-128, 127),
            Ty::U16 => (0, 65535),
            Ty::Usize if self.word == 2 => (0, 65535),
            Ty::U32 | Ty::Usize => (0, 0xffff_ffff),
            Ty::I32 => (-0x8000_0000, 0x7fff_ffff),
            _ => (-32768, 32767),
        }
    }
    pub(crate) fn fits(&self, t: &Ty, v: i64) -> bool {
        let (lo, hi) = self.range(t);
        (lo..=hi).contains(&v)
    }
    /// An address or a `usize` as it stands in memory.
    pub(crate) fn bytes(&self, v: u32) -> Vec<u8> {
        v.to_be_bytes()[4 - self.word as usize..].to_vec()
    }
}
