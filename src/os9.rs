//! The module that runs programs for FUZIX under NitrOS-9 Level 2: see OS9.md.
use crate::text;
use std::collections::HashMap;

const KUR: &str = include_str!("../targets/os9/kur.s");
/// Where the name is in it, and how long it can be.
const NAME: usize = 13;
const ROOM: usize = 8;

/// The module with this name: `kur` runs any program, the others the one of the same name
/// in /dd/lib/ku.
pub fn module(name: &str) -> Result<Vec<u8>, String> {
    if name.is_empty() || name.len() > ROOM || !name.bytes().all(|b| b.is_ascii_alphanumeric()) {
        return Err(format!("{name:?} cannot be the name of a module here"));
    }
    let mut m = text::assemble(&text::parse(KUR, "kur")?, 0, &HashMap::new())?.code;
    m[NAME..NAME + name.len()].copy_from_slice(name.as_bytes());
    m[NAME + name.len() - 1] |= 0x80;
    m[8] = !m[..8].iter().fold(0, |a, b| a ^ b);
    let at = m.len() - 3;
    let c = !crc(&m[..at]);
    m[at..].copy_from_slice(&c.to_be_bytes()[1..]);
    Ok(m)
}
/// The three that belong into /dd/CMDS.
pub fn write(to: &std::path::Path) -> Result<(), String> {
    std::fs::create_dir_all(to).map_err(|e| e.to_string())?;
    ["kur", "ku", "tku"].iter().try_for_each(|n| std::fs::write(to.join(n), module(n)?).map_err(|e| e.to_string()))
}
/// The check of OS-9 over a module: 24 bits.
fn crc(m: &[u8]) -> u32 {
    m.iter().fold(0xffffff, |mut c, b| {
        c ^= (*b as u32) << 16;
        for _ in 0..8 {
            c = if c & 0x800000 != 0 { c << 1 ^ 0x800063 } else { c << 1 } & 0xffffff
        }
        c
    })
}
