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
/// The same with a program for FUZIX in it, which then needs nothing else: what ku-link writes
/// under OS-9. None when both do not fit into memory together.
pub fn with(name: &str, program: &[u8]) -> Result<Option<Vec<u8>>, String> {
    let mut m = module("kur")?;
    m.truncate(m.len() - 3);
    let at = m.len();
    m.extend(program);
    let named = m.len();
    m.extend(name.bytes());
    *m.last_mut().unwrap() |= 0x80;
    let size = m.len() + 3;
    // The module is at the top, in blocks of 8 KB, and the last 512 bytes belong to the kernel.
    let high = 0x10000usize.saturating_sub((size + 0x200).next_multiple_of(0x2000));
    let word = |k: usize| u16::from_be_bytes([program[k], program[k + 1]]) as usize;
    if word(6) + word(10) + 0x500 > high {
        return Ok(None);
    }
    for (k, v) in [(2, size), (4, named), (11, high), (14, at)] {
        m[k..k + 2].copy_from_slice(&(v as u16).to_be_bytes())
    }
    m[13] = 0;
    m[8] = !m[..8].iter().fold(0, |a, b| a ^ b);
    let c = !crc(&m);
    m.extend(&c.to_be_bytes()[1..]);
    Ok(Some(m))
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
