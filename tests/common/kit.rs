//! Programs made by the version written in ku.
use ku::fuzix::{Disk, World};
use ku::link::Image;
use ku::project::Target;
use std::collections::BTreeMap;
use std::path::Path;

/// The version written in ku: its stages and what they need. KU_KIT says where they are already.
fn kit() -> &'static BTreeMap<String, Vec<u8>> {
    static KIT: std::sync::OnceLock<BTreeMap<String, Vec<u8>>> = std::sync::OnceLock::new();
    fn add(d: &mut BTreeMap<String, Vec<u8>>, p: &Path, n: &str) {
        for e in std::fs::read_dir(p).unwrap() {
            let e = e.unwrap();
            let to = format!("{n}/{}", e.file_name().to_str().unwrap());
            if e.path().is_dir() { add(d, &e.path(), &to) } else { d.insert(to, std::fs::read(e.path()).unwrap()); }
        }
    }
    KIT.get_or_init(|| {
        let given = std::env::var("KU_KIT");
        let at = given.as_ref().map_or_else(|_| std::env::temp_dir().join(format!("ku-stack-{}", std::process::id())), |k| k.into());
        if given.is_err() { ku::kit(&at).unwrap() }
        let mut d = BTreeMap::new();
        add(&mut d, &at, "kit");
        if given.is_err() { std::fs::remove_dir_all(&at).unwrap() }
        d
    })
}
/// What that makes of a program, or says.
pub fn in_ku(src: &str, level: u64, t: &Target) -> Result<Image, String> {
    let mut d = kit().clone();
    d.insert("x.ku".into(), src.into());
    let mut w = World::new(Disk::Memory(d), b"");
    let e = w.run(&Image::fuzix(kit()["kit/ku"].clone()), None, &["ku", &format!("-O{level}"), "-t", t.name, "-L", "kit", "x.ku"], 2_000_000_000)?;
    let said = String::from_utf8_lossy(&e.said).into_owned();
    if e.b != 0 { return Err(said) }
    let Disk::Memory(mut d) = w.disk else { unreachable!() };
    if t.name == "fuzix" { return Ok(Image::fuzix(d.remove("x").unwrap())) }
    let mut i = Image::board(d.remove("x.bin").unwrap());
    i.bss.1 = u16::from_str_radix(said.split("memory up to ").nth(1).unwrap().get(..4).unwrap(), 16).unwrap() - i.bss.0;
    Ok(i)
}
