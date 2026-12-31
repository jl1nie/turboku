# proj.sh old|new: every project and single file of the repository: hash of the program, or the mistakes
cd $HOME/w; cat > cmp/proj.rs <<'R'
use std::hash::{Hash, Hasher};
fn main() { for d in std::env::args().skip(1) {
  let p = std::path::Path::new(&d);
  let r = if p.is_dir() { ku::project::Project::open(p).and_then(|p| p.check(&Default::default())) } else {
    let mut pl = ku::modules::Places { dirs: vec![p.parent().unwrap().into()], target: ku::project::target(if d.contains("fuzix") || d.contains("demo") || d.contains("/bench/") || d.contains("examples") || d.contains("tests") {"fuzix"} else {"multicomp"}).unwrap().files, root: Default::default() };
    let s = std::fs::read_to_string(p).unwrap();
    let mut r = ku::modules::load(&d, &s, &pl).and_then(|m| ku::check(&m)); if r.is_err() { pl.target = ku::project::target("multicomp").unwrap().files; let q = ku::modules::load(&d, &s, &pl).and_then(|m| ku::check(&m)); if q.is_ok() { r = q } } r.map_err(|e| e.to_string()) };
  match r { Err(e) => println!("{d}\tno {}", e.replace('\n', " | ")), Ok(mut p) => { p.funcs.iter_mut().flat_map(|f| &mut f.vars).for_each(|v| v.ty.clear()); let mut h = std::collections::hash_map::DefaultHasher::new(); format!("{:?}{:?}{:?}{:?}", p.funcs, p.globals, p.sigs, p.strs).hash(&mut h); println!("{d}\tok {:x}", h.finish()) } }
} }
R
v=$1; grep -q proj cmp/$v/Cargo.toml || printf '[[bin]]\nname = "proj-%s"\npath = "../proj.rs"\n' $v >> cmp/$v/Cargo.toml
bash mk.sh $v; cd ${2:-$HOME/turboku}; $HOME/w/cmp/t-$v/release/proj-$v $(find . -name ku.toml -not -path './target/*' | xargs -n1 dirname | sort) $(ls lib/*.ku targets/*/*.ku examples/*.ku bench/*/*.ku demo/*/*.ku tests/*.ku tests/*/*.ku)
