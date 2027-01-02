use ku::codegen::{Inline, Options, Range};
use ku::fuzix::{Disk, World};
use ku::project::{self, Kind, Project, Target};
use ku::m68k::run as netbsd;
use ku::project::{Built, Checked};
use ku::{check, link, modules};
use std::path::Path;
use std::process::exit;
const USAGE: &str = "ku (working name): a small typed language for the 6809 and the m68k

  ku new NAME              make a project: NAME/ku.toml and NAME/src/main.ku
  ku build [FILE] [-o OUT] write the image (a project's goes to build/)
  ku check [FILE]          only look for mistakes, in all functions
  ku judge FILE [--core]   what the eight rules say of it, for programs to read; --core: and it in the form they see
  ku run [FILE] [-- ARGS]  compile and run here (or run a finished program for fuzix): for multicomp on rs6809's Multicomp machine,
                           for fuzix and netbsd with their system calls imitated; files are
                           those of this folder. netbsd needs QEMU's qemu-m68k
  ku test                  run every fn test_...() -> bool of the project
  ku list [FILE]           print the generated code
  ku kit FOLDER            write the compiler for fuzix and all it needs into a folder
  ku os9 FOLDER            write the modules that run ku, tku and other programs for fuzix
                           under NitrOS-9 Level 2
Without FILE the command is for the project this folder is in.
Options: --target NAME (multicomp, fuzix or netbsd, which is for the 68020 and up; a project says
which in ku.toml, and this is for another one), --size (prefer small
code), --plain (no search), --no-inline, --no-range-checks
(an index outside no longer stops the program), --org HEX, --max CYCLES";
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let (mut words, mut out, mut max) = (vec![], None, 2_000_000_000u64);
    let mut o = Options::default();
    let mut target = None;
    let mut core = false;
    let mut args: Vec<&str> = Vec::new();
    let mut i = 0;
    while i < a.len() {
        let next = |i: &mut usize| {
            *i += 1;
            a.get(*i).cloned().unwrap_or_else(|| fail("an option needs a value"))
        };
        match a[i].as_str() {
            "--size" => o.size = 30.0,
            "--plain" => o.search = false,
            "--core" => core = true,
            "--no-inline" => o.inline = Inline::Off,
            "--all-inline" => o.inline = Inline::All,
            "--no-range-checks" => o.range = Range::None,
            "--all-range-checks" => o.range = Range::All,
            "--org" => o.org = Some(u16::from_str_radix(&next(&mut i), 16).unwrap_or_else(|_| fail("bad address"))),
            "--max" => max = next(&mut i).parse().unwrap_or_else(|_| fail("bad number")),
            "--target" => target = Some(project::target(&next(&mut i)).unwrap_or_else(|e| fail(&e))),
            "--" => {
                args = a[i + 1..].iter().map(|a| a.as_str()).collect();
                break;
            }
            "-o" => out = Some(next(&mut i)),
            f if f.starts_with('-') => fail(USAGE),
            f => words.push(f.to_string()),
        }
        i += 1
    }
    let words: Vec<&str> = words.iter().map(|w| w.as_str()).collect();
    let here = || Project::find(Path::new("."), target).unwrap_or_else(|e| fail(&e));
    // The image, its target and its name.
    let image = |file: Option<&&str>| match file {
        Some(f) => {
            let t = target.unwrap_or(&project::TARGETS[0]);
            let n = Path::new(f).file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
            one(f, &o, t).map(|i| (i, t, n))
        }
        None => {
            let p = here();
            p.made(&o).map(|i| (i, p.target, p.set.name.clone()))
        }
    }.unwrap_or_else(|e| fail(&e));
    match &words[..] {
        ["new", name] => {
            project::new(Path::new(name), target.unwrap_or(&project::TARGETS[0])).unwrap_or_else(|e| fail(&e));
            eprintln!("made {name}; try: cd {name}, then ku run")
        }
        ["check", f @ ..] if f.len() < 2 => {
            match f.first() {
                Some(f) => checked(f, &o, target.unwrap_or(&project::TARGETS[0])),
                None => here().check(&o),
            }.unwrap_or_else(|e| fail(&e));
            println!("no mistakes")
        }
        ["judge", f] => {
            let src = std::fs::read_to_string(f).unwrap_or_else(|e| fail(&format!("{f}: {e}")));
            let t = target.unwrap_or(&project::TARGETS[0]);
            let places = modules::Places { dirs: vec![modules::folder(f)], target: t.files, ..Default::default() };
            match modules::load(f, &src, &places).map(|m| ku::judged_for(&m, t.machine())) {
                Ok(j) => {
                    print!("{j}");
                    if core {
                        println!("{}", j.core.unwrap_or_else(|e| format!("outside: {e}")))
                    }
                }
                Err(e) => println!("stops\n-\t{}\t{}\t{}", e.file.as_deref().unwrap_or("-"), e.line, e.msg.replace('\n', " ")),
            }
        }
        ["build", f @ ..] if f.len() < 2 => {
            let (img, t, name) = image(f.first());
            let out = out.map(|o| o.into()).unwrap_or_else(|| {
                if !f.is_empty() {
                    fail("-o is missing")
                }
                let p = here();
                let d = p.dir.join("build");
                std::fs::create_dir_all(&d).unwrap_or_else(|e| fail(&format!("{}: {e}", d.display())));
                d.join(format!("{name}{}", t.ending))
            });
            std::fs::write(&out, img.bytes()).unwrap_or_else(|e| fail(&format!("{}: {e}", out.display())));
            #[cfg(unix)]
            if let Built::Elf(_) = img {
                let how = std::os::unix::fs::PermissionsExt::from_mode(0o755);
                std::fs::set_permissions(&out, how).unwrap_or_else(|e| fail(&format!("{}: {e}", out.display())))
            }
            eprintln!("{}: {img}", out.display())
        }
        ["run", f @ ..] if f.len() < 2 => {
            let (img, t, name) = match f.first() {
                // A finished program for FUZIX.
                Some(p) if !p.ends_with(".ku") => {
                    let b = std::fs::read(p).unwrap_or_else(|e| fail(&format!("{p}: {e}")));
                    (Built::Flat(link::Image::fuzix(b)), project::target("fuzix").unwrap(), p.to_string())
                }
                p => image(p),
            };
            let img = match img {
                Built::Flat(i) => i,
                Built::Elf(i) => {
                    let mut w = netbsd::World::new(netbsd::Disk::Folder(".".into()), b"");
                    (w.echo, w.stdin) = (true, Box::new(std::io::stdin()));
                    args.insert(0, &name);
                    match w.run(&i.elf, &args, &[]).unwrap_or_else(|e| fail(&e)) {
                        netbsd::End::Exit(n) => exit(n as i32),
                        netbsd::End::Signal { signal, pc } => fail(&format!("ended by signal {signal} at ${pc:08x}")),
                    }
                }
            };
            match t.kind {
                Kind::Board if !args.is_empty() => fail("a program for the bare board gets no arguments"),
                Kind::Board => {
                    let (t, c) = ku::run::machine(&img, max).unwrap_or_else(|e| fail(&e));
                    print!("{}", String::from_utf8_lossy(&t));
                    eprintln!("[{} bytes, {c} cycles]", img.code.len())
                }
                _ => {
                    let mut w = World::default();
                    (w.disk, w.live) = (Disk::Folder(".".into()), true);
                    args.insert(0, &name);
                    let e = w.run(&img, None, &args, max).unwrap_or_else(|e| fail(&e));
                    eprintln!("[{} bytes, {} cycles, ended with {}]", img.code.len(), e.cycles, e.b);
                    exit(e.b as i32)
                }
            }
        }
        ["list", f @ ..] if f.len() < 2 => {
            let (img, ..) = image(f.first());
            print!("{}", img.list());
            eprintln!("{:?}", img.sizes())
        }
        ["test"] => {
            let r = here().test(&o).unwrap_or_else(|e| fail(&e));
            let bad = r.iter().filter(|t| !t.1).count();
            for (n, ok, said) in &r {
                println!("{} {n}", if *ok { "ok    " } else { "FAILED" });
                if !ok && !said.is_empty() {
                    println!("       {}", said.trim_end().replace('\n', "\n       "))
                }
            }
            println!("{} tests, {bad} failed", r.len());
            if bad != 0 {
                exit(1)
            }
        }
        ["dis", f] => {
            let c = std::fs::read(f).unwrap_or_else(|e| fail(&format!("{f}: {e}")));
            let mut a = 0x110u16;
            while (a as usize) < 0x100 + c.len() {
                let l = rs6809::ice::disasm::disassemble(&|p| c.get((p as usize).wrapping_sub(0x100)).copied().unwrap_or(0), a);
                println!("{a:04x}  {}", l.text);
                a += (l.len as u16).max(1)
            }
        }
        // For the compiler in self/: what its first stage would write.
        ["tree", f, out] => {
            let src = std::fs::read_to_string(f).unwrap_or_else(|e| fail(&format!("{f}: {e}")));
            let places = modules::Places { dirs: vec![modules::folder(f)], target: target.unwrap_or(&project::TARGETS[0]).files, ..Default::default() };
            let p = modules::load(f, &src, &places).and_then(|m| check(&m)).unwrap_or_else(|e| fail(&e.to_string()));
            std::fs::write(out, ku::irfile::write(&p, &["main".into()])).unwrap_or_else(|e| fail(&format!("{out}: {e}")))
        }
        // Everything that the compiler for FUZIX needs, in one folder.
        // The sources of the compiler for the m68k, and the way back: see src/m68k/own.rs.
        ["own", to] => ku::m68k::own::write(Path::new(env!("CARGO_MANIFEST_DIR")), Path::new(to)).unwrap_or_else(|e| fail(&e)),
        ["own", "from", from] => ku::m68k::own::take(Path::new(env!("CARGO_MANIFEST_DIR")), Path::new(from)).unwrap_or_else(|e| fail(&e)),
        ["kit", to] if target.is_some_and(|t| t.name == "netbsd") => ku::kit68(Path::new(to)).unwrap_or_else(|e| fail(&e)),
        ["kit", to] => ku::kit(Path::new(to)).unwrap_or_else(|e| fail(&e)),
        // What runs it under NitrOS-9 Level 2.
        ["os9", to] => ku::os9::write(Path::new(to)).unwrap_or_else(|e| fail(&e)),
        ["parts", out] if target.is_some_and(|t| t.name == "netbsd") => std::fs::write(out, ku::m68k::parts::file()).unwrap_or_else(|e| fail(&format!("{out}: {e}"))),
        ["parts", out] => std::fs::write(out, ku::parts::file(&ku::parts::ours())).unwrap_or_else(|e| fail(&format!("{out}: {e}"))),
        _ => fail(USAGE),
    }
}
/// A single file, with the files next to it and those of the target.
fn one(file: &str, o: &Options, t: &'static Target) -> Result<Built, String> {
    project::make(&checked(file, o, t)?, o, t)
}
fn checked(file: &str, o: &Options, t: &'static Target) -> Result<Checked, String> {
    let src = std::fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
    let places = modules::Places { dirs: vec![modules::folder(file)], target: t.files, asm: t.asm(), ..Default::default() };
    project::checked(&modules::load(file, &src, &places).map_err(|e| e.to_string())?, o, t)
}
fn fail(m: &str) -> ! {
    eprintln!("{m}");
    exit(1)
}
