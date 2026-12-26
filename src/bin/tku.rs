//! TurboKu on this computer: the program for FUZIX, in a terminal of 80 by 24 or more.
//!
//!     cargo run --release --bin tku [FILE.ku]
//!
//! It sees the files of the folder at hand. The compiler that it starts is the one for FUZIX
//! too, so everything takes as many steps as there, though not as long.
use ku::fuzix::{Disk, Tty, World};
use ku::link::Image;
use ku::{codegen, project};
use std::io::{IsTerminal, Read};
use std::path::Path;
use std::process::{Command, Stdio, exit};

fn stty(args: &[&str]) -> Option<String> {
    let o = Command::new("stty").args(args).stdin(Stdio::inherit()).output().ok()?;
    o.status.success().then(|| String::from_utf8_lossy(&o.stdout).trim().to_string())
}
fn fail(e: &str) -> ! {
    eprintln!("{e}");
    exit(1)
}
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let home = Path::new(env!("CARGO_MANIFEST_DIR"));
    let o = codegen::Options { inline: codegen::Inline::Off, size: 30.0, ..Default::default() };
    let image = project::Project::open(&home.join("tku")).and_then(|p| p.build(&o)).unwrap_or_else(|e| fail(&e));
    if !std::io::stdin().is_terminal() || !std::io::stdout().is_terminal() {
        fail("tku needs a terminal")
    }
    let Some(before) = stty(&["-g"]) else { fail("tku needs stty, as on Linux and macOS") };
    // The compiler is made once for each build of this program.
    let made = std::env::current_exe().and_then(|p| p.metadata()).and_then(|m| m.modified()).ok().and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok()).map_or(0, |d| d.as_secs());
    let kit = std::env::temp_dir().join(format!("tku-kit-{made}"));
    if !kit.join("ready").exists() {
        eprintln!("Making the compiler for the first time ...");
        ku::kit(&kit).and_then(|_| std::fs::write(kit.join("ready"), "").map_err(|e| e.to_string())).unwrap_or_else(|e| fail(&e))
    }
    let mut w = World { disk: Disk::Folder(".".into()), lib: Some(kit.clone()), ..World::default() };
    let (to, from) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let mut b = [0; 64];
        while let Ok(n @ 1..) = std::io::stdin().read(&mut b) {
            if to.send(b[..n].to_vec()).is_err() {
                break;
            }
        }
    });
    let mut t = Tty::new(&[]);
    t.real = Some(from);
    w.tty = Some(t);
    stty(&["raw", "-echo"]);
    let mut a = vec!["tku"];
    a.extend(args.iter().map(|s| &s[..]));
    let r = w.run(&Image::fuzix(image.code), None, &a, u64::MAX);
    stty(&[&before]);
    println!();
    match r {
        Ok(e) => exit(e.b as i32),
        Err(e) => fail(&e),
    }
}
