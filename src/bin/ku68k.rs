//! Run a NetBSD/m68k program: see `ku::m68k::run`.
use ku::m68k::run::{Disk, End, World};
use std::process::ExitCode;

const HELP: &str = "ku68k [-r DIR] [-t SECONDS] [--tty] [-e NAME=VALUE] PROGRAM [ARGUMENT...]
  -r DIR  DIR is the root the program sees, and PROGRAM is a path inside it. Without -r
          PROGRAM is a file of this PC and the program's files are in memory.
Needs qemu-m68k (QEMU's user mode). KU68K_TRACE=1 lists the system calls.";

fn run() -> Result<End, String> {
    let mut args = std::env::args().skip(1).peekable();
    let (mut root, mut env, mut time, mut tty) = (None, vec![], 600, false);
    while let Some(a) = args.next_if(|a| a.starts_with('-')) {
        let mut value = || args.next().ok_or(HELP);
        match a.as_str() {
            "-r" => root = Some(value()?),
            "-t" => time = value()?.parse().map_err(|_| HELP)?,
            "-e" => env.push(value()?),
            "--tty" => tty = true,
            _ => return Err(HELP.into()),
        }
    }
    let argv: Vec<String> = args.collect();
    let name = argv.first().ok_or(HELP)?;
    let path = match &root {
        Some(r) => std::path::Path::new(r).join(name.trim_start_matches('/')),
        None => name.into(),
    };
    let image = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let disk = root.map_or_else(|| Disk::Memory(Default::default()), |r| Disk::Folder(r.into()));
    let mut w = World::new(disk, b"");
    w.stdin = Box::new(std::io::stdin());
    (w.echo, w.tty, w.timeout) = (true, tty, std::time::Duration::from_secs(time));
    let argv: Vec<&str> = argv.iter().map(String::as_str).collect();
    let env: Vec<&str> = env.iter().map(String::as_str).collect();
    w.run(&image, &argv, &env)
}

fn main() -> ExitCode {
    match run() {
        Ok(End::Exit(n)) => n.into(),
        Ok(End::Signal { signal, pc }) => {
            eprintln!("ku68k: killed by signal {signal} at {pc:#010x}");
            (128 + signal as u8).into()
        }
        Err(e) => {
            eprintln!("ku68k: {e}");
            125.into()
        }
    }
}
