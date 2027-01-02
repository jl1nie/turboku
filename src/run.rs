//! Run images in rs6809.
use crate::codegen::Pass;
use crate::link::Image;
use rs6809::{Bus, Cpu, Machine};

/// 64 KB of plain memory.
pub struct Ram(pub Box<[u8; 65536]>);
impl Default for Ram {
    fn default() -> Self {
        Ram(Box::new([0; 65536]))
    }
}
impl Bus for Ram {
    fn read(&mut self, a: u16) -> u8 {
        self.0[a as usize]
    }
    fn write(&mut self, a: u16, v: u8) {
        self.0[a as usize] = v
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Stats {
    pub ret: u16,
    pub cycles: u64,
    pub instructions: u64,
}
const RETURN: u16 = 0xfff0;
/// Run from `pc` until it returns; D, X and the stack are as given.
pub fn run_at(m: &mut Ram, cpu: &mut Cpu, pc: u16) -> Result<(u64, u64), String> {
    cpu.pc = pc;
    cpu.s = cpu.s.wrapping_sub(2);
    m.write16(cpu.s, RETURN);
    let s = cpu.s;
    let (start, mut n) = (cpu.cycles, 0);
    while cpu.pc != RETURN {
        cpu.step(m).map_err(|e| e.to_string())?;
        n += 1;
        if n > 200_000_000 {
            return Err(format!("no end after {n} instructions, pc ${:04x}", cpu.pc));
        }
    }
    if cpu.s != s.wrapping_add(2) {
        return Err(format!("stack is off by {}", cpu.s.wrapping_sub(s.wrapping_add(2)) as i16));
    }
    Ok((cpu.cycles - start, n))
}
/// Load an image and call one of its functions, checking that Y and U survive.
pub fn call(i: &Image, m: &mut Ram, f: &str, args: &[u16]) -> Result<Stats, String> {
    let abi = i.abis.get(f).ok_or(format!("no function {f}"))?;
    let mut cpu = Cpu::default();
    (cpu.s, cpu.y, cpu.u, cpu.x) = (0xfe00, 0x5a5a, 0xa5a5, 0xdead);
    for (a, (w, p)) in args.iter().zip(&abi.args).rev() {
        if *p == Pass::Stack {
            cpu.s -= *w as u16;
            if *w == 1 { m.write(cpu.s, *a as u8) } else { m.write16(cpu.s, *a) }
        }
    }
    let s = cpu.s;
    // Garbage where the callee must not look.
    cpu.a = 0xee;
    for (a, (_, p)) in args.iter().zip(&abi.args) {
        match p {
            Pass::B => cpu.b = *a as u8,
            Pass::D => cpu.set_d(*a),
            Pass::X => cpu.x = *a,
            Pass::Stack | Pass::Target | Pass::Env => (),
        }
    }
    let (cycles, instructions) = run_at(m, &mut cpu, i.syms[f])?;
    if (cpu.y, cpu.u, cpu.s) != (0x5a5a, 0xa5a5, s) {
        return Err(format!("{f} changed Y, U or S"));
    }
    let ret = if abi.ret_ptr { cpu.x } else if abi.ret_w == 1 { cpu.b as u16 } else { cpu.d() };
    Ok(Stats { ret, cycles, instructions })
}
pub fn load(i: &Image) -> Ram {
    let mut m = Ram::default();
    m.0[i.org as usize..i.org as usize + i.code.len()].copy_from_slice(&i.code);
    m
}
pub struct End {
    pub said: Vec<u8>,
    pub cycles: u64,
    pub b: u8,
    /// It stopped itself.
    pub halted: bool,
}
/// Run a program with `main` on rs6809's Multicomp machine; the console is the ACIA at $FFD0.
pub fn machine(i: &Image, max: u64) -> Result<(Vec<u8>, u64), String> {
    machine_at(i, None, max).map(|e| (e.said, e.cycles))
}
/// The whole program, or one function without arguments.
pub fn machine_at(i: &Image, f: Option<&str>, max: u64) -> Result<End, String> {
    // A boot ROM that copies the image is what a board would do; here it is loaded directly.
    let null = std::fs::File::open("/dev/null").map_err(|e| e.to_string())?;
    let mut m = Machine::multicomp(&[0u8; 8192], null).map_err(|e| e.to_string())?;
    // The mapper's top bit switches the ROM off.
    m.write(0xffde, 0x80);
    for (n, b) in i.code.iter().enumerate() {
        m.write(i.org + n as u16, *b)
    }
    let mut cpu = Cpu::default();
    cpu.s = 0xfe00;
    let stop = i.syms["halt."];
    let halt = match f {
        None => {
            cpu.pc = i.org;
            stop
        }
        Some(f) => {
            for a in 0..i.bss.1 {
                m.write(i.bss.0 + a, 0)
            }
            // It returns to address 0, where nothing is.
            cpu.s -= 2;
            m.write(cpu.s, 0);
            m.write(cpu.s + 1, 0);
            cpu.pc = i.syms[f];
            0
        }
    };
    cpu.cc = 0x50;
    let end = i.bss.0 + i.bss.1;
    while cpu.pc != halt && cpu.pc != stop {
        m.step(&mut cpu).map_err(|e| e.to_string())?;
        if cpu.s < end {
            return Err(format!("the stack has run into what is below it, pc ${:04x}, s ${:04x}", cpu.pc, cpu.s));
        }
        if cpu.cycles > max {
            return Err(format!("no end after {max} cycles, pc ${:04x}", cpu.pc));
        }
    }
    let said = m.serial(0).map(|a| a.tx.clone()).unwrap_or_default();
    Ok(End { said, cycles: cpu.cycles, b: cpu.b, halted: f.is_some() && cpu.pc == stop })
}
