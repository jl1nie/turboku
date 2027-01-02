//! Programs that share something with interrupts, and a machine on which one comes wherever it is asked for.
use ku::link::Image;
use rs6809::{Cpu, Machine};

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum When {
    Never,
    /// Once, when so many have run with interrupts on.
    At(u64),
    /// After so many again and again.
    Each(u64),
}
/// What it writes, how many interrupts came, and how many could have. `both`: a FIRQ comes right into each IRQ.
pub fn run(i: &Image, when: When, both: bool) -> Result<(String, u64, u64), String> {
    let null = std::fs::File::open("/dev/null").unwrap();
    let mut m = Machine::multicomp(&[0u8; 8192], null).unwrap();
    use rs6809::Bus;
    m.write(0xffde, 0x80);
    for (n, b) in i.code.iter().enumerate() {
        m.write(i.org + n as u16, *b)
    }
    let mut cpu = Cpu::default();
    (cpu.s, cpu.pc, cpu.cc) = (0xfe00, i.org, 0x50);
    let (irq, firq) = (i.syms.contains_key("irq"), i.syms.contains_key("firq"));
    let (mut n, mut came) = (0u64, 0);
    let mut left = 60_000_000u64;
    // What has no function for it stays off.
    let off = if irq { 0x10 } else { 0x40 };
    let end = i.syms.get("end.").copied().unwrap_or(i.bss.0 + i.bss.1);
    let mut low = cpu.s;
    while cpu.pc != i.syms["halt."] {
        // Inside of one the other bit is off too.
        if cpu.cc & off == 0 {
            if match when { When::Never => false, When::At(k) => k == n, When::Each(k) => n % k == k - 1 } {
                came += 1;
                let one = irq && (!firq || both || came % 2 == 0);
                cpu.interrupt(&mut m, one, firq && !one, false);
                // Right behind an IRQ a FIRQ still comes through.
                if both && one && firq {
                    cpu.interrupt(&mut m, false, true, false);
                }
            }
            n += 1
        }
        low = low.min(cpu.s);
        // See stack.rs.
        if cpu.s < end { return Err(format!("the stack has run into the variables, pc ${:04x}", cpu.pc)) }
        cpu.step(&mut m).map_err(|e| e.to_string())?;
        left -= 1;
        if left == 0 {
            return Err(format!("no end, pc ${:04x}", cpu.pc));
        }
    }
    if cpu.s != 0xfe00 {
        return Err(format!("the stack ends at ${:04x}", cpu.s));
    }
    let used = 0xfe00 - low as i32;
    if i.stack.main != 0 && i.stack.ask.is_empty() && used > i.stack.main { return Err(format!("{used} bytes of stack and not {}", i.stack.main)) }
    Ok((String::from_utf8_lossy(&m.serial(0).unwrap().tx).into_owned(), came, n))
}

/// Name, program, and what it has to write wherever interrupts come.
pub const SHARED: [(&str, &str, &str); 3] = [
    // Four bytes that belong together are never seen half written, from either side, and no step of a count is lost.
    ("together", "
enum Two { Small(u8), Large(u16, u16) }
struct All { a: u32, b: u32, c: Two }
atomic var all: All
atomic var bad: u8
atomic var came: u16
atomic var steps: u16
interrupt fn look(x: &All) -> bool {
    if x.a != x.b { return false }
    return match x.c { Small(n) => u32(n) == x.a, Large(p, q) => p == q && u32(p) == x.a }
}
interrupt fn set(x: &mut All, n: u16) {
    x.a = u32(n)
    x.b = u32(n)
    x.c = if n < 256 { Small(u8(n)) } else { Large(n, n) }
}
interrupt fn irq() {
    if !look(&all) { bad += 1 }
    came += 1
    steps += 1
    set(&mut all, came * 300)
}
fn main() {
    for i in 1..5 {
        atomic { set(&mut all, i * 70) }
        if !atomic { look(&all) } { atomic { bad += 1 } }
        atomic { steps += 1 }
    }
    if atomic { steps == came + 4 } && atomic { bad } == 0 { print(\"well\") } else { print(\"bad\") }
}
", "well"),
    // A text goes from the interrupt to the program through a list: nothing is lost, doubled or out of order.
    ("list", "
atomic var keys: [..4]u8
atomic var next: u8
interrupt fn irq() { if next < 6 && keys.push('a' + next) { next += 1 } }
fn take() -> Option<u8> { atomic {
    if keys.len == 0 { return None }
    let c = keys[0]
    for i in 1..keys.len { keys[i - 1] = keys[i] }
    let _ = keys.pop()
    return Some(c)
} }
fn main() {
    var want: u8 = 'a'
    for i in 0..9 { if let Some(c) = take() { if c != want { print(\"bad {c:c}\") }
        want += 1 } }
    print(\"{u8(0)}\")
}
", "0"),
    // What has an owner goes from one side to the other, and is closed once.
    ("owners", "
own struct Key { n: u8 } drop close
atomic var open: u8
atomic var room: Option<Key>
interrupt fn close(k: Key) { let Key(_) = k
    atomic { open -= 1 } }
interrupt fn make(n: u8) -> Key { atomic { open += 1 }
    return Key(n) }
interrupt fn irq() { let old = replace(&mut room, Some(make(1))) }
fn main() {
    for i in 0..3 {
        let k = atomic { replace(&mut room, None) }
        let old = atomic { replace(&mut room, Some(make(2))) }
    }
    atomic { room = None
        if open != 0 { print(\"bad {open}\") } }
    print(\"end\")
}
", "end"),
];
const HANDLERS: [&str; 3] = [
    "interrupt fn irq() { busy$(3) }",
    "interrupt fn firq() { busy$(5) }",
    "interrupt fn irq() { busy$(3) } interrupt fn firq() { busy$(5) }",
];
/// It uses all registers and the routines for what the processor cannot do.
const BUSY: &str = "atomic var n$: u32 atomic var t$: [5]u16 interrupt fn busy$(k: u8) { atomic { n$ = n$ * 7 + u32(k) let i = u8(n$ % 5) t$[i] = t$[(i + 2) % 5] * 31 + u16(n$ / 9) % 77 } }";
/// A program that knows nothing of interrupts, and functions for them that work hard.
pub fn busy(src: &str, k: usize) -> String {
    format!("{src}\n{}", format!("{BUSY}; {}", HANDLERS[k % 3]).replace(" interrupt fn", "; interrupt fn").replace(" atomic var", "; atomic var").replace(" let i", "; let i").replace(" t$[i] =", "; t$[i] =").replace('$', "_of_it"))
}
