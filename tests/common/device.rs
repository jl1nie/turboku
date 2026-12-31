//! What is done to addresses made from numbers stays as it is written (SPEC 3): nothing is
//! left out, done twice or put in another order.
use ku::{fuzix::World, link::Image};

/// What stands in main behind `let d = 0xFE80 as *u8`, and what the device sees: `w` and `r`,
/// the last digit of the address, and what is written. The n-th use reads n.
const CASES: &[(&str, &str)] = &[
    ("d.* = 1\n d.* = 1", "w0=1 w0=1"),
    ("d.* = 1\n d.* = 2", "w0=1 w0=2"),
    ("let a = d.*\n let b = d.*\n print(\"{b}{a}\")", "r0 r0"),
    // Nobody wants the value.
    ("let a = d.*\n d[1] = 7", "r0 w1=7"),
    ("let a = d[1]\n let b = d[0]\n d[2] = a\n d[2] = b", "r1 r0 w2=0 w2=1"),
    // Another variable is no reason to change the order.
    ("let e = 0xFE84 as *u8\n e.* = 1\n d.* = 2\n e.* = 3", "w4=1 w0=2 w4=3"),
    ("while d.* < 3 { }\n d[1] = 9", "r0 r0 r0 r0 w1=9"),
    ("for i in 0..3 { d.* = 5 }", "w0=5 w0=5 w0=5"),
    ("for i in 0..3 { g = d.* }", "r0 r0 r0"),
    ("d.* = d[1] + d[2]", "r1 r2 w0=1"),
    ("d.* += 4", "r0 w0=4"),
    ("d.* |= 128\n d.* &= 1", "r0 w0=128 r0 w0=0"),
    ("if d.* == 0 && d.* == 1 { d[3] = 1 }", "r0 r0 w3=1"),
    ("if d.* == 9 && d.* == 1 { d[3] = 1 }", "r0"),
    ("d.* = 3\n g = 1\n let a = d.*\n g = a\n d[1] = g", "w0=3 r0 w1=1"),
    ("let r = 0xFE80 as *Regs\n r.data = 65\n while r.state & 2 == 0 { }\n r.data = 66", "w1=65 r0 r0 w1=66"),
    ("put(d, 1)\n put(d, 1)", "w0=1 w0=1"),
    ("port.* = 1\n port.* = 2\n let a = port.*", "w8=1 w8=2 r8"),
    ("port[1] = 1\n let a = port[1]\n let b = port[1]", "w9=1 r9 r9"),
    ("regs.data = 1\n let a = regs.data\n let b = regs.state", "w1=1 r1 r0"),
    ("let p = port\n p.* = 1\n let a = p.*", "w8=1 r8"),
    ("port.* = 0\n port[g] = 0\n d[2] = 0", "w8=0 w8=0 w2=0"),
    ("look(d)", "r0"),
    ("put(d, 0)", "w0=0"),
    ("wipe(d, 3)", "w0=0 w1=0 w2=0"),
    ("wait(d)", "r0 r0 r0 r0"),
    ("look(port + 1)", "r9"),
    ("let a = regs.data * 0 + 1\n g = a", "r1"),
    ("let a = d.* * 0\n d[1] = a", "r0 w1=0"),
];
pub fn check(name: &str, compile: impl Fn(&str) -> Result<Image, String>) {
    let mut bad = vec![];
    for (body, want) in CASES {
        let plain = !body.contains(['*', '[', '.']);
        let (open, close) = if plain { ("", "") } else { ("unsafe {", "}") };
        let src = format!("struct Regs {{ state: u8, data: u8 }}\nvar g: u8\nlet port = 0xFE88 as *u8\nfn put(p: *u8, n: u8) {{ unsafe {{ p.* = n }} }}\nlet regs = 0xFE80 as *Regs\nfn look(p: *u8) {{ let a = unsafe {{ p.* }} }}\nfn wipe(p: *u8, n: u8) {{ for i in 0..n {{ unsafe {{ p[i] = 0 }} }} }}\nfn wait(p: *u8) {{ while unsafe {{ p.* < 3 }} {{ }} }}\nfn main() {{ let d = 0xFE80 as *u8\n {open} {body}\n{close} }}\n");
        let i = compile(&src).unwrap_or_else(|e| panic!("{body}: {e}"));
        let mut w = World { device: Some(vec![]), ..World::default() };
        w.run(&i, None, &["x"], 1_000_000).unwrap_or_else(|e| panic!("{name}: {body}: {e}"));
        let got: Vec<_> = w.device.unwrap().iter().map(|&(a, v, write)| if write { format!("w{:x}={v}", a & 15) } else { format!("r{:x}", a & 15) }).collect();
        if got.join(" ") != *want { bad.push(format!("{name}: {body}\n  wanted {want}\n  got    {}", got.join(" "))) }
    }
    assert!(bad.is_empty(), "{}", bad.join("\n"))
}
