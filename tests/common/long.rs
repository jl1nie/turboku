//! Random programs with 32-bit integers, worked out in Rust at the same time.
struct R(u64);
impl R {
    fn n(&mut self, n: u64) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 20) % n) as usize
    }
}
/// a, b (u32), c, d (i32) are variables of the function, k (u16), l (i16), m (u8), n (i8) too.
struct M { r: R, a: u32, b: u32, c: i32, d: i32, k: u16, l: i16, m: u8, n: i8, g: u32, h: i32, arr: [u32; 4], v: u32, w: i32 }
const SOME: [u32; 14] = [0, 1, 2, 3, 7, 255, 256, 65535, 65536, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff, 0x1234_5678, 0xdead_beef];
impl M {
    fn u(&mut self, d: u32) -> (String, u32) {
        let j = self.r.n(4);
        match if d == 0 { self.r.n(7) } else { self.r.n(26) } {
            0 => { let x = SOME[self.r.n(14)]; (format!("u32({x})"), x) }
            1 => ("a".into(), self.a),
            2 => ("b".into(), self.b),
            3 => ("g".into(), self.g),
            4 => (format!("arr[{j}]"), self.arr[j]),
            5 => ("s.v".into(), self.v),
            6 => ("u32(k)".into(), self.k as u32),
            7 => ("u32(m)".into(), self.m as u32),
            8 => { let (s, x) = self.i(d - 1); (format!("u32({s})"), x as u32) }
            9 | 10 => { let ((s, x), (t, y)) = (self.u(d - 1), self.u(d - 1)); (format!("({s} + {t})"), x.wrapping_add(y)) }
            11 | 12 => { let ((s, x), (t, y)) = (self.u(d - 1), self.u(d - 1)); (format!("({s} - {t})"), x.wrapping_sub(y)) }
            13 => { let ((s, x), (t, y)) = (self.u(d - 1), self.u(d - 1)); (format!("({s} * {t})"), x.wrapping_mul(y)) }
            14 => { let ((s, x), (t, y)) = (self.u(d - 1), self.u(d - 1)); (format!("({s} / ({t} | 1))"), x / (y | 1)) }
            15 => { let ((s, x), (t, y)) = (self.u(d - 1), self.u(d - 1)); (format!("({s} % ({t} | 1))"), x % (y | 1)) }
            16 => { let ((s, x), (t, y)) = (self.u(d - 1), self.u(d - 1)); (format!("({s} & {t})"), x & y) }
            17 => { let ((s, x), (t, y)) = (self.u(d - 1), self.u(d - 1)); (format!("({s} | {t})"), x | y) }
            18 => { let ((s, x), (t, y)) = (self.u(d - 1), self.u(d - 1)); (format!("({s} ^ {t})"), x ^ y) }
            19 => { let (s, x) = self.u(d - 1); (format!("(~{s})"), !x) }
            20 => { let (s, x) = self.u(d - 1); let n = self.r.n(32); (format!("({s} << {n})"), x << n) }
            21 => { let (s, x) = self.u(d - 1); let n = self.r.n(32); (format!("({s} >> {n})"), x >> n) }
            22 => { let (s, x) = self.u(d - 1); let n = self.m & 31; if self.r.n(2) == 0 { (format!("({s} << (m & 31))"), x << n) } else { (format!("({s} >> (m & 31))"), x >> n) } }
            23 => { let (s, x) = self.u(d - 1); (format!("id({s})"), x) }
            24 => { let ((s, x), (t, y)) = (self.u(d - 1), self.i(d - 1)); (format!("mix({s}, k, {t})"), (x ^ self.k as u32).wrapping_add(y as u32)) }
            _ => (format!("(u32(k) * u32({j}))"), self.k as u32 * j as u32),
        }
    }
    fn i(&mut self, d: u32) -> (String, i32) {
        match if d == 0 { self.r.n(6) } else { self.r.n(17) } {
            0 => { let x = SOME[self.r.n(14)] as i32; if x == i32::MIN { ("(-2147483647 - 1)".into(), x) } else { (format!("i32({x})"), x) } }
            1 => ("c".into(), self.c),
            2 => ("d".into(), self.d),
            3 => ("h".into(), self.h),
            4 => ("s.w".into(), self.w),
            5 => ("i32(l)".into(), self.l as i32),
            6 => ("i32(n)".into(), self.n as i32),
            7 => { let (s, x) = self.u(d - 1); (format!("i32({s})"), x as i32) }
            8 => { let ((s, x), (t, y)) = (self.i(d - 1), self.i(d - 1)); (format!("({s} + {t})"), x.wrapping_add(y)) }
            9 => { let ((s, x), (t, y)) = (self.i(d - 1), self.i(d - 1)); (format!("({s} - {t})"), x.wrapping_sub(y)) }
            10 => { let ((s, x), (t, y)) = (self.i(d - 1), self.i(d - 1)); (format!("({s} * {t})"), x.wrapping_mul(y)) }
            11 => { let ((s, x), (t, y)) = (self.i(d - 1), self.i(d - 1)); (format!("({s} / ({t} | 1))"), x.wrapping_div(y | 1)) }
            12 => { let ((s, x), (t, y)) = (self.i(d - 1), self.i(d - 1)); (format!("({s} % ({t} | 1))"), x.wrapping_rem(y | 1)) }
            13 => { let (s, x) = self.i(d - 1); let n = self.r.n(32); (format!("({s} >> {n})"), x >> n) }
            14 => { let (s, x) = self.i(d - 1); (format!("neg({s})"), x.wrapping_neg()) }
            15 => { let ((s, x), (t, y)) = (self.i(d - 1), self.i(d - 1)); (format!("bh({s}, {t})"), x.min(y)) }
            _ => ("(i32(l) * i32(l))".into(), self.l as i32 * self.l as i32),
        }
    }
    fn cond(&mut self) -> (String, bool) {
        let o = self.r.n(6);
        let op = ["==", "!=", "<", "<=", ">", ">="][o];
        let by = |c: std::cmp::Ordering| [c.is_eq(), c.is_ne(), c.is_lt(), c.is_le(), c.is_gt(), c.is_ge()][o];
        if self.r.n(2) == 0 {
            let ((s, x), (t, y)) = (self.u(1), self.u(1));
            (format!("{s} {op} {t}"), by(x.cmp(&y)))
        } else {
            let ((s, x), (t, y)) = (self.i(1), self.i(1));
            (format!("{s} {op} {t}"), by(x.cmp(&y)))
        }
    }
    fn stmt(&mut self) -> String {
        let j = self.r.n(4);
        match self.r.n(17) {
            0 | 1 => { let (s, x) = self.u(3); self.a = x; format!("a = {s}") }
            2 => { let (s, x) = self.u(3); self.b = x; format!("b = {s}") }
            3 => { let (s, x) = self.i(3); self.c = x; format!("c = {s}") }
            4 => { let (s, x) = self.i(3); self.d = x; format!("d = {s}") }
            5 => { let (s, x) = self.u(2); self.g = x; format!("g = {s}") }
            6 => { let (s, x) = self.i(2); self.h = x; format!("h = {s}") }
            7 => { let (s, x) = self.u(2); self.arr[j] = x; format!("arr[{j}] = {s}") }
            8 => { let (s, x) = self.u(2); self.v = x; format!("s.v = {s}") }
            9 => { let (s, x) = self.i(2); self.w = x; format!("s.w = {s}") }
            10 => { let (s, x) = self.u(2); self.k = (x >> 5) as u16; format!("k = u16({s} >> 5)") }
            11 => { let (s, x) = self.i(2); (self.l, self.n) = (x as i16, x as i8); format!("l = i16({s})\n n = i8(l)") }
            12 => { let (s, x) = self.u(2); self.g = self.g.wrapping_add(x); format!("g += {s}") }
            13 => { let (s, x) = self.u(2); self.arr[j] = self.arr[j].wrapping_sub(x); format!("arr[u8({j})] -= {s}") }
            14 => { self.a = self.a.wrapping_add(3); self.b = self.a; "b = bump(&mut a)".into() }
            _ => {
                let (s, x) = self.cond();
                let (t, y) = self.u(1);
                if x { self.b = self.b.wrapping_add(y) } else { self.m = self.m.wrapping_add(1) }
                format!("if {s} {{ b += {t} }} else {{ m += 1 }}")
            }
        }
    }
}
/// A program whose f leaves a number in g, and that number.
pub fn program(pre: &str, seed: u64) -> (String, u32) {
    let mut m = M {
        r: R(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1), a: 123456789, b: 7, c: -100000, d: 40, k: 50000, l: -300, m: 9, n: -5,
        g: 0, h: 0, arr: [0; 4], v: 0, w: 0,
    };
    let b: Vec<String> = (0..7).map(|_| m.stmt()).collect();
    let want = [m.a, m.b, m.c as u32, m.d as u32, m.k as u32, m.l as u32, m.m as u32, m.g, m.h as u32, m.arr[0], m.arr[1], m.arr[2], m.arr[3], m.v, m.w as u32]
        .iter().fold(0u32, |h, x| h.wrapping_mul(31).wrapping_add(*x));
    let sum = ["a", "b", "u32(c)", "u32(d)", "u32(k)", "u32(l)", "u32(m)", "g", "u32(h)", "arr[0]", "arr[1]", "arr[2]", "arr[3]", "s.v", "u32(s.w)"]
        .iter().map(|x| format!(" q = q * 31 + {x}\n")).collect::<String>();
    let src = format!("{pre}fn f() {{ var a: u32 = 123456789\n var b: u32 = 7\n var c: i32 = -100000\n var d: i32 = 40\n var k: u16 = 50000\n var l: i16 = -300\n var m: u8 = 9\n var n: i8 = -5\n {}\n var q: u32 = 0\n{sum} g = q }}", b.join("\n "));
    (src, want)
}
