D='''fn dirty() -> u8 { var b: [160]u8
 var i = 0 as u16
 while i < 160 { b[i] = 201
 i += 1 }
 return b[i - 1] }
fn see(s: []u8) { print("{s.len}:{s[0]} ") }
'''
E={}
E['plain enum never set']=D+'''enum C { X, Y, Z, U, V, W, T, R }
fn f(k: u16) { var a: [8]C
 match a[k] { C.X => print("X"), C.Y => print("Y"), C.Z => print("Z"), C.U => print("U"), C.V => print("V"), C.W => print("W"), C.T => print("T"), C.R => print("R") }
 let n = a[k] as u8
 print("{n} ") }
fn main() { let d = dirty()
 f(1) }
'''
E['enum of numbers never set']=D+'''enum C { X(u8), Y(u16), Z(u8), U(u8), V(u8), W, T, R }
fn f(k: u16) { var a: [8]C
 match a[k] { C.X(n) => print("X{n}"), C.Y(n) => print("Y{n}"), C.Z(n) => print("Z"), C.U(n) => print("U"), C.V(n) => print("V"), C.W => print("W"), C.T => print("T"), C.R => print("R") } }
fn main() { let d = dirty()
 f(1) }
'''
E['struct with bool never set']=D+'''struct S { b: bool, n: u8 }
let t: [2]u8 = [5, 6]
fn f(k: u16) { var a: [8]S
 print("{t[a[k].b as u8]} {a[k].b} ") }
fn main() { let d = dirty()
 f(1) }
'''
E['bool as an index never set']=D+'''let t: [2]u8 = [5, 6]
fn f(k: u16) { var a: [8]bool
 print("{t[a[k] as u8]} ") }
fn main() { let d = dirty()
 f(1) }
'''
E['plain variable never set']=D+'''enum C { X, Y, Z }
fn f(k: u16) { var a: C
 var b: bool
 if k > 9 { a = C.Y
 b = true }
 match a { C.X => print("X"), C.Y => print("Y"), C.Z => print("Z") }
 print("{b}") }
fn main() { let d = dirty()
 f(1) }
'''
E['struct never set']=D+'''struct S { c: C, b: bool, n: u8 }
enum C { X, Y, Z }
fn f(k: u16) { var a: S
 match a.c { C.X => print("X"), C.Y => print("Y"), C.Z => print("Z") }
 print("{a.b}{a.n}") }
fn main() { let d = dirty()
 f(1) }
'''
E['write by a slice never set']=D+'''var g: [2000]u8
fn f(k: u16) { var a: [3][]mut u8
 let s = a[k]
 print("{s.len} ")
 s[5] = 1 }
fn main() { let d = dirty()
 f(1) }
'''
E['function never set']=D+'''fn f(k: u16) { var a: [3]fn()
 a[k]() }
fn main() { let d = dirty()
 f(1) }
'''
E['memory too much']='''use os
var g: [20]u8
fn main() { let m = os.memory(65000)
 print("{m.len} ") }
'''
E['memory little left']='''use os
fn f(n: u16) -> u16 { var a: [20]u8
 a[n & 15] = n as u8
 if n == 0 { return 0 }
 return f(n - 1) + a[n & 15] as u16 }
fn main() { let m = os.memory(300)
 var i = 0 as u16
 let k = m.len - 100
 print("{m.len} {m[k]} ")
 let r = f(100)
 print("{r} {m[k]}") }
'''
E['cut below']='''fn f(s: []u8, k: u16) -> u8 { return s[k - 1] }
fn main() { print("{f("abc", 0)}") }
'''
E['index of a wide number']='''fn f(s: []u8, k: u32) -> u8 { return s[k] }
fn main() { print("{f("abc", 65537)}") }
'''
E['index times two']='''var g: [100]u16
fn f(k: u16) -> u16 { return g[k * 2] }
fn main() { g[0] = 5
 print("{f(32768)} ") }
'''
E['negative index']='''fn f(s: []u8, k: i8) -> u8 { return s[k] }
fn main() { print("{f("abc", -1)}") }
'''
for n,t in E.items(): open('p_'+n.replace(' ','_')+'.ku','w').write(t)
