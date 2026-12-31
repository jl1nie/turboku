D='''fn dirty() -> u8 { var b: [120]u8
 var i = 0 as u16
 while i < 120 { b[i] = 85
 i += 1 }
 return b[i - 1] }
fn see(s: []u8) { print("{s.len}:{s[0]} ") }
'''
E={}
E['enum in an array never set']=D+'''enum Q { A([]u8), B(u16) }
fn f(k: u16) { var a: [3]Q
 if k > 9 { a[0] = Q.B(1) }
 match a[k] { Q.A(s) => see(s), Q.B(n) => print("n{n} ") } }
fn main() { let d = dirty()
 f(1) }
'''
E['option in an array never set']=D+'''fn f(k: u16) { var a: [3]Option<[]u8>
 if let Some(s) = a[k] { see(s) } else { print("none ") } }
fn main() { let d = dirty()
 f(1) }
'''
E['slice in a struct in an array never set']=D+'''struct S { n: u8, s: []u8 }
fn f(k: u16) { var a: [3]S
 print("{a[k].s.len} ") }
fn main() { let d = dirty()
 f(1) }
'''
E['slice in an array never set']=D+'''fn f(k: u16) { var a: [3][]u8
 print("{a[k].len} ") }
fn main() { let d = dirty()
 f(1) }
'''
E['bool in an array never set']=D+'''fn f(k: u16) { var a: [3]bool
 let i = a[k] as u8
 print("{i} {a[k]} ") }
fn main() { let d = dirty()
 f(1) }
'''
E['owner in an array never set']=D+'''own struct O { n: u16 } drop fo
fn fo(o: O) { let O(n) = o
 print("gone{n} ") }
fn f(k: u16) { var a: [3]O
 if k > 9 { a[0] = O(1) } }
fn main() { let d = dirty()
 f(1) }
'''
E['node field never set']='''fn main() { print("-") }
'''
E['global enum before it is set']='''enum Q { A([]u8), B(u16) }
var g: Q
fn main() { match g { Q.A(s) => print("A{s.len} "), Q.B(n) => print("B{n} ") } }
'''
E['number out of an enum by as']='''enum C { X, Y }
fn main() { let n = 7 as u8
 let c = n as C
 match c { C.X => print("X"), C.Y => print("Y") } }
'''
E['bool from a number']='''fn main() { let n = 7 as u8
 let b = n as bool
 print("{b}") }
'''
E['pointer in an ordinary file']='''fn main() { let p = 5 as *u8
 p.* = 1 }
'''
E['return a view of a local']='''fn f() -> []u8 { var a: [3]u8
 return a[..] }
fn main() { print("{f().len}") }
'''
E['shift too far']='''fn f(n: u8, k: u8) -> u8 { return n << k }
fn main() { print("{f(1, 200)} {f(1, 8)}") }
'''
E['divide by nothing']='''fn f(n: u16, k: u16) -> u16 { return n / k }
fn main() { print("{f(5, 0)} ") }
'''
E['minus one signed divide']='''fn f(n: i16, k: i16) -> i16 { return n / k }
fn main() { print("{f(-32768, -1)} ") }
'''
E['list from a wrong length']='''fn main() { var l: [..3]u8 = []
 var i = 0 as u8
 while i < 9 { let ok = l.push(i)
 i += 1 }
 print("{l.len} ")
 let x = l.pop()
 l.clear()
 let y = l.pop()
 print("{l.len}") }
'''
E['match on a number with no way']='''fn f(n: u8) -> u8 { match n { 0 => return 1
 1 => return 2 } }
fn main() { print("{f(9)}") }
'''
E['no result']='''fn f(n: u8) -> u16 { if n > 3 { return 1 } }
fn main() { print("{f(1)}") }
'''
E['function in a table over its end']='''fn a() { print("a") }
let t: [2]fn() = [a, a]
fn f(k: u16) { t[k]() }
fn main() { f(2) }
'''
E['main again']='''fn main() { main() }
'''
for n,t in E.items(): open('p_'+n.replace(' ','_')+'.ku','w').write(t)
