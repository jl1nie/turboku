E={}
E['format small']='''fn main() { var b: [4]u8
 let s = format(&mut b, "{12345}")
 print("{s}") }
'''
E['copy too long']='''use mem
fn main() { var b: [4]u8
 var g: [2]u8
 mem.copy(&mut b, "abcdefgh")
 print("{b[3]} {g[0]}") }
'''
E['copy too short']='''use mem
fn main() { var b: [4]u8
 mem.copy(&mut b, "ab")
 print("{b[3]}") }
'''
E['move out']='''use mem
fn f(k: usize) { var b: [8]u8
 mem.move(&mut b, k, 0, 8)
 print("{b[3]}") }
fn main() { f(4) }
'''
E['move wraps']='''use mem
fn f(k: usize) { var b: [8]u8
 mem.move(&mut b, k, 0, 40000)
 print("{b[3]}") }
fn main() { f(40000) }
'''
E['wide fill']='''use fmt
fn f(k: usize) { let s = fmt.fill("ab", k)
 print("{s.len}") }
fn main() { f(300) }
'''
E['wide digits']='''use fmt
fn f(k: u16) { let s = fmt.digits(12, k)
 print("{s.len}") }
fn main() { f(300)
 f(65535)
 f(255)
 f(100) }
'''
E['wide print']='''fn main() { print("{5:39}|") 
 print("{5:200}|") }
'''
E['fmt one']='''use fmt
fn main() { let s = fmt.one(65, 200)
 print("{s.len}") }
'''
E['fmt end']='''use fmt
fn f(k: usize) { var b: [4]u8
 let s = fmt.end(&mut b, k)
 print("{s.len}") }
fn main() { f(9) }
'''
E['fmt add']='''use fmt
fn f(k: usize) { var b: [4]u8
 let n = fmt.add(&mut b, k, "abc")
 print("{n}") }
fn main() { f(2)
 f(65535) }
'''
E['global function']='''var g: fn()
fn main() { g() }
'''
E['global table of functions']='''var g: [2]fn()
fn main() { g[1]() }
'''
E['global option function']='''var g: Option<fn()>
fn main() { if let Some(f) = g { f() } else { print("none") } }
'''
E['number text']='''use str
fn main() { if let Some(n) = str.number("99999999999") { print("{n}") } else { print("none") }
 if let Some(n) = str.number("") { print("{n}") } else { print("none") } }
'''
E['read length']='''use os
fn main() { var b: [4]u8
 let f = os.stdin()
 if let Ok(n) = os.read(&f, &mut b) { print("{n}") } else { print("err") } }
'''
for n,t in E.items(): open('p_'+n.replace(' ','_')+'.ku','w').write(t)
