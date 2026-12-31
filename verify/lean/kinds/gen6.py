E={}
E['memory left 700']='''use os
fn f(n: u16) -> u16 { var a: [20]u8
 a[n & 15] = n as u8
 if n == 0 { return 0 }
 return f(n - 1) + a[n & 15] as u16 }
fn main() { let m = os.memory(700)
 let k = m.len - 100
 print("{m.len} {m[k]} ")
 let r = f(60)
 print("{r} {m[k]}") }
'''
for w,(ty,v) in {'below':('u16','0'),'wide':('u32','65537'),'negative':('i8','-1'),'negative16':('i16','-3')}.items():
    ix='k - 1' if w=='below' else 'k'
    E['index '+w]=f'''fn f(s: []u8, k: {ty}) -> u8 {{ return s[{ix}] }}
fn main() {{ let x = f("abc", {v})
 print("{{x}}") }}
'''
E['arena then stack']='''use arena
use os
struct N { v: [20]u8, o: Option<Shared<N>> } new unsafe tree
var trees: arena.Arena
fn tree(n: usize) -> *u8 { return arena.take(&mut trees, n) }
fn z() -> [20]u8 { var a: [20]u8
 var i = 0 as u16
 while i < 20 { a[i] = 7
 i += 1 }
 return a }
fn f(n: u16, m: Shared<N>) -> u16 { var a: [20]u8
 a[n & 15] = n as u8
 if n == 0 { return 0 }
 return f(n - 1, m) + a[n & 15] as u16 }
fn main() { trees = unsafe { arena.new(os.memory(700)) }
 let n = new N(z(), None)
 let r = f(80, n)
 print("{r} {n.v[0]} {n.v[19]}") }
'''
E['closure in closure']='''fn run(f: &fn()) { f() }
fn go(n: u16) { var a: [40]u8
 a[n & 31] = 1
 if n > 0 { run(|| { run(|| { a[2] = 3
 go(n - 1) }) }) } }
fn main() { go(3000)
 print("fine") }
'''
E['two functions']='''fn a(n: u16) -> u16 { if n == 0 { return 0 }
 return b(n - 1) + 1 }
fn b(n: u16) -> u16 { if n == 0 { return 0 }
 return a(n - 1) + 1 }
fn main() { print("{a(20000)}") }
'''
E['by a table']='''fn a(n: u16) -> u16 { if n == 0 { return 0 }
 return t[0](n - 1) + 1 }
let t: [1]fn(u16) -> u16 = [a]
fn main() { print("{a(20000)}") }
'''
for n,t in E.items(): open('p_'+n.replace(' ','_')+'.ku','w').write(t)
