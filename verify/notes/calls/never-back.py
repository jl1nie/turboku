# what is told only to who calls: the same put, with what goes, then used in the same function; which then returns or not
P='''use arena
struct N { v: u16, next: Option<Shared<N>> } new unsafe tree
enum Q { A([2]u8), B(u32) }
struct S { s: Shared<N> }
struct T { t: []u8 }
var room: [400]u8
var trees: arena.Arena
let z7: [2]u8 = [7, 7]
fn tree(n: usize) -> *u8 { return arena.take(&mut trees, n) }
fn mark() -> arena.Mark { return unsafe { arena.mark(&mut trees) } }
fn run(f: &fn()) { f() }
'''
E={'returns':'','panic':'panic("x")','loop':'loop { }','loop around':None}
B={ # name: (parameters, body, how it is called: declarations, arguments)
'node behind &mut':('d: &mut S','{ let m = mark()\n d.s = new N(5, None) }\n let h = new N(9, None)\n print("{d.s.v}")','var s = S(new N(1, None))','&mut s'),
'node by closure':('d: &fn(Shared<N>), e: &fn() -> u16','{ let m = mark()\n d(new N(5, None)) }\n let h = new N(9, None)\n print("{e()}")','var s = S(new N(1, None))','|n| { s.s = n }, || { return s.s.v }'),
'node own closure':('d: &mut S','run(|| { let m = mark()\n d.s = new N(5, None) })\n let h = new N(9, None)\n print("{d.s.v}")','var s = S(new N(1, None))','&mut s'),
'view of enum behind &mut':('d: &mut T, q: &mut Q','if let A(ref a) = q.* { d.t = a[..] }\n q.* = B(0x55555555)\n print("{d.t[0]}")','var s = T(z7[..])\n var q: Q = A(z7)','&mut s, &mut q'),
'view of local behind &mut':('d: &mut T','{ var a: [2]u8 = z7\n d.t = a[..] }\n { var b: u16 = 0x5555\n print("{d.t[0]}") }','var s = T(z7[..])','&mut s'),
'view of list behind &mut':('d: &mut T, l: &mut [..4]u8','d.t = l[..]\n l.clear()\n l.push(9)\n print("{d.t[0]}")','var s = T(z7[..])\n var l: [..4]u8\n l.push(7)','&mut s, &mut l'),
'mark given':('m: arena.Mark, z: Shared<N>','let y = new N(5, None)\n fin(m)\n let h = new N(9, None)\n print("{y.v}")','let q = new N(1, None)\n let m = mark()','m, q'),
'mark given, after':('m: arena.Mark, z: Shared<N>','fin(m)\n let h = new N(9, None)\n print("{z.v}")','let m = mark()\n let q = new N(5, None)','m, q'),
'mark behind &mut, after':('m: &mut arena.Mark, z: Shared<N>','m.* = mark()\n let h = new N(9, None)\n print("{z.v}")','var m = mark()\n let q = new N(5, None)','&mut m, q'),
'global':('','{ let m = mark()\n gs = Some(new N(5, None)) }\n let h = new N(9, None)\n if let Some(x) = gs { print("{x.v}") }','',''),
'order of two':('a: &mut T, b: &mut T','{ let t = b.t\n a.t = t }\n print("{a.t[0]}")','var a = T(z7[..])\n var b = T(z7[..])','&mut a, &mut b'),
}
o=''
for n,(p,b,d,a) in B.items():
    for e,x in E.items():
        body=f'loop {{ {b}\n }}' if x is None else b+('\n '+x if x else '')
        o+=f'### {n}|{e}\n{P}var gs: Option<Shared<N>>\nfn fin(m: arena.Mark) {{ }}\nfn p({p}) {{ {body} }}\nfn main() {{ trees = unsafe {{ arena.new(&mut room) }}\n {d}\n p({a}) }}\n'
open('nr.txt','w').write(o)
