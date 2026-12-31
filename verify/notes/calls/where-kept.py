# where a function is kept, by how it is called: what it does (another enum in a global variable) is known at the call. Each once over a view of it, once behind
P='''use arena
enum Q { A([2]u8), B(u32) }
var g: Q
let z7: [2]u8 = [7, 7]
fn set() { g = B(0x55555555) }
fn nop() { }
fn setn(n: u8) -> u8 { set()
 return n }
struct T { f: fn(), n: u8 }
struct TT { t: &T, n: u8 }
struct TV { t: T, n: u8 }
struct NF { f: fn(), n: u8 } new unsafe tree
enum E { No, Yes(fn()) }
var room: [400]u8
var trees: arena.Arena
fn tree(n: usize) -> *u8 { return arena.take(&mut trees, n) }
fn run(f: &fn()) { f() }
fn runf(f: fn()) { f() }
fn pick() -> fn() { return set }
fn pick2(b: bool) -> fn() { if b { return set }
 return nop }
fn mkT() -> T { return T(set, 1) }
'''
W={ # name: (declarations, before, the call)
'direct':('','','set()'),'var':('','let f: fn() = set','f()'),'struct':('','let s = T(set, 1)','s.f()'),'by &':('fn by(s: &T) { s.f() }','let s = T(set, 1)','by(&s)'),
'by & let':('fn by(s: &T) { let k = s.f\n k() }','let s = T(set, 1)','by(&s)'),'by &fn':('fn by(s: &fn()) { s() }','let s: fn() = set','by(&s)'),'by &mut':('fn by(s: &mut T) { s.f() }','var s = T(set, 1)','by(&mut s)'),
'by copy':('fn by(s: T) { s.f() }','let s = T(set, 1)','by(s)'),'two refs':('fn by(s: &TT) { s.t.f() }','let s = T(set, 1)\n let t = TT(&s, 1)','by(&t)'),'in in':('fn by(s: &TV) { s.t.f() }','let s = TV(T(set, 1), 1)','by(&s)'),
'put &mut':('fn put(s: &mut T) { s.f = set }','var s = T(nop, 1)\n put(&mut s)','s.f()'),'put &mut by &':('fn put(s: &mut T) { s.f = set }\nfn by(s: &T) { s.f() }','var s = T(nop, 1)\n put(&mut s)','by(&s)'),
'out':('fn out(s: &T, d: &mut T) { d.f = s.f }','let s = T(set, 1)\n var d = T(nop, 1)\n out(&s, &mut d)','d.f()'),'ret':('','let f = pick()','f()'),'ret now':('','','pick()()'),'ret T':('','','mkT().f()'),'ret if':('','let f = pick2(true)','f()'),
'glob':('var gt: T','gt = T(set, 1)','gt.f()'),'glob init':('var gt: T = T(set, 1)','','gt.f()'),'glob let':('let gt: T = T(set, 1)','','gt.f()'),'glob fn':('var gf: fn() = set','','gf()'),'glob fn let':('let gf: fn() = set','','gf()'),
'glob table':('let tb: [2]fn() = [nop, set]','','tb[1]()'),'glob table of T':('let tb: [2]T = [T(nop, 1), T(set, 1)]','','tb[1].f()'),'glob var table':('var tb: [2]fn() = [nop, set]','','tb[1]()'),'glob in in':('let gt: TV = TV(T(set, 1), 1)','','gt.t.f()'),
'glob enum':('let ge: E = Yes(set)','','if let Yes(f) = ge { f() }'),'glob opt':('var ge: Option<fn()>','ge = Some(set)','if let Some(f) = ge { f() }'),'glob opt init':('let ge: Option<fn()> = Some(set)','','if let Some(f) = ge { f() }'),
'glob slice':('let tb: [2]fn() = [nop, set]\nfn by(s: []fn()) { s[1]() }','','by(tb[..])'),'glob ref':('let gt: T = T(set, 1)\nfn by(s: &T) { s.f() }','','by(&gt)'),
'enum':('','let e = Yes(set)','if let Yes(f) = e { f() }'),'opt':('','let e: Option<fn()> = Some(set)','if let Some(f) = e { f() }'),'opt by &':('fn by(e: &Option<fn()>) { if let Some(ref f) = e.* { f() } }','let e: Option<fn()> = Some(set)','by(&e)'),
'tuple':('','let e = (set, 1)','let (f, _) = e\n f()'),'param':('','','runf(set)'),'as closure':('','','run(set)'),'as closure var':('','let f: fn() = set','run(f)'),'in closure':('','let s = T(set, 1)','run(|| { s.f() })'),'closure as fn':('','','runf(|| { set() })'),
'closure as fn kept':('','let s = T(|| { set() }, 1)','s.f()'),'closure hands':('fn hand(f: &fn(fn()), s: &T) { f(s.f) }','let s = T(set, 1)','hand(|k| { k() }, &s)'),'closure gets':('fn hand(f: &fn(&fn())) { f(set) }','','hand(|k| { k() })'),'closure gets clo':('fn hand(f: &fn(&fn())) { f(|| { set() }) }','','hand(|k| { k() })'),
'closure gives':('fn ask(f: &fn() -> fn()) { let k = f()\n k() }','','ask(|| { return set })'),'node':('','let n = new NF(set, 1)','n.f()'),'node by':('fn by(n: Shared<NF>) { n.f() }','let n = new NF(set, 1)','by(n)'),
'replace':('','var s: fn() = nop\n let was = replace(&mut s, set)','s()'),'replace old':('','var s: fn() = set\n let was = replace(&mut s, nop)','was()'),'if value':('','let f: fn() = if trees.low == 0 { nop } else { set }','f()'),
'array':('','var a: [2]fn()\n a[0] = nop\n a[1] = set','a[1]()'),'list':('var l: [..3]fn()','l.push(set)','l[0]()'),'list for':('var l: [..3]fn()','l.push(set)','for f in l { f() }'),'table for':('let tb: [2]fn() = [nop, set]','','for f in tb { f() }'),
'drop':('own struct D { f: fn(), n: u8 } drop dd\nfn dd(d: D) { let D(f, _) = d\n f() }','','if true { let d = D(set, 1) }'),'drop kept':('own struct D { f: fn(), n: u8 } drop dd\nfn dd(d: D) { let D(f, _) = d\n f() }\nvar gd: Option<D>','gd = Some(D(set, 1))','gd = None'),
'drop table':('own struct D { n: u8 } drop dd\nlet tb: [2]fn() = [nop, set]\nfn dd(d: D) { let D(n) = d\n tb[n]() }','','if true { let d = D(1) }'),'next':('struct I { f: fn(), n: u8 } next nn\nfn nn(i: &mut I) -> Option<u8> { if i.n == 1 { return None }\n i.n = 1\n i.f()\n return Some(1) }','','for z in I(set, 0) { }'),
'map fn':('','','for z in (1..2).map(setn) { }'),'map var':('','let f: fn(u8) -> u8 = setn','for z in (1..2).map(f) { }'),'map field':('struct TM { f: fn(u8) -> u8, n: u8 }\nfn by(t: &TM) { for z in (1..2).map(t.f) { } }','let t = TM(setn, 1)','by(&t)'),
'gen':('struct G<U> { x: U, k: u8 }\nfn by(s: G<fn()>) { s.x() }','','by(G(set, 1))'),'gen fn':('fn id<U>(x: U) -> U { return x }','','id(set)()'),'gen by':('struct G<U> { x: U, k: u8 }\nfn take<U>(s: &G<U>) -> U { return s.x }','let s: G<fn()> = G(set, 1)','take(&s)()'),
'raw':('fn by(p: *T) { unsafe { p.f() } }','var s = T(set, 1)','by(&s as *T)'),'room':('fn tree2(n: usize) -> *u8 { gf()\n return arena.take(&mut trees, n) }\nvar gf: fn() = set\nstruct N2 { n: u8 } new unsafe tree2','','let n = new N2(1)'),
}
o=''
for n,(d,b,c) in W.items():
    for k in('over','behind'):
        m=f'match g {{ A(ref l) => {{ {b}\n {c}\n print("{{l[0]}}") }}\n B(_) => {{ }} }}' if k=='over' else f'match g {{ A(ref l) => {{ {b}\n print("{{l[0]}} ")\n {c} }}\n B(_) => {{ }} }}'
        o+=f'### {n}|{k}\n{P}{d}\nfn main() {{ trees = unsafe {{ arena.new(&mut room) }}\n g = A(z7)\n {m} }}\n'
open('d4.txt','w').write(o)
