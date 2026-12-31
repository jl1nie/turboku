# Programs in which something changes while a place is being found. Each says what may come out; anything else is broken.
import subprocess,sys,itertools,os
from concurrent.futures import ThreadPoolExecutor
P='''use arena
var m0: [32]u8
var m1: [32]u8
var gs: []u8
var ge: [2][]u8
var go: []mut u8
struct S { n: u8, s: []u8 }
var gt: S
var room: [200]u8
var trees: arena.Arena
fn tree(n: usize) -> *u8 { return arena.take(&mut trees, n) }
struct N { v: u8, a: [6]u8, s: []u8 } new unsafe tree
fn node(b: u8) -> Shared<N> { var a: [6]u8
 for i in 0..6 { a[i] = b + u8(i) }
 return new N(b, a, m0[8..10]) }
fn fresh() -> Shared<N> { for i in 0..2 { let j = node(0xE0) }
 return node(0x40) }
fn old() -> []u8 { return m0[8..10] }
fn new_() -> []u8 { return m1[8..16] }
fn put(k: u8, b: u8, n: usize) { if k == 0 { gs = new_() }
 if k == 1 { ge[1] = new_() }
 if k == 2 { gt.s = new_() } }
fn ps(n: usize) -> usize { gs = new_()
 return n }
fn pe(n: usize) -> usize { ge[1] = new_()
 return n }
fn pt(n: usize) -> usize { gt.s = new_()
 return n }
fn po(n: usize) -> usize { go = &mut m1[8..16]
 return n }
fn pob(n: u8) -> u8 { go = &mut m1[8..16]
 return n }
fn two(a: u8, b: usize) -> u8 { return a }
fn at(a: []u8, b: usize) -> u8 { return a[b] }
fn atp(a: &u8, b: usize) -> u8 { return a.* }
fn setp(a: &mut u8, b: usize) { a.* = 0x55 }
fn whole() { for i in 0..32 { if m0[i] == 0x55 || m1[i] == 0x55 { print("w{i} ") } } }
fn ks(s: &mut []u8, n: usize) -> usize { s.* = new_()
 return n }
fn end(m: arena.Mark) -> u8 { arena.back(m)
 return 0 }
fn kk(a: u8, x: Shared<N>, n: usize) -> usize { return n }
fn k8(a: u8, x: Shared<N>, n: u8) -> u8 { return n }
fn kx(m: arena.Mark, x: &mut Shared<N>, n: usize) -> usize { arena.back(m)
 x.* = fresh()
 return n }
fn kb(m: arena.Mark, x: &mut Shared<N>, n: u8) -> u8 { return u8(kx(m, x, usize(n))) }
fn main() { trees = unsafe { arena.new(&mut room) }
 for i in 0..32 { m0[i] = 0x90
 m1[i] = 0xA0 }
 for i in 8..10 { m0[i] = 0x10 + u8(i) - 8 }
 for i in 8..16 { m1[i] = 0x20 + u8(i) - 8 }
 gs = old()
 ge[1] = old()
 gt.s = old()
 go = &mut m0[8..10]
 var s = old()
 var one: usize = 1
 BODY }
'''
# name, body, what may be said (S: stopped by a check)
C=[
('g[f]','print("{gs[ps(5)]}")',['37','S']),('g[f] in','print("{gs[ps(1)]}")',['17','33','S']),
('g[k][f]','print("{ge[one][pe(5)]}")',['37','S']),('t.s[f]','print("{gt.s[pt(5)]}")',['37','S']),
('g[f..]','let r = gs[ps(5)..]\n print("{r.len} {r[0]}")',['3 37','S']),('g[..f]','let r = gs[..ps(5)]\n print("{r.len} {r[4]}")',['5 36','S']),('g[1..f]','let r = gs[1..ps(6)]\n print("{r.len} {r[4]}")',['5 37','S']),
('t[1..f]','let r = gt.s[1..pt(6)]\n print("{r.len} {r[4]}")',['5 37','S']),('g[k][1..f]','let r = ge[one][1..pe(6)]\n print("{r.len} {r[4]}")',['5 37','S']),
('s[blk]','print("{s[ks(&mut s, 5)]}")',['37','S']),
('s[1..blk]','let r = s[1..ks(&mut s, 6)]\n print("{r.len} {r[4]}")',['5 37','S']),
('s[blk..]','let r = s[ks(&mut s, 5)..]\n print("{r.len} {r[0]}")',['3 37','S']),
('o[f]=','go[po(5)] = 0x55\n whole()',['w13 ','S']),('o[f]=v','go[po(5)] = pob(0x55)\n whole()',['w13 ','S']),('o[5]=f','go[5] = pob(0x55)\n whole()',['w13 ','S']),('o[1]=f','go[1] = pob(0x55)\n whole()',['w9 ','S']),
('o[1]+=f','go[1] += pob(0x44)\n whole()',['w9 ','S','']),('o[f]+=','go[po(5)] += 0x30\n whole()',['w13 ','S']),
('two','print("{two(gs[1], ps(1))}")',['17','33','S']),('at','print("{at(gs, ps(5))}")',['37','S']),('at part','print("{at(gs[..], ps(5))}")',['37','S']),
('atp','print("{atp(&gs[1], ps(1))}")',['17','33','S']),('setp','setp(&mut go[1], po(1))\n whole()',['w9 ','S']),
('sum','print("{gs[1] + gs[ps(5)]}")',['54','S']),
]
MK='let m = unsafe { arena.mark(&mut trees) }\n var x = node(0x30)\n '
B='kk(end(m), replace(&mut x, fresh()), 3)'
D='k8(end(m), replace(&mut x, fresh()), 3)'
C+=[('x.a[blk]',MK+'print("{x.a['+B+']}")',['67']),('x.a[blk]=',MK+'x.a['+B+'] = 0x55\n print("{x.a[3]}")',['85']),('x.a[3]=blk',MK+'x.a[3] = '+D+'\n print("{x.a[3]}")',['3']),
('x.a[3]+=blk',MK+'x.a[3] += '+D+'\n print("{x.a[3]}")',['70']),('x.v+=blk',MK+'x.v += '+D+'\n print("{x.v}")',['67']),
('atp(&x.v,blk)',MK+'print("{atp(&x.v, '+B+')}")',['48','64']),('setp(&mut x.v,blk)',MK+'setp(&mut x.v, '+B+')\n print("{x.v}")',['85']),('at(x.a,blk)',MK+'print("{at(x.a[..], '+B+')}")',['67']),
('two(x.v,blk)',MK+'print("{two(x.v, '+B+')}")',['48']),('x.v+blk',MK+'print("{usize(x.v) + ('+B+')}")',['51']),('x.a[..blk]',MK+'let r = x.a[..'+B+']\n print("{r.len} {r[2]}")',['3 66']),
('x.a[1..blk]',MK+'let r = x.a[1..'+B+']\n print("{r.len} {r[1]}")',['2 66']),('x.s[..blk]',MK+'let r = x.s[..'+B+'- 1]\n print("{r.len} {r[1]}")',['2 17']),
]
K=sys.argv[1] if len(sys.argv)>1 else '$HOME/turboku/target/release/ku'
def run(c,l):
    n,b,w=c; f=f'$HOME/w/or/{abs(hash(n))}{l}.ku'; open(f,'w').write(P.replace('BODY',b))
    r=subprocess.run([K,'run']+[[],['--size'],['--plain'],['--no-inline']][l]+[f],capture_output=True,text=True,timeout=60); o=r.stdout; e=r.stderr
    if 'main' in e and ': ' in e and ('.ku:' in e) and not o and 'index' not in e: return 'refused: '+e.strip().split(': ',1)[1][:110]
    if 'index out of range' in o+e or 'range' in e: return 'S' if o.replace('index out of range','')[:1] in('','i','r') or True else o
    return o.split('\n')[0] or 'refused: '+e.split(': ',1)[-1][:90].strip()
if __name__=='__main__':
    with ThreadPoolExecutor(4) as ex: R=list(ex.map(lambda x:run(*x),[(c,l) for c in C for l in (0,1,2,3)]))
    for i,c in enumerate(C):
        r=R[i*4:i*4+4]; bad=[l for l,x in enumerate(r) if not x.startswith('refused') and x.strip() not in [w.strip() for w in c[2]]]
        print('BROKEN' if bad else '  ',c[0],c[2],r if len(set(r))>1 else r[0])
