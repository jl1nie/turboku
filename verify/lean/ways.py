# every column of the table of a function, by every way that it can come out
HEAD='''use arena
use mem
enum Q { A([2]u8), B(u32) }
struct N { v: u16 } new unsafe tree
struct NV { l: [2]u8 } new unsafe tree
let z2: [2]u8 = [7, 7]
let y2: [2]u8 = [85, 85]
var room: [400]u8
var room2: [100]u8
var trees: arena.Arena
var gn: Option<Shared<N>>
own struct O { n: u8 } drop fo
fn fo(o: O) { let O(n) = o
 print("o{n} ") }
fn tree(n: usize) -> *u8 { return arena.take(&mut trees, n) }
fn mark() -> arena.Mark { return unsafe { arena.mark(&mut trees) } }
fn see(s: []u8) { print("{s[0]} ") }
fn run(f: &fn()) { f() }
fn runt(f: &fn(&mut TT), m: &mut TT) { f(m) }
'''
# name: type, first value (may use what is before), what is before, what is done with m, what comes after
E={
'shape':('Q','A(z2)','','m.* = B(9)',"@V",'var s: []u8 = "x"\n if let A(ref w) = m { s = w[..] }','see(s)'),
'view':('[]u8','"x"','',"L",'','','see(m)'),
'nodein':('Shared<N>','new N(5)','','m.* = new N(1)','','let k = mark()','arena.back(k)\n let z = new N(777)\n print("{m.v}")'),
'oldin':('Shared<N>','new N(5)','','if let Some(q) = gn { m.* = q }','','let k = mark()\n gn = Some(new N(1))\n gn = Some(new N(2))','arena.back(k)\n let z = new N(777)\n print("{m.v}")'),
'mark':('arena.Mark','mark()','','m.* = mark()','','let n = new N(1)','let z = new N(777)\n print("{n.v}")'),
'swapmark':('arena.Mark','mark()','','let k = replace(m, mark())\n arena.back(k)','','let n = new N(1)','let z = new N(777)\n print("{n.v}")'),
'nodeview':('[]u8','"x"','','m.* = (new NV(z2)).l[..]','','let k = mark()','arena.back(k)\n let z = new NV(y2)\n see(m)'),
'read':('Q','A(z2)','','if let A(ref w) = m.* { see(w[..]) }','','',''),
'arena':('arena.Arena','unsafe { arena.new(&mut room2) }','','m.* = unsafe { arena.new(&mut room2) }','','','print("a")'),
'len':('[]u8','z2[..]','','m.* = m.*[..1]','','','if m.len == 2 { see(m) }'),
}
W={
'direct':('fn p(m: &mut T) { S }','p(&mut m)'),
'clo':('','run(|| { S1 })'),
'inclo':('fn p(m: &mut T) { run(|| { S }) }','p(&mut m)'),
'inclo2':('fn q(m: &mut T) { S }\nfn p(m: &mut T) { run(|| { q(m) }) }','p(&mut m)'),
'cloq':('fn q(m: &mut T) { S }','run(|| { q(&mut m) })'),
'nest':('fn p(m: &mut T) { run(|| { run(|| { S }) }) }','p(&mut m)'),
'given':('','runt(|m| { S }, &mut m)'),
'givein':('fn p(m: &mut T) { runt(|m| { S }, m) }','p(&mut m)'),
'field':('struct H { a: T, n: u8 }\nfn p(h: &mut H) { let m = &mut h.a\n S }','p(&mut hh)'),
'infield':('struct H { a: T, n: u8 }\nfn p(h: &mut H) { run(|| { let m = &mut h.a\n S }) }','p(&mut hh)'),
'held':('struct H { a: &mut T, n: u8 }\nfn p(h: H) { let H(m, _) = h\n S }','p(H(&mut m, 1))'),
'two':('fn q(m: &mut T) { S }\nfn p(m: &mut T) { q(m) }','p(&mut m)'),
'pass':('fn p(m: &mut T, f: &fn(&mut T)) { f(m) }','p(&mut m, |m| { S })'),
'passin':('fn p0(m: &mut T, f: &fn(&mut T)) { f(m) }\nfn p(m: &mut T) { p0(m, |m| { S }) }','p(&mut m)'),
'loop':('fn p(m: &mut T) { var i: u8 = 0\n while i < 2 { run(|| { S })\n i += 1 } }','p(&mut m)'),
'ret':('fn id(m: &mut T) -> &mut T { return m }\nfn p(m0: &mut T) { let m = id(m0)\n S }','p(&mut m)'),
'inret':('fn id(m: &mut T) -> &mut T { return m }\nfn p(m0: &mut T) { run(|| { let m = id(m0)\n S }) }','p(&mut m)'),
'opt':('fn p(o: Option<&mut T>) { if let Some(m) = o { S } }','p(Some(&mut m))'),
'inheld':('struct H { a: &mut T, n: u8 }\nfn p(h: H) { let H(m, _) = h\n run(|| { S }) }','p(H(&mut m, 1))'),
'list':('fn p(l: []mut T) { let m = &mut l[0]\n S }','p(&mut ms)'),
'inlist':('fn p(l: []mut T) { run(|| { let m = &mut l[0]\n S }) }','p(&mut ms)'),
'clolist':('','run(|| { let m = &mut ms[0]\n S })'),
'glob':('var m: T\nfn p() { S1 }','p()'),
'inglob':('var m: T\nfn p() { run(|| { S1 }) }','p()'),
}
import re,sys
out=[]
for e,(t,v,_,s,_,bef,aft) in E.items():
    for w,(d,call) in W.items():
        for part in (0,1):                 # the statement itself or behind a condition
            st=s if s!='L' else 'var l = z2\n m.* = l[..]'
            if part: st='if room2[0] == 0 { '+st+' }'
            s1=re.sub(r'\bm\.\*',"m",st).replace('replace(m','replace(&mut m')
            f=lambda x: x.replace('S1',s1) if 'S1' in x else re.sub(r'\bS\b',lambda _: st,x)
            fld=w in('field','infield')
            init=f' var m: {t} = {v}\n' if not w in('glob','inglob') and not fld else f' m = {v}\n' if not fld else f' var hh = H({v}, 1)\n'
            ls=w in('list','inlist','clolist')
            if ls: init=f' ms[0] = {v}\n'
            if e=='mark' or e=='swapmark': init=init.replace('m: arena.Mark','m')
            b,a=bef,aft
            if fld: b=re.sub(r'\bm\b','hh.a',b); a=re.sub(r'\bm\b','hh.a',a)
            if ls: b=re.sub(r'\bm\b','ms[0]',b); a=re.sub(r'\bm\b','ms[0]',a)
            D=re.sub(r'\bT\b',t,(f('var ms: [1]T\n') if ls else '')+f(d)); C=f(call)
            # the inner name that a closure gets
            H=HEAD.replace('TT',t)
            if w not in('given','givein'): H='\n'.join(x for x in H.split('\n') if not x.startswith('fn runt'))
            out.append(f'### {e}|{w}|{part}\n'+H+D+'\nfn main() { trees = unsafe { arena.new(&mut room) }\n'+init+(' '+b+'\n' if b else '')+' '+C+'\n'+(' '+a if a else '')+' }\n')
open('/tmp/ways.txt','w').write(''.join(out)); print(len(out))
