# withmark.py OUT: a mark and something that leads to a node, in one value.
import sys,itertools
pre='''use arena
struct N { v: [2]u8 } new unsafe tree
let z2: [2]u8 = [7, 7]
let y4: [2]u8 = [85, 85]
var room: [400]u8
var trees: arena.Arena
fn tree(n: usize) -> *u8 { return arena.take(&mut trees, n) }
fn mark() -> arena.Mark { return unsafe { arena.mark(&mut trees) } }
fn see(s: []u8) { print("{s[0]} ") }
'''
# what leads to the node: type, made from the node k, and looked at by name n
leads={'the node':('Shared<N>','k','see(n.v[..])'),'its bytes':('[]u8','k.v[..]','see(n)'),'an Option of it':('Option<Shared<N>>','Some(k)','if let Some(q) = n { see(q.v[..]) }')}
# the value that holds both: declarations, type, made, taken apart (names m and n), {} what is done
holds={
 'a struct':('struct H { m: arena.Mark, n: T }\n','H','H(M, K)','let H(m, n) = X\n {}'),
 'the other order':('struct H { n: T, m: arena.Mark }\n','H','H(K, M)','let H(n, m) = X\n {}'),
 'a struct in a struct':('struct G { m: arena.Mark, u: u8 }\nstruct H { g: G, n: T }\n','H','H(G(M, 1), K)','let H(g, n) = X\n let G(m, u) = g\n {}'),
 'both inside another':('struct G { m: arena.Mark, n: T }\nstruct H { g: G, u: u8 }\n','H','H(G(M, K), 1)','let H(g, u) = X\n let G(m, n) = g\n {}'),
 'two marks':('struct H { o: arena.Mark, m: arena.Mark, n: T }\n','H','H(O, M, K)','let H(o, m, n) = X\n {}\n arena.stay(o)'),
 'an Option':('struct G { m: arena.Mark, n: T }\nstruct H { g: Option<G>, u: u8 }\n','H','H(Some(G(M, K)), 1)','let H(g, u) = X\n if let Some(a) = g { let G(m, n) = a\n {} }'),
 'an enum':('enum H { A(arena.Mark, T), B(u8) }\n','H','A(M, K)','match X { A(m, n) => { {} }, B(u) => { } }'),
}
uses={'goes back, then looks':'arena.back(m)\n let z = new N(y4)\n L','looks, then goes back':'L\n arena.back(m)','stays':'arena.stay(m)\n let z = new N(y4)\n L'}
def main(b): return 'fn main() { trees = unsafe { arena.new(&mut room) }\n '+b+' }\n'
# where it goes before it is taken apart
ways={
 'here':lambda H,mk,do:('',mk+'\n '+do.replace('X','x')),
 'by another name':lambda H,mk,do:('',mk+'\n let y = x\n '+do.replace('X','y')),
 'an argument':lambda H,mk,do:('fn f(x: H) { '+do.replace('X','x')+' }\n',mk+'\n f(x)'),
 'one more between':lambda H,mk,do:('fn g(x: H) { '+do.replace('X','x')+' }\nfn f(y: H) { g(y) }\n',mk+'\n f(x)'),
 'an Option of it given':lambda H,mk,do:('fn f(o: Option<H>) { if let Some(x) = o { '+do.replace('X','x')+' } }\n',mk+'\n f(Some(x))'),
 'made elsewhere':lambda H,mk,do:('fn f() -> H { '+mk+'\n return x }\n','let x = f()\n '+do.replace('X','x')),
 'a closure gets it':lambda H,mk,do:('fn run(f: &fn(H), x: H) { f(x) }\n',mk+'\n run(|x| { '+do.replace('X','x')+' }, x)'),
 'its own cleaning up':lambda H,mk,do:('fn fh(x: H) { '+do.replace('X','x')+' }\n',mk),
 'through a function':lambda H,mk,do:('fn f(x: H) -> H { return x }\n',mk+'\n let y = f(x)\n '+do.replace('X','y')),
}
out=[]
for (ln,(T,K,look)),(hn,(decl,H,made,apart)),(un,use),(wn,way),age in itertools.product(leads.items(),holds.items(),uses.items(),ways.items(),['younger','older']):
  far=(ln!='the node')+(hn!='a struct')+(wn not in('here','an argument'))+(un=='stays')
  if far>2: continue
  mark='let m0 = mark()\n let m1 = mark()' ; node='let k = new N(z2)'
  first=(mark+'\n '+node) if age=='younger' else (node+'\n '+mark)
  mk=first+'\n let x = '+made.replace('M','m1').replace('O','m0').replace('K',K)
  if hn!='two marks': mk=mk.replace('let m0 = mark()\n ','')
  do=apart.replace('{}',use.replace('L',look))
  d=decl.replace('T',T) if 'T' in decl else decl
  if wn=='its own cleaning up':
    if hn=='an enum': continue
    d=d.replace('struct H {','own struct H {').rstrip('\n')+' drop fh\n'
  fns,body=way(H,mk,do)
  out.append(f'### {age} | {ln} | {hn} | {un} | {wn}\n{pre}{d}{fns}{main(body)}')
  # the same, the node made where the value is made: nobody else leads to it
  if age=='younger' and ln=='the node':
    out.append(f'### {age} | {ln} | {hn} | {un} | {wn} | no other name\n{pre}{d}{fns}{main(body).replace("let k = new N(z2)","").replace("K","k")}'.replace(made.replace('M','m1').replace('O','m0').replace('K','k'),made.replace('M','m1').replace('O','m0').replace('K','new N(z2)')))
open(sys.argv[1],'w').write(''.join(out)); print(len(out))
