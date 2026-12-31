# what comes out as a result, or goes in by value
import re
src=open(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"ways.py")).read(); HEAD=src.split("'''")[1]
HEAD='\n'.join(x for x in HEAD.split('\n') if not x.startswith('fn runt'))
HEAD+='fn get(f: &fn() -> RR) -> RR { return f() }\nfn gett(f: &fn(TT) -> RR, x: TT) -> RR { return f(x) }\n'
Z='let z = new N(777)\n print("{r.v}")'
# type in, type out, the result made of x, before, what is given, after
E={
'inview':('&Q','[]u8','inside(x)','var m: Q = A(z2)','&m','m = B(9)\n see(r)'),
'inview2':('&mut Q','[]u8','inside(x)','var m: Q = A(z2)','&mut m','m = B(9)\n see(r)'),
'node':('u16','Shared<N>','new N(x)','let k = mark()','1','arena.back(k)\n '+Z),
'old':('u16','Shared<N>','geto()','let k = mark()\n gn = Some(new N(1))\n gn = Some(new N(2))','1','arena.back(k)\n '+Z),
'nodethru':('Shared<N>','Shared<N>','x','let k = mark()\n let n = new N(1)','n','arena.back(k)\n '+Z),
'nodeview':('Shared<NV>','[]u8','x.l[..]','let k = mark()\n let n = new NV(z2)','n','arena.back(k)\n let z = new NV(y2)\n see(r)'),
'newview':('u16','[]u8','(new NV(z2)).l[..]','let k = mark()','1','arena.back(k)\n let z = new NV(y2)\n see(r)'),
'markmade':('u16','arena.Mark','mark()','','1','let n = new N(1)\n arena.back(r)\n let z = new N(777)\n print("{n.v}")'),
'markthru':('arena.Mark','arena.Mark','x','let k = mark()\n let n = new N(1)','k','arena.back(r)\n let z = new N(777)\n print("{n.v}")'),
'markback':('arena.Mark','u8','gone(x)','let k = mark()\n let n = new N(1)','k','let z = new N(777)\n print("{n.v} {r}")'),
'marklost':('arena.Mark','u8','ends(x)','let k = mark()\n let n = new N(1)','k','let z = new N(777)\n print("{n.v} {r}")'),
'cut':('[]u8','[]u8','x[..1]','var b = z2','b[..]','b[0] = 9\n see(r)'),
}
EXTRA='fn inside(q: &Q) -> []u8 { if let A(ref w) = q.* { return w[..] }\n return "x" }\nfn geto() -> Shared<N> { if let Some(q) = gn { return q }\n return new N(3) }\nfn gone(k: arena.Mark) -> u8 { arena.back(k)\n return 1 }\nfn ends(k: arena.Mark) -> u8 { return 1 }\n'
W={
'here':('','let r = X[A]'),
'direct':('fn p(x: T) -> R { return X }','let r = p(A)'),
'two':('fn q(x: T) -> R { return X }\nfn p(x: T) -> R { return q(x) }','let r = p(A)'),
'clo':('','let r = get(|| X[A])'),
'inclo':('fn p(x: T) -> R { return get(|| X) }','let r = p(A)'),
'inclo2':('fn q(x: T) -> R { return X }\nfn p(x: T) -> R { return get(|| q(x)) }','let r = p(A)'),
'nest':('fn p(x: T) -> R { return get(|| get(|| X)) }','let r = p(A)'),
'given':('','let r = gett(|x| X, A)'),
'givein':('fn p(x: T) -> R { return gett(|x| X, x) }','let r = p(A)'),
'pass':('fn p(x: T, f: &fn(T) -> R) -> R { return f(x) }','let r = p(A, |x| X)'),
'put':('fn p(x: T, o: &mut Option<R>) { o.* = Some(X) }','var o: Option<R> = None\n p(A, &mut o)\n let Some(r) = o else { return }'),
'putclo':('fn p(x: T, o: &mut Option<R>) { run(|| { o.* = Some(X) }) }','var o: Option<R> = None\n p(A, &mut o)\n let Some(r) = o else { return }'),
'cloput':('','var o: Option<R> = None\n run(|| { o = Some(X[A]) })\n let Some(r) = o else { return }'),
'box':('struct H { a: R, n: u8 }\nfn p(x: T) -> H { return H(X, 1) }','let H(r, _) = p(A)'),
'inbox':('struct H { a: T, n: u8 }\nfn p(h: H) -> R { let H(x, _) = h\n return X }','let r = p(H(A, 1))'),
'inboxc':('struct H { a: T, n: u8 }\nfn p(h: H) -> R { return get(|| { let H(x, _) = h\n X }) }','let r = p(H(A, 1))'),
'opt':('fn p(x: T) -> Option<R> { return Some(X) }','let Some(r) = p(A) else { return }'),
'optclo':('fn geto2(f: &fn() -> Option<R>) -> Option<R> { return f() }\nfn p(x: T) -> Option<R> { return geto2(|| Some(X)) }','let Some(r) = p(A) else { return }'),
'cond':('fn p(x: T) -> Option<R> { if room2[0] == 0 { return Some(X) }\n return None }','let Some(r) = p(A) else { return }'),
'loop':('fn p(x: T) -> R { while true { return X }\n return p(x) }','let r = p(A)'),
}
out=[]
for e,(t,r,x,bef,a,aft0) in E.items():
    for w,(d,c) in W.items():
        def f(s):
            s=s.replace('X[A]',re.sub(r'\bx\b',lambda _:a if not a.startswith('&') or 1 else a,x)) if 'X[A]' in s else s
            s=re.sub(r'\bX\b',lambda _:x,s); s=re.sub(r'\bA\b(?!\()',lambda _:a,s)
            s=re.sub(r'(?<=[<(: ])T\b',lambda _:t,s); return re.sub(r'(?<=[<(: ])R\b(?!\()',lambda _:r,s)
        H=(HEAD+EXTRA).replace('TT',t).replace('RR',r)
        if 'gett(' not in d+c: H='\n'.join(l for l in H.split('\n') if not l.startswith('fn gett'))
        if 'get(' not in d+c: H='\n'.join(l for l in H.split('\n') if not l.startswith('fn get('))
        good={'[]u8':'see(r)','Shared<N>':'print("{r.v}")','arena.Mark':'arena.back(r)','u8':'print("{r}")'}[r]
        for k,aft in enumerate((aft0,good)): out.append(f'### {e}|{w}|{k}\n'+H+f(d)+'\nfn main() { trees = unsafe { arena.new(&mut room) }\n'+(' '+bef+'\n' if bef else '')+' '+f(c)+'\n '+aft+' }\n')
open('/tmp/ways2.txt','w').write(''.join(out)); print(len(out))
