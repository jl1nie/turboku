# ways3.py: the things done of ../../ways.py, by the ways out that it has not: tables, cleaning up, next, calls that go round, containers in containers, function values, chains
import os,re
D=os.path.dirname(os.path.abspath(__file__)); s=open(D+'/../../ways.py').read()
i=s.index('\nW={')+1; j=s.index('\n}\n',i)+3
W='''W={
'tab':('fn p(m: &mut T) { S }\\nlet tb: [1]fn(&mut T) = [p]','tb[0](&mut m)'),
'drop':('own struct D { a: &mut T } drop dd\\nfn dd(d: D) { let D(m) = d\\n S }','if true { let d = D(&mut m) }'),
'dropin':('own struct D { a: &mut T } drop dd\\nfn dd(d: D) { let D(m) = d\\n run(|| { S }) }','if true { let d = D(&mut m) }'),
'dropret':('own struct D { a: &mut T } drop dd\\nfn dd(d: D) { let D(m) = d\\n S }\\nfn p(m: &mut T) -> u8 { let d = D(m)\\n return 1 }','p(&mut m)'),
'dropgive':('own struct D { a: &mut T } drop dd\\nfn dd(d: D) { let D(m) = d\\n S }\\nfn eat(d: D) { }\\nfn p(m: &mut T) { eat(D(m)) }','p(&mut m)'),
'dropopt':('own struct D { a: &mut T } drop dd\\nfn dd(d: D) { let D(m) = d\\n S }\\nfn p(m: &mut T) { var d: Option<D> = Some(D(m))\\n d = None }','p(&mut m)'),
'next':('struct I { a: &mut T, n: u8 } next nn\\nfn nn(i: &mut I) -> Option<u8> { if i.n == 1 { return None }\\n i.n = 1\\n let m = &mut i.a.*\\n S\\n return Some(1) }','for z9 in I(&mut m, 0) { }'),
'nextin':('struct I { a: &mut T, n: u8 } next nn\\nfn nn(i: &mut I) -> Option<u8> { if i.n == 1 { return None }\\n i.n = 1\\n run(|| { let m = &mut i.a.*\\n S })\\n return Some(1) }','for z9 in I(&mut m, 0) { }'),
'nextfn':('struct I { a: &mut T, n: u8 } next nn\\nfn nn(i: &mut I) -> Option<u8> { if i.n == 1 { return None }\\n i.n = 1\\n let m = &mut i.a.*\\n S\\n return Some(1) }\\nfn p(m: &mut T) { for z9 in I(m, 0) { } }','p(&mut m)'),
'round':('fn p(i: u8, m: &mut T) { if i == 0 { S\\n return }\\n q(i - 1, m) }\\nfn q(i: u8, m: &mut T) { p(i, m) }','p(2, &mut m)'),
'roundin':('fn p(i: u8, m: &mut T) { if i == 0 { S\\n return }\\n run(|| { q(i - 1, m) }) }\\nfn q(i: u8, m: &mut T) { p(i, m) }','p(2, &mut m)'),
'tuple':('fn p(t: (&mut T, u8)) { let (m, _) = t\\n S }','p((&mut m, 1))'),
'optheld':('struct H { a: &mut T, n: u8 }\\nfn p(o: Option<H>) { if let Some(h) = o { let H(m, _) = h\\n S } }','p(Some(H(&mut m, 1)))'),
'heldheld':('struct H { a: &mut T, n: u8 }\\nstruct G { h: H }\\nfn p(g: G) { let G(h) = g\\n let H(m, _) = h\\n S }','p(G(H(&mut m, 1)))'),
'refheld':('struct H { a: &mut T, n: u8 }\\nfn p(h: &mut H) { let m = &mut h.a.*\\n S }','if true { var hh = H(&mut m, 1)\\n p(&mut hh) }'),
'refheldin':('struct H { a: &mut T, n: u8 }\\nfn p(h: &mut H) { run(|| { let m = &mut h.a.*\\n S }) }','if true { var hh = H(&mut m, 1)\\n p(&mut hh) }'),
'refheld2':('struct H { a: &mut T, n: u8 }\\nfn q(m: &mut T) { S }\\nfn p(h: &mut H) { q(&mut h.a.*) }','if true { var hh = H(&mut m, 1)\\n p(&mut hh) }'),
'fnval':('fn q(m: &mut T) { S }\\nfn p(f: fn(&mut T), m: &mut T) { f(m) }','p(q, &mut m)'),
'fnheld':('fn q(m: &mut T) { S }\\nstruct F { f: fn(&mut T), n: u8 }\\nfn p(f: F, m: &mut T) { f.f(m) }','p(F(q, 1), &mut m)'),
'fnenum':('fn q(m: &mut T) { S }\\nfn p(f: Option<fn(&mut T)>, m: &mut T) { if let Some(g) = f { g(m) } }','p(Some(q), &mut m)'),
'chain':('','for z9 in (0..1).map(|i| { S1\\n i }) { }'),
'chainin':('fn p(m: &mut T) { for z9 in (0..1).map(|i| { S\\n i }) { } }','p(&mut m)'),
'enum':('enum EM { E0, E1(&mut T) }\\nfn p(o: EM) { match o { E0 => { }\\n E1(m) => { S } } }','p(E1(&mut m))'),
'gen':('struct B<U> { x: U, k: u8 }\\nfn p(b: B<&mut T>) { let B(m, _) = b\\n S }','p(B(&mut m, 1))'),
'block':('','{ let m9 = &mut m\\n run(|| { let m = &mut m9.*\\n S }) }'),
}
'''
s=s[:i]+W+s[j:]; s=s.replace('/tmp/ways.txt',os.environ.get('OUT','/tmp/ways3.txt'))
exec(s)
