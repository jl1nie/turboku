"""within.py FILE...: programs that use one variable several times inside one expression: all pairs of a use and a use, before and behind
the one that gives it away, for four kinds of values. They are spread over the files, for `KU_CASES` of tests/core.rs, which asks
the judge in Lean about each, and for `ku-fuzz`. What is right also has to write the same with every setting, and drop once."""
import sys
import itertools
K={'own':dict(ty='F',mk='F(1)',pre='''own struct F { n: u8 } drop end
fn end(f: F) { let F(n) = f
 print("d{n} ") }
fn mk() -> F { return F(1) }
''',see='see(&x)',up='up(&mut x)',rd='x.n',R='&F',W='&mut F',r='&x',w='&mut x',b=('f.n','f.n += 1\n return f.n')),
'pair':dict(ty='P',pre='''own struct F { n: u8 } drop end
struct P { f: F, k: u8 }
fn end(f: F) { let F(n) = f
 print("d{n} ") }
fn mk() -> P { return P(F(1), 2) }
''',see='see(&x)',up='up(&mut x)',rd='x.f.n',R='&P',W='&mut P',r='&x',w='&mut x',b=('f.f.n','f.f.n += 1\n return f.f.n')),
'view':dict(ty='[]mut u8',pre='''var g: [4]u8
fn mk() -> []mut u8 from static { return &mut g[..] }
''',see='see(x)',up='up(&mut x[..])',rd='x[0]',R='[]u8',W='[]mut u8',r='x[1..]',w='&mut x[1..]',b=('f[0]','f[0] += 1\n return f[0]')),
'mut':dict(ty='&mut u8',pre='''var g: u8
fn mk() -> &mut u8 from static { return &mut g }
''',see='see(x)',up='up(&mut x.*)',rd='x.*',R='&u8',W='&mut u8',r='&x.*',w='&mut x.*',b=('f.*','f.* += 1\n return f.*'))}
out=[]
for kn,k in K.items():
    pre=k['pre']+'''fn see(f: %s) -> u8 { return %s }
fn up(f: %s) -> u8 { %s }
fn eat(f: %s) -> u8 { return 5 }
fn back(f: %s) -> %s { return f }
fn may(n: u8) -> Option<u8> { if n == 9 { return None }
 return Some(n) }
fn run(f: &fn() -> u8) -> u8 { return f() }
fn aa(a: u8, b: u8) -> u8 { return a * 10 + b }
fn av(a: u8, f: %s) -> u8 { return a }
fn va(f: %s, a: u8) -> u8 { return a }
fn ra(f: %s, a: u8) -> u8 { return a + see(f) }
fn wa(f: %s, a: u8) -> u8 { return a + up(f) }
fn rv(f: %s, v: %s) -> u8 { return 1 }
fn vr(v: %s, f: %s) -> u8 { return 1 }
fn vv(v: %s, f: %s) -> u8 { return 1 }
fn aav(a: u8, b: u8, f: %s) -> u8 { return a + b }
'''%(k['R'],k['b'][0],k['W'],k['b'][1],k['ty'],k['ty'],k['ty'],k['ty'],k['ty'],k['R'],k['W'],k['R'],k['ty'],k['ty'],k['R'],k['ty'],k['ty'],k['ty'])
    if kn in('view','mut'): pre=pre.replace('fn back(f: %s) -> %s {'%(k['ty'],k['ty']),'fn back(f: %s) -> %s from f {'%(k['ty'],k['ty']))
    A=[k['see'],k['up'],k['rd'],'eat(x)','may(%s)?'%k['see'],'may(eat(x))?','if c { eat(x) } else { %s }'%k['rd'],'if %s == 1 { 2 } else { 3 }'%k['see'],'run(|| { return %s })'%k['see'],'run(|| { return %s })'%k['up'],'eat(back(x))','1']
    V=['x','back(x)']
    E=[]
    for a in A:
        for b in A: E+= ['aa(%s, %s)'%(a,b),'%s + %s'%(('(%s)'%a if a.startswith('if') else a),b) ]
        for v in V: E+=['av(%s, %s)'%(a,v),'va(%s, %s)'%(v,a)]+['aav(%s, %s, %s)'%(a,b,v) for b in A[:5]]
        E+=['ra(%s, %s)'%(k['r'],a),'wa(%s, %s)'%(k['w'],a)]
    for v in V: E+=['rv(%s, %s)'%(k['r'],v),'vr(%s, %s)'%(v,k['r'])]+['vv(%s, %s)'%(v,u) for u in V]
    for i,e in enumerate(E):
        for j,after in enumerate(['','\n print("{%s}")'%k['see'],'\n x = mk()\n print("{%s}")'%k['see']]):
            if j and i%3!=j: continue
            out.append('### %s\n'%('%s %s'%(kn,e.replace('\n',' ')))+pre+'fn go(c: bool) -> Option<u8> { var x = mk()\n let r = %s\n print("{r} ")%s\n return Some(r) }\nfn main() { let _ = go(true)\n let _ = go(false) }\n'%(e,after))
files = sys.argv[1:]
for i, f in enumerate(files): open(f, 'w').write(''.join(out[i::len(files)]))
print(len(out), 'programs')
