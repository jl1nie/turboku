#!/usr/bin/env python3
"""more.py TABLE [N] [SEED]: tables of ways of writing that gen.py has no core for: the Rust version ($RUST) and another compiler ($KU) have
to say the same, and the same has to come out. Lean is not asked: what differs is judged by hand (found-ku/3.txt, found/7.txt).
values: what an if, a match, a loop or a block gives is a reference. opens: patterns on parts of a variable while another part is lent.
chains: for, map, find .. over a part of a variable, with something done to that part or beside it. order: two values in one expression that look at or change the same."""
import sys, os, re, random, itertools, subprocess, collections
def values():
    H='var yes: bool = true\nvar g: []mut u8\nvar gg: u8\nstruct S { a: &mut u8, n: u8 }\nstruct O { f: []u8, g: u8 }\nenum E { No, On(u8), Tw(u8) }\nfn see(a: &u8) { }\nfn set(a: &mut u8) { a.* = 1 }\nfn give(mut a: &mut u8) -> &mut u8 { return a }\nfn eat(mut a: []u8) { }\n'
    W={ # ways a value comes
    'if':'if yes {{ {0} }} else {{ {0} }}','if2':'if yes {{ {0} }} else {{ {1} }}','blk':'{{ {0} }}','match':'match e {{ No => {0}\n On(k) => {1}\n Tw(k) => {0} }}',
    'loop':'loop {{ break {0} }}','ifloop':'loop {{ if yes {{ break {0} }}\n break {1} }}','iflet':'if let On(k) = e {{ {0} }} else {{ {1} }}','nest':'if yes {{ if yes {{ {0} }} else {{ {1} }} }} else {{ {0} }}','blk2':'{{ let q = 3\n {0} }}','plain':'{0}','arg':'give({0})'}
    V={'mut':('&mut x','&mut y'),'ref':('&x','&y'),'mutv':('p','r'),'fld':('s.a','r'),'refm':('&p.*','&r.*'),'mm':('&mut p.*','&mut r.*')}
    U={'let':'let z = {}\n','var':'var z: {t} = {}\n','set':'var z: {t} = &mut w\n z = {}\n','use':'set({})\n','put':'s.a = {}\n let z = 1\n','ret':None}
    A=['x = 1','let h = x','p.* = 1','r.* = 2','let h = p.*','s.a.* = 4','w = 3','let h = y']
    E=['let v = z','']
    def go():
        for (wn,w),(vn,v),(un,u) in itertools.product(W.items(),V.items(),U.items()):
            if u is None: continue
            t='&u8' if vn in('ref','refm') else '&mut u8'
            if wn=='arg' and t=='&u8': continue
            if t=='&u8' and un in('set','use','put'): continue
            for a in A:
                for e in ('z','-','zs'):
                    if un in('use','put') and e!='-': continue
                    val=w.format(*v); b=u.replace('{t}',t).replace('{}',val,1)
                    use={'z':' let v = z.*\n','-':'','zs':' let v = z.*\n let c = s.n\n'}[e]
                    # pre: who is borrowed
                    pre=''
                    if vn in('mutv','refm','mm'): pre=' var p: &mut u8 = &mut x\n var r: &mut u8 = &mut y\n'
                    if vn=='fld': pre=' var r: &mut u8 = &mut y\n'
                    need='p' in a.split('.')[0].split() 
                    if ('p.' in a) and 'var p' not in pre: continue
                    if ('r.' in a) and 'var r' not in pre: continue
                    yield f'{wn} {vn} {un} {a.replace(" ","_")} {e}',H+f'fn test(e: E, mut s: S) {{ var x: u8 = 0\n var y: u8 = 1\n var w: u8 = 2\n{pre} {b} {a}\n{use}}}\nfn main() {{ }}\n'
    return dict(go())
def opens():
    H='''use arena
var trees: arena.Arena
var yes: bool = true
var gl: []mut u8
enum K { Nu(u8), In(bool), Ls([]u8) } new trees
struct N { f: u8, g: u8 } new trees
enum E { No, On(u8), Li([]u8) }
struct S { f: Shared<K>, g: u8, e: E, l: []u8, n: Shared<N>, o: Option<[]u8>, a: [2]E }
fn see(a: &u8) { }
fn seel(a: []u8) { }
fn keep(mut a: []u8) { }
fn same(a: &mut S) -> &mut S { return a }
'''
    B={'g':'&mut x.g','f':'&mut x.f','e':'&mut x.e','l':'&mut x.l','n':'&mut x.n','o':'&mut x.o','a':'&mut x.a','a0':'&mut x.a[0]','all':'same(&mut x)','nog':None}
    T={'g':'u8','f':'Shared<K>','e':'E','l':'[]u8','n':'Shared<N>','o':'Option<[]u8>','a':'[2]E','a0':'E','all':'S'}
    P={'Nu':('Nu(z)','x.f'),'rNu':('Nu(ref z)','x.f'),'rLs':('Ls(ref z)','x.f'),'Ls':('Ls(z)','x.f'),'On':('On(z)','x.e'),'mOn':('On(ref mut z)','x.e'),'rLi':('Li(ref z)','x.e'),'mLi':('Li(ref mut z)','x.e'),'Li':('Li(z)','x.e'),'rO':('Some(ref z)','x.o'),'mO':('Some(ref mut z)','x.o'),'O':('Some(z)','x.o'),'rA':('Li(ref z)','x.a[0]'),'mA':('On(ref mut z)','x.a[i]'),'A':('On(z)','x.a[1]')}
    F={'if':'if let {p} = {w} {{ {c}\n {u} }}','else':'let {p} = {w} else {{ return }}\n {c}\n {u}','match':'match {w} {{ {p} => {{ {c}\n {u} }}\n _ => {{ }} }}','while':'while let {p} = {w} {{ {c}\n {u}\n break }}','and':'if yes && let {p} = {w} && yes {{ {c}\n {u} }}','ifval':'let h = if let {p} = {w} {{ {c}\n {u}\n 1 }} else {{ 2 }}'}
    C=['','x.g = 1','x.e = No','x.l = "a"','x.f = new Nu(2)','x.o = None','x.a[1] = No','let q = x.n.g','let q = &x','keep(x.l)']
    U={'z':'let v = z','-':'','y':'let v = y'}
    L={}
    for (h,hv),(b,bv),(p,(pp,w)),(f,fv),c,(u,uv) in itertools.product((('par','mut x: S, '),('var','x0: S, '),('ref','x: &mut S, ')),B.items(),P.items(),F.items(),C,U.items()):
        if b!='nog' and c not in ('','x.g = 1','let q = x.n.g'): continue
        if b=='nog' and u=='y' or h=='ref' and (b=='all' or c=='let q = &x'): continue
        pre='' if b=='nog' else f' var y: &mut {T[b]} = {bv}\n'
        post='' if b=='nog' or f=='else' and u=='y' else ' let v2 = y\n'
        L[f'{h} {b} {p} {f} {c.replace(" ","_")} {u}']=H+f'fn test({hv}i: u8) {{\n{" var x = x0" + chr(10) if h == "var" else ""}{pre} {fv.format(p=pp,w=w,c=c,u=uv)}\n{post}}}\nfn main() {{ arena.start(&mut trees, 2000) }}\n'
    return L
def chains():
    H='''struct S { f: u8, l: [3]u8, v: [..4]u8, t: [2][3]u8, i: I, o: Option<u8> }
struct I { a: u8, b: [3]u8 }
var gl: S
var ga: [3]u8
fn see(a: &u8) { }
fn two(a: &mut u8, b: u8) -> u8 { return b }
'''
    # where the elements are, something else of the same one, something beside it
    W={'l':('{x}.l','{x}.l[0]','{x}.f'),'v':('{x}.v','{x}.v[0]','{x}.l[1]'),'t0':('{x}.t[0]','{x}.t[1][0]','{x}.i.a'),'ib':('{x}.i.b','{x}.i.b[1]','{x}.i.a'),'cut':('{x}.l[1..]','{x}.l[0]','{x}.v[0]'),'vc':('{x}.v[..]','{x}.v[0]','{x}.f')}
    X={'var':'x','par':'x','ref':'x','glob':'gl','arr':'x[1]'}
    St=['','.rev()','.step_by(2)','.enumerate()','.rev().enumerate()','.filter(|c| true)','.rev().filter(|c| true)','.step_by(2).enumerate()','.zip(&ga)','.rev().zip(&ga)','.zip(&mut ga)']
    End={'for':'for {n} in {c} {{ {b}\n {u} }}','pair':'for y in {c} {{ {b}\n {w} }}','map':'let m = {c}.map(|{n}| {{ {b}\n {u}\n 1 }}).sum()','any':'let m = {c}.any(|{n}| {{ {b}\n {u}\n true }})','find':'let m = {c}.find(|{m}| true)\n {b}\n let k = m','fold':'let m = {c}.fold(0, |s, {m}| {{ {b}\n s }})'}
    Do={'look':'let q = {p}','put':'{p} = 1','lend':'let q = &{p}','call':'let q = two(&mut {p}, 1)','none':''}
    L={}
    for (wn,w),(xn,x),(i,s),(en,e),mut,(dn,d),which in itertools.product(W.items(),X.items(),enumerate(St),End.items(),(0,1),Do.items(),(1,2)):
        if dn=='none' and which==2: continue
        two='enumerate' in s or 'zip' in s
        if en=='pair' and not two: continue
        c='('+('&mut ' if mut else '&')+w[0].format(x=x)+')'+s
        n='(z, y)' if two and 'zip' not in s else '(y, z)' if two else 'y'
        if en in('map','any') and two: n=n[1:-1] if False else n
        u='y.* = 2' if mut else 'let k = y.*'
        fld='y.1' if 'enumerate' in s else 'y.0'
        w_=f'{fld}.* = 2' if mut else f'let k = {fld}.*'
        body=e.format(n=n,c=c,b=d.format(p=w[which].format(x=x)),u=u,w=w_,m='y')
        head={'var':'fn t() {\n var x: S\n','par':'fn t(mut x: S) {\n','ref':'fn t(x: &mut S) {\n','glob':'fn t() {\n','arr':'fn t(mut x: [2]S) {\n'}[xn]
        L[f'{wn} {xn} {i} {en} {mut} {dn} {which}']=H+head+' '+body+'\n}\nfn main() { }\n'
    return L
def order():
    H='''struct S { f: u8, l: [3]u8, v: [..4]u8, w: [..4]u8, i: I, o: Option<u8>, r: &mut u8 }
struct I { a: u8, b: [..3]u8 }
enum E { No, On(u8) }
var gl: [..4]u8
fn two(a: &mut u8, b: u8) -> u8 { return b }
fn lst(a: &mut [..4]u8, b: u8) -> u8 { return b }
fn sum(a: []u8) -> u8 { return 0 }
fn run(f: &mut fn()) -> u8 { f()
 return 1 }
fn ref(a: &mut [..4]u8) -> &mut u8 { return &mut a[0] }
'''
    V=['x.v[0]','u8(x.v.len)','sum(x.v[..])','two(&mut x.v[0], 1)','two(&mut x.f, x.f)','lst(&mut x.v, 1)','run(|| { x.v.clear() })','run(|| { x.f = 1 })','replace(&mut x.f, 2)','replace(&mut x.v[0], x.f)','if let Some(k) = x.v.pop() { k } else { 2 }','x.r.*','two(x.r, 1)','ref(&mut x.v).*','gl[0]','lst(&mut gl, 1)','x.i.b[x.f]','x.f']
    C=['x.v.push({v})','let _ = x.v.push({v})','x.v[{v}] = 1','x.v[0] = {v}','x.v[{v}] = {w}','x.v[0] += {v}','ref(&mut x.v).* = {v}','two(&mut x.v[0], {v})','two(&mut x.v[{v}], {w})','two(ref(&mut x.v), {v})','x.r.* = {v}','x.f = {v}','x.o = Some({v})','x.i = I({v}, x.i.b)','replace(&mut x.v[0], {v})','replace(&mut x.v[{v}], {w})','let q = &x.v[{v}]\n let k = {w}\n let m = q.*','let q = &mut x.v[{v}]\n let k = {w}\n q.* = 1','let q = x.v[..]\n let k = {v}\n let m = q.len','sum(x.v[{v}..{w}])','gl.push({v})','gl[0] = {v}','match {v} {{ 0 => x.v.clear()\n _ => {{ }} }}','let (a, b) = ({v}, {w})','let (a, b) = (&mut x.v[0], {v})\n a.* = b','while {v} > 0 {{ let k = {w}\n break }}','for n in 0..{v} {{ let k = {w} }}','for n in &x.v {{ let k = {v} }}','x = S({v}, x.l, x.v, x.w, x.i, x.o, x.r)']
    L={}
    for (h,hv),(i,c),(a,v),(b,w) in itertools.product((('par','mut x: S) { '),('var','mut x0: S) { var x = x0\n '),('ref','x: &mut S) { ')),enumerate(C),enumerate(V),enumerate(V)):
        if '{w}' not in c and b or h=='ref' and i==len(C)-1: continue
        L[f'{h} {i} {a} {b}']=H+'fn t('+hv+c.format(v=v,w=w)+'\n}\nfn main() { }\n'
    return L

def run(tool, text): return {l.split('\t')[0]: l.rstrip('\n').split('\t')[1:] for l in subprocess.run([tool, '/dev/stdin'], input=text, capture_output=True, text=True).stdout.splitlines()}
if __name__ == '__main__':
    L = {'values': values, 'opens': opens, 'chains': chains, 'order': order}[sys.argv[1]](); k = list(L); random.seed(int(sys.argv[3]) if len(sys.argv) > 3 else 1); random.shuffle(k)
    k = k[:int(sys.argv[2])] if len(sys.argv) > 2 else k; text = ''.join(f'### {n}\n{L[n]}' for n in k)
    a = run(os.environ.get('RUST', '.work/rust/release/ku-fuzz'), text); b = run(os.environ.get('KU', '.work/kuv/release/ku-fuzz-stages'), text); t = collections.Counter(); ex = {}
    for n in k:
        x, y = a[n], b.get(n, ['no answer', '']); u, v = x[0] == 'takes', y[0] == 'takes'
        s = ('both take' if x[1:] == y[1:] else 'DIFFERENT COMES OUT') if u and v else 'both refuse' if not u and not v else 'ONLY THE OTHER TAKES' if v else 'ONLY THE OTHER REFUSES ' + re.sub(r"main.ku:\d+: |'\w+'|line \d+", '', y[0])[:110]
        t[s] += 1; ex.setdefault(s, n + '\n' + L[n] + '   ' + x[0][:150])
    print(len(k))
    for s, n in t.most_common(): print(f'{n:7} {s}' + ('' if s.startswith('both') else '   ' + ex[s]))
