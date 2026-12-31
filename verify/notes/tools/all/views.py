# All small programs with views, and what is right: every way through one is walked with a stack of borrows for each array
# (as in Stacked Borrows). A program is wrong if on some way a view is used that somebody else has overtaken, or whose
# array is gone, or one of a local array is put into a global variable.
import itertools, sys, collections
PRE='''var g: [2]u8
var v: []u8
var sink: u8
var k: u8
fn c() -> bool { k += 1
 return k & 1 == 0 }
fn see(s: []u8) { sink ^= s[0] }
fn wg() { g[0] = 1 }
fn rg() { sink ^= g[0] }
%%
'''
HEAD='''fn main() { var a: [2]u8
 var z: [2]u8
 var s: []u8 = "x"
 var t: []u8 = "x"
 var p: []mut u8 = &mut z
 var q: []mut u8 = p[..0] if0
'''
HEAD='''fn main() { var a: [2]u8
 var y: [2]u8
 var z: [2]u8
 var s: []u8 = "x"
 var t: []u8 = "x"
 var p: []mut u8 = &mut y
 var q: []mut u8 = &mut z
'''
class Bad(Exception): pass
class M:
    def __init__(m):
        m.n=0; m.st={x:[(0,'U')] for x in 'aygz'}; m.v={'s':None,'t':None}
        m.bor('p','y',0,'U'); m.bor('q','z',0,'U')
    def read(m,x,tag):
        st=m.st.get(x)
        if st is None: raise Bad
        i=next((i for i,e in enumerate(st) if e[0]==tag),None)
        if i is None: raise Bad
        m.st[x]=st[:i+1]+[e for e in st[i+1:] if e[1]!='U']
    def write(m,x,tag):
        st=m.st.get(x)
        if st is None: raise Bad
        i=next((i for i,e in enumerate(st) if e[0]==tag),None)
        if i is None or st[i][1]!='U': raise Bad
        m.st[x]=st[:i+1]
    def bor(m,w,x,tag,kind):
        (m.write if kind=='U' else m.read)(x,tag); m.n+=1; m.st[x].append((m.n,kind)); m.v[w]=(x,m.n)
    def of(m,w,frm,kind):
        if m.v[frm] is None: m.v[w]=None; return
        m.bor(w,*m.v[frm],kind)
    def use(m,w):
        if m.v[w]: m.read(*m.v[w])
    def copy(m,w,frm): m.use(frm); m.v[w]=m.v[frm]
    def keep(m,w):
        m.use(w)
        if m.v[w] and m.v[w][0]!='g': raise Bad
    def none(m,w): m.v[w]=None
    def block(m,w,kind):
        m.st['d']=[(0,'U')]; m.bor(w,'d',0,kind); del m.st['d']
S={ # text: what it does
'sa':('s = a[..]',lambda m:m.bor('s','a',0,'S')), 'sg':('s = g[..]',lambda m:m.bor('s','g',0,'S')),
'ts':('t = s',lambda m:m.copy('t','s')), 'st':('s = t[..]',lambda m:m.copy('s','t')), 'sp':('s = p[..]',lambda m:m.of('s','p','S')),
'pa':('p = &mut a',lambda m:m.bor('p','a',0,'U')), 'pg':('p = &mut g',lambda m:m.bor('p','g',0,'U')),
'qp':('q = &mut p[..]',lambda m:m.of('q','p','U')), 'pp':('p = &mut p[..]',lambda m:m.of('p','p','U')), 'pq':('p = &mut q[..]',lambda m:m.of('p','q','U')),
'wa':('a[0] = 1',lambda m:m.write('a',0)), 'ra':('sink ^= a[0]',lambda m:m.read('a',0)),
'wg':('g[0] = 1',lambda m:m.write('g',0)), 'cw':('wg()',lambda m:m.write('g',0)), 'cr':('rg()',lambda m:m.read('g',0)),
'us':('see(s)',lambda m:m.use('s')), 'ut':('sink ^= t[0]',lambda m:m.use('t')),
'wp':('p[0] = 1',lambda m:m.write(*m.v['p'])), 'rp':('see(p)',lambda m:m.use('p')), 'wq':('q[0] = 1',lambda m:m.write(*m.v['q'])),
'sd':('{ var d: [2]u8\n s = d[..] }',lambda m:m.block('s','S')), 'pd':('{ var d: [2]u8\n p = &mut d }',lambda m:m.block('p','U')),
'vs':('v = s',lambda m:m.keep('s')), 'sv':('s = v[..]',lambda m:m.none('s')), 'uv':('see(v)',lambda m:None),
}
# Shapes: the text with places, and the ways through them.
def rep(x): return [x*n for n in range(4)]
SH={
'line':('{0}\n {1}\n {2}\n {3}',[[0,1,2,3]]),
'if':('{0}\n if c() {{ {1} }} else {{ {2} }}\n {3}',[[0,1,3],[0,2,3]]),
'one':('{0}\n if c() {{ {1}\n {2} }}\n {3}',[[0,1,2,3],[0,3]]),
'while':('{0}\n while c() {{ {1}\n {2} }}\n {3}',[[0]+w+[3] for w in rep([1,2])]),
'head':('while c() {{ {0}\n {1}\n {2} }}\n {3}',[w+[3] for w in rep([0,1,2])]),
'break':('{0}\n loop {{ {1}\n if c() {{ break }}\n {2} }}\n {3}',[[0]+w+[1,3] for w in rep([1,2])]),
'next':('{0}\n while c() {{ {1}\n if c() {{ continue }}\n {2} }}\n {3}',[[0]+sum(w,[])+[3] for n in range(4) for w in itertools.product([[1],[1,2]],repeat=n)]),
'match':('{0}\n loop {{ if c() {{ {1}\n break }} else {{ {2} }} }}\n {3}',[[0]+w+[1,3] for w in rep([2])]),
}
def right(ways,st):
    for w in ways:
        m=M()
        try:
            for i in w: S[st[i]][1](m)
        except Bad: return False
    return True
USES=['us','ut','wp','rp','wq','vs','uv']
MAKES=['sa','sg','ts','sp','pa','pg','qp','pp','pq','sd','pd','sv','vs']
if __name__=='__main__':
    out=sys.argv[1]; import os
    os.makedirs(out,exist_ok=True); tot=collections.Counter()
    exp=open(out+'.want','w')
    for sh,(t,ways) in SH.items():
        fs=[open(f'{out}/{sh}{k}.txt','w') for k in range(4)]
        for f in fs: f.write(PRE)
        for n,st in enumerate(itertools.product(MAKES,S,S,USES)):
            ok=right(ways,st); nm='_'.join(st); tot[sh,ok]+=1
            fs[n%4].write(f'### {nm}\n{HEAD} '+t.format(*[S[x][0] for x in st])+' }\n'); exp.write(f'{sh}\t{nm}\t{"ok" if ok else "no"}\n')
    print(sum(tot.values()),dict(tot))
