# All small programs with marks of an arena and nodes: what was got while a mark was held is gone with it.
import itertools, sys, collections, os
from views import Bad
from owners import turns
PRE='''use arena
let z4: [4]u8 = [7, 0, 0, 0]
var room: [400]u8
var trees: arena.Arena
var sink: u16
var k: u8
fn tree(n: usize) -> *u8 { return arena.take(&mut trees, n) }
struct N { v: u16, line: [4]u8, next: Option<Shared<N>> } new unsafe tree
fn node() -> Shared<N> { return new N(7, z4, None) }
fn mark() -> arena.Mark { return unsafe { arena.mark(&mut trees) } }
fn both(m: arena.Mark, x: Shared<N>) { arena.back(m) }
fn pass(x: Shared<N>) -> Shared<N> { return x }
fn first(x: Shared<N>) -> []u8 { return x.line[..] }
fn c() -> bool { k += 1
 return k & 1 == 0 }
fn see(s: []u8) { sink ^= u16(s[0]) }
fn at(x: Shared<N>) { sink ^= x.v }
%%
'''
HEAD='''fn main() { trees = unsafe { arena.new(&mut room) }
 var x = node()
 var m = mark()
 var y = node()
 var n = mark()
 var s: []u8 = "x"
'''
E=frozenset()
class W:
    def __init__(w):
        w.i=0; w.dead=set(); w.gone=set(); w.k={}
        w.v={'x':(E,E),'s':(E,E)}; w.mk('m'); w.v['y']=w.now(); w.mk('n')
    def new(w): w.i+=1; return w.i
    def mk(w,m): w.k[m]=w.new()
    def held(w): return frozenset(w.k[m] for m in w.k if m not in w.gone)
    def now(w): h=w.held(); return (h,h)
    def end(w,i): w.dead.add(i)
    def ok(w,s):
        if s & w.dead: raise Bad
    def use(w,v): w.ok(w.v[v][0]|w.v[v][1])
    def top(w,v): w.ok(w.v[v][0])
    def need(w,m):
        if m in w.gone: raise Bad
    def set(w,v,new): w.v[v]=new
    def got(w,v): w.set(v,w.now())
    def copy(w,to,v): w.use(v); w.set(to,w.v[v])
    def cons(w,to,v): w.use(v); w.set(to,(w.held(),w.v[v][0]|w.v[v][1]))
    def thru(w,to,v): w.use(v); w.set(to,tuple(a|w.held() for a in w.v[v]))
    def next(w,to,v): w.top(v); d=w.v[v][1]; w.ok(d); w.set(to,(d,d))
    def view(w,v): w.top(v); w.set('s',(w.v[v][0],E))
    def see(w,v): w.use(v); w.set('s',(w.v[v][0]|w.v[v][1]|w.held(),E))
    def back(w,m): w.need(m); w.gone.add(m); w.end(w.k[m])
    def stay(w,m):
        w.need(m); w.gone.add(m); w.loose(w.k[m])
    def loose(w,i):
        w.v={v:tuple(a-{i} for a in x) for v,x in w.v.items()}
    def again(w,m):
        if m not in w.gone: w.end(w.k[m])
        w.gone.discard(m); w.mk(m)
    def move(w,to,m):
        w.need(m); i=w.k[m]; w.gone.add(m)
        if to not in w.gone: w.end(w.k[to])
        w.gone.discard(to); w.k[to]=i
    def swap(w):
        w.need('m'); w.need('n'); w.k['m'],w.k['n']=w.k['n'],w.k['m']
    def both(w,m,v):
        w.need(m); w.use(v)
        if w.k[m] in w.v[v][0]|w.v[v][1]: raise Bad
        w.back(m)
    def turn(w,v): i=w.new(); w.k['t']=i; w.got(v); del w.k['t']; w.end(i)
    def drop(w,m): w.end(w.k[m])
S={
'xn':('x = node()',lambda w:w.got('x')),'yn':('y = node()',lambda w:w.got('y')),'xy':('x = y',lambda w:w.copy('x','y')),'yx':('y = x',lambda w:w.copy('y','x')),
'xc':('x = new N(7, z4, Some(y))',lambda w:w.cons('x','y')),'yc':('y = new N(7, z4, Some(x))',lambda w:w.cons('y','x')),
'yt':('y = pass(x)',lambda w:w.thru('y','x')),
'xx':('if let Some(q) = x.next { y = q } else { y = x }',None),
'mb':('arena.back(m)',lambda w:w.back('m')),'nb':('arena.back(n)',lambda w:w.back('n')),'ms':('arena.stay(m)',lambda w:w.stay('m')),'ns':('arena.stay(n)',lambda w:w.stay('n')),
'mm':('m = mark()',lambda w:w.again('m')),'nm':('n = mark()',lambda w:w.again('n')),'nv':('n = m',lambda w:w.move('n','m')),'mv':('m = n',lambda w:w.move('m','n')),
'by':('both(m, y)',lambda w:w.both('m','y')),'bx':('both(n, x)',lambda w:w.both('n','x')),
'tx':('{ let t = mark()\n x = node() }',lambda w:w.turn('x')),
'sx':('s = x.line[..]',lambda w:w.view('x')),'sy':('s = y.line[..]',lambda w:w.view('y')),'sf':('s = first(x)',lambda w:w.see('x')),
'ux':('at(x)',lambda w:w.use('x')),'uy':('sink ^= y.v',lambda w:w.top('y')),'us':('see(s)',lambda w:w.use('s')),
}
del S['xx']
SH={
'line':('{0}\n {1}\n {2}\n {3}',[[0,1,2,3]]),
'if':('{0}\n if c() {{ {1} }} else {{ {2} }}\n {3}',[[0,1,'J',3],[0,2,'J',3]]),
'one':('{0}\n if c() {{ {1}\n {2} }}\n {3}',[[0,1,2,'J',3],[0,'J',3]]),
'while':('{0}\n while c() {{ {1}\n {2} }}\n {3}',[[0]+w+[3] for w in turns([1,2],[])]),
'break':('{0}\n loop {{ {1}\n if c() {{ break }}\n {2} }}\n {3}',[[0]+w+[3] for w in turns([1,2],[1])]),
'some':('{0}\n while c() {{ if c() {{ {1}\n break }}\n {2} }}\n {3}',[[0]+w+['J',3] for w in turns([2],[1])]+[[0]+w+['J',3] for w in turns([2],[])]),
}
ORDER='nm'
def run(w,way,st,meet):
    first=None
    for i in way:
        if i=='H': first=set(w.gone)
        elif i=='B':
            if w.gone-first: raise Bad
            for v in ORDER:
                if v in first and v not in w.gone: w.drop(v); w.gone.add(v)
        elif i=='J':
            if meet is None: return set(w.gone)
            for v in ORDER:
                if v in meet and v not in w.gone: w.drop(v); w.gone.add(v)
        else: S[st[i]][1](w)
def right(ways,st):
    meet=None
    try:
        if any('J' in w for w in ways): meet=set().union(*[run(W(),w,st,None) for w in ways])
        for w in ways: run(W(),w,st,meet)
    except Bad: return False
    return True
if __name__=='__main__':
    out=sys.argv[1]; ev=int(sys.argv[2]) if len(sys.argv)>2 else 1; os.makedirs(out,exist_ok=True); tot=collections.Counter(); exp=open(out+'.want','w')
    for sh,(t,ways) in SH.items():
        fs=[open(f'{out}/{sh}{k}.txt','w') for k in range(4)]
        for f in fs: f.write(PRE)
        for n,st in enumerate(itertools.product(S,S,S,['ux','uy','us','by'])):
            if n%ev and sh!='line': continue
            ok=right(ways,st); nm='_'.join(st); tot[sh,ok]+=1
            fs[n%4].write(f'### {nm}\n{HEAD} '+t.format(*[S[x][0] for x in st])+' }\n'); exp.write(f'{sh}\t{nm}\t{"ok" if ok else "no"}\n')
    print(sum(tot.values()),dict(tot))
