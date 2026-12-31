# All small programs with values that have one owner and a view in them: what is cleaned up uses and changes what it sees.
import itertools, sys, collections, os
from views import M, Bad
PRE='''own struct O { v: []mut u8 } drop fin
fn fin(o: O) { let O(v) = o
 v[0] = 9 }
own struct G { n: u8 } drop low
fn low(x: G) { let G(n) = x
 g[0] = n }
var g: [2]u8
var sink: u8
var k: u8
fn c() -> bool { k += 1
 return k & 1 == 0 }
fn see(s: []u8) { sink ^= s[0] }
fn eat(o: O) { }
fn eatg(o: G) { }
%%
'''
HEAD='''fn main() { var a: [2]u8
 var y: [2]u8
 var z: [2]u8
 var s: []u8 = "x"
 var h = G(1)
 var p = O(&mut y)
 var q = O(&mut z)
'''
OWN='hpq'
class W(M):
    def __init__(m): super().__init__(); m.gone=set(); m.v['h']=None
    def drop(m,v):
        if v=='h': m.write('g',0)
        else: m.write(*m.v[v])
    def need(m,v):
        if v in m.gone: raise Bad
    def give(m,v): m.need(v); m.gone.add(v)
    def fresh(m,v,x):
        old=None if v in m.gone else m.v[v]
        m.write(x,0) if x!='d' else None
        m.n+=1; m.st[x].append((m.n,'U'))
        if old: m.write(*old)
        m.v[v]=(x,m.n); m.gone.discard(v)
    def eat(m,v): m.give(v); m.drop(v)
    def move(m,to,v):
        m.give(v); m.write(*m.v[v])
        if to not in m.gone: m.drop(to)
        m.v[to]=m.v[v]; m.gone.discard(to)
    def newh(m):
        if 'h' not in m.gone: m.drop('h')
        m.gone.discard('h')
    def sub(m,v): m.need(v); m.of('s',v,'S')
    def poke(m,v): m.need(v); m.write(*m.v[v])
    def tmp(m,x): m.write(x,0)
    def dead(m,v):
        m.st['d']=[(0,'U')]; m.fresh(v,'d'); del m.st['d']
S={
'pa':('p = O(&mut a)',lambda m:m.fresh('p','a')), 'pg':('p = O(&mut g)',lambda m:m.fresh('p','g')), 'qa':('q = O(&mut a)',lambda m:m.fresh('q','a')),
'ep':('eat(p)',lambda m:m.eat('p')), 'eq':('eat(q)',lambda m:m.eat('q')), 'qp':('q = p',lambda m:m.move('q','p')), 'pq':('p = q',lambda m:m.move('p','q')),
'wp':('p.v[0] = 1',lambda m:m.poke('p')), 'sp':('s = p.v[..]',lambda m:m.sub('p')), 'sa':('s = a[..]',lambda m:m.bor('s','a',0,'S')), 'sg':('s = g[..]',lambda m:m.bor('s','g',0,'S')),
'us':('see(s)',lambda m:m.use('s')), 'ra':('sink ^= a[0]',lambda m:m.read('a',0)), 'wg':('g[0] = 1',lambda m:m.write('g',0)),
'to':('{ let o = O(&mut a) }',lambda m:m.tmp('a')), 'th':('{ let o = G(2) }',lambda m:m.tmp('g')), 'eh':('eatg(h)',lambda m:m.eat('h')), 'nh':('h = G(3)',lambda m:m.newh()),
'pd':('{ var d: [2]u8\n p = O(&mut d) }',lambda m:m.dead('p')), 'no':('k = 1',lambda m:None),
}
# J: ways meet; H: a loop begins; B: its next turn. Numbers of one shape name the meeting.
def turns(w,brk):
    out=[]
    for n in range(4): out.append(['H']+(w+['B'])*n+brk)
    return out
SH={
'line':('{0}\n {1}\n {2}\n {3}',[[0,1,2,3]]),
'if':('{0}\n if c() {{ {1} }} else {{ {2} }}\n {3}',[[0,1,'J',3],[0,2,'J',3]]),
'one':('{0}\n if c() {{ {1}\n {2} }}\n {3}',[[0,1,2,'J',3],[0,'J',3]]),
'while':('{0}\n while c() {{ {1}\n {2} }}\n {3}',[[0]+w+[3] for w in turns([1,2],[])]),
'break':('{0}\n loop {{ {1}\n if c() {{ break }}\n {2} }}\n {3}',[[0]+w+[3] for w in turns([1,2],[1])]),
'some':('{0}\n while c() {{ if c() {{ {1}\n break }}\n {2} }}\n {3}',[[0]+w+['J',3] for w in turns([2],[1])]+[[0]+w+['J',3] for w in turns([2],[])]),
}
def run(m,w,st,meet):
    """Up to the first meeting that is not known; gives what is gone there."""
    first=None
    for i in w:
        if i=='H': first=set(m.gone)
        elif i=='B':
            if m.gone-first: raise Bad
            for v in OWN:
                if v in first and v not in m.gone: m.drop(v); m.gone.add(v)
        elif i=='J':
            if meet is None: return set(m.gone)
            for v in OWN:
                if v in meet and v not in m.gone: m.drop(v); m.gone.add(v)
        else: S[st[i]][1](m)
    for v in 'qph':
        if v not in m.gone: m.drop(v)
def right(ways,st):
    meet=None
    try:
        if any('J' in w for w in ways): meet=set().union(*[run(W(),w,st,None) for w in ways])
        for w in ways: run(W(),w,st,meet)
    except Bad: return False
    return True
if __name__=='__main__':
    out=sys.argv[1]; os.makedirs(out,exist_ok=True); tot=collections.Counter(); exp=open(out+'.want','w')
    for sh,(t,ways) in SH.items():
        fs=[open(f'{out}/{sh}{k}.txt','w') for k in range(4)]
        for f in fs: f.write(PRE)
        for n,st in enumerate(itertools.product(S,S,S,['us','wp','ep','qp','no','ra','wg'])):
            if n%3 and sh!='line' and len(sys.argv)<3: continue
            ok=right(ways,st); nm='_'.join(st); tot[sh,ok]+=1
            fs[n%4].write(f'### {nm}\n{HEAD} '+t.format(*[S[x][0] for x in st])+' }\n'); exp.write(f'{sh}\t{nm}\t{"ok" if ok else "no"}\n')
    print(sum(tot.values()),dict(tot))
