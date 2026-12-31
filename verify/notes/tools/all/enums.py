# All small programs with views of what is in an enum: in a variable, in a global variable, in a node.
import itertools, sys, collections, os
from views import M, Bad, rep
PRE='''enum Q { A([2]u8), B(u16) }
let z2: [2]u8 = [7, 7]
var room: [300]u8
var low: usize = 300
fn take(n: usize) -> *u8 { low -= n
 return (&mut room[low]) as *u8 }
struct N { q: Q, v: u8 } new unsafe take
var g: Q
var sink: u8
var k: u8
fn c() -> bool { k += 1
 return k & 1 == 0 }
fn see(s: []u8) { sink ^= s[0] }
fn cg() { g = B(9) }
fn ce(e: &mut Q) { e.* = B(9) }
fn cx(x: Shared<N>) { x.q = B(9) }
fn mg(e: &Q, s: []u8) { sink ^= s[0] }
fn vg(e: &Q) -> []u8 { if let A(ref w) = e.* { return w[..] }
 return "x" }
%%
'''
HEAD='''fn main() { var e = A(z2)
 g = A(z2)
 let x = new N(A(z2), 1)
 let y = new N(A(z2), 1)
 var s: []u8 = "x"
 var t: []u8 = "x"
'''
class W(M):
    def __init__(m): m.n=0; m.st={x:[(0,'U')] for x in 'egn'}; m.v={'s':None,'t':None}
    def whole(m,x): m.write(x,0)
S={
'se':('if let A(ref w) = e { s = w[..] }',lambda m:m.bor('s','e',0,'S')),'sg':('if let A(ref w) = g { s = w[..] }',lambda m:m.bor('s','g',0,'S')),'sn':('if let A(ref w) = x.q { s = w[..] }',lambda m:m.bor('s','n',0,'S')),
'sf':('s = vg(&e)',lambda m:m.bor('s','e',0,'S')),'sG':('s = vg(&g)',lambda m:m.bor('s','g',0,'S')),
'ts':('t = s',lambda m:m.copy('t','s')),'st':('s = t[..]',lambda m:m.copy('s','t')),
'ee':('e = B(9)',lambda m:m.whole('e')),'eg':('g = B(9)',lambda m:m.whole('g')),'en':('y.q = B(9)',lambda m:m.whole('n')),
'we':('if let A(ref mut w) = e { w[0] = 1 }',lambda m:m.whole('e')),'wg':('if let A(ref mut w) = g { w[0] = 1 }',lambda m:m.whole('g')),'wn':('if let A(ref mut w) = y.q { w[0] = 1 }',lambda m:None),
'cg':('cg()',lambda m:m.whole('g')),'ce':('ce(&mut e)',lambda m:m.whole('e')),'cG':('ce(&mut g)',lambda m:m.whole('g')),'cx':('cx(y)',lambda m:m.whole('n')),
're':('if let B(n) = e { sink ^= 1 }',lambda m:m.read('e',0)),'mg':('mg(&g, s)',lambda m:(m.read('g',0),m.use('s'))),'nv':('y.v = 3',lambda m:None),
'us':('see(s)',lambda m:m.use('s')),'ut':('see(t)',lambda m:m.use('t')),
}
MK=['se','sg','sn','sf','sG']
SH={
'line':('{0}\n {1}\n {2}\n {3}',[[0,1,2,3]]),
'if':('{0}\n if c() {{ {1} }} else {{ {2} }}\n {3}',[[0,1,3],[0,2,3]]),
'while':('{0}\n while c() {{ {1}\n {2} }}\n {3}',[[0]+w+[3] for w in rep([1,2])]),
'break':('{0}\n loop {{ {1}\n if c() {{ break }}\n {2} }}\n {3}',[[0]+w+[1,3] for w in rep([1,2])]),
}
for a,x,nm in [('e','e','e'),('g','g','g'),('x.q','n','x')]:
    SH['in'+nm]=('{0}\n if let A(ref w) = '+a+' {{ {1}\n {2}\n sink ^= w[0] }}\n {3}',[[0,('b',x),1,2,'u',3]])
    SH['run'+nm]=('{0}\n if let A(ref w) = '+a+' {{ run(|| {{ {1}\n {2} }})\n sink ^= w[0] }}\n {3}',[[0,('b',x),1,2,'u',3]])
PRE=PRE.replace('%%\n','fn run(f: &fn()) { f() }\n%%\n')
MAY=('se','sg','sn')
def right(ways,st,sh):
    # What names into an enum may find nothing there.
    out=[]
    for w in ways:
        pos=[n for n,i in enumerate(w) if isinstance(i,int) and st[i] in MAY]
        for r in range(1<<len(pos)): out.append([i for n,i in enumerate(w) if n not in pos or r>>pos.index(n)&1])
    for w in out:
        m=W()
        try:
            for i in w:
                if isinstance(i,tuple): m.bor('w',i[1],0,'S')
                elif i=='u': m.use('w')
                else:
                    if sh.startswith('run') and i in (1,2) and st[i] in ('se','ts','st','sf'): raise Bad
                    S[st[i]][1](m)
        except Bad: return False
    return True
if __name__=='__main__':
    out=sys.argv[1]; os.makedirs(out,exist_ok=True); tot=collections.Counter(); exp=open(out+'.want','w')
    for sh,(t,ways) in SH.items():
        fs=[open(f'{out}/{sh}{k}.txt','w') for k in range(4)]
        for f in fs: f.write(PRE)
        for n,st in enumerate(itertools.product(MK,S,S,['us','ut'] if len(S)<30 else ['us'])):
            ok=right(ways,st,sh); nm='_'.join(st); tot[sh,ok]+=1
            fs[n%4].write(f'### {nm}\n{HEAD} '+t.format(*[S[x][0] for x in st])+' }\n'); exp.write(f'{sh}\t{nm}\t{"ok" if ok else "no"}\n')
    print(sum(tot.values()),dict(tot))
