# All small programs with views where some of it is done in a closure that is called at once: as if it stood there,
# but that a view of something here does not go into a variable around the closure.
import itertools, sys, collections, os
import views
from views import M, Bad, S, HEAD, rep
PRE=views.PRE.replace('%%\n','fn run(f: &fn()) { f() }\nfn on(f: &fn()) { run(&f) }\n%%\n')
def inner(st,m):
    # What may not be put into a variable from outside of the closure.
    if st in ('sa','ts','st','sp','pa','qp','pq'): raise Bad
    if st in ('sd','pd'): raise Bad
    S[st][1](m)
SH={ # which are inside of a closure: 1
'mid':('{0}\n run(|| {{ {1} }})\n {2}\n {3}',[[0,(1,),2,3]]),
'two':('{0}\n run(|| {{ {1}\n {2} }})\n {3}',[[0,(1,),(2,),3]]),
'deep':('{0}\n on(|| {{ run(|| {{ {1} }})\n {2} }})\n {3}',[[0,(1,),(2,),3]]),
'if':('{0}\n if c() {{ run(|| {{ {1} }}) }} else {{ {2} }}\n {3}',[[0,(1,),3],[0,2,3]]),
'inif':('{0}\n run(|| {{ if c() {{ {1} }} else {{ {2} }} }})\n {3}',[[0,(1,),3],[0,(2,),3]]),
'while':('{0}\n while c() {{ run(|| {{ {1} }})\n {2} }}\n {3}',[[0]+w+[3] for w in rep([(1,),2])]),
'loop':('{0}\n run(|| {{ while c() {{ {1}\n {2} }} }})\n {3}',[[0]+w+[3] for w in rep([(1,),(2,)])]),
}
def right(ways,st):
    for w in ways:
        m=M()
        try:
            for i in w:
                if isinstance(i,tuple): inner(st[i[0]],m)
                else: S[st[i]][1](m)
        except Bad: return False
    return True
if __name__=='__main__':
    out=sys.argv[1]; ev=int(sys.argv[2]); os.makedirs(out,exist_ok=True); tot=collections.Counter(); exp=open(out+'.want','w')
    for sh,(t,ways) in SH.items():
        fs=[open(f'{out}/{sh}{k}.txt','w') for k in range(4)]
        for f in fs: f.write(PRE)
        for n,st in enumerate(itertools.product(views.MAKES,S,S,views.USES)):
            if n%ev: continue
            ok=right(ways,st); nm='_'.join(st); tot[sh,ok]+=1
            fs[(n//ev)%4].write(f'### {nm}\n{HEAD} '+t.format(*[S[x][0] for x in st])+' }\n'); exp.write(f'{sh}\t{nm}\t{"ok" if ok else "no"}\n')
    print(sum(tot.values()),dict(tot))
