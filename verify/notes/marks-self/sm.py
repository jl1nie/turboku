import re,sys,collections
W=set("again bounds.look bounds.loop_ bounds.stmt bounds.visit bounds.test bounds.join_to check.arms check.function check.maybe check.turns record syms.names heads.types_of value.elements stmt.cases write gen.best gen.only_x gen.turns code.names walk.rest main".split())
S=collections.Counter();R=collections.Counter();B=collections.Counter()
for f in sys.argv[1:]:
    for l in open(f):
        m=re.match(r'(\w+) (left|back|read) (\w+) (.*) \| (\d+) (\d+)$',l)
        if not m: continue
        st,k,lo,t,n,mx=m.groups(); t=re.sub(r'(\.\d+)(?=[<+ ]|$)','',t)
        if k=='read':
            if lo!='above' and st!='lex': R[st,lo,'<'.join(t.split('<')[:3])]+=int(n)
            continue
        who,_,of=t.partition(' : '); c=[x for x in who.split('<') if x not in('arena.back','mem.forget','arena.forget')]
        if not c or c[0] not in W: 
            continue
        if k=='left': S[st,lo,c[0],of]+=int(n)
        else: B[st,lo,c[0]]+=int(n)
for k,v in sorted(B.items()): print('back',*k,v)
for k,v in sorted(S.items()): print('left',*k,v)
for k,v in sorted(R.items()): print('READ',*k,v)
