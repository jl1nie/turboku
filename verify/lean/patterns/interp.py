# interp.py: runs the programs of two.py step by step and looks at every use of a reference: is what it leads to
# still there, and has it changed since? This asks neither ku nor rustc.
import random,re
class Cell:
    __slots__=('kind','sub','val','w','r','dead')
    def __init__(s,kind,sub=None,val=None): s.kind=kind; s.sub=sub or {}; s.val=val; s.w=[]; s.r=[]; s.dead=False
class Ref:
    n=0
    __slots__=('to','mut','born','chain','id')
    def __init__(s,to,mut,born,chain): Ref.n+=1; s.id=Ref.n; s.to=to; s.mut=mut; s.born=born; s.chain=chain|{s.id}
FL={'SR':('a','b'),'SM':('a','n'),'SO':('o','d'),'D':('e','f')}
class Stop(Exception): pass
class Run:
    def __init__(s,rnd): s.r=rnd; s.t=0; s.env=[{}]; s.bad=set(); s.steps=0
    # values are trees: ('E',tag,a,b) ('S',{..}) ('A',[..]) Ref, None, ('Some',v), int
    def cell(s,v):
        if isinstance(v,tuple) and v[0]=='E': return Cell('E',{'0':Cell('I',val=v[2]),'1':Cell('I',val=v[3])},v[1])
        if isinstance(v,tuple) and v[0]=='S': return Cell('S',{k:s.cell(x) for k,x in v[1].items()})
        if isinstance(v,tuple) and v[0]=='A': return Cell('A',{str(i):s.cell(x) for i,x in enumerate(v[1])})
        if isinstance(v,tuple) and v[0]=='Some': return Cell('O',{'0':s.cell(v[1])},True)
        if v is None: return Cell('O',{},False)
        return Cell('I',val=v)
    def all(s,c): yield c; yield from (y for x in list(c.sub.values()) for y in s.all(x))
    def get(s,c,chain=frozenset()):
        s.t+=1
        for x in s.all(c): x.r.append((s.t,chain))
        return s.val(c)
    def val(s,c):
        if c.kind=='E': return ('E',c.val,c.sub['0'].val,c.sub['1'].val)
        if c.kind=='S': return ('S',{k:s.val(x) for k,x in c.sub.items()})
        if c.kind=='A': return ('A',[s.val(x) for x in c.sub.values()])
        if c.kind=='O': return ('Some',s.val(c.sub['0'])) if c.val else None
        return c.val
    def put(s,c,v,chain=frozenset()):
        s.t+=1
        def go(c,v):
            c.w.append((s.t,chain))
            if c.kind=='E': c.val=v[1]; go(c.sub['0'],v[2]); go(c.sub['1'],v[3])
            elif c.kind=='S': [go(c.sub[k],v[1][k]) for k in c.sub]
            elif c.kind=='A': [go(c.sub[k],v[1][int(k)]) for k in c.sub]
            elif c.kind=='O':
                c.val=v is not None
                if v is not None:
                    if '0' in c.sub and isinstance(v[1],(int,Ref)): go(c.sub['0'],v[1])
                    else: c.sub={'0':s.cell(v[1])}; c.sub['0'].w.append((s.t,chain))
                elif '0' in c.sub: c.sub['0'].w.append((s.t,chain))
            else: c.val=v
        go(c,v)
    def use(s,p):
        """p is followed: what is wrong with it?"""
        assert isinstance(p,Ref),p
        if p.to.dead: s.bad.add('GONE'); raise Stop
        for c in s.all(p.to):
            for t,ch in c.w:
                if t>p.born and p.id not in ch: s.bad.add('changed under &mut' if p.mut else 'CHANGED under &')
            if p.mut:
                for t,ch in c.r:
                    if t>p.born and p.id not in ch: s.bad.add('read under &mut')
        return p.to
    # places: (cell, chain, mut)
    def place(s,x):
        m=re.match(r'\w+',x); v=m[0]; x=x[m.end():]
        for e in reversed(s.env):
            if v in e: c=e[v]; break
        else: raise KeyError(v)
        ch=frozenset()
        def auto(c,ch):
            while c.kind=='I' and isinstance(c.val,Ref): p=c.val; c=s.use(p); ch=ch|p.chain
            return c,ch
        while x:
            if x.startswith('.*'): p=c.val; c=s.use(p); ch=ch|p.chain; x=x[2:]
            elif x[0]=='.': m=re.match(r'\.(\w+)',x); c,ch=auto(c,ch); c=c.sub[m[1]]; x=x[m.end():]
            else: m=re.match(r'\[(\d)\]',x); c,ch=auto(c,ch); c=c.sub[m[1]]; x=x[m.end():]
        return c,ch
    def split(s,a):
        out=[];d=0;b=''
        for ch in a:
            if ch in '([': d+=1
            if ch in ')]': d-=1
            if ch==',' and d==0: out.append(b.strip()); b=''
            else: b+=ch
        if b.strip(): out.append(b.strip())
        return out
    def child(s,p,mut=None): return Ref(p.to,p.mut if mut is None else mut,s.tick(),p.chain)
    def tick(s): s.t+=1; return s.t
    def ex(s,x):
        x=x.strip()
        if x.startswith('&mut '): c,ch=s.place(x[5:]); return Ref(c,True,s.tick(),ch)
        if x[0]=='&': c,ch=s.place(x[1:]); s.get(c,ch); return Ref(c,False,s.tick(),ch)
        if x=='None': return None
        m=re.match(r'(\w+)\(',x)
        if m and x.endswith(')'):
            f=m[1]; a=[s.ex(y) for y in s.split(x[m.end():-1])]
            if f=='N': return ('E','N',a[0],0)
            if f=='P': return ('E','P',a[0],a[1])
            if f=='Some': return ('Some',a[0])
            if f in FL: return ('S',dict(zip(FL[f],a)))
            for p in a: s.use(p)
            if f in('id','id16','low'): return s.child(a[0],False)
            if f=='idm': return s.child(a[0])
            if f=='pick': return s.child(s.r.choice(a),False)
            if f=='geta': return s.get(a[0].to.sub['a'],a[0].chain)
            if f=='getm': q=a[0].to.sub['a'].val; s.use(q); return Ref(q.to,True,s.tick(),q.chain|a[0].chain)
            if f in('getd','atm'): return Ref(a[0].to.sub['f' if f=='getd' else '0'],True,s.tick(),a[0].chain)
            if f=='at0': return Ref(a[0].to.sub['0'],False,s.tick(),a[0].chain)
            if f in('see','see16'): s.get(a[0].to,a[0].chain); return 0
            if f=='poke': s.put(a[0].to,('E','N',3,0),a[0].chain); return 0
            if f=='poke16': s.put(a[0].to,7,a[0].chain); return 0
            raise Exception('call '+x)
        if re.fullmatch(r'\d+',x): return int(x)
        c,ch=s.place(x); return s.get(c,ch)
    def block(s,L,i,run):
        """from L[i] to its closing line; gives the line behind it"""
        s.env.append({}); 
        while not re.fullmatch(r'\s*\}\)?',L[i]): i=s.line(L,i,run)
        for c in s.env.pop().values():
            for x in s.all(c): x.dead=True
        return i+1
    def bind(s,v,x): s.env[-1][v]=s.cell(x)
    def over(s,L,i):
        d=0
        while True:
            l=L[i].strip(); d+=l.count('{')-l.count('}'); i+=1
            if d==0: return i
    def match(s,pat,c,ch):
        m=re.fullmatch(r'Some\((ref mut |ref )?(\w+)\)',pat)
        if m:
            s.get(c,ch) if not m[1] else c.r.append((s.tick(),ch))
            if not c.val: return None
            q=c.sub['0']; return {m[2]: Ref(q,'mut' in m[1],s.tick(),ch) if m[1] else s.val(q)}
        m=re.fullmatch(r'P\((ref mut|ref) (\w+), (ref mut|ref) (\w+)\)',pat); c.r.append((s.tick(),ch))
        if c.val!='P': return None
        t=s.tick(); return {m[2]:Ref(c.sub['0'],'mut' in m[1],t,ch),m[4]:Ref(c.sub['1'],'mut' in m[3],t,ch)}
    def line(s,L,i,run):
        s.steps+=1
        if s.steps>3000: raise Stop
        l=L[i].strip()
        if l in('if c() {','while c() {','run(|| {'):
            n=s.r.randint(0,1) if l[0]=='i' else s.r.randint(0,3) if l[0]=='w' else s.r.randint(1,2)
            for _ in range(n): s.block(L,i+1,run)
            return s.over(L,i)
        m=re.fullmatch(r'if let (.*?\)) = ([\w.*\[\]]+) \{(.*)',l)
        if m:
            c,ch=s.place(m[2]); b=s.match(m[1],c,ch)
            if m[3]:
                if b is not None: s.env.append({}); [s.bind(k,v) for k,v in b.items()]; s.ex(m[3].rstrip('} ').strip()); s.env.pop()
                return i+1
            if b is not None:
                s.env.append({}); [s.bind(k,v) for k,v in b.items()]; s.block(L,i+1,run)
                for c in s.env.pop().values(): c.dead=True
            return s.over(L,i)
        m=re.fullmatch(r'for (.*?) in \(&(mut )?(\w+)\)(.*) \{',l)
        if m:
            c,ch=s.place(m[3]); mu=bool(m[2]); src=Ref(c,mu,s.tick(),ch); v=re.search(r'v\d+',m[1])[0]; ks=['0','1']
            if '.rev' in m[4]: ks=['1','0']
            for k in ks:
                s.use(src) if mu else s.use(src)
                s.env.append({}); s.bind(v,Ref(c.sub[k],mu,s.tick(),src.chain)); s.block(L,i+1,run)
                for x in s.env.pop().values(): x.dead=True
            return s.over(L,i)
        m=re.fullmatch(r'var (\w+)(?:: ([^=]*?))?(?: = (.*))?',l)
        if m:
            z=('E','N',0,0)
            v=s.ex(m[3]) if m[3] else ('A',[z,z] if 'E' in m[2] else [0,0]); c=s.cell(v)
            if m[1] in s.env[-1]:
                for x in s.all(s.env[-1][m[1]]): x.dead=True
            s.env[-1][m[1]]=c; return i+1
        m=re.fullmatch(r'([\w.*\[\]]+) = (.*)',l)
        if m:
            v=s.ex(m[2]); c,ch=s.place(m[1]); s.put(c,v,ch); return i+1
        s.ex(l); return i+1
def check(lines,seed=0,times=10):
    bad=set(); r=random.Random(seed)
    for _ in range(times):
        x=Run(r)
        try:
            i=0
            while i<len(lines): i=x.line(lines,i,None)
        except Stop: pass
        bad|=x.bad
    return bad
