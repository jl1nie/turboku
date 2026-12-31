import sys,collections
for s in "decl parse borrow lower opt gen gen2 link cache list pack lex ku".split():
    F={};cur=None;L={}
    for l in open(f"$HOME/w/yng/{s}.txt"):
        w=l.rstrip('\n').split(' ')
        if w[0]=='F': cur=w[1]; F.setdefault(cur,[]); continue
        if len(w)<4 or w[0] not in 'PCD': continue
        F[cur].append((int(w[1]),w[2],w[0],l.rstrip('\n').split(' ',3)[3]))
    calls={f:{r[3].split(' ')[0] for r in v if r[2]=='C'} for f,v in F.items()}
    stores={f:[(r[1],r[3]) for r in v if r[2]=='P' and ' NEW ' not in r[3] and r[3].count(' : ')>=3 and r[3].split(' : ')[2].strip() and r[3].split(' ')[1] in 'GNO'] for f,v in F.items()}
    goes={}
    for f,v in F.items():
        g=[(r[1],r[2]+' '+r[3]) for r in v if (r[2]=='D' and r[3] in('arena.Mark','mem.Kept','arena.Kept')) or (r[2]=='C' and r[3].split(' ')[0] in('arena.back','arena.forget','mem.forget','arena.new'))]
        if g: goes[f]=g
    def reach(f):
        seen={f};q=[f]
        while q:
            for c in calls.get(q.pop(),()):
                if c not in seen: seen.add(c);q.append(c)
        return seen
    print('=====',s)
    for f,g in goes.items():
        r=reach(f)
        G=collections.OrderedDict()
        for h in sorted(r):
            for line,t in stores.get(h,[]):
                k,at,ty,rm,way=[x.strip() for x in (t.split(' ',1)+[''])[0:1]+t.split(' ',1)[1].split(' : ')]
                G.setdefault((at,ty,rm,way),[]).append(f"{h}:{line}{k[0]}")
        print(f"-- {f} {g}  reach {len(r)}")
        if len(r)<400 and '-v' in sys.argv:
            for k,v in G.items(): print('    ',*k,'|',' '.join(v[:6]),len(v))
