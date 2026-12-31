# pairs.py OUT FILE...: programs for the pairs of axis values that the FILEs do not have; what cannot be built is told by its reason
import re,sys,itertools,collections,random,os
D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D); sys.path.insert(0,D+'/..'); import gen,axes
def point(n):
    q=dict(gen.DEF)
    for a in axes.AX:
        k=(' '+n).find(' '+a+'=')
        if k>=0:
            v=[v for v in axes.AX[a] if (' '+n).startswith(v,k+len(a)+2)]
            if v: q[a]=max(v,key=len)
    return q
def pairs(q): return {(a,q[a],b,q[b]) for a,b in itertools.combinations(axes.AX,2)}
CAN={(a,x,b,y) for a,b in itertools.combinations(axes.AX,2) for x in axes.AX[a] for y in axes.AX[b] if axes.ok({a:x,b:y})}
if __name__=='__main__':
    G=set(); r=random.Random(7)
    for f in sys.argv[2:]:
        for l in open(f):
            if l.startswith('### '): G|=pairs(point(l[4:].rstrip('\n')))
    miss=sorted(CAN-G); r.shuffle(miss); W=collections.Counter(); W1={}; n=0; o=open(sys.argv[1],'w')
    for p in miss:
        if p in G: continue
        why=collections.Counter()
        for t in range(24):
            try: q=gen.near({p[0]:p[1],p[2]:p[3]},r,0.0 if t<3 else 0.3 if t<12 else 0.6)
            except Exception as e: why['X '+type(e).__name__]+=1; continue
            if not q or q[p[0]]!=p[1] or q[p[2]]!=p[3]: why['no point']+=1; continue
            try: a,b=gen.build(q,False),gen.build(q,True)
            except gen.No as e: why[str(e)]+=1; continue
            except Exception as e: why['X '+type(e).__name__+' '+str(e)[:30]]+=1; continue
            m=' '.join(k+'='+v for k,v in q.items() if v!=gen.DEF[k]); o.write(f'### 甲 {m}\n{a.rstrip()}\n### 乙 {m}\n{b.rstrip()}\n'); n+=1; G|=pairs(q); why=None; break
        if why: k=why.most_common(1)[0][0]; W[k]+=1; W1.setdefault(k,p)
    print('programs',2*n,'pairs',len(CAN&G),'of',len(CAN))
    for k,v in W.most_common(60): print(v,k,W1[k])
