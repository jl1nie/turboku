# score.py K-FILE... -- PROGRAMS...: the quality of the data. How many of the 84 judgments are missed when one is off, how many of those are seen (by the output, or by the machine of the model: the .j beside the programs), and how many pairs of axis values the programs have.
# Leaves the programs that find them, few of each, in kill-set.txt.
import re,json,sys,os,itertools; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D+'/..'); sys.path.insert(0,D)
i=sys.argv.index('--'); ks,ps=sys.argv[1:i],sys.argv[i+1:]
T=json.load(open(D+'/../mut.json')); same={'13','85'} # these two change nothing when they are off: overlap-ja.md
P={}; J={}
for f in ps:
    for c in open(f).read().split('### ')[1:]: n,t=c.split('\n',1); P[n]=t
    if os.path.exists(f+'.j'):
        for l in open(f+'.j'):
            x=l.split('\t'); J[x[0]]=len(x)>3 and x[3] and 'changed 0 lost 0 bad [] 0' not in x[3] and '[shape]' not in x[3]
K={}; S=set(); U={}
for f in ks:
    for l in open(f):
        m=re.match(r'KILL (\d+) (\d+) (\d+) (\d+) (\d+) \| (.*)',l)
        if not m or m[1] not in T: continue
        U[m[1]]=U.get(m[1],0)+int(m[2])
        if int(m[4]): K.setdefault(m[1],[]).extend(n.strip() for n in m[6].split(' ; '))
        if int(m[5]): S.add(m[1])
M={k for k,v in K.items() if any(J.get(n) for n in v)}
print(f'見つけた {len(K)}/{len(T)-len(same)}  出力か機械で見えた {len(S|M)} (出力 {len(S)}、機械 {len(M)})')
for k in T:
    if k not in K and k not in same: print('  見つけない',k,T[k],'通った例',U.get(k,0))
print('  見えない:',' / '.join(f'{k} {T[k]}' for k in T if k in K and k not in S|M))
out=open(D+'/kill-set.txt','w'); done=set()
for k in K:
    for n in sorted(K[k],key=lambda n:(not J.get(n),len(P.get(n,'x'*9999))))[:2]:
        if n in P and n not in done: done.add(n); out.write(f'### {n}\n{P[n].rstrip()}\n')
print('組を見つける例',len(done),'本 kill-set.txt')
import axes,gen
G=set()
for n in P:
    q=dict(gen.DEF)
    for a in axes.AX:
        k=n.find(' '+a+'=')
        if k>=0:
            v=[v for v in axes.AX[a] if n.startswith(v,k+len(a)+2)]
            if v: q[a]=max(v,key=len)
    G|={(a,q[a],b,q[b]) for a,b in itertools.combinations(axes.AX,2)}
can={(a,x,b,y) for a,b in itertools.combinations(axes.AX,2) for x in axes.AX[a] for y in axes.AX[b] if axes.ok({a:x,b:y})}
print(f'2つ組 {len(G&can)}/{len(can)}')
