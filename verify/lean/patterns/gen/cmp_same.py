# cmp_same.py OUTPUT: what the runner said of the programs of same.py, the two of a pair beside each other
import sys,re,collections
R={}; n=None
for l in open(sys.argv[1],errors='replace'):
    if l.startswith('### '): n=l[4:].rstrip('\n'); R[n]=[]
    elif n: R[n].append(re.sub(r' at \$[0-9A-F]+(\\n)?','',l.strip()))
C=collections.Counter(); bad=[]
for k in R:
    if k[0]!='左': continue
    a,b=R[k],R['右'+k[1:]]
    kind=lambda x: 'refused' if any('says' in q for q in x) else 'runs'
    a0,b0=(re.sub(r'^rust( plain)?\s*','',q) for q in (a[0],b[0]))
    odd=[q for q in a[1:]+b[1:] if q]
    t='same' if a0==b0 and not odd else kind(a)+'/'+kind(b) if kind(a)!=kind(b) or kind(a)=='refused' else 'other output'
    if odd: t+=' (plain differs)'
    C[t]+=1
    if t!='same' and 'step_by belongs' not in a[0]: bad.append((t,k[2:],a[:2],b[:2]))
print(dict(C)); [print(*x,sep='\n     ') for x in bad[:int((sys.argv[2:]+['30'])[0])]]
