# pair525.py FILE: of what cnt.sh wrote, the pairs of a lent place and a changed one with the same root: 7 roots, 5 kinds of steps each, 3 ways
import sys,re,collections
R=['var','par','par-&','par-&mut','outer','global','name']; S=set(); C=collections.Counter()
def split(p):
    m=re.match(r'(par-&mut|par-&|var|par|outer|global|ref-name|name|ref|[a-z-]+)(.*)',p); r,w=m[1],m[2]
    r={'ref-name':'name','ref':'name'}.get(r,r)
    if r.startswith('par-&mut'): r='par-&mut'
    k='' if w in('','>') and True and w=='' else '.f' if w=='.f' else '[]' if w.startswith('[]') and len(w)<=3 and '>' not in w else '>' if w.startswith('>') and w=='>' else 'deep'
    return r,k
for l in open(sys.argv[1]):
    m=re.search(r'PAIR (lent|lentmut) (\S+) (\S+) (\S+)',l)
    if not m: continue
    a,b=split(m[2]),split(m[4])
    way={('lent','change'):0,('lentmut','look'):1,('lentmut','change'):2}.get((m[1],m[3]))
    if a[0]==b[0] and way is not None: S.add((a[0],a[1],b[1],way)); 
for s in S: C[s[0]]+=1
print(len(S),dict(C))
if len(sys.argv)>2:
    import itertools
    for r in C:
        miss=[(a or '全体',b or '全体',w) for a in('','.f','[]','>','deep') for b in('','.f','[]','>','deep') for w in(0,1,2) if (r,a,b,w) not in S]
        print(r,len(miss),miss[:75])
