# after two.sh: every program that ku takes, run by interp.py; those that rustc refuses, sorted by what is seen
import sys,pickle,re,bisect,collections; sys.path.insert(0,'../w/lend/at')
from interp import check
P,m=pickle.load(open('/tmp/two.pkl','rb')); L=[x[0] for x in m]; bad={}
for l in open('/tmp/two.err'):
    k=re.match(r'/tmp/two.rs:(\d+):\d+: error(\[E\d+\])?: (.*)',l)
    if k: i=m[bisect.bisect_right(L,int(k[1]))-1]; bad.setdefault(i[1],[]).append((int(k[1])-i[0],k[2],k[3]))
c=collections.Counter(); out=[]; err=collections.Counter()
for i in range(4):
    for x in open(f'../w/lend/new/reb/two.{i}').read().split('### ')[1:]:
        n,_,b=x.partition('\n'); n=int(n); v=re.search(r'^  rust +(.*)',b,re.M)[1]; ku=not v.startswith('says: main')
        try: b=check([z[0] for z in P[n]],n,10 if ku else 6)
        except Exception as e: err[type(e).__name__+' '+str(e)[:60]]+=1; continue
        k=(('takes' if ku else 'refuses'),('takes' if n not in bad else 'refuses'),', '.join(sorted(b)) or 'nothing')
        c[k]+=1; out.append((k,n))
for k,n in sorted(c.items()): print(n,'ku',k[0],'| rustc',k[1],'| seen:',k[2])
print(err.most_common(5)); pickle.dump((out,P,bad),open('/tmp/twoall.pkl','wb'))
