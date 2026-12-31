# the old verdict of the examples as they were beside the new one of the same in the new form
cd $HOME/w/ex; [ -f old.out ] || timeout 280 ../cmp/t-old/release/verd-old c > old.out; timeout 280 ../cmp/t-new/release/verd-new n > new.out
python3 - <<'P'
import re,collections
r=lambda f:[l.rstrip('\n').split('\t',1) for l in open(f,errors='replace')]
a,b=r('old.out'),r('new.out'); assert len(a)==len(b),(len(a),len(b))
c=collections.Counter(); ex=collections.defaultdict(list)
for (k,x),(k2,y) in zip(a,b):
    assert k==k2,(k,k2)
    s=lambda v:v.split()[0]
    t='same '+s(x) if x==y or s(x)==s(y)=='no' else 'CODE' if s(x)==s(y)=='ok' else s(x)+' -> '+s(y)
    c[t]+=1; ex[t].append((k,x,y))
print(dict(c))
with open('diff','w') as f:
    for t,l in ex.items():
        if t.startswith('same'): continue
        for k,x,y in l: f.write(f'{t}\t{k}\t{x}\t{y}\n')
P
awk -F'\t' '$1=="ok -> no"{print $4}' diff | sed "s/main.ku:[0-9]*: //;s/line [0-9]*/line N/g;s/'[a-z0-9.]*'/'x'/g" | sort | uniq -c | sort -rn | cut -c1-200 | head -${1:-40}
