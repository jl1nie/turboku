#!/bin/bash
# cmp.sh NAME FILES..: old and new side by side; differences to out/NAME.diff
cd $HOME/w; mkdir -p out; n=$1; shift
[ -f out/$n.old ] && [ -z "$FRESH" ] || J=${J:-3} timeout 280 cmp/t-old/release/verd-old "$@" > out/$n.old
J=${J:-3} timeout 280 cmp/t-new/release/verd-new "$@" > out/$n.new
python3 - $n <<'P'
import sys,collections,re
n=sys.argv[1]; r=lambda x:[l.rstrip('\n').split('\t',1) for l in open(f'$HOME/w/out/{n}.{x}',errors='replace')]
a,b=r('old'),r('new'); c=collections.Counter(); ex={}
assert len(a)==len(b),(len(a),len(b))
for (k,x),(_,y) in zip(a,b):
    s=lambda v:v.split()[0]
    if x==y: t='same '+s(x)
    elif s(x)==s(y)=='ok': t='CODE differs'
    elif s(x)==s(y)=='no': t='text differs' if re.search(r'\d+',x)[0]==re.search(r'\d+',y)[0] else 'line differs'
    else: t=f'{s(x)} -> {s(y)}'
    c[t]+=1; ex.setdefault(t,[]).append((k,x,y))
print(n,dict(c))
with open(f'$HOME/w/out/{n}.diff','w') as f:
    for t,l in ex.items():
        if t.startswith('same'): continue
        for k,x,y in l: f.write(f'{t}\t{k}\t{x}\t{y}\n')
P
