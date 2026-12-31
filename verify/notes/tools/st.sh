# st.sh BASE: the examples (new form) and projects now beside what BASE said
cd $HOME/w; B=${1:-stage2}
bash proj.sh new 2>/dev/null | grep -aP '\t(ok|no) ' > out/p.new; diff <(cut -c1-300 out/p.$B) <(cut -c1-300 out/p.new) | grep '^>' | cut -c1-220 | head -${N:-12}; echo "projects that differ: $(diff out/p.$B out/p.new | grep -c '^>')"
cd ex; timeout 280 ../cmp/t-new/release/verd-new n > new.out
python3 - $B <<'P'
import re,collections,sys
r=lambda f:[l.rstrip('\n').split('\t',1) for l in open(f,errors='replace')]
a,b=r(sys.argv[1]+'.out'),r('new.out'); assert len(a)==len(b),(len(a),len(b))
c=collections.Counter(); ex=collections.defaultdict(list)
s=lambda v:v.split()[0]
for (k,x),(k2,y) in zip(a,b):
    t='same' if x==y else 'other words' if s(x)==s(y)=='no' else 'CODE' if s(x)==s(y)=='ok' else s(x)+' -> '+s(y)
    c[t]+=1; ex[t].append((k,x,y))
print(dict(c))
with open('diff','w') as f:
    for t,l in ex.items():
        if t!='same':
            for k,x,y in l: f.write(f'{t}\t{k}\t{x}\t{y}\n')
P
for k in "ok -> no:4" "no -> ok:3" "PANIC -> ok:3" "ok -> PANIC:4" "no -> PANIC:3"; do awk -F'\t' -v k="${k%:*}" -v c=${k##*:} '$1==k{print k": "$c}' diff | sed "s/ | .*//;s/main.ku:[0-9]*: //;s/line [0-9]*/line N/g;s/'[a-zA-Z0-9_.]*'/'x'/g" | sort | uniq -c | sort -rn | cut -c1-220 | head -14; done
