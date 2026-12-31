# both.sh [0 m]: all examples and tables in both ways (0: refused where it is looked at, m: where a mark goes), each dumped once
cd ~/w/lean; bash nat.sh > /tmp/nat.out 2>&1 || { grep -A6 error /tmp/nat.out; exit 1; }
export J=/tmp/judge.$$; cp bin/judge $J; D=verify/notes; export LEAN_PATH=$PWD/lean-4.37.1-small/lib/lean:$PWD/out
X=$(ls -t ../ku21d/target/release/build/ku/*/out/own_check-* | grep -v '\.d$' | head -1); T=/tmp/bt; mkdir -p $T
for p in $D/exits/*.txt $D/without/*.txt $D/order/*.txt /tmp/ex/*.txt /tmp/ways*p.txt /tmp/mgap.txt /tmp/pq*.txt /tmp/ma?.txt; do grep -q '^%%' $p || continue; b=$T/$(echo $p | md5sum | cut -c1-8); [ $b.ok -nt $p ] && continue; rm -f $b.*; (cd ../ku21d; PROBE=$p DUMP=$b.dump $X dump >/dev/null 2>&1); [ -f $b.dump ] || { echo "no dump of $p"; continue; }; python3 - $b.dump <<'P'
import sys
f=sys.argv[1]; c=open(f).read().split('### ')[1:]
for k in range(0,len(c),12): open(f'{f}.{k//12:04}','w').write(''.join('### '+x for x in c[k:k+12]))
P
rm $b.dump; touch $b.ok; done
for m in ${@:-0}; do ls $T/*.dump.???? | xargs -P4 -I{} sh -c '$J {} 1 '$m' ${SEEDS:-6} > {}.'$m' 2>&1'; echo "== $m"; cat $T/*.dump.????.$m > /tmp/ju.out; python3 - <<'P'
import re,collections
T=collections.Counter(); miss=[]; cur=None
for l in open('/tmp/ju.out'):
    if l[0]==' ' or '\t' not in l: continue
    f=l.rstrip('\n').split('\t')
    if len(f)<5 or f[2]=='no tree': T['not read']+=1; continue
    b=re.search(r'bad \[(.*?)\] (\d+)',f[4]); m='breaks' if b and b[2]!='0' else 'changed' if 'changed 0' not in f[4] else 'lost' if 'lost 0' not in f[4] else 'fine'
    c='takes' if f[1][:1]=='=' else 'refuses'; T[f'compiler {c}, judge {f[2]}, machine {m}']+=1
    if f[2]=='taken' and m!='fine': miss.append((f[0],m))
for k,c in sorted(T.items()): print(c,k)
print('MISSED',[x for x,m in miss if m=='breaks'],'changed',[x for x,m in miss if m=='changed'],'LOST',[x for x,m in miss if m=='lost'])
P
done

rm $J
