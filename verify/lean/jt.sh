# jt.sh PROBE.txt... : judge and machine on each program: which are taken and break. 4 at a time
cd ~/w/lean; export LEAN_PATH=$PWD/lean-4.37.1-small/lib/lean:$PWD/out A=${ATSTORE:-0}
export X=$(ls -t ../ku21d/target/release/build/ku/*/out/own_check-* | grep -v '\.d$' | head -1); T=/tmp/jt; rm -rf $T; mkdir $T
for p in "$@"; do b=$T/$(echo $p | tr '/ ' '__'); (cd ../ku21d; PROBE=$p DUMP=$b.dump $X dump >/dev/null 2>&1); python3 - $b.dump <<'P'
import sys
f=sys.argv[1]; c=open(f).read().split('### ')[1:]
for k in range(0,len(c),12): open(f'{f}.{k//12:04}','w').write(''.join('### '+x for x in c[k:k+12]))
P
rm $b.dump; done
ls $T/*.dump.* | xargs -P4 -I{} sh -c 'bin/judge {} 1 $A 12 > {}.out 2>&1'
for p in "$@"; do b=$T/$(echo $p | tr '/ ' '__'); cat $b.dump.*.out > /tmp/ju.out
python3 - "$p" <<'P'
import sys,re,collections
T=collections.Counter(); ex=collections.defaultdict(list); cur=None; why={}
for l in open('/tmp/ju.out'):
    l=l.rstrip('\n')
    if l.startswith('    '): why.setdefault(cur,[]).append(l.strip()); continue
    if '\t' not in l: continue
    f=l.split('\t'); cur=f[0]
    if len(f)<5 or f[2]=='no tree': T[('not read',)]+=1; continue
    b=re.search(r'bad \[(.*?)\] (\d+)',f[4]); m='breaks '+b[1] if b and b[2]!='0' else 'changed' if 'changed 0' not in f[4] else 'lost' if 'lost 0' not in f[4] else 'stops' if 'ok 0 ' in f[4] else 'ok'
    k=('compiler takes' if f[1][:1]=='=' else 'compiler refuses','judge '+f[2],'machine '+m); T[k]+=1; ex[k].append(cur)
print('##',sys.argv[1])
for k,c in sorted(T.items()): print(c,*k,sep=' | ')
for k in ex:
    if k[1]=='judge taken' and k[2] not in('machine ok','machine stops'): print('  !!',k[0],k[2],ex[k][:12])
    if k[1]=='judge refused' and k[0]=='compiler takes' and k[2] in('machine ok','machine stops'): print('  over:',[(n,why.get(n,[''])[0][:90]) for n in ex[k][:8]])
P
done
