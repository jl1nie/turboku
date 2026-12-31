# ways.sh PROGRAM.py LIST: makes the programs of a table and shows it. c: the compiler takes it, J: the judge does, B: the machine breaks
python3 $1; python3 ~/w/one/conv.py $2.txt $2p.txt; bash ~/w/one/jt.sh $2p.txt | grep -v over:; python3 - <<'P'
import re
T={};why={};cur=None
for l in open('/tmp/ju.out'):
    if l[0]!=' ' and '\t' in l:
        f=l.rstrip().split('\t'); cur=f[0]; b=re.search(r'bad \[.*?\] (\d+)',f[-1]) if len(f)>4 else None
        T[cur]=(f[1][:1]=='=', f[2], ('B' if b[1]!='0' else '.' if 'changed 0' in f[4] else 'v') if b else '?', f[1])
    elif l.startswith('    '): why.setdefault(cur,l.strip())
es=[];ws=[]
for k in T:
    e,w,p=k.split('|')
    if (e,p) not in es: es.append((e,p))
    if w not in ws: ws.append(w)
print(' '*10,*[w[:7].ljust(7) for w in ws])
for e,p in es: print((e+p).ljust(10),*[(lambda t:(('c' if t[0] else '-')+('J' if t[1]=='taken' else '-' )+t[2]).ljust(7) if t else 'none   ')(T.get(f'{e}|{w}|{p}')) for w in ws])
seen=set()
for k,t in T.items():
    if t[2]=='?':
        m=re.sub(r'_?\d+','',t[3])
        if m not in seen: seen.add(m); print(k,t[3][:200])
P
