# df.py NAME: judge (dd/NAME.o) beside new (2757de0) and outs: cross table, and where judge and outs differ
import sys,re,collections
n=sys.argv[1]; J={}; cur=None; order=[]
for l in open(f'dd/{n}.o',errors='replace'):
    l=l.rstrip('\n')
    if l.startswith('    '):
        if cur: J[cur][2].append(l.strip())
    elif '\t' in l:
        f=l.split('\t'); cur=f[0]; order.append(cur); J[cur]=[f[1],f[2],[],f[4] if len(f)>4 else '']
O={}
for v in('new','outs'):
    O[v]={}
    for l in open(f'cmpset/{n}-{v}.out',errors='replace'):
        a=l.rstrip('\n').split('\t',1)
        if len(a)==2: O[v][a[0]]=a[1]
T=collections.Counter(); D=[]
for k in order:
    s,j,w,m=J[k]; o=O['outs'].get(k,'?')
    b=re.search(r'bad \[(.*?)\] (\d+)',m); mm='壊れる' if b and b[2]!='0' else '忘れ' if re.search(r'lost [1-9]',m) else '値' if re.search(r'changed [1-9]',m) else '無事' if m else '-'
    j='通す' if j=='taken' else '断る' if j=='refused' else '読めない'
    oo='通す' if o.startswith('ok') else '断る' if o.startswith('no') else o[:8]
    T[f'判定 {j}, 試作 {oo}, 機械 {mm}']+=1
    if j!='読めない' and j!=oo: D.append((k,j,oo,mm,'; '.join(w[:2]),o))
print('##',n); [print(c,k) for k,c in sorted(T.items())]
with open(f'cmpset/{n}.diff','w') as f:
    for d in D: f.write('\t'.join(x[:300] for x in d)+'\n')
