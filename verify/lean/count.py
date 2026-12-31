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
