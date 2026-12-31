import re,sys
d=open(sys.argv[1]).read(); want=sys.argv[2:]; seen=set()
for p in d.split('### ')[1:]:
    ys=[l for l in p.split('\n') if l.startswith('YF ')]
    for l in p.split('\n'):
        if l.startswith('Y '):
            n=re.search(r'"(\S+)',ys[int(l.split()[2])]).group(1)
            if n in want and n not in seen:
                seen.add(n); s=re.sub(r'\s+',' ',l)
                s=re.sub(r' , line : \d+ \}','}',s); s=re.sub(r'TE \{ k : ','{',s); s=re.sub(r' ?([(),{}\[\]]) ?',r'\1',s); s=re.sub(r',ty : ',':',s); print(p.split('\n')[0],n,s,'\n')
