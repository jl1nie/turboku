import glob,re,collections,sys
A=collections.defaultdict(list)
for f in sorted(glob.glob('cmpset/*.diff')):
    for l in open(f):
        k,j,o,m,w,c=(l.rstrip('\n').split('\t')+['']*6)[:6]
        n=lambda s:re.sub(r"'[^']*'\d*",'X',re.sub(r'#\d+|main\.ku:\d+: |line \d+|\(5, in [^)]*\)','',s))
        if j=='断る': key=(j+'/'+o,re.sub(r'^\S+: ','',n(w.split('; ')[0]))[:110])
        else: key=(j+'/'+o,n(c.split(' | ')[0])[:120])
        A[key].append((k,m))
for (h,r),v in sorted(A.items(),key=lambda x:(x[0][0],-len(x[1]))):
    print(h,len(v),dict(collections.Counter(m for _,m in v)),'|',r,'|',' ; '.join(k[:60] for k,_ in v[:2]))
