import glob,os,re,sys
os.chdir('$HOME/w/ex')
best={}
for f in os.listdir('mig'):
    o,n,h=open('mig/'+f,errors='surrogateescape').read().split('\0',2)
    if o not in best or len(n)>len(best[o]): best[o]=n
c=[0,0]
for f in sorted(os.listdir('c')):
    t=open('c/'+f,errors='surrogateescape').read(); pre,_,rest=t.partition('%%\n')
    if not _: pre,rest='',t
    out=[]
    for x in rest.split('### ')[1:]:
        n,_,b=x.partition('\n'); ps=b.split('\n@ ')
        def new(src):
            m=best.get(src); c[m is not None]+=1
            return re.sub(r'^unsafe\n','',m if m is not None else src)
        o='### '+n+'\n'+new(pre+ps[0]+'\n')
        for p in ps[1:]:
            k,_,t2=p.partition('\n'); o+='\n@ '+k+'\n'+new(t2+'\n')
        out.append(o)
    open('n/'+f,'w',errors='surrogateescape').write(''.join(out))
print(c)
