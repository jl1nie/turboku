# cmp.sh NAME: what the compiler says of NAME/ beside NAME.want
cd $HOME/w/all; ../cmp/t-new/release/verd-new $1 > $1.out; python3 - $1 <<'P'
import sys,collections,re
n=sys.argv[1]; want={}
for l in open(n+'.want'): a,b,c=l.rstrip('\n').split('\t'); want[a,b]=c
T=collections.Counter(); ex=collections.defaultdict(list)
for l in open(n+'.out',errors='replace'):
    k,v=l.rstrip('\n').split('\t',1); f,nm=k.split(':',1); f=re.sub(r'\d*\.txt$','',f); w=want[f,nm]; g=v.split()[0]
    m=re.sub(r"\d+",'N',v.split(' | ')[0]) if g!='ok' else ''
    t=(w,g if g in('ok','no') else 'CRASH'); T[t]+=1
    if t[0]!=t[1]: ex[t[0]+' -> '+t[1]+'  '+m[:130]].append(f+':'+nm)
print(dict(T))
for k,v in sorted(ex.items(),key=lambda x:-len(x[1]))[:14]: print(len(v),k,'\n     ',min(v,key=len),v[0],v[-1])
P
