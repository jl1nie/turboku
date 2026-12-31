# ex.py FILE COMPILER(=|!) JUDGE(taken|refused|no tree) MACHINE(ok|bad|changed) [N]: one program for each way in which the judge says no, only its last part
import sys,re,collections
f,c,j,m=sys.argv[1:5]; N=int((sys.argv[5:]+['9'])[0]); L=int((sys.argv[6:]+['330'])[0])
P={x.split('\n',1)[0]:x.split('\n',1)[1] for x in open(f).read().split('### ')[1:]}; S=collections.defaultdict(list)
for l in open(f+'.j'):
    x=l.rstrip('\n').split('\t')
    if len(x)<5 or x[1][0]!=c or x[2]!=j: continue
    k='changed' if 'changed 0' not in x[3] else 'ok' if 'bad [] 0' in x[3] else 'bad'
    if k==m: S[(re.sub(r'\d+|\'\w*\'','_',x[4].split(' ; ')[0]),re.sub(r"\d+|'\w+'",'_',x[1])[:60])].append((x[0],x[4]))
for k,v in sorted(S.items(),key=lambda x:-len(x[1]))[:N]:
    n=min(v,key=lambda n:len(P[n[0]])); t=P[n[0]]; i=t.find('fn main'); b=max(0,i-L); print('=====',len(v),k,'\n  ',n[0],'|',n[1][:140]); print(t[b:t.find('\n body()')] if '\n body()' in t else t[b:])
