# taken.py FILE: what the compiler and the judge both take, and the machine says breaks: one of each kind (file of the kind's programs: FILE.taken)
import sys,re,collections
P={c.split('\n',1)[0]:c.split('\n',1)[1] for c in open(sys.argv[1]).read().split('### ')[1:]}
S=collections.defaultdict(list)
for l in open(sys.argv[1]+'.j'):
    f=l.rstrip('\n').split('\t')
    if len(f)<4 or f[1]!='=' or f[2]!='taken' or 'stop 0 changed 0 lost 0 bad [] 0' in f[3]: continue
    S[re.sub(r'\d+','_',f[3])].append(f[0])
o=open(sys.argv[1]+'.taken','w')
for k,v in S.items():
    print('=====',len(v),k,v[0]); t=P[v[0]]; i=t.find('fn main'); print(t[max(0,i-700):])
    for n in v: o.write(f'### {n}\n{P[n]}')
