import json,sys
T={int(k):v for k,v in json.load(open('/tmp/mut.json')).items()}
S={}
for n in ['at','ex','two','glob','marks','owners','enums','clos','views','order']:
    try: L=open(f'/tmp/k-{n}.txt').read().split('\n')
    except: continue
    if len(L)<5: continue
    S[n]=(L[0].split()[1:],{int(l.split()[1]):[int(x) for x in l.split()[2:6]] for l in L[1:] if l})
for n,(a,d) in S.items():
    k=[i for i in T if d[i][2]]; v=[i for i in T if d[i][3]]
    print(n,'programs',a[0],'refused',a[1],'killed',len(k),'seen',len(v),'of',len(T))
allk={i for i in T if any(d[i][2] for _,d in S.values())}; allv={i for i in T if any(d[i][3] for _,d in S.values())}
print('all killed',len(allk),'seen',len(allv)); 
for i in sorted(T):
    if i not in allk: print(i,T[i],sum(d[i][0] for _,(a,d) in S.items()))
