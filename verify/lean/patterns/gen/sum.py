# sum.py FILE.m: what the compiler said beside what the machine saw
import collections,re,sys
C=collections.Counter(); ex={}
for l in open(sys.argv[1]):
    n,s,m=l.rstrip('\n').split('\t')
    if m=='not read': k=(n[0],'型',re.sub(r"\d+|'[^']*'",'_',s[2:])[:110])
    else: k=(n[0],'通す' if s=='=' else '断る','壊れる' if 'bad []' not in m else '替わる' if 'changed 0' not in m else '忘れる' if 'lost 0' not in m else '無事')
    C[k]+=1; ex.setdefault(k,[]).append(n)
for k,v in sorted(C.items(),key=lambda x:(x[0][1]=='型',-x[1])): print(v,*k,'|',min(ex[k],key=len)[:110])
