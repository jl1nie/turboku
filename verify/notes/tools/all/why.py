# why.py NAME: what is accepted and should not be, by the statements that make the view that is used at last
import sys,collections
n=sys.argv[1]; want={}
for l in open(n+'.want'): a,b,c=l.rstrip('\n').split('\t'); want[a,b]=c
import re
T=collections.Counter(); ex={}
for l in open(n+'.out',errors='replace'):
    k,v=l.rstrip('\n').split('\t',1); f,nm=k.split(':',1); f=re.sub(r'\d*\.txt$','',f)
    if v.startswith('ok') and want[f,nm]=='no':
        st=nm.split('_'); key=(f,)+tuple(sorted(set(st)&set(sys.argv[2].split(',')))); T[key]+=1; ex.setdefault(key,nm)
for k,c in T.most_common(40): print(c,k,ex[k])
