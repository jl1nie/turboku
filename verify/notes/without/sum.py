import re
D='hand v o m e c ex rnd'.split(); T='rules marks borrow nodes ownership'.split()
R=[]
for l in open('$HOME/w/wo/result.tsv'):
    f=l.rstrip('\n').split('\t'); d=dict(x.split(':',1) for x in f[1:])
    t=[x for x in T if d[x]!='.']; g=[x for x in D if d[x]!='+0-0']
    R.append((f[0],t,g,d))
print(len(R)); 
print('no test and no data', [r[0] for r in R if not r[1] and not r[2]])
print('no test', [r[0] for r in R if not r[1]])
print('no test in rules', [r[0] for r in R if 'rules' not in r[1]])
print('no made data (v o m e c ex rnd)', [r[0] for r in R if not [x for x in r[2] if x!='hand']])
for x in D: print(x, sum(x in r[2] for r in R))
for x in T: print(x, sum(x in r[1] for r in R))
