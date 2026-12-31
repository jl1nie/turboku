import sys
f,n=sys.argv[1:3]; t=open(f).read(); a,b=t.split('%%\n',1) if '%%\n' in t else ('',t)
x=[x for x in ('\n'+b).split('\n### ')[1:] if x.split('\n',1)[0]==n][0].split('\n',1)[1]
open('/tmp/y.ku','w').write(a+x); print(x)
