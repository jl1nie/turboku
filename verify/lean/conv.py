# conv.py IN OUT: programs with a `main` each ("### name" before each) into a probe file
import re,sys
cs=open(sys.argv[1]).read().split('### ')[1:]; o="use arena\nuse mem\nfn begin() { }\nfn over() { }\nvar bad: bool\n%%\n"
for c in cs:
    n,b=c.split('\n',1); b=re.sub(r'^use \w+\n','',b,flags=re.M)
    names=set(re.findall(r'^(?:own )?(?:unsafe )?(?:struct|enum|fn|var|let) (\w+)',b,re.M))-{'main'}
    for x in names: b=re.sub(r'(?<![\w.])'+x+r'\b',x+'_@',b)
    o+='### '+n+'\n'+b.replace('fn main()','fn t_@(c9: bool)').rstrip('\n')+'\n'
open(sys.argv[2],'w').write(o)
