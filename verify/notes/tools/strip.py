# every program that was refused for what a pointer leads to has to be refused again without its unsafe blocks
import re,subprocess
rows=[l.rstrip('\n').split('\t') for l in open('diff',errors='replace')]
rows=[r for r in rows if r[0]=='no -> ok' and ('unsafe' in r[2])]
files={}
def prog(d,k):
    f,n=k.split(':',1)
    if f not in files: files[f]=dict(x.split('\n',1) for x in ('\n'+open(f'{d}/{f}').read()).split('\n### ')[1:])
    return files[f][n]
o=''
for i,r in enumerate(rows): o+=f'### {i}\n'+prog('n',r[1]).replace('unsafe {','{')+'\n'
open('/tmp/strip.txt','w').write(o)
v=subprocess.run(['$HOME/w/cmp/t-new/release/verd-new','/tmp/strip.txt'],capture_output=True,text=True).stdout.splitlines()
import collections
c=collections.Counter(x.split('\t')[1].split()[0] for x in v); print(c)
for x in v:
    if '\tok' in x: print(rows[int(x.split(':')[1].split('\t')[0])][1:3])
