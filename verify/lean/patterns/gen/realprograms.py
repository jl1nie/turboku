# realprograms.py ROOT OUT: the programs of the repository that were not written for the judge, as one corpus for dump.rs: what SPEC says
# (tests/rules, those that run), the tests in ku, and the examples. One that needs files beside it is left out and counted.
import sys,re,glob,os
root,out=sys.argv[1:]; cases=[]; left=0
for f in sorted(glob.glob(root+'/tests/rules/*.txt')):
    n=os.path.basename(f)[:-4]; now=None
    for i,l in enumerate(open(f),1):
        if re.match(r'# ',l): now=None; continue
        if re.match(r'[=!]( |$)',l):
            now=[f'rules | {n} | {i}',l[0],'']; cases.append(now); continue
        if now: now[2]+=l
for f in sorted(glob.glob(root+'/tests/*.ku')+glob.glob(root+'/tests/options/*.ku')+glob.glob(root+'/examples/*.ku')):
    cases.append([f'{os.path.dirname(os.path.relpath(f,root))} | {os.path.basename(f)[:-3]}','=',open(f).read()])
k=0
with open(out,'w') as o:
    for n,s,t in cases:
        if s!='=' or 'fn main' not in t: continue
        if re.search(r'^(-- |@ |file )',t,re.M): left+=1; continue
        k+=1; o.write(f'### {n}\n{t}\n')
print(k,'programs;',left,'left out')
