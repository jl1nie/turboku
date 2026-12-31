# pair.py FILE.j FILE OUT: both ways round (甲: looked at after, 乙: before) of what the compiler and the judge take, on the emulator: they print the same, in another order, unless what is looked at has changed. Needs no model.
import sys,re,subprocess,collections
j,f=sys.argv[1:3]; T='.'+f.split('/')[-1][:-4]; P={c.split('\n',1)[0]:c.split('\n',1)[1] for c in open(f).read().split('### ')[1:]}
ok={r[0] for r in (l.rstrip('\n').split('\t') for l in open(j)) if len(r)>2 and r[1]=='=' and (r[2]=='taken' or 'all' in sys.argv[3:])}
N=[n for n in ok if n[0]=='甲' and '乙'+n[1:] in ok]; open('/tmp/pr'+T+'.txt','w').write(''.join(f'### {m}\n{P[m]}' for n in N for m in(n,'乙'+n[1:])))
o=subprocess.run('bash /tmp/ord.sh /tmp/pr'+T+'.txt',shell=True,capture_output=True,text=True,errors='replace').stdout
R={x.split('\n')[0]:x for x in o.split('### ')[1:]}; bad=[]; out=0
g=lambda n:(re.search(r'"(.*?)"',R.get(n,'')) or [0,None])[1]
for n in N:
    a,b=g(n),g('乙'+n[1:])
    k=lambda x:sorted(re.sub(r'\s|\\n','',x or ''))
    if 'index out of range' in (a or '')+(b or ''): out+=1; continue  # stops where it should: another place
    if k(a)!=k(b): bad.append((n,a,b))
print(len(N),'pairs, stop at a range:',out,'not the same:',len(bad)); open('/tmp/pr'+T+'.bad','w').write('\n'.join('\t'.join(map(str,x)) for x in bad))
