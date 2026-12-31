# cut.py FILE NAME-START TEST: makes the program smaller by whole lines while TEST holds for its row of judge.py (python on said, judge, machine), as f.e. "judge=='taken' and '[gone]' in machine"
import sys,subprocess,os
f,n,test=sys.argv[1:4]; L=next(x.split('\n',1)[1] for x in open(f).read().split('### ')[1:] if x.startswith(n)).rstrip('\n').split('\n')
def tryall(cs):
    open('/tmp/cut.txt','w').write(''.join(f'### {i}\n'+'\n'.join(c)+'\n' for i,c in enumerate(cs))); subprocess.run(['python3',os.environ.get('JUDGE','../w/one/judge.py'),'/tmp/cut.txt'])
    r=[]
    for l in open('/tmp/cut.txt.j'):
        x=l.rstrip('\n').split('\t'); said,judge,machine=x[1],x[2],x[3]
        if eval(test): r.append(int(x[0]))
    return r
while True:
    cs=[L[:i]+L[j:] for i in range(len(L)) for j in range(i+1,min(i+3,len(L))+1)]
    ok=tryall(cs)
    if not ok: break
    L=min((cs[i] for i in ok),key=lambda c:len('\n'.join(c)))
    # and the ones that go together
print('\n'.join(L))
