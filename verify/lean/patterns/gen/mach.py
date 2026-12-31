# mach.py FILE [SEEDS STEPS]: every program through the compiler (events) and through the machine of Base.lean; writes FILE.m: name, said, what the machine saw
import sys,re,subprocess,os,concurrent.futures as cf
s=open('verify/lean/go.py').read(); exec(s[s.index('def prune'):s.index('def lean')])
X=subprocess.run("ls -t ../dmp/target/release/build/ku/*/out/dump-* | grep -v '\\.d$' | head -1",shell=True,capture_output=True,text=True).stdout.strip()
f=sys.argv[1]; seeds,steps=(sys.argv[2:]+['8','1500'])[:2]; d=f+'.dump'
subprocess.run([X,'dump'],env={**os.environ,'PROBE':f,'DUMP':d},stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,cwd='../dmp')
c=open(d).read().split('### ')[1:]; k=[(i,prune(x)) for i,x in enumerate(c)]; good=[(i,x) for i,x in k if x]; res=[None]*len(c)
def lean(j):
    p=good[j::4]; open(f'{d}{j}','w').write(''.join('### '+x for _,x in p))
    r=subprocess.run(f'cd ../w/one; LEAN_PATH=../w/one/out lean --run Ku/BaseRun.lean {d}{j} {seeds} {steps}',shell=True,capture_output=True,text=True)
    o=[l for l in r.stdout.split('\n') if '\t' in l]
    if len(o)!=len(p): print('machine told',len(o),'of',len(p),(r.stdout+r.stderr)[-300:])
    for (i,_),l in zip(p,o): res[i]=l.split('\t')[2]
with cf.ThreadPoolExecutor(4) as ex: list(ex.map(lean,range(4)))
with open(f+'.m','w') as w:
    for i,x in enumerate(c): n,said=x.split('\n',2)[:2]; w.write(f'{n}\t{said}\t{res[i] or "not read"}\n')
