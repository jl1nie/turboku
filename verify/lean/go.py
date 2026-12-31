# go.py FILE... : every program through the compiler and through the machine of the proofs; and what the 6809 said, if FILE.out has it
import sys,re,subprocess,collections,os,concurrent.futures as cf
sys.path.insert(0,'~/w'); from cl import load
W='../w/lean'; TREE=os.environ.get('TREE','../ku21d'); SEEDS=os.environ.get('SEEDS','12'); STEPS=os.environ.get('STEPS','2500')
X=subprocess.run(f"ls -t {TREE}/target/release/build/ku/*/out/own_check-* | grep -v '\\.d$' | head -1",shell=True,capture_output=True,text=True).stdout.strip()
def prune(t):
    ls=t.split('\n'); head=[l for l in ls[:2]]+[l for l in ls if l.startswith('G ')]; fs={}; cur=None; main=None
    for l in ls:
        if l.startswith('F '): cur=l.split(' ',2)[1]; fs[cur]=[l]; main=cur if l.split(' ')[2]=='main' and cur.endswith('_0') else main
        elif l.startswith('E ') and cur: fs[cur].append(l)
    if not main: return None
    seen=set(); todo=[main]+re.findall(r'\bf\d+_\d+\b',' '.join(h for h in head if h.startswith('G ')))
    while todo:
        f=todo.pop()
        if f in seen or f not in fs: continue
        seen.add(f); todo+=re.findall(r'\bf\d+_\d+\b',' '.join(fs[f]))
    body=[]
    for f in [main]+[f for f in fs if f in seen and f!=main]: body+=['F main'+fs[f][0][2+len(f):] if f==main else fs[f][0]]+fs[f][1:]
    return '\n'.join(head+body)+'\n'
def lean(a):
    p,q=a; r=subprocess.run(f'cd {W}; export LEAN_PATH=$PWD/lean-4.37.1-small/lib/lean:$PWD/out; lean-4.37.1-small/bin/lean --run Ku/BaseRun.lean {p} {SEEDS} {STEPS} > {q} 2>&1',shell=True)
def go(f):
    d=f'/tmp/one_{os.path.basename(f)}.dump'; subprocess.run([X,'dump'],env={**os.environ,'PROBE':f,'DUMP':d},stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
    c=open(d).read().split('### ')[1:]; k=[(i,prune(x)) for i,x in enumerate(c)]; good=[(i,x) for i,x in k if x]
    parts=[good[j::4] for j in range(4)]
    for j,p in enumerate(parts): open(f'{d}{j}','w').write(''.join('### '+x for _,x in p))
    with cf.ThreadPoolExecutor(4) as ex: list(ex.map(lean,[(f'{d}{j}',f'{d}{j}.o') for j in range(4)]))
    res=[None]*len(c)
    for j,p in enumerate(parts):
        o=[l for l in open(f'{d}{j}.o').read().split('\n') if '\t' in l]
        if len(o)!=len(p): print('machine told',len(o),'of',len(p),open(f'{d}{j}.o').read()[-300:])
        for (i,_),l in zip(p,o): res[i]=l
    out=[]
    for i,x in enumerate(c):
        name,said=x.split('\n',2)[:2]; m=res[i].split('\t')[2] if res[i] else 'not read'; out.append((name,said,m))
    return out
if __name__=='__main__':
    T=collections.Counter(); ex=collections.defaultdict(list)
    for f in sys.argv[1:]:
        R=go(f); real={}
        o=f.replace('.txt','.19')
        if os.path.exists(o): real={n:d['rust'] for n,_,d in [(x[1],0,x[2]) for x in load(o)]}
        with open(f'/tmp/one_{os.path.basename(f)}.res','w') as w:
            for name,said,m in R:
                b=re.search(r'bad \[(.*?)\] (\d+)',m); ch=re.search(r'changed (\d+)',m)
                lo=re.search(r'lost (\d+)',m); mm='not read' if not b else 'machine breaks: '+b.group(1) if b.group(2)!='0' else 'machine: owner lost' if lo and lo.group(1)!='0' else 'machine: value changed' if ch and ch.group(1)!='0' else 'machine ok'
                r=real.get(name,''); r='' if not real else '6809 BAD' if 'BAD' in r else '6809 ok' if r[:1]=='=' else ''
                k=('taken' if said[0]=='=' else 'refused',mm,r); T[k]+=1; ex[k].append(name); w.write(f'{k}\t{name}\t{said}\t{m}\n')
    for k,c in sorted(T.items()): print(c,*k,sep=' | '); print('      ',*ex[k][:4],sep='  ;  ')
