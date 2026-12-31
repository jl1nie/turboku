# judge.py FILE [SEEDS] (U=u: R5 is asked where it is used): every program through the compiler, the judge of Lean and the machine of Lean. FILE.j: name, compiler, judge, machine, why the judge says no, checks: all, left out by the compiler, may be left out by the judge
import sys,re,subprocess,os,concurrent.futures as cf
import glob,os; X=max([p for p in glob.glob('../dmp/target/release/build/ku/*/out/dump-*') if not p.endswith('.d')],key=os.path.getmtime)
f=sys.argv[1]; seeds=(sys.argv[2:]+['6'])[0]; d=f+'.dump'
subprocess.run([X,'dump'],env={**os.environ,'PROBE':f,'DUMP':d},stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,cwd='../dmp')
c=open(d).read().split('### ')[1:]; res=[None]*len(c)
def lean(j):
    idx=list(range(len(c)))[j::4]; open(f'{d}{j}','w').write(''.join('### '+c[i] for i in idx))
    r=subprocess.run(f'cd ../w/one; {os.environ.get("JB","./nat/judge")} {d}{j} 1 {os.environ.get("U","0")} {seeds}',shell=True,capture_output=True,text=True)
    rows=[]
    for l in r.stdout.split('\n'):
        if '\t' in l and not l.startswith('    '): rows.append([l.split('\t'),[]])
        elif l.startswith('  checks') and rows: rows[-1][0][3:4]=[' '.join(re.findall(r'\d+',l))]
        elif l.startswith('    ') and rows: rows[-1][1].append(l.strip())
    if len(rows)!=len(idx): print('judge told',len(rows),'of',len(idx),(r.stdout+r.stderr)[-300:])
    for i,x in zip(idx,rows): res[i]=x
with cf.ThreadPoolExecutor(4) as ex: list(ex.map(lean,range(4)))
with open(f+'.j','w') as w:
    for i,x in enumerate(c):
        n,said=x.split('\n',2)[:2]; r=res[i]
        if r is None: w.write(f'{n}\t{said}\t?\tnot run\t\n'); continue
        a,why=r; w.write('\t'.join([n,said,a[2] if len(a)>3 else a[2][:120],(a[4] if len(a)>4 else ''),' ; '.join(why),(a[3] if len(a)>4 and 'rounds' not in a[3] else '')])+'\n')
