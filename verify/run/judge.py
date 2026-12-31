# judge.py FILE: every program of FILE through the compiler (events), the judge and the machine. FILE.j has a line for each: name, what the compiler said, the judge, the machine, why the judge says no, checks
import sys,re,subprocess,os,concurrent.futures as cf,env
f=os.path.abspath(sys.argv[1]); seeds=(sys.argv[2:]+['6'])[0]; d=f+'.dump'; P=int(os.environ.get('JOBS','4'))
subprocess.run([env.test('dump'),'dump'],env={**os.environ,'PROBE':f,'DUMP':d},stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,cwd=env.W+'/ku')
c=open(d).read().split('### ')[1:]; res=[None]*len(c)
def lean(j):
    idx=list(range(len(c)))[j::P]; open(f'{d}{j}','w').write(''.join('### '+c[i] for i in idx))
    r=subprocess.run([env.JUDGE,f'{d}{j}','1','0',seeds],capture_output=True,text=True); rows=[]
    for l in r.stdout.split('\n'):
        if '\t' in l and not l.startswith('    '): rows.append([l.split('\t'),[]])
        elif l.startswith('  checks') and rows: rows[-1][0][3:4]=[' '.join(re.findall(r'\d+',l))]
        elif l.startswith('    ') and rows: rows[-1][1].append(l.strip())
    if len(rows)!=len(idx): print('judge told',len(rows),'of',len(idx),(r.stdout+r.stderr)[-300:])
    for i,x in zip(idx,rows): res[i]=x
    os.remove(f'{d}{j}')
with cf.ThreadPoolExecutor(P) as ex: list(ex.map(lean,range(P)))
os.remove(d)
with open(f+'.j','w') as w:
    for i,x in enumerate(c):
        n,said=x.split('\n',2)[:2]; r=res[i]
        if r is None: w.write(f'{n}\t{said}\t?\tnot run\t\n'); continue
        a,why=r; w.write('\t'.join([n,said,a[2] if len(a)>3 else a[2][:120],(a[4] if len(a)>4 else ''),' ; '.join(why),(a[3] if len(a)>4 and 'rounds' not in a[3] else '')])+'\n')
