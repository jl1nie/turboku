# cover.py FILE [SEEDS STEPS]: what the judge takes: does some run of the machine come to the end, and which events does none pass (cover.lean); FILE.cov, and a summary
import sys,re,subprocess,os,glob,collections,concurrent.futures as cf
f=sys.argv[1]; seeds,steps=(sys.argv[2:]+['12','2500'])[:2]; N=4; H=os.environ.get('WL','../w/one'); DMP=os.environ.get('DMP','../dmp')
X=max([p for p in glob.glob(DMP+'/target/release/build/ku/*/out/dump-*') if not p.endswith('.d')],key=os.path.getmtime)
c=open(f).read().split('### ')[1:]
def part(k):
    r=''
    for i in range(k,len(c),N*150):
        p=f'{f}.c{k}'; open(p,'w').write(''.join('### '+x for x in c[i:i+N*150:N]))
        subprocess.run([X,'dump'],env={**os.environ,'PROBE':p,'DUMP':p+'.d'},stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,cwd=DMP)
        q=subprocess.run([H+'/nat/cover',p+'.d',seeds,steps],capture_output=True,text=True); r+=q.stdout
        if q.returncode: r+=f'?? part {k} {i} {q.stderr[-200:]}\n'
    for e in('','.d'): os.path.exists(f'{f}.c{k}{e}') and os.remove(f'{f}.c{k}{e}')
    return r
if not os.environ.get('SUM'):
    with cf.ThreadPoolExecutor(N) as ex: open(f+'.cov','w').write(''.join(ex.map(part,range(N))))
C=collections.Counter(); E=collections.Counter(); W=collections.Counter(); ex={}
for l in open(f+'.cov'):
    x=l.rstrip('\n').split('\t')
    if len(x)<5: C[x[1][:12] if len(x)>1 else x[0][:30]]+=1; continue
    C['taken']+=1; a,b=map(int,re.search(r'(\d+)/(\d+)',x[2]).groups())
    if x[1].startswith('ok 0 '):
        k=re.sub(r'\d+','_',x[3]); C['never comes to the end']+=1; W[k]+=1; ex.setdefault(k,x[0])
    elif a==b: C['ends, all events passed']+=1
    else:
        C['ends, some events not passed']+=1
        for w in {w.split(':')[0]+':'+w.split(':')[2] for w in x[4].split()}: E[w]+=1; ex.setdefault(w,x[0])
print(dict(C)); print('never ends, by what it stops at:')
for k,v in W.most_common(25): print(' ',v,k[:160],'|',ex[k][:110])
print('not passed by any run (programs):','')
for k,v in E.most_common(40): print(' ',v,k,'|',ex[k][:110])
