import sys,pathlib,subprocess,os,lzma,json,concurrent.futures
root=pathlib.Path(__file__).resolve().parent; runid=sys.argv[1]
bin=next(p for p in (root/'ku/target/release/deps').glob('dump-*') if p.is_file() and p.suffix!='.d')
batch=int(os.environ.get('BATCH',64)); judge=root/'nat/runner';old=root.parent/'oldjudge/nat/runner'; stop=root/'STOP'
for src in sys.argv[2:]:
 p=pathlib.Path(src);corpus=(lzma.open(p,'rt') if p.suffix=='.xz' else p.open()).read().split('### ')[1:]
 print('START',p.name,len(corpus),flush=True)
 counts=dict(programs=0,compiler_accepted=0,no_tree=0,judge_taken=0,judge_refused=0,mean_events=0,mean_functions=0,untyped_takes=0,prior_candidates=0,prior_functions=0,prior_events=0,verdict_equal=0)
 for i in range(0,len(corpus),batch):
  if stop.exists():print('STOPPED',p.name,i,json.dumps(counts),flush=True);sys.exit(1)
  sub=corpus[i:i+batch];probe=root/f'probe-{runid}.txt';dump=root/f'dump-{runid}.txt'
  probe.write_text(''.join('### '+s for s in sub));dump.unlink(missing_ok=True)
  r=subprocess.run([str(bin),'dump'],cwd=root/'ku',env={**os.environ,'PROBE':str(probe),'DUMP':str(dump)},capture_output=True)
  if r.returncode or not dump.exists():print('DUMP_FAIL',r.returncode,r.stderr[-1000:],flush=True);stop.touch();sys.exit(2)
  rows=dump.read_text().split('### ')[1:]
  if len(rows)!=len(sub):print('COUNT_MISMATCH',len(rows),len(sub),flush=True);stop.touch();sys.exit(2)
  def run(exe):return subprocess.run([str(exe),str(dump)],capture_output=True,text=True)
  with concurrent.futures.ThreadPoolExecutor(2) as ex:js,bs=list(ex.map(run,[judge,old]))
  if js.returncode or bs.returncode:print('JUDGE_FAIL',js.returncode,bs.returncode,js.stderr[-2000:],bs.stderr[-1000:],flush=True);stop.touch();sys.exit(2)
  oldv={l.split('\t')[1]:l.split('\t')[2] for l in bs.stdout.splitlines() if l.startswith('VERDICT\t')}
  cases={};bad={};newv={};unt={}
  for l in js.stdout.splitlines():
   if l.startswith('CASE '):
    name,status,me,mf,pc,pf,pe,b=l[5:].rsplit(' ',7);cases[name]=(status,int(me),int(mf),int(pc),int(pf),int(pe),int(b))
   elif l.startswith('BAD\t'):
    name=l.split('\t')[1];bad.setdefault(name,[]).append(l)
   elif l.startswith('VERDICT\t'):
    _,name,v,u=l.split('\t');newv[name]=v;unt[name]=int(u)
  for exp,row in zip(sub,rows):
   name=exp.splitlines()[0];lines=row.splitlines();assert lines[0]==name
   if lines[1]=='! CRASH':print('CRASH',name,flush=True);stop.touch();sys.exit(2)
   if name not in cases:break
   status,me,mf,pc,pf,pe,b=cases[name]
   nv=newv.get(name,'no_tree');ov=oldv.get(name,'missing')
   if b or nv!=ov:
    stop.touch();said=lines[1];failure=bad.get(name,[])+([f'VERDICT_CHANGED old={ov} new={nv}'] if nv!=ov else []);(root/f'failure-{runid}.ku').write_text(exp.partition('\n')[2]);(root/f'failure-{runid}.txt').write_text(f'corpus={p.name} index={i+sub.index(exp)} compiler={said} judge={status}\n'+ '\n'.join(failure)+'\n'+row)
    print('PRE_FAILURE_COUNTS',json.dumps(counts),flush=True);print('FAILED',p.name,name,said,status,*failure,sep='\n',flush=True);sys.exit(1)
   counts['programs']+=1;counts['compiler_accepted']+=lines[1]=='=';counts['no_tree']+=status=='no_tree';counts['judge_taken']+=status=='taken';counts['judge_refused']+=status=='refused';counts['mean_events']+=me;counts['mean_functions']+=mf;counts['untyped_takes']+=unt.get(name,0);counts['prior_candidates']+=pc;counts['prior_functions']+=pf;counts['prior_events']+=pe;counts['verdict_equal']+=1
  if len(cases)!=len(sub):print('MISMATCH',len(cases),len(sub),js.stdout[-2000:],flush=True);stop.touch();sys.exit(2)
  if i==0 or (i//batch)%10==0:print('progress',counts['programs'],json.dumps(counts),flush=True)
 print('DONE',p.name,json.dumps(counts),flush=True)
