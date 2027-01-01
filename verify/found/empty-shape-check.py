import sys,pathlib,subprocess,os,lzma,json,concurrent.futures
root=pathlib.Path(os.environ.get("SCAN_ROOT",str(pathlib.Path(__file__).resolve().parent))); runid=sys.argv[1]
empty_only=os.environ.get("EMPTY_ONLY")=="1"; start=int(os.environ.get("START",0)); limit=int(os.environ.get("LIMIT",0))
bin=next(p for p in (root/'ku/target/release/deps').glob('dump-*') if p.is_file() and p.suffix!='.d')
batch=int(os.environ.get('BATCH',64)); judge=pathlib.Path(os.environ.get('NEW_RUNNER',str(root/'nat/runner')));old=pathlib.Path(os.environ.get('OLD_RUNNER',str(root.parent/'oldjudge/nat/runner'))); stop=root/'STOP'
for src in sys.argv[2:]:
 p=pathlib.Path(src);corpus=(lzma.open(p,'rt') if p.suffix=='.xz' else p.open()).read().split('### ')[1:]
 print('START',p.name,len(corpus),flush=True)
 counts=dict(programs=0,compiler_accepted=0,no_tree=0,judge_taken=0,judge_refused=0,mean_events=0,mean_functions=0,untyped_takes=0,prior_candidates=0,prior_functions=0,prior_events=0,verdict_equal=0,machine_equal=0)
 end=min(len(corpus),start+limit) if limit else len(corpus)
 for i in range(start,end,batch):
  if stop.exists():print('STOPPED',p.name,i,json.dumps(counts),flush=True);sys.exit(1)
  sub=corpus[i:min(i+batch,end)];probe=root/f'probe-{runid}.txt';dump=root/f'dump-{runid}.txt'
  probe.write_text(''.join('### '+s for s in sub));dump.unlink(missing_ok=True)
  r=subprocess.run([str(bin),'dump'],cwd=root/'ku',env={**os.environ,'PROBE':str(probe),'DUMP':str(dump)},capture_output=True)
  if r.returncode or not dump.exists():print('DUMP_FAIL',r.returncode,r.stderr[-1000:],flush=True);stop.touch();sys.exit(2)
  rows=dump.read_text().split('### ')[1:]
  if len(rows)!=len(sub):print('COUNT_MISMATCH',len(rows),len(sub),flush=True);stop.touch();sys.exit(2)
  def run(exe):return subprocess.run([str(exe),str(dump)]+(["empty-only"] if empty_only else []),capture_output=True,text=True)
  if empty_only:js=run(judge);bs=subprocess.CompletedProcess([],0,"","")
  else:
   with concurrent.futures.ThreadPoolExecutor(2) as ex:js,bs=list(ex.map(run,[judge,old]))
  if js.returncode or bs.returncode:print('JUDGE_FAIL',js.returncode,bs.returncode,js.stderr[-2000:],bs.stderr[-1000:],flush=True);stop.touch();sys.exit(2)
  oldv={l.split('\t')[1]:l.split('\t')[2] for l in bs.stdout.splitlines() if l.startswith('VERDICT\t')}
  cases={};bad={};newv={};unt={};nm={};om={}
  for l in bs.stdout.splitlines():
   if l.startswith("MACHINE\t"):
    _,name,r=l.split("\t",2);om[name]=r
  for l in js.stdout.splitlines():
   if l.startswith('CASE '):
    name,status,me,mf,pc,pf,pe,b=l[5:].rsplit(' ',7);cases[name]=(status,int(me),int(mf),int(pc),int(pf),int(pe),int(b))
   elif l.startswith('BAD\t'):
    name=l.split('\t')[1];bad.setdefault(name,[]).append(l)
   elif l.startswith('MACHINE\t'):
    _,name,r=l.split('\t',2);nm[name]=r
   elif l.startswith('VERDICT\t'):
    _,name,v,u=l.split('\t');newv[name]=v;unt[name]=int(u)
  for exp,row in zip(sub,rows):
   name=exp.splitlines()[0];lines=row.splitlines();assert lines[0]==name
   if lines[1]=='! CRASH':print('CRASH',name,flush=True);stop.touch();sys.exit(2)
   if name not in cases:break
   status,me,mf,pc,pf,pe,b=cases[name]
   nv=newv.get(name,'no_tree');ov=oldv.get(name,'missing')
   if b or (not empty_only and (nv!=ov or nm.get(name)!=om.get(name))):
    stop.touch();said=lines[1];failure=bad.get(name,[])+([f'VERDICT_CHANGED old={ov} new={nv}'] if not empty_only and nv!=ov else [])+([f'MACHINE_CHANGED old={om.get(name)} new={nm.get(name)}'] if not empty_only and nm.get(name)!=om.get(name) else []);(root/f'failure-{runid}.ku').write_text(exp.partition('\n')[2]);(root/f'failure-{runid}.txt').write_text(f'corpus={p.name} index={i+sub.index(exp)} compiler={said} judge={status}\n'+ '\n'.join(failure)+'\n'+row)
    print('PRE_FAILURE_COUNTS',json.dumps(counts),flush=True);print('FAILED',p.name,name,said,status,*failure,sep='\n',flush=True);sys.exit(1)
   counts['programs']+=1;counts['compiler_accepted']+=lines[1]=='=';counts['no_tree']+=status=='no_tree';counts['judge_taken']+=status=='taken';counts['judge_refused']+=status=='refused';counts['mean_events']+=me;counts['mean_functions']+=mf;counts['untyped_takes']+=unt.get(name,0);counts['prior_candidates']+=pc;counts['prior_functions']+=pf;counts['prior_events']+=pe;counts['verdict_equal']+=not empty_only;counts['machine_equal']+=not empty_only and name in nm
  if len(cases)!=len(sub):print('MISMATCH',len(cases),len(sub),js.stdout[-2000:],flush=True);stop.touch();sys.exit(2)
  if i==0 or (i//batch)%10==0:print('progress',counts['programs'],json.dumps(counts),flush=True)
 print('DONE',p.name,json.dumps(counts),flush=True)
