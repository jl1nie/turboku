import sys,pathlib,subprocess,os,lzma,json,concurrent.futures,re
root=pathlib.Path(os.environ.get("SCAN_ROOT",str(pathlib.Path(__file__).resolve().parent))); runid=sys.argv[1]
empty_only=os.environ.get("EMPTY_ONLY")=="1"; start=int(os.environ.get("START",0)); limit=int(os.environ.get("LIMIT",0))
bin=next(p for p in (root/'ku/target/release/deps').glob('dump-*') if p.is_file() and p.suffix!='.d')
oldbin=pathlib.Path(os.environ["OLD_DUMPER"]); batch=int(os.environ.get('BATCH',64)); judge=pathlib.Path(os.environ.get('NEW_RUNNER',str(root/'nat/runner')));old=pathlib.Path(os.environ.get('OLD_RUNNER',str(root.parent/'oldjudge/nat/runner'))); stop=root/'STOP'
for src in sys.argv[2:]:
 p=pathlib.Path(src);corpus=(lzma.open(p,'rt') if p.suffix=='.xz' else p.open()).read().split('### ')[1:]
 print('START',p.name,len(corpus),flush=True)
 counts=dict(programs=0,compiler_accepted=0,no_tree=0,judge_taken=0,judge_refused=0,mean_events=0,mean_functions=0,untyped_takes=0,prior_candidates=0,prior_functions=0,prior_events=0,verdict_equal=0,machine_equal=0,machine_checked=0,machine_changed_long=0,with_long=0,without_long=0,ok_changed=0,stop_changed=0,changed_changed=0,bad_equal=0,stop_to_ok=0,ok_to_stop=0,accepted_zero_ok=0,accepted_machine=0,rejected_machine=0,accepted_zero_ok_old=0,bad_count_only=0,recheck96=0,recheck96_new_reason=0,rejected_lost_changed=0,machine_changed_short=0,accepted_old_empty_fixed=0,recheck96_old_reason_missing=0,recheck96_same_small=0,recheck96_same_small_recovered=0,recheck96_same_small_missing=0,recheck768_same_small=0)
 end=min(len(corpus),start+limit) if limit else len(corpus)
 for i in range(start,end,batch):
  if stop.exists():print('STOPPED',p.name,i,json.dumps(counts),flush=True);sys.exit(1)
  sub=[f'@{i+j} '+v for j,v in enumerate(corpus[i:min(i+batch,end)])];probe=root/f'probe-{runid}.txt';dump=root/f'dump-{runid}.txt';odump=root/f'old-dump-{runid}.txt'
  probe.write_text(''.join('### '+s for s in sub));dump.unlink(missing_ok=True)
  r=subprocess.run([str(bin),'dump'],cwd=root/'ku',env={**os.environ,'PROBE':str(probe),'DUMP':str(dump)},capture_output=True)
  if r.returncode or not dump.exists():print('DUMP_FAIL',r.returncode,r.stderr[-1000:],flush=True);stop.touch();sys.exit(2)
  if not empty_only:
   odump.unlink(missing_ok=True)
   oldr=subprocess.run([str(oldbin),'dump'],cwd=root/'ku',env={**os.environ,'PROBE':str(probe),'DUMP':str(odump)},capture_output=True)
   if oldr.returncode or not odump.exists():print('OLD_DUMP_FAIL',oldr.returncode,oldr.stderr[-1000:],flush=True);stop.touch();sys.exit(2)
   oldrows=odump.read_text().split('### ')[1:]
  rows=dump.read_text().split('### ')[1:]
  if len(rows)!=len(sub):print('COUNT_MISMATCH',len(rows),len(sub),flush=True);stop.touch();sys.exit(2)
  def run(exe):return subprocess.run([str(exe),str(odump if exe==old else dump)]+(["empty-only"] if empty_only else []),capture_output=True,text=True)
  if empty_only:js=run(judge);bs=subprocess.CompletedProcess([],0,"","")
  else:
   with concurrent.futures.ThreadPoolExecutor(2) as ex:js,bs=list(ex.map(run,[judge,old]))
  if js.returncode or bs.returncode:print('JUDGE_FAIL',js.returncode,bs.returncode,js.stderr[-2000:],bs.stderr[-1000:],flush=True);stop.touch();sys.exit(2)
  oldv={l.split('\t')[1]:l.split('\t')[2] for l in bs.stdout.splitlines() if l.startswith('VERDICT\t')}
  cases={};bad={};newv={};unt={};nm={};om={};long={}
  for l in bs.stdout.splitlines():
   if l.startswith("MACHINE\t"):
    _,name,r=l.split("\t",2);om[name]=r
  for l in js.stdout.splitlines():
   if l.startswith('CASE '):
    name,status,me,mf,pc,pf,pe,b=l[5:].rsplit(' ',7);cases[name]=(status,int(me),int(mf),int(pc),int(pf),int(pe),int(b))
   elif l.startswith('BAD\t'):
    name=l.split('\t')[1];bad.setdefault(name,[]).append(l)
   elif l.startswith('LONG\t'):
    _,name,v=l.split('\t');long[name]=v=='true'
   elif l.startswith('MACHINE\t'):
    _,name,r=l.split('\t',2);nm[name]=r
   elif l.startswith('VERDICT\t'):
    _,name,v,u=l.split('\t');newv[name]=v;unt[name]=int(u)
  for exp,row in zip(sub,rows):
   name=exp.splitlines()[0];lines=row.splitlines();assert lines[0]==name
   if not empty_only and oldrows[sub.index(exp)].splitlines()[1]!=lines[1]:
    print('COMPILER_VERDICT_CHANGED',name,oldrows[sub.index(exp)].splitlines()[1],lines[1],flush=True);stop.touch();sys.exit(1)
   if lines[1]=='! CRASH':print('CRASH',name,flush=True);stop.touch();sys.exit(2)
   if name not in cases:break
   status,me,mf,pc,pf,pe,b=cases[name]
   nv=newv.get(name,'no_tree');ov=oldv.get(name,'missing')
   changed=[];machineBad=False;detail=[]
   if not empty_only and nv in ('true','false') and nv==ov:
    def result(v):
     m=re.search(r'ok (\d+) stop (\d+) changed (\d+) lost (\d+) bad (\[.*\]) (\d+)$',v or '')
     if not m:raise ValueError(f"missing machine result {name}: {v}")
     return m.groups()
    def reasons(res):return set(x.strip() for x in res[4][1:-1].split(',') if x.strip())
    n,o=result(nm.get(name)),result(om.get(name))
    nr,orr=reasons(n),reasons(o)
    changed=[k for k,i_ in [('ok',0),('stop',1),('changed',2)] if n[i_]!=o[i_]]
    if nv=='true':
     machineBad=int(n[3])>0 or int(n[5])>0 or int(o[3])>0 or bool(orr-{'empty'})
     if not machineBad and int(o[5])>0 and orr=={'empty'}:
      counts['accepted_old_empty_fixed']+=1;print('OLD_EMPTY_FIXED',name,om.get(name),nm.get(name),flush=True)
     if machineBad:detail.append("ACCEPTED_BAD_OR_LOST")
     if int(n[0])==0:counts['accepted_zero_ok']+=1;print('ZERO_OK',name,flush=True)
     if int(o[0])==0:counts['accepted_zero_ok_old']+=1
    else:
     if n[3]!=o[3]:counts['rejected_lost_changed']+=1
     if nr==orr and n[5]!=o[5]:
      counts['bad_count_only']+=1;print("BAD_COUNT_ONLY",name,o[5],n[5],flush=True)
     if nr!=orr:
      counts['recheck96']+=1
      re_new=root/f'recheck-new-{runid}.txt';re_old=root/f'recheck-old-{runid}.txt'
      re_new.write_text('### '+row);re_old.write_text('### '+oldrows[sub.index(exp)])
      def recheck(pair):
       exe,f=pair; rr=subprocess.run([str(exe),str(f),'96'],capture_output=True,text=True)
       if rr.returncode:raise RuntimeError(f"96 seed failed: {rr.stderr[-1000:]}")
       line=next(l.split('\t',2)[2] for l in rr.stdout.splitlines() if l.startswith('MACHINE\t'))
       return result(line),line
      with concurrent.futures.ThreadPoolExecutor(2) as ex:(n96,ns),(o96,os_)=list(ex.map(recheck,[(judge,re_new),(old,re_old)]))
      missing=reasons(o96)-reasons(n96)
      added=reasons(n96)-reasons(o96)
      print("RECHECK96",name,"old",os_,"new",ns,"old-only",sorted(missing),"new-only",sorted(added),flush=True)
      if added:counts['recheck96_new_reason']+=1
      if missing:
       counts['recheck96_old_reason_missing']+=1
       # Retain the normal comparison. The new small=true runs are
       # additional observation paths, never used to excuse a bad
       # machine run of an accepted program.
       recovered=False
       if os.environ.get('MATCH_SMALL_NEW'):
        counts['recheck96_same_small']+=1
        exe=pathlib.Path(os.environ['MATCH_SMALL_NEW'])
        matched,nms=recheck((exe,re_new))
        remain=missing-reasons(matched)
        print("RECHECK96_NEW_ALL_SMALL",name,"new",nms,"still-missing",sorted(remain),flush=True)
        if remain:
         counts['recheck768_same_small']+=1
         rr=subprocess.run([str(exe),str(re_new),'768'],capture_output=True,text=True)
         if rr.returncode:raise RuntimeError(f"768 seed failed: {rr.stderr[-1000:]}")
         ns768=next(l.split('\t',2)[2] for l in rr.stdout.splitlines() if l.startswith('MACHINE\t'))
         remain=remain-reasons(result(ns768))
         print("RECHECK768_NEW_ALL_SMALL",name,"new",ns768,"still-missing",sorted(remain),flush=True)
        recovered=not remain
        if recovered:counts['recheck96_same_small_recovered']+=1
        else:
         counts['recheck96_same_small_missing']+=1
         detail.append(f"768_NEW_ALL_SMALL_OLD_ONLY {sorted(remain)}")
       if not recovered:
        machineBad=True;detail.append(f"96_SEEDS_OLD_ONLY {sorted(missing)} old={os_} new={ns}")
    if not machineBad:
     counts['bad_equal']+=nr==orr and n[5]==o[5]
     counts['accepted_machine' if nv=='true' else 'rejected_machine']+=1
     counts['with_long' if long.get(name,False) else 'without_long']+=1
     if changed:
      counts['machine_changed_long' if long.get(name,False) else 'machine_changed_short']+=1
      if int(n[0])>int(o[0]):counts['stop_to_ok']+=1
      if int(n[0])<int(o[0]):counts['ok_to_stop']+=1
      for k in changed:counts[k+'_changed' if k!='changed' else 'changed_changed']+=1
   if b or (not empty_only and (nv!=ov or machineBad)):
    stop.touch();said=lines[1]
    failure=detail+bad.get(name,[])+([f'VERDICT_CHANGED old={ov} new={nv}'] if not empty_only and nv!=ov else [])+([f'MACHINE_CHANGED old={om.get(name)} new={nm.get(name)} long={long.get(name)}'] if machineBad else [])
    (root/f'failure-{runid}.ku').write_text(exp.partition('\n')[2]);(root/f'failure-{runid}.txt').write_text(f'corpus={p.name} index={i+sub.index(exp)} compiler={said} judge={status}\n'+ '\n'.join(failure)+'\n'+row)
    print('PRE_FAILURE_COUNTS',json.dumps(counts),flush=True);print('FAILED',p.name,name,said,status,*failure,sep='\n',flush=True);sys.exit(1)
   counts['programs']+=1;counts['compiler_accepted']+=lines[1]=='=';counts['no_tree']+=status=='no_tree';counts['judge_taken']+=status=='taken';counts['judge_refused']+=status=='refused';counts['mean_events']+=me;counts['mean_functions']+=mf;counts['untyped_takes']+=unt.get(name,0);counts['prior_candidates']+=pc;counts['prior_functions']+=pf;counts['prior_events']+=pe;counts['verdict_equal']+=not empty_only;counts['machine_checked']+=not empty_only and name in nm;counts['machine_equal']+=not empty_only and name in nm and nm.get(name)==om.get(name)
  if len(cases)!=len(sub):print('MISMATCH',len(cases),len(sub),js.stdout[-2000:],flush=True);stop.touch();sys.exit(2)
  if True:print('progress',counts['programs'],json.dumps(counts),flush=True)
 print('DONE',p.name,json.dumps(counts),flush=True)
