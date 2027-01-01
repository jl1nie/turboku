"""Compare Mean before/after owner-aware begin. Dump each corpus once,
select conservatively by real loaded type declarations, run only that subset.
Force every owned-examples.txt regression including the arrayless control."""
import sys,os,pathlib,lzma,json,subprocess,re,concurrent.futures
root=pathlib.Path(os.environ['OWN_ROOT']);root.mkdir(parents=True,exist_ok=True)
runid=os.environ.get('RUN_ID','default');old=os.environ['OWN_OLD'];new=os.environ['OWN_NEW'];dumper=os.environ['NEW_DUMPER'];ku=os.environ['KU_DIR']
start=int(os.environ.get('START',0));batch=int(os.environ.get('BATCH',32));seeds=int(os.environ.get('SEEDS',12))
def runner(exe,dump,n):
 r=subprocess.run([exe,str(dump),str(n)],capture_output=True,text=True,check=True);rows={}
 for line in r.stdout.splitlines():
  if line.startswith('NO_TREE\t'):rows[line.split('\t',1)[1]]=('no_tree',None,line)
  elif line.startswith('MACHINE\t'):
   _,name,verdict,res=line.split('\t',3);m=re.search(r'ok (\d+) stop (\d+) changed (\d+) lost (\d+) bad (\[.*\]) (\d+)$',res)
   if not m:raise RuntimeError(line)
   rows[name]=(verdict,m.groups(),line)
 return rows
for path in sys.argv[1:]:
 p=pathlib.Path(path);corpus=(lzma.open(p,'rt') if p.suffix=='.xz' else p.open()).read().split('### ')[1:]
 c=dict(programs=0,selected=0,unaffected=0,compiler_accepted=0,no_tree=0,old_accepted=0,new_accepted=0,old_rejected=0,new_rejected=0,old_accept_new_reject=0,old_reject_new_accept=0,old_accept_new_reject_empty12=0,old_accept_new_reject_empty96=0,old_accept_new_reject_no_empty96=0,old_accept_new_reject_other_bad12=0,old_accept_new_reject_no_bad12=0,old_accepted_zero_ok=0,old_accept_bad=0,old_accept_lost=0,accept_bad=0,accept_lost=0,accepted_zero_ok=0)
 print('START',p.name,len(corpus),start,flush=True)
 for i in range(start,len(corpus),batch):
  if (root/'STOP').exists():print('STOPPED',p.name,i,json.dumps(c),flush=True);sys.exit(1)
  sub=[f'@{i+j} '+s for j,s in enumerate(corpus[i:i+batch])];names=[s.splitlines()[0] for s in sub]
  probe=root/f'probe-{runid}.txt';dump=root/f'dump-{runid}.txt';filtered=root/f'filtered-{runid}.txt';probe.write_text(''.join('### '+s for s in sub));dump.unlink(missing_ok=True)
  r=subprocess.run([dumper,'dump'],cwd=ku,env={**os.environ,'PROBE':str(probe),'DUMP':str(dump)},capture_output=True,text=True,check=True)
  raw=dump.read_text().split('### ')[1:]
  if len(raw)!=len(sub):raise RuntimeError('dump count mismatch')
  if p.name=='owned-examples.txt':selected=set(names)
  else:
   r=subprocess.run([old,str(dump),'1','select'],capture_output=True,text=True,check=True)
   selected={line.split('\t',1)[1] for line in r.stdout.splitlines() if line.startswith('SELECT\t')}
  assert selected<=set(names)
  selectedRows=[(source,entry) for source,entry in zip(sub,raw) if source.splitlines()[0] in selected]
  if selectedRows:
   filtered.write_text(''.join('### '+entry for _,entry in selectedRows))
   with concurrent.futures.ThreadPoolExecutor(2) as ex:o,n=list(ex.map(lambda exe:runner(exe,filtered,seeds),[old,new]))
   assert set(o)==set(n)==selected
   for source,entry in selectedRows:
    name=source.splitlines()[0];ov,om,ol=o[name];nv,nm,nl=n[name];lines=entry.splitlines()
    if len(lines)<2 or lines[1]=='! CRASH' or (ov=='no_tree')!=(nv=='no_tree'):raise RuntimeError(f'tree/crash mismatch {name}')
    if nv=='true' and (int(nm[3]) or int(nm[5])):
     c['accept_bad']+=int(nm[5])>0;c['accept_lost']+=int(nm[3])>0;(root/'STOP').touch();(root/f'failure-{runid}.ku').write_text(source.partition('\n')[2]);(root/f'failure-{runid}.txt').write_text(f'{p.name} {name}\n{ol}\n{nl}\n### '+entry);print('PRE_FAILURE_COUNTS',json.dumps(c),flush=True);print('FAILED',p.name,name,nl,flush=True);sys.exit(1)
    if p.name=='owned-examples.txt':print('OWNED_RESULT',p.name,name,lines[1],ol,nl,flush=True)
    c['selected']+=1;c['compiler_accepted']+=lines[1]=='=';c['no_tree']+=nv=='no_tree';c['old_accepted']+=ov=='true';c['old_rejected']+=ov=='false';c['new_accepted']+=nv=='true';c['new_rejected']+=nv=='false'
    if ov=='true':
     c['old_accepted_zero_ok']+=int(om[0])==0;c['old_accept_bad']+=int(om[5])>0;c['old_accept_lost']+=int(om[3])>0
    if nv=='true':c['accepted_zero_ok']+=int(nm[0])==0
    if ov=='false' and nv=='true':c['old_reject_new_accept']+=1;print('NEW_ACCEPTANCE',p.name,name,ol,nl,flush=True)
    if ov=='true' and nv=='false':
     c['old_accept_new_reject']+=1;print('NEW_REJECTION',p.name,name,ol,nl,flush=True)
     # A newly rejected old acceptance is a candidate hidden by old Mean,
     # not automatically an over-refusal. Check for the actual empty fault.
     if re.search(r'\bempty\b',nm[4]):c['old_accept_new_reject_empty12']+=1
     else:
      if int(nm[5]):c['old_accept_new_reject_other_bad12']+=1
      else:c['old_accept_new_reject_no_bad12']+=1
      one=root/f'recheck-{runid}.txt';one.write_text('### '+entry)
      _,m96,line96=runner(new,one,96)[name]
      if re.search(r'\bempty\b',m96[4]):c['old_accept_new_reject_empty96']+=1
      else:c['old_accept_new_reject_no_empty96']+=1
      print('NEW_REJECTION_EMPTY_RECHECK',p.name,name,line96,flush=True)
  c['programs']+=len(sub);c['unaffected']+=len(sub)-len(selectedRows)
  print('progress',p.name,i+len(sub),json.dumps(c),flush=True)
 print('DONE',p.name,json.dumps(c),flush=True);start=0
