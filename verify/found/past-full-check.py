"""Compare pre-past Judge and past Judge with the same latest Mean,
fixed machine and compiler dump. New accepted bad or lost stops.
Old accepted/new refused: count actual bad found and no-bad cases.
For latter, recheck at 96 ordinary seeds and keep both counts."""
import sys,os,pathlib,lzma,json,subprocess,re,concurrent.futures
root=pathlib.Path(os.environ['PAST_ROOT']);root.mkdir(parents=True,exist_ok=True)
runid=os.environ.get('RUN_ID','default')
old=os.environ['PAST_OLD'];new=os.environ['PAST_NEW'];dumper=os.environ['NEW_DUMPER'];ku=os.environ['KU_DIR']
start=int(os.environ.get('START',0));batch=int(os.environ.get('BATCH',32));seeds=int(os.environ.get('SEEDS',12))
def runner(exe,dump,n):
 r=subprocess.run([exe,str(dump),str(n)],capture_output=True,text=True)
 if r.returncode:raise RuntimeError(r.stderr[-2000:])
 rows={}
 for line in r.stdout.splitlines():
  if line.startswith('NO_TREE\t'):
   rows[line.split('\t',1)[1]]=('no_tree',None,line)
  elif line.startswith('MACHINE\t'):
   _,name,verdict,res=line.split('\t',3)
   m=re.search(r'ok (\d+) stop (\d+) changed (\d+) lost (\d+) bad (\[.*\]) (\d+)$',res)
   if not m:raise RuntimeError(line)
   rows[name]=(verdict,m.groups(),line)
 return rows
for path in sys.argv[1:]:
 p=pathlib.Path(path);corpus=(lzma.open(p,'rt') if p.suffix=='.xz' else p.open()).read().split('### ')[1:]
 c=dict(programs=0,compiler_accepted=0,no_tree=0,old_accepted=0,new_accepted=0,old_rejected=0,new_rejected=0,old_accept_new_reject=0,old_reject_new_accept=0,reject_bad12=0,reject_no_bad12=0,reject_bad96=0,reject_no_bad96=0,accept_bad=0,accept_lost=0,accepted_zero_ok=0)
 print('START',p.name,len(corpus),start,flush=True)
 for i in range(start,len(corpus),batch):
  if (root/'STOP').exists():print('STOPPED',p.name,i,json.dumps(c),flush=True);sys.exit(1)
  sub=[f'@{i+j} '+s for j,s in enumerate(corpus[i:i+batch])]
  probe=root/f'probe-{runid}.txt';dump=root/f'dump-{runid}.txt';probe.write_text(''.join('### '+s for s in sub));dump.unlink(missing_ok=True)
  r=subprocess.run([dumper,'dump'],cwd=ku,env={**os.environ,'PROBE':str(probe),'DUMP':str(dump)},capture_output=True,text=True)
  if r.returncode or not dump.exists():raise RuntimeError(r.stderr[-2000:])
  raw=dump.read_text().split('### ')[1:]
  if len(raw)!=len(sub):raise RuntimeError('dump count mismatch')
  with concurrent.futures.ThreadPoolExecutor(2) as ex:
   o,n=list(ex.map(lambda exe:runner(exe,dump,seeds),[old,new]))
  if len(o)!=len(sub) or len(n)!=len(sub):raise RuntimeError(f'runner count {len(o)} {len(n)} {len(sub)}')
  for j,(source,entry) in enumerate(zip(sub,raw)):
   name=source.splitlines()[0];ov,om,ol=o[name];nv,nm,nl=n[name]
   lines=entry.splitlines()
   if len(lines)<2 or lines[1]=='! CRASH' or ov=='no_tree' and nv!='no_tree' or ov!='no_tree' and nv=='no_tree':raise RuntimeError(f'tree/crash mismatch {name}')
   if nv=='true' and (int(nm[3]) or int(nm[5])):
    c['accept_bad']+=int(nm[5])>0;c['accept_lost']+=int(nm[3])>0
    (root/'STOP').touch();(root/f'failure-{runid}.ku').write_text(source.partition('\n')[2]);(root/f'failure-{runid}.txt').write_text(f'{p.name} index={i+j}\n{ol}\n{nl}\n### '+entry)
    print('PRE_FAILURE_COUNTS',json.dumps(c),flush=True);print('FAILED',p.name,i+j,ol,nl,sep='\n',flush=True);sys.exit(1)
   c['programs']+=1;c['compiler_accepted']+=lines[1]=='='
   c['no_tree']+=nv=='no_tree'
   c['old_accepted']+=ov=='true';c['old_rejected']+=ov=='false'
   c['new_accepted']+=nv=='true';c['new_rejected']+=nv=='false'
   if nv=='true':c['accepted_zero_ok']+=int(nm[0])==0
   if ov=='true' and nv=='false':
    c['old_accept_new_reject']+=1
    # Bad is the requested indicator; lost is logged separately in result.
    if int(nm[5]):
     c['reject_bad12']+=1
     print('NEW_REJECTION_BAD',p.name,i+j,nl,flush=True)
    else:
     c['reject_no_bad12']+=1
     one=root/f'recheck-{runid}.txt';one.write_text('### '+entry)
     _,m96,line96=runner(new,one,96)[name]
     if int(m96[5]):c['reject_bad96']+=1
     else:
      c['reject_no_bad96']+=1
      with (root/f'overrefusal-{runid}.txt').open('a') as f:f.write('### '+source)
     print('NEW_REJECTION_RECHECK',p.name,i+j,line96,flush=True)
   elif ov=='false' and nv=='true':
    c['old_reject_new_accept']+=1;print('NEW_ACCEPTANCE',p.name,i+j,ol,nl,flush=True)
  print('progress',p.name,i+len(sub),json.dumps(c),flush=True)
 print('DONE',p.name,json.dumps(c),flush=True);start=0
