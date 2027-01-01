"""Instrumented copy of the exact machine: count only .other's zero branch.
Also record accepted cases with bad/lost; do not change Judge or machine sources.
Corpus is ###-separated; run all examples at the ordinary 12-seed policy."""
import sys,os,pathlib,lzma,json,subprocess,re
root=pathlib.Path(os.environ['OTHER_ROOT']);root.mkdir(parents=True,exist_ok=True)
runner=os.environ['OTHER_RUNNER'];dumper=os.environ['NEW_DUMPER'];ku=os.environ['KU_DIR']
batch=int(os.environ.get('BATCH',64));start=int(os.environ.get('START',0));seeds=int(os.environ.get('SEEDS',12))
paths=sys.argv[1:]
for path in paths:
 p=pathlib.Path(path);corpus=(lzma.open(p,'rt') if p.suffix=='.xz' else p.open()).read().split('### ')[1:]
 counts=dict(programs=0,accepted=0,refused=0,no_tree=0,accepted_bad=0,accepted_lost=0,other_zero=0,other_zero_accepted=0,other_zero_refused=0,accepted_zero_ok=0)
 print('START',p.name,len(corpus),start,flush=True)
 for i in range(start,len(corpus),batch):
  if (root/'STOP').exists():print('STOPPED',p.name,i,json.dumps(counts),flush=True);sys.exit(1)
  cases=[f'@{i+j} '+s for j,s in enumerate(corpus[i:i+batch])]
  probe=root/'probe.txt';dump=root/'dump.txt';probe.write_text(''.join('### '+x for x in cases));dump.unlink(missing_ok=True)
  out=subprocess.run([dumper,'dump'],cwd=ku,env={**os.environ,'PROBE':str(probe),'DUMP':str(dump)},capture_output=True,text=True)
  if out.returncode or not dump.exists():raise RuntimeError(out.stderr[-1000:])
  run=subprocess.run([runner,str(dump),str(seeds)],capture_output=True,text=True)
  if run.returncode:raise RuntimeError(run.stderr[-1000:])
  markers=run.stderr.count('OTHER_ZERO_LEND')+run.stdout.count('OTHER_ZERO_LEND')
  rows=[l for l in run.stdout.splitlines() if l.startswith(('MACHINE\t','NO_TREE\t'))]
  if len(rows)!=len(cases):raise RuntimeError(f'row count {len(rows)} vs {len(cases)}')
  counts['other_zero']+=markers
  problems=[]
  status={}
  for row in rows:
   counts['programs']+=1
   if row.startswith('NO_TREE\t'):counts['no_tree']+=1;continue
   _,name,ok,line=row.split('\t',3);status[name]=ok
   m=re.search(r'ok (\d+) stop (\d+) changed (\d+) lost (\d+) bad (\[.*\]) (\d+)$',line)
   if not m:raise RuntimeError(row)
   n,_,_,lost,reasons,bad=m.groups()
   counts['accepted' if ok=='true' else 'refused']+=1
   if ok=='true':
    counts['accepted_zero_ok']+=int(n)==0
    counts['accepted_bad']+=int(bad)>0
    counts['accepted_lost']+=int(lost)>0
    if int(bad) or int(lost):problems.append(row)
  # Attribute diagnostic markers exactly by rerunning only the marked
  # batch case by case. A rejected case reaching this branch is not
  # an accepted-program counterexample; count it and preserve evidence.
  if markers:
   observed=0
   single=root/'one-dump.txt'
   for raw in dump.read_text().split('### ')[1:]:
    name=raw.splitlines()[0]
    single.write_text('### '+raw)
    one=subprocess.run([runner,str(single),str(seeds)],capture_output=True,text=True)
    if one.returncode:raise RuntimeError(one.stderr[-1000:])
    num=one.stderr.count('OTHER_ZERO_LEND')+one.stdout.count('OTHER_ZERO_LEND')
    if not num:continue
    observed+=num;accepted=status.get(name)=='true'
    counts['other_zero_accepted' if accepted else 'other_zero_refused']+=num
    log=f'OTHER_ZERO {p.name} {name} accepted={accepted} count={num}'
    print(log,flush=True)
    with (root/'other-zero-cases.log').open('a') as f:f.write(log+'\n'+one.stdout+'\n')
    if accepted:problems.append(log)
   if observed!=markers:raise RuntimeError(f'marker recount {observed} != {markers}')
  print('progress',p.name,i+len(cases),json.dumps(counts),flush=True)
  if problems:
   (root/'STOP').touch()
   (root/'failure.log').write_text(f'{p.name} batch {i}\nOTHER_ZERO={markers}\n'+'\n'.join(problems)+'\n'+run.stderr)
   (root/'failure-probe.txt').write_text(probe.read_text())
   print('FAILED',p.name,i,'markers',markers,'accepted_bad/lost',len(problems),flush=True);sys.exit(1)
 print('DONE',p.name,json.dumps(counts),flush=True);start=0
