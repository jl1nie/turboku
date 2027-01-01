"""Check actual judge gone on tag events and static put(.last) more places.
Each corpus is standard '### name' separated source. Keep accepted/rejected
counts separately; report even rejected counterexamples. No machine change.
"""
import sys, pathlib, os, subprocess, lzma, json
root=pathlib.Path(os.environ["TAG_MORE_ROOT"]); root.mkdir(exist_ok=True,parents=True)
runner=os.environ["TAG_MORE_RUNNER"]; dumper=os.environ["NEW_DUMPER"]; ku=os.environ["KU_DIR"]
start=int(os.environ.get("START",0)); batch=int(os.environ.get("BATCH",64))
for arg in sys.argv[1:]:
 p=pathlib.Path(arg); corpus=(lzma.open(p,'rt') if p.suffix=='.xz' else p.open()).read().split('### ')[1:]
 counts=dict(programs=0,tag=0,tag_gone=0,more=0,more_random=0,accepted_tag=0,accepted_tag_gone=0,accepted_more=0,accepted_more_random=0)
 print("START",p.name,len(corpus),start,flush=True)
 for i in range(start,len(corpus),batch):
  sub=corpus[i:i+batch]; probe=root/'probe.txt'; dump=root/'dump.txt'
  probe.write_text(''.join('### '+s for s in sub)); dump.unlink(missing_ok=True)
  r=subprocess.run([dumper,'dump'],cwd=ku,env={**os.environ,'PROBE':str(probe),'DUMP':str(dump)},capture_output=True)
  if r.returncode or not dump.exists():raise RuntimeError(f"dump failed: {r.stderr[-1000:]}")
  res=subprocess.run([runner,str(dump)],capture_output=True,text=True,check=True)
  rows=[l for l in res.stdout.splitlines() if l.startswith('CASE\t')]
  if len(rows)!=len(sub):raise ValueError((p.name,i,len(rows),len(sub)))
  for line in res.stdout.splitlines():
   if line.startswith('TAG_GONE\t') or line.startswith('MORE_RANDOM\t'):
    print(line,flush=True)
    name=line.split('\t')[1]
    program=next((v for v in sub if v.splitlines()[0]==name),None)
    if program is not None:
     (root/f"counterexample-{p.stem}-{i}-{len(list(root.glob('counterexample*')))}.ku").write_text(program.partition('\n')[2])
  for row in rows:
   _,name,t,b,m,mb,ok=row.split('\t'); counts['programs']+=1
   for key,n in zip(('tag','tag_gone','more','more_random'),map(int,(t,b,m,mb))):
    counts[key]+=n
    if ok=='true':counts['accepted_'+key]+=n
  print("progress",p.name,i+len(sub),json.dumps(counts),flush=True)
  if counts['tag_gone'] or counts['more_random']:
   print("COUNTEREXAMPLE_BATCH",p.name,i,flush=True)
   # first offending batch preserved; don't silently treat as static axiom
   sys.exit(1)
 print("DONE",p.name,json.dumps(counts),flush=True)
 start=0
