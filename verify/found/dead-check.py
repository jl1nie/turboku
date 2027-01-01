import sys, pathlib, subprocess, os, lzma, json, re, time
root=pathlib.Path(__file__).resolve().parent
bin=next(p for p in (root/'ku/target/release/deps').glob('dump-*') if p.is_file() and p.suffix!='.d')
batch=int(os.environ.get('BATCH',256))
for src in sys.argv[1:]:
 p=pathlib.Path(src)
 corpus=(lzma.open(p,'rt') if p.suffix=='.xz' else p.open()).read().split('### ')[1:]
 print('START',p.name,len(corpus),flush=True)
 counts=dict(programs=0,with_trace=0,no_trace=0,compiler_accepted=0,traces=0,events=0,reached=0,steps=0)
 for i in range(0,len(corpus),batch):
  sub=corpus[i:i+batch]
  probe=root/'probe.txt'; dump=root/'probe.dump'
  probe.write_text(''.join('### '+s for s in sub))
  if dump.exists():dump.unlink()
  r=subprocess.run([str(bin),'dump'],cwd=root/'ku',env={**os.environ,'PROBE':str(probe),'DUMP':str(dump)},capture_output=True)
  if r.returncode or not dump.exists(): 
   print('DUMP_FAIL',r.returncode,r.stdout[-1000:],r.stderr[-1000:],flush=True);sys.exit(2)
  rows=dump.read_text().split('### ')[1:]
  if len(rows)!=len(sub):print('COUNT_MISMATCH',len(rows),len(sub),flush=True);sys.exit(2)
  for expected,row in zip(sub,rows):
   lines=row.splitlines()
   if lines[0]!=expected.splitlines()[0]:print('NAME_MISMATCH',flush=True);sys.exit(2)
   if lines[1]=='! CRASH': print('CRASH',lines[0],flush=True);sys.exit(2)
   counts['programs']+=1;counts['compiler_accepted']+=lines[1]=='='
   trace=[l for l in lines if l.startswith('DEAD_TRACE ')]
   fail=[l for l in lines if l.startswith('DEAD_BAD ')]
   if fail:
    (root/'first-failure.ku').write_text(expected.partition('\n')[2])
    (root/'first-failure.txt').write_text(f'corpus={p.name} index={i+sub.index(expected)}\n'+row)
    print('FAILED',p.name,lines[0],lines[1],*fail,sep='\n',flush=True);sys.exit(1)
   counts['with_trace']+=bool(trace);counts['no_trace']+=not trace
   for l in trace:
    _,_,_,n,nr,ns,nb=l.split()
    if int(nb): print('MISSING_FAILURE_RECORD',l,flush=True);sys.exit(2)
    counts['traces']+=1;counts['events']+=int(n);counts['reached']+=int(nr);counts['steps']+=int(ns)
  if i==0 or (i//batch)%10==0:print('progress',counts['programs'],json.dumps(counts),flush=True)
 print('DONE',p.name,json.dumps(counts),flush=True)
