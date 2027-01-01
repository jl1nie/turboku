import re,subprocess,sys,concurrent.futures
from pathlib import Path
main=Path(sys.argv[1]); needed=[]
def rec(p):
 for m in re.findall(r'^import Ku\.([A-Za-z0-9_]+)',p.read_text(),re.M):
  q=Path('Ku')/(m+'.lean')
  if q not in needed:rec(q);needed.append(q)
rec(main)
for p in needed:
 r=subprocess.run(['lean','-o','out/Ku/'+p.stem+'.olean','-c','nat/'+p.stem+'.c',str(p)],capture_output=True,text=True)
 if r.returncode:print(p,r.stdout,r.stderr,flush=True);sys.exit(1)
 print(p,'Lean ok',flush=True)
r=subprocess.run(['lean','-c','nat/'+main.stem+'.c',str(main)],capture_output=True,text=True);print(r.stdout,r.stderr,flush=True);assert r.returncode==0
prefix=subprocess.check_output(['lean','--print-prefix'],text=True).strip()
def cc(p):
 r=subprocess.run(['cc','-O1','-w','-c','-I'+prefix+'/include','-o',str(p.with_suffix('.o')),str(p)],capture_output=True,text=True);print(p,'cc',r.returncode,r.stderr[-1000:],flush=True);assert r.returncode==0
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:list(pool.map(cc,Path('nat').glob('*.c')))
subprocess.run(['cc','-o','nat/runner',*[str(p) for p in Path('nat').glob('*.o')],'-L'+prefix+'/lib/lean','-lleanshared','-Wl,-rpath,'+prefix+'/lib/lean'],check=True)
