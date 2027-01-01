from pathlib import Path
import subprocess,re,sys
p=Path('Ku');order=[];visited=set()
def visit(f):
    if f in visited:return
    visited.add(f)
    for m in re.findall(r'^import Ku\.([A-Za-z0-9_]+)',f.read_text(),re.M):visit(p/(m+'.lean'))
    order.append(f)
for f in sorted(p.glob('*.lean')):visit(f)
for i,f in enumerate(order,1):
    r=subprocess.run(['lean','-o',f'out/Ku/{f.stem}.olean',str(f)],text=True,capture_output=True)
    s=r.stdout+r.stderr;Path(f'log/{f.stem}.log').write_text(s)
    if r.returncode or 'sorryAx' in s or "declaration uses 'sorry'" in s:print('FAIL',i,f,s[-4000:],flush=True);sys.exit(1)
    print('OK',i,f.name,flush=True)
print('DONE',len(order),flush=True)
