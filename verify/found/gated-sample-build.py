from pathlib import Path
import re, subprocess, sys
seen=set(); order=[]
def visit(p):
    if p in seen:return
    seen.add(p)
    for m in re.findall(r'^import Ku\.([A-Za-z0-9_]+)',p.read_text(),re.M):
        visit(Path('Ku')/(m+'.lean'))
    order.append(p)
visit(Path(sys.argv[1]))
for p in order:
    if p.parent.name!='Ku':continue
    o=Path('out/Ku')/(p.stem+'.olean')
    if o.exists() and o.stat().st_mtime>=p.stat().st_mtime:continue
    r=subprocess.run(['lean','-o',str(o),str(p)],capture_output=True,text=True)
    s=r.stdout+r.stderr
    if r.returncode or 'sorryAx' in s or "declaration uses 'sorry'" in s:
        print(p,s,flush=True);sys.exit(1)
    print('OK',p,flush=True)
