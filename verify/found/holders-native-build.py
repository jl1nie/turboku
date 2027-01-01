from pathlib import Path
import re,subprocess,concurrent.futures
main=Path('MachineAudit.lean'); needed=[]; seen=set()
def rec(p):
    for m in re.findall(r'^import Ku\.([A-Za-z0-9_]+)',p.read_text(),re.M):
        if m not in seen:
            seen.add(m); q=Path('Ku')/(m+'.lean'); rec(q); needed.append(q)
rec(main)
for p in needed+[main]:
    cmd=['lean','-c',f'nat/{p.stem}.c']
    if p!=main: cmd+=['-o',f'out/Ku/{p.stem}.olean']
    subprocess.run(cmd+[str(p)],check=True)
    print('Lean OK',p,flush=True)
prefix=subprocess.check_output(['lean','--print-prefix'],text=True).strip()
def cc(p):
    subprocess.run(['cc','-O1','-w','-c','-I'+prefix+'/include','-o',str(p.with_suffix('.o')),str(p)],check=True);print('CC OK',p,flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:list(pool.map(cc,Path('nat').glob('*.c')))
subprocess.run(['cc','-o','nat/MachineAudit',*[str(p) for p in Path('nat').glob('*.o')],'-L'+prefix+'/lib/lean','-lleanshared','-Wl,-rpath,'+prefix+'/lib/lean'],check=True)
