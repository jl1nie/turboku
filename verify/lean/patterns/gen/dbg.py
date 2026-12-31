# dbg.py FILE NAME [SEED count]: the events of one program in the machine
import sys,subprocess
f,n=sys.argv[1:3]
for j in range(4):
    for x in open(f'{f}.dump{j}').read().split('### ')[1:]:
        if x.startswith(n+'\n'): open('/tmp/dbg.dump','w').write('### '+x)
r=subprocess.run(f'cd ../w/one; LEAN_PATH=out2 lean --run Ku/BaseRun.lean /tmp/dbg.dump {(sys.argv[3:]+["1"])[0]} 1500',shell=True,capture_output=True,text=True)
print('\n'.join((r.stderr+r.stdout).split('\n')[-int((sys.argv[4:]+["12"])[0]):]))
