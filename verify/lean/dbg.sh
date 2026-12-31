# dbg.sh FILE NAME : the events that the machine goes through in one program
cd ~/w/lean; export LEAN_PATH=$PWD/lean-4.37.1-small/lib/lean:$PWD/out
mkdir -p dbg/Ku out2/Ku; sed 's/    let some e := (pr.funs\[k\]?).bind (·.evs\[i\]?) | .bad .shape/    let some e := (pr.funs[k]?).bind (·.evs[i]?) | .bad .shape\n    dbgTrace s!"{k}:{i} {repr e.what |>.pretty 1000}" fun _ => do/' Ku/Base.lean > dbg/Ku/Base.lean
lean-4.37.1-small/bin/lean -o out2/Ku/Base.olean dbg/Ku/Base.lean 2>&1 | grep -A5 error
python3 - "$1" "$2" <<'P'
import sys
f,n=sys.argv[1:3]
for j in range(4):
    for x in open(f'/tmp/one_{f}.txt.dump{j}').read().split('### ')[1:]:
        if x.startswith(n+'\n'): open('/tmp/dbg.dump','w').write('### '+x)
P
LEAN_PATH=$PWD/lean-4.37.1-small/lib/lean:$PWD/out2 lean-4.37.1-small/bin/lean --run Ku/BaseRun.lean /tmp/dbg.dump ${3:-1} 2500 2>&1
