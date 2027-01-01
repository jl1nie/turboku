#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
W="$RUNNER_TEMP/shape-scope-sample"
mkdir -p "$W"/{out/Ku,nat,results,compiler}
(cd "$ROOT"; echo '6bcd22c4eed7007bbec11004415f4342c12194740b6da23cd220fedd754c66a9  verify/lean/proof/Ku/Judge.lean' | sha256sum -c -
echo '9d38a8cb9eeb0b5591edc79593d31f826e6223eaa5d7096f52e0b9a88056b15f  verify/lean/proof/Ku/Mean.lean' | sha256sum -c -)
lean --version | grep '4.37.1'
rustc --version | grep '1.95.0'
cp -r "$ROOT/verify/lean/proof/Ku" "$W/"
python3 "$ROOT/verify/found/shape-scope-standalone.py" "$ROOT" "$W/MachineAudit.lean"
(cd "$W"; LEAN_PATH=out python3 "$ROOT/verify/found/holders-native-build.py") > "$W/results/build.log" 2>&1
K="$W/compiler"
git -C "$ROOT" archive HEAD -- . ':(exclude)verify' ':(exclude).github' | tar xf - -C "$K"
(cd "$K"; sed '/^diff .*own_check/,$d' "$ROOT/verify/lean/dumper.patch" | patch -s -p1; cp "$ROOT/verify/lean/patterns/gen/dump.rs" tests/; cargo test --release --test dump --no-run) > "$W/results/compiler.log" 2>&1
DUMPBIN=$(find "$K/target/release/deps" -maxdepth 1 -type f -executable -name 'dump-*' | head -1)
python3 - "$ROOT" "$W/results" <<'PY'
import hashlib,lzma,pathlib,random,json,sys
root,out=map(pathlib.Path,sys.argv[1:])
groups=[root/"verify/run"/(x+".txt.xz") for x in ["c1_tab","c1_ways","c1_fm","c1_new"]]
groups += [root/"verify/found/added-corpus"/(x+".txt.xz") for x in ["arena","twin","rest","slice"]]
sources=[];manifest=[]
for f in groups:
    xs=lzma.open(f,"rt").read().split("### ")[1:]
    ids=sorted(random.Random(20270102).sample(range(len(xs)),100))
    for i in ids:
        row=f"{f.stem.split('.')[0]} @{i} "+xs[i]
        sources.append("### "+row)
    manifest.append({"group":f.name,"indices":ids})
p=out/"sample.ku.txt";p.write_text("".join(sources))
(out/"manifest.json").write_text(json.dumps({"selection_seed":20270102,"programs":len(sources),"source_sha256":hashlib.sha256(p.read_bytes()).hexdigest(),"groups":manifest},indent=2))
PY
(cd "$K"; PROBE="$W/results/sample.ku.txt" DUMP="$W/results/sample.dump.txt" "$DUMPBIN" dump) > "$W/results/dump.log" 2>&1
"$W/nat/MachineAudit" "$W/results/sample.dump.txt" | tee "$W/results/shape-scope.log"
