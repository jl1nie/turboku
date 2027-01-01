#!/usr/bin/env bash
# The scope of the first whole proof, and accepts beside solve, on the programs of realprograms.py.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/../.." && pwd); W=$RUNNER_TEMP/first-real; mkdir -p "$W/results" "$W/ku"
git -C "$ROOT" archive HEAD -- . ':(exclude)verify' ':(exclude).github' | tar xf - -C "$W/ku"
(cd "$W/ku"; sed '/^diff .*own_check/,$d' "$ROOT/verify/lean/dumper.patch" | patch -s -p1; cp "$ROOT/verify/lean/patterns/gen/dump.rs" tests/; cargo test --release --test dump --no-run) > "$W/results/compiler.log" 2>&1 & A=$!
scan() { mkdir -p "$W/$1"/{out/Ku,nat}; cp -r "$ROOT/verify/lean/proof/Ku" "$W/$1/"; cp "$ROOT/verify/found/$1-scan.lean" "$W/$1/MachineAudit.lean"; cd "$W/$1"; LEAN_PATH=out python3 "$ROOT/verify/found/holders-native-build.py"; }
scan first-scope > "$W/results/scope-build.log" 2>&1 & B=$!
scan first-accept > "$W/results/accept-build.log" 2>&1 & C=$!
scan first-fit > "$W/results/fit-build.log" 2>&1 & D=$!
wait $A || { tail -20 "$W/results/compiler.log"; exit 1; }; wait $B || { tail -20 "$W/results/scope-build.log"; exit 1; }; wait $C || { tail -20 "$W/results/accept-build.log"; exit 1; }; wait $D || { tail -20 "$W/results/fit-build.log"; exit 1; }
python3 "$ROOT/verify/lean/patterns/gen/realprograms.py" "$ROOT" "$W/real.txt"
(cd "$W/ku"; PROBE="$W/real.txt" DUMP="$W/real.dump" "$(find target/release/deps -maxdepth 1 -type f -executable -name 'dump-*' | head -1)" dump) > /dev/null 2>&1
tell() { python3 - "$1" "$2" <<'P'
import sys; print('::notice title=real '+sys.argv[1]+'::'+open(sys.argv[2]).read()[:60000].replace('%','%25').replace('\n','%0A'))
P
}
for s in first-scope first-fit first-accept; do "$W/$s/nat/MachineAudit" "$W/real.dump" > "$W/results/$s.txt"; tell $s "$W/results/$s.txt"; done
