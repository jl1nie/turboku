#!/usr/bin/env bash
# The judge as it is, and as it was when everything that was taken apart was given up: on every program of the corpora in which
# something is taken apart, and on those of apartfree.py. Told as notices: who changed from refused to taken, and whether memory breaks.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/../.." && pwd); W=$RUNNER_TEMP/apart-free; mkdir -p "$W/results" "$W/compiler"
K="$W/compiler"
git -C "$ROOT" archive HEAD -- . ':(exclude)verify' ':(exclude).github' | tar xf - -C "$K"
(cd "$K"; sed '/^diff .*own_check/,$d' "$ROOT/verify/lean/dumper.patch" | patch -s -p1; cp "$ROOT/verify/lean/patterns/gen/dump.rs" tests/; cargo test --release --test dump --no-run) > "$W/results/compiler.log" 2>&1 &
build() { # NAME MAIN: verify/run/judge with this main, in $W/NAME
  local d=$W/$1; mkdir -p "$d/out/Ku" "$d/nat"; cp -r "$ROOT/verify/run/judge" "$d/Ku"; case $1 in
    old) sed -i 's/if took || apart && owned then/if took || apart then/' "$d/Ku/Judge.lean"; grep -q 'if took || apart then' "$d/Ku/Judge.lean";;
    *) sed -i 's/if took || apart then/if took || apart \&\& owned then/' "$d/Ku/Judge.lean"; grep -q 'if took || apart && owned then' "$d/Ku/Judge.lean";;
  esac
  cp "$2" "$d/Main.lean"; cd "$d"
  order() { local m; for m in "$@"; do case " $done_ " in *" $m "*) ;; *) order $(sed -n 's/^import Ku\.//p' Ku/$m.lean); done_="$done_ $m"; echo "$m";; esac; done; }
  done_=""; order Load > order.txt
  for m in $(awk '!s[$0]++' order.txt); do LEAN_PATH=out lean -o out/Ku/$m.olean -c nat/$m.c Ku/$m.lean; done
  LEAN_PATH=out lean -c nat/Main.c Main.lean
  for f in nat/*.c; do leanc -O1 -w -c -o "${f%.c}.o" "$f" & done; wait
  leanc -o main nat/*.o
}
(build old "$ROOT/verify/run/judge/JudgeRun.lean") > "$W/results/old.log" 2>&1 & A=$!
(build new "$ROOT/verify/run/judge/JudgeRun.lean") > "$W/results/new.log" 2>&1 & B=$!
(build pick "$ROOT/verify/found/apart-free-scan.lean") > "$W/results/pick.log" 2>&1 & C=$!
wait $A || { tail -5 "$W/results/old.log"; exit 1; }; wait $B; wait $C; wait
cmp -s "$W/old/Ku/Judge.lean" "$W/new/Ku/Judge.lean" && { echo "::error::both judges are the same"; exit 1; }
DUMPBIN=$(find "$K/target/release/deps" -maxdepth 1 -type f -executable -name 'dump-*' | head -1)
python3 "$ROOT/verify/lean/patterns/gen/apartfree.py" "$W/apartfree.txt"
for f in "$ROOT"/verify/run/c1_*.txt.xz "$ROOT"/verify/found/added-corpus/*.txt.xz; do xzcat "$f" > "$W/$(basename "$f" .txt.xz).txt"; done
# A thousand programs at a time: a dump is read as a whole.
mkdir "$W/part"
for f in "$W"/*.txt; do awk -v p="$W/part/$(basename "$f" .txt)" '/^### / { if (n % 1000 == 0) { close(o); o = sprintf("%s@%03d.txt", p, n / 1000) } n++ } o { print > o }' "$f"; rm "$f"; done
ls "$W/part" | wc -l; free -g | sed -n 2p; df -h "$W" | tail -1
run() { # one corpus
  local n=$1; (cd "$K"; PROBE="$W/part/$n.txt" DUMP="$W/$n.dump" "$DUMPBIN" dump) > /dev/null 2>&1
  "$W/pick/main" "$W/$n.dump" "$W/$n.some" > "$W/results/$n.pick"; rm "$W/$n.dump"
  "$W/old/main" "$W/$n.some" 1 0 6 > "$W/results/$n.old" ; "$W/new/main" "$W/$n.some" 1 0 6 > "$W/results/$n.new"; rm "$W/$n.some"; }
export -f run; export W K DUMPBIN
(cd "$W/part"; ls *.txt | sed 's/.txt$//') | xargs -P 4 -I{} bash -c 'run {}'
python3 "$ROOT/verify/found/apart-free-tell.py" "$W/results"
