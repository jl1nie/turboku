#!/bin/bash
# setup.sh: builds what the exhaustive run needs, in verify/.work: the compiler with the exporter, and the judge with the machine.
# Needs: lean (4.37.1), cargo, a C compiler (cc), git, python3, patch, tar.
set -e
R=$(cd "$(dirname "$0")" && pwd); V=$(dirname "$R"); W=$V/.work; mkdir -p "$W/out/Ku" "$W/nat"
v=$(lean --version); case "$v" in *"version 4.37.1"*) ;; *) echo "this needs Lean 4.37.1, not: $v"; exit 1;; esac
if [ ! -f "$W/ku/ready" ]; then
  rm -rf "$W/ku"; mkdir "$W/ku"; git -C "$V/.." archive HEAD -- . ':(exclude)verify' | tar x -C "$W/ku"
  (cd "$W/ku" && sed '/^diff .*own_check/,$d' "$V/lean/dumper.patch" | patch -s -p1 && cp "$V/lean/patterns/gen/dump.rs" "$R/emu.rs" tests/ && cargo test --release --test dump --test emu --no-run && touch ready)
fi
cd "$W"; rm -rf Ku; cp -r "$R/judge" Ku
order() { local m; for m in "$@"; do case " $done_ " in *" $m "*) ;; *) order $(sed -n 's/^import Ku\.//p' Ku/$m.lean); done_="$done_ $m"; echo $m;; esac; done; }
done_=""; order JudgeRun > order.txt
for m in $(awk '!s[$0]++' order.txt); do LEAN_PATH=out lean -o out/Ku/$m.olean -c nat/$m.c Ku/$m.lean; done
P=$(lean --print-prefix); C=${CC:-cc}; pids=""
for f in nat/*.c; do $C -O1 -w -c -I"$P/include" -o "${f%.c}.o" "$f" & pids="$pids $!"; done; for p in $pids; do wait $p; done
$C -o nat/judge nat/*.o -L"$P/lib/lean" -lleanshared -Wl,-rpath,"$P/lib/lean"
echo "ready: $W/nat/judge"
