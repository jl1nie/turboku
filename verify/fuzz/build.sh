#!/bin/bash
# build.sh: makes what the fuzzing needs in verify/fuzz/.work: `judge` (the rules and the machine of verify/core, with Why.lean) and `ku`
# (the Rust compiler, rust/). Needs Lean 4.37.1, a C compiler and cargo. Only what has changed is made again.
set -e
cd "$(dirname "$0")"; W=$PWD/.work; C=$PWD/../core; mkdir -p "$W/nat/KuCore"
case "$(lean --version)" in *"version 4.37.1"*) ;; *) echo "this needs Lean 4.37.1"; exit 1;; esac
S=$(cat "$C"/KuCore/{Lang,Run,Judge,Read}.lean Why.lean Fuzz.lean build.sh | sha256sum)
if [ "$S" != "$(cat "$W/judge.sum" 2>/dev/null)" ]; then
  export LEAN_PATH=$W/nat
  cp "$C"/KuCore/{Lang,Run,Judge,Read}.lean "$W/nat/KuCore/"; cp Why.lean Fuzz.lean "$W/nat/"; cd "$W/nat"
  sed -i '/^open KuCore$/,$d' KuCore/Read.lean  # its own `main`
  for m in KuCore/Lang KuCore/Run KuCore/Judge KuCore/Read Why Fuzz; do lean -o $m.olean -c $m.c $m.lean; done
  P=$(lean --print-prefix); pids=""
  for f in KuCore/*.c Why.c Fuzz.c; do ${CC:-cc} -O2 -w -c -I"$P/include" -o "${f%.c}.o" "$f" & pids="$pids $!"; done
  for p in $pids; do wait $p; done
  ${CC:-cc} -o ../judge KuCore/*.o Why.o Fuzz.o -L"$P/lib/lean" -lleanshared -Wl,-rpath,"$P/lib/lean"
  cd ../..; echo "$S" > "$W/judge.sum"
fi
cargo build --release --quiet --manifest-path rust/Cargo.toml --target-dir "$W/rust"
