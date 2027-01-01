#!/usr/bin/env bash
# Compare all three candidates together, using identical source dumps.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
W="$RUNNER_TEMP/combined"
mkdir -p "$W/results"
(cd "$ROOT"; echo '6bcd22c4eed7007bbec11004415f4342c12194740b6da23cd220fedd754c66a9  verify/lean/proof/Ku/Judge.lean' | sha256sum -c -)
(cd "$ROOT"; echo '9d38a8cb9eeb0b5591edc79593d31f826e6223eaa5d7096f52e0b9a88056b15f  verify/lean/proof/Ku/Mean.lean' | sha256sum -c -)
lean --version | grep '4.37.1'
rustc --version | grep '1.95.0'
for mode in old new; do
  D="$W/$mode"; mkdir -p "$D/out/Ku" "$D/nat"
  cp -r "$ROOT/verify/lean/proof/Ku" "$D/Ku"
  python3 "$ROOT/verify/found/combined-candidate-standalone.py" "$ROOT" "$D/MachineAudit.lean"
  if [[ "$mode" == new ]]; then
    patch "$D/Ku/Judge.lean" < "$ROOT/verify/found/holders-running-judge.patch"
  fi
  (cd "$D"; LEAN_PATH=out python3 "$ROOT/verify/found/holders-native-build.py") > "$W/results/build-$mode.log" 2>&1
done
K="$W/compiler"; mkdir -p "$K"
git -C "$ROOT" archive HEAD -- . ':(exclude)verify' ':(exclude).github' | tar xf - -C "$K"
(cd "$K"; sed '/^diff .*own_check/,$d' "$ROOT/verify/lean/dumper.patch" | patch -s -p1; cp "$ROOT/verify/lean/patterns/gen/dump.rs" tests/; cargo test --release --test dump --no-run)
P="$ROOT/verify"
if [[ "$1" == near || "$1" == wrap || "$1" == c1b ]]; then
  bash "$P/run/make2.sh"
  (cd "$ROOT"; sha256sum -c verify/found/dead-corpus-sha256.txt)
else
  (cd "$ROOT"; grep 'verify/run/' verify/found/dead-corpus-sha256.txt | sha256sum -c -)
fi
export COMBINED_ROOT="$W/results" COMBINED_OLD="$W/old/nat/MachineAudit" COMBINED_NEW="$W/new/nat/MachineAudit" NEW_DUMPER
NEW_DUMPER=$(find "$K/target/release/deps" -maxdepth 1 -type f -executable -name 'dump-*' | head -1)
export KU_DIR="$K" RUN_ID="$1" SEEDS=12
case "$1" in
  near) files=("$P/.work/two/c2_near.txt");;
  wrap) files=("$P/.work/two/c2_wrap.txt");;
  c1a) files=("$P/run/c1_tab.txt.xz" "$P/run/c1_ways.txt.xz" "$P/run/c1_fm.txt.xz" "$P/run/c1_g0.txt.xz" "$P/run/c1_g1.txt.xz" "$P/run/c1_g2.txt.xz" "$P/run/c1_g3.txt.xz");;
  c1b) files=("$P/run/c1_new.txt.xz" "$P/run/c1_pp.txt.xz" "$P/run/c1_same.txt.xz" "$P/run/c1_two.txt.xz" "$P/.work/two/c2_unset.txt");;
  rest) files=("$P/found/added-corpus/rest.txt.xz");;
  added) files=("$P/found/added-corpus/"{arena,slice,shape,more,twin}.txt.xz);;
  regression) files=("$P/found/holders-running-examples.txt");;
  *) exit 2;;
esac
python3 "$P/found/combined-candidate-check.py" "${files[@]}" | tee "$W/results/$1.log"
