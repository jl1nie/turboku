#!/usr/bin/env bash
# Isolated holders audit; no source modifications in the checked-out branch.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
W="$RUNNER_TEMP/holders"
mkdir -p "$W" "$W/results"
echo '6bcd22c4eed7007bbec11004415f4342c12194740b6da23cd220fedd754c66a9  verify/lean/proof/Ku/Judge.lean' | (cd "$ROOT" && sha256sum -c -)
lean --version | grep '4.37.1'
rustc --version | grep '1.95.0'
for mode in old new; do
  D="$W/$mode"; mkdir -p "$D/out/Ku" "$D/nat"
  cp -r "$ROOT/verify/lean/proof/Ku" "$D/Ku"
  cp "$ROOT/verify/found/past-machine-audit.lean" "$D/MachineAudit.lean"
  if [[ "$mode" == old ]]; then git -C "$ROOT" show f20c3a2:verify/lean/proof/Ku/Judge.lean > "$D/Ku/Judge.lean"; fi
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
export PAST_ROOT="$W/results" PAST_OLD="$W/old/nat/MachineAudit" PAST_NEW="$W/new/nat/MachineAudit" NEW_DUMPER
NEW_DUMPER=$(find "$K/target/release/deps" -maxdepth 1 -type f -executable -name 'dump-*' | head -1)
export KU_DIR="$K" RUN_ID="$1" START=0 SEEDS=12
S="$P/found/past-full-check.py"
case "$1" in
  near) files=("$P/.work/two/c2_near.txt");;
  wrap) files=("$P/.work/two/c2_wrap.txt");;
  c1a) files=("$P/run/c1_tab.txt.xz" "$P/run/c1_ways.txt.xz" "$P/run/c1_fm.txt.xz" "$P/run/c1_g0.txt.xz" "$P/run/c1_g1.txt.xz" "$P/run/c1_g2.txt.xz" "$P/run/c1_g3.txt.xz");;
  c1b) files=("$P/run/c1_new.txt.xz" "$P/run/c1_pp.txt.xz" "$P/run/c1_same.txt.xz" "$P/run/c1_two.txt.xz" "$P/.work/two/c2_unset.txt");;
  rest) files=("$P/found/added-corpus/rest.txt.xz");;
  added) files=("$P/found/added-corpus/"{arena,slice,shape,more,twin}.txt.xz);;
  *) exit 2;;
esac
set +e
python3 "$S" "${files[@]}" | tee "$W/results/$1.log"
rc=${PIPESTATUS[0]}
set -e
python3 "$P/found/holders-checkpoint.py" "$W/results" > "$W/results/checkpoint.json"
exit "$rc"
