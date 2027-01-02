#!/bin/bash
# compare.sh [FILE..]: what the core and the Rust version say of the same programs (tests/core.rs): the examples of
# tests/rules, or files with programs behind lines `### name`. LEAN is a folder with bin/lean of 4.37.1.
set -e
cd "$(dirname "$0")"; export LEAN=${LEAN:-$HOME/w/lean-4.37.1-small} OUT=${OUT:-$PWD/out}
[ -f "$OUT/KuCore/Judge.olean" ] && [ -z "$(find KuCore/Lang.lean KuCore/Run.lean KuCore/Judge.lean -newer "$OUT/KuCore/Judge.olean")" ] || ./build.sh Lang Run Judge
[ $# = 0 ] || { KU_CASES=$(realpath "$@" | tr '\n' ' '); export KU_CASES; }
cd ../..; KU_WHY=1 KU_LEAN=$LEAN KU_CORE=$OUT cargo test --release --test core -- --nocapture
