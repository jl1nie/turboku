#!/bin/bash
# ty.sh PROBE.txt…: which rules of types say no, and to what
cd ~/w/lean; export LEAN_PATH=$PWD/lean-4.37.1-small/lib/lean:$PWD/out
X=$(ls -t ../ku21d/target/release/build/ku/*/out/own_check-* | grep -v '\.d$' | head -1)
for f in "$@"; do (cd ../ku21d; PROBE=$f DUMP=/tmp/ty.dump $X dump >/dev/null 2>&1); lean-4.37.1-small/bin/lean --run Ku/TypesRun.lean /tmp/ty.dump; done
