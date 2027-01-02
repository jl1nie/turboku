#!/bin/bash
# build.sh [FILE..]: checks the files of the core in their order, or only these. LEAN is a folder with bin/lean of 4.37.1.
set -e
cd "$(dirname "$0")"; L=${LEAN:-$HOME/w/lean-4.37.1-small}; O=${OUT:-$HOME/w/core-out}; mkdir -p "$O/KuCore"
export LEAN_PATH=$L/lib/lean:$O
[ $# -gt 0 ] || set -- $(cat order.txt)
for f in "$@"; do "$L/bin/lean" -o "$O/KuCore/$f.olean" "KuCore/$f.lean" || { echo "FAILED $f"; exit 1; }; done
