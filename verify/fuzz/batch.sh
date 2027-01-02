#!/bin/bash
# batch.sh OUT D N SEED [PARTS]: N examples by lot, in PARTS parts side by side, compared; the sum on the screen, parts in .work/OUT.*
cd "$(dirname "$0")"; O=.work/$1; K=${5:-4}; mkdir -p "$(dirname "$O")"; ns=""
for i in $(seq $K); do python3 gen.py $O.$i lot $2 $(($3 / K)) $4$i 2>&1 | grep -v '^[0-9]* examples' | tail -3 & ns="$ns $O.$i"; done; wait
python3 compare.py $ns > $O.sum 2>$O.err; tail -3 $O.err; python3 sum.py $ns
