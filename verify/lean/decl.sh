cd ~/w/lean; export LEAN_PATH=$PWD/lean-4.37.1-small/lib/lean:$PWD/out; rm -rf /tmp/pc; mkdir /tmp/pc
ls $1/*.dump | xargs -n 200 sh -c 'cat "$@" > /tmp/pc/$$.d' _
ls /tmp/pc/*.d | xargs -P3 -n1 sh -c 'lean-4.37.1-small/bin/lean --run Ku/DeclareRun.lean $1 > $1.out 2>&1' _
cat /tmp/pc/*.out > /tmp/decl.out; awk -F'\t' 'NF>2{k=substr($2,1,1) " " $3; sub(/same .*/,"same",k); n[k]++; e[k]=$1 " " $2} END{for(k in n) print n[k], k, "e.g.", e[k]}' /tmp/decl.out | sort -rn | cut -c1-330 | head -${N:-60}
