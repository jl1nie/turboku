# many files, in pieces, 3 at a time; rules counted, one example each
cd ~/w/lean; export LEAN_PATH=$PWD/lean-4.37.1-small/lib/lean:$PWD/out; rm -rf /tmp/pc; mkdir /tmp/pc
ls $1/*.dump | xargs -n 400 sh -c 'cat "$@" > /tmp/pc/$$.d' _
ls /tmp/pc/*.d | xargs -P3 -n1 sh -c 'lean-4.37.1-small/bin/lean --run Ku/TypesRun.lean $1 > $1.out 2>&1' _
cat /tmp/pc/*.out > /tmp/ty.out; echo programs $(cut -f1 /tmp/ty.out | sort -u | wc -l) functions $(cat /tmp/pc/*.d | grep -c '^Y '); grep -v '	ok' /tmp/ty.out | awk -F'\t' 'NF>2{split($3,a,": "); k=substr($2,1,1) " " a[2]; n[k]++; e[k]=$1 " " a[1] " " a[3]} END{for(k in n) print n[k], k, "e.g.", e[k]}' | sort -rn | head -${N:-40}
