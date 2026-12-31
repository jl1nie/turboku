# dumps.sh DIR: the rules of types on the dumps in it
cd ~/w/lean; export LEAN_PATH=$PWD/lean-4.37.1-small/lib/lean:$PWD/out
cat $1/*.dump > /tmp/all.dump; lean-4.37.1-small/bin/lean --run Ku/TypesRun.lean /tmp/all.dump > /tmp/ty.out
echo programs $(cut -f1 /tmp/ty.out | sort -u | wc -l) functions $(grep -c '^Y ' /tmp/all.dump) no: ; grep -v '	ok' /tmp/ty.out | awk -F'\t' '{print substr($2,1,1) " " $3}' | sort | uniq -c | sort -rn | head -${N:-40}
