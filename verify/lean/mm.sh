# mm.sh PROBE.txt [1|0]: each program on the machine with the events of Lean, beside what the 6809 said
cd ~/w/lean; export LEAN_PATH=$PWD/lean-4.37.1-small/lib/lean:$PWD/out
X=$(ls -t ../ku21d/target/release/build/ku/*/out/own_check-* | grep -v '\.d$' | head -1)
(cd ../ku21d; PROBE=$1 DUMP=/tmp/mm.dump $X dump >/dev/null 2>&1; TR=$PWD bash ~/w/new/run.sh $1 /tmp/mm.real)
lean-4.37.1-small/bin/lean --run Ku/MeanMachine.lean /tmp/mm.dump ${3:-12} 2500 ${2:-1} > /tmp/mm.out
paste <(cut -f1,3 /tmp/mm.out | cut -c1-110) <(grep '^  ' /tmp/mm.real | cut -f2- | cut -c1-90)
