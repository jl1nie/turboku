# ju.sh PROBE.txt [mode] [atStore]: the judge on each program, beside what the 6809 said
cd ~/w/lean; export LEAN_PATH=$PWD/lean-4.37.1-small/lib/lean:$PWD/out
X=$(ls -t ../ku21d/target/release/build/ku/*/out/own_check-* | grep -v '\.d$' | head -1)
rm -f /tmp/ju.dump; (cd ../ku21d; PROBE=$1 DUMP=/tmp/ju.dump $X dump >/dev/null 2>&1)
bin/judge /tmp/ju.dump ${2:-1} ${3:-0} ${4:-12} $5 $6 $7 > /tmp/ju.out 2>&1
