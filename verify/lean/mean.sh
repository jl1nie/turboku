# mean.sh PROBE.txt…: events of Lean against those of the compiler
cd ~/w/lean; export LEAN_PATH=$PWD/lean-4.37.1-small/lib/lean:$PWD/out
X=$(ls -t ../ku21d/target/release/build/ku/*/out/own_check-* | grep -v '\.d$' | head -1); rm -f /tmp/mean.all
for f in "$@"; do (cd ../ku21d; PROBE=$f DUMP=/tmp/me.dump $X dump >/dev/null 2>&1); bin/mean /tmp/me.dump >> /tmp/mean.all; done
echo programs $(grep -c '	same' /tmp/mean.all) same functions $(grep '	same' /tmp/mean.all | awk '{s+=$NF}END{print s}') others $(grep '	' /tmp/mean.all | grep -vc '	same')
