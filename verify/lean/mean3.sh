# mean3.sh PROBE.txt…: mean.sh, 3 files at a time
cd ~/w/lean; export LEAN_PATH=$PWD/lean-4.37.1-small/lib/lean:$PWD/out
export X=$(ls -t ../ku21d/target/release/build/ku/*/out/own_check-* | grep -v '\.d$' | head -1); rm -rf /tmp/m3; mkdir /tmp/m3
printf '%s\n' "$@" | xargs -P3 -I{} sh -c 'b=/tmp/m3/$(basename {}).$$; (cd ../ku21d; PROBE={} DUMP=$b.dump $X dump >/dev/null 2>&1); bin/mean $b.dump > $b.out 2>&1'
cat /tmp/m3/*.out > /tmp/mean.all
echo programs $(grep -c '	same' /tmp/mean.all) same functions $(grep '	same' /tmp/mean.all | awk '{s+=$NF}END{print s}') others $(grep '	' /tmp/mean.all | grep -v 'no events' | grep -vc '	same')
