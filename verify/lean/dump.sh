# dump.sh FILE...: dumps of these files into /tmp/bt, 12 programs each, 4 files at a time
X=$(ls -t ../ku21d/target/release/build/ku/*/out/own_check-* | grep -v '\.d$' | head -1); export X
printf '%s\n' "$@" | xargs -P4 -I{} sh -c 'b=/tmp/bt/$(echo {} | md5sum | cut -c1-8); [ $b.ok -nt {} ] && exit; rm -f $b.*; (cd ../ku21d; PROBE={} DUMP=$b.dump $X dump >/dev/null 2>&1); python3 ../w/one/cut.py $b.dump; rm $b.dump; touch $b.ok'
