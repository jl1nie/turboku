# kills.sh OUT FILE...: see kills in the counting copy
O=$1; shift; cd ../cnt; B=$(ls -t target/release/build/ku/*/out/both-* | grep -v '\.d$' | head -1); PROBE="$*" $B kills --exact --nocapture 2>/dev/null | grep -a '^KILL\|^ALL' > $O
