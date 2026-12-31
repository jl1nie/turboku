cd ../reb; B=$(ls -t target/release/build/ku/*/out/both-* | grep -v '\.d$' | head -1); RUSTONLY=1 QUICK=1 PROBE=${1:-/tmp/ord.txt} $B --nocapture 2>/dev/null | grep -a '^###\|^  r'
