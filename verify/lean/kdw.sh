# kdw.sh OUT: dumps of the ku compiler, the examples and tku, whole
cd ../ku21d; X=$(ls -t target/release/build/ku/*/out/own_check-* | grep -v '\.d$' | head -1); mkdir -p $1
KUWHOLE=1 KUDUMP=$1 DIRS="tku $(ls -d self/*/ examples/*/ | tr '\n' ' ')" KUS="$(ls examples/*.ku | tr '\n' ' ')" $X projects --nocapture
