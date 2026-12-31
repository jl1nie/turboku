# builds once, then runs the bundles beside each other; T: how long each may take
cd $HOME/turboku; mkdir -p ../w/tt; cargo test --release --no-run 2>&1 | grep -E "^error" -A9 | head -40
for t in "$@"; do (s=$SECONDS; timeout ${T:-110} cargo test --release --test $t --no-fail-fast > ../w/tt/$t.log 2>&1; echo "$((SECONDS-s))s" >> ../w/tt/$t.log) & while [ $(jobs -r | wc -l) -ge 4 ]; do sleep 0.3; done; done; wait
for t in "$@"; do echo $t $(tail -1 ../w/tt/$t.log) $(grep -a "test result" ../w/tt/$t.log | cut -c1-60); done
