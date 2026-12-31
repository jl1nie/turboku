# jd.sh VARIANT [atStore]: the judge on the 13 programs of a variant
K=$HOME/w/cmp/t-dump/release/ku; V=$1; D=/tmp/kd-$V; rm -rf $D; mkdir -p $D
for s in lex decl parse borrow lower opt gen gen2 link cache list pack ku; do (mkdir $D/$s; cd $HOME/w/yng/v/$V/self/$s && KUWHOLE=1 KUDUMP=$D/$s $K check >$D/$s.said 2>&1; cat $D/$s/*.dump > $D/$s.dump; rm -r $D/$s) & done; wait
cd $HOME/w/lean; export LEAN_PATH=$PWD/lean-4.37.1-small/lib/lean:$PWD/out
ls -S $D/*.dump | xargs -P4 -I{} sh -c 'timeout 250 lean-4.37.1-small/bin/lean --run Ku/JudgeRun.lean {} 1 '${2:-0}' > {}.out 2>&1 || echo TIME >> {}.out'
for s in $D/*.out; do n=$(basename $s .dump.out); grep '^    ' $s | sed "s/^ */$n: /"; grep -v '^    ' $s | grep -v taken | cut -c1-100 | sed "s/^/$n == /"; done
