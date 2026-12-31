# each.sh: for each function that gives a mark back: which globals are looked at behind it, and whether an older node may lead there
cd ~/w/lean
while read b f; do echo "$b $f"; done <<'L' | xargs -P4 -L1 sh -c 'bin/judge ${P:-/tmp/kd/x/19552-}$0.dump 1 u:$1 > /tmp/each_$0_$1 2>&1'
10 gen.best
10 gen.only_x
10 gen.turns
10 main
14 syms.names
15 again
15 bounds.look
15 bounds.loop_
15 bounds.stmt
15 bounds.visit
15 record
15 check.function
15 check.turns
15 check.arms
15 check.maybe
15 string
16 main
16 write
17 code.names
18 stmt.cases
6 walk.rest
8 heads.types_of
8 value.elements
9 main
L
for f in /tmp/each_*; do n=${f#/tmp/each_}; b=${n%%_*}; echo "$b ${n#*_}: $(grep R5 $f | grep "global '" | sed "s/.*global '[^']*'\([0-9]*\).*/\1/" | sort -n | uniq | while read k; do grep '^G ' ${P:-/tmp/kd/x/19552-}$b.dump | sed -n "${k}p" | cut -d' ' -f2; done | tr '\n' ' ') $(grep -q 'older node' $f && echo '[older node]') $(grep R5 $f | grep -v "global '\|older node" | sed 's/ #.*//;s/^ *//' | sort -u | cut -c1-110 | tr '\n' ';')"; done | sort -n
