# run.sh TARGET FILES: 2757de0 and v0.2.0
T=$1; shift; for f in "$@"; do for w in reb v020; do B=../reb/target/release/ku; [ $w = v020 ] && B=../w/v020/target/release/ku; s=$f
 [ $w = reb ] && { sed 's/= arena.new(/= unsafe { arena.new(/;s/\(arena.new(&mut room)\)/\1 }/;s/ new tree$/ new unsafe tree/' $f > /tmp/kk_$$.ku; s=/tmp/kk_$$.ku; }
 echo "$(basename $f .ku) $w: $(timeout 60 $B run --target $T --max 400000000 $s 2>&1 | head -c 300 | tr '\n' '|')"; done; done
