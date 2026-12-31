# same.sh keep: remember what is said now of all programs; same.sh: compare with that (projects, examples, random ones, own cases)
cd $HOME/w; [ "$1" = keep ] || bash mk.sh new
(bash proj.sh new 2>/dev/null | grep -aP '\t(ok|no) ' > out/p.new) & (cd ex; timeout 280 ../cmp/t-new/release/verd-new n > new.out) & (cd rnd; timeout 280 ../cmp/t-new/release/verd-new . > ../rnd-new.out) & (cd ex2; timeout 280 ../cmp/t-new/release/verd-new n > new.out) & wait
for f in out/p.new ex/new.out rnd-new.out ex2/new.out; do if [ "$1" = keep ]; then cp $f $f.kept; else echo "$f: $(wc -l < $f) lines, $(diff $f.kept $f | grep -c '^>') differ"; diff $f.kept $f | grep '^[<>]' | cut -c1-200 | head -${N:-4}; fi; done
