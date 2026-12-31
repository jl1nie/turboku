# all.sh: all the example files (first), or the big programs (all.sh big)
D=verify/notes; C=verify/lean
if [ "$1" = big ]; then bash ~/w/one/js.sh /tmp/kd/x 1 ${2:-0} | head -14; grep -v R5 /tmp/js.all | head -60 | cut -c1-200; exit; fi
mkdir -p /tmp/ex; for f in judge-diff closure-mark; do python3 ~/w/one/conv.py $C/$f.txt /tmp/ex/$f.txt; done; cp /tmp/fb.txt /tmp/ex/found-all.txt; python3 ~/w/one/conv.py /tmp/st.txt /tmp/ex/st.txt; python3 ~/w/one/conv.py /tmp/cc.txt /tmp/ex/cc.txt; cp /tmp/farp.txt /tmp/rules.txt /tmp/gaps.txt /tmp/two.txt /tmp/ex/
bash ~/w/one/jt.sh $D/exits/*.txt $D/without/*.txt $D/order/*.txt /tmp/ex/*.txt
