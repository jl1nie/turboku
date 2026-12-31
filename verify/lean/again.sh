# again.sh: builds the judge, then all the examples, the two tables and the big programs; only what is not as it should be
cd ~/w/lean; bash nat.sh > /tmp/nat.out 2>&1 || { grep -A6 error /tmp/nat.out; exit 1; }
cd ~/w/one; [ -f /tmp/waysp.txt ] || { python3 ways.py; python3 ways2.py; for w in ways ways2; do python3 conv.py /tmp/$w.txt /tmp/${w}p.txt; done; }
python3 conv.py verify/lean/machine-gaps.txt /tmp/mgap.txt
{ bash all.sh 2>/dev/null; bash jt.sh /tmp/waysp.txt /tmp/ways2p.txt /tmp/mgap.txt; } > /tmp/again.out; grep '!!' /tmp/again.out | cut -c1-250; grep '^[0-9]' /tmp/again.out | awk -F'|' '{split($1,a," ");t[$2"|"$3"|"$4]+=a[1]}END{for(k in t)print t[k]" |"k}' | sort
bash all.sh big > /tmp/big.out; cut -d: -f2 /tmp/js.all | cut -c1-4 | sort | uniq -c
