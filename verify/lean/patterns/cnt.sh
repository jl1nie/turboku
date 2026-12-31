# cnt.sh OUT FILE...: which cases of trace.rs and lend.rs the programs in these files have; a counting copy of rebuild, only for that
O=$1; shift; B=$(ls -t ../cnt/target/release/build/ku/*/out/both-* | grep -v '\.d$' | head -1); cd ../cnt; rm -f /tmp/cnt.*
i=0; for f in "$@"; do RUSTONLY=1 QUICK=1 ONLYCHECK=1 PROBE=$f timeout 600 $B --nocapture 2>/tmp/cnt.$i.e >/tmp/cnt.$i.o; i=$((i+1)); done
cat /tmp/cnt.*.e | grep -a '^@@' | sed 's/^@@//' | python3 -c "
import sys,collections
c=collections.Counter()
# each file says 1,2,4..: the last one counts
last={}
for l in sys.stdin:
    n,k=l.rstrip().split(' ',1); c[k]+=(int(n)+1)//2
for k,n in sorted(c.items()): print(n,k)" > $O; wc -l $O; grep -ac '^###' /tmp/cnt.*.o | awk -F: '{s+=$2} END{print s, "programs"}'
