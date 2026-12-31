cd ~/w/lend; rm -f /tmp/many.out; mkdir -p new/kept
for s in $*; do CH=1 NF=1 J=0 bash at/two.sh $s 14000 > /tmp/m1; head -1 /tmp/m1 >> /tmp/many.out; python3 at/twoall.py >> /tmp/many.out; cp /tmp/twoall.pkl new/kept/$s.pkl; done; echo DONE >> /tmp/many.out
