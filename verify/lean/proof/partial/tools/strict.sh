# strict.sh: the machine with arrays of their real length and an outside index counted as a break (pf4), on all examples
cd $HOME/w; D=/tmp/str; rm -rf $D; mkdir -p $D; : > /tmp/strict.out; ls /tmp/exn/* | xargs -n12 | while read l; do ./cmp/t-dmp/release/verd-dmp $l > $D/all
python3 - $D 100 <<'P'
import sys
D,n=sys.argv[1],int(sys.argv[2]); c=open(D+'/all',errors='replace').read().split('### ')[1:]
for k in range(0,len(c),n): open(f'{D}/p{k//n:05}','w').write(''.join('### '+x for x in c[k:k+n]))
P
rm $D/all; ls $D/p????? | xargs -P2 -I{} sh -c "timeout 900 $HOME/w/pf4/bin/judge {} 1 0 4 2>&1 | grep -a rounds > {}.o || echo TIME {} >> /tmp/strict.time"; cat $D/*.o >> /tmp/strict.out; rm $D/p*; done; echo done >> /tmp/strict.out
