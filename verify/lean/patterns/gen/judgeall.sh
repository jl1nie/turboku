# judgeall.sh FILE: judge.py in parts of 2,500 programs; FILE.j
f=$1; rm -f $f.p* $f.jdone; python3 -c "
c=open('$f').read().split('### ')[1:]
for i in range(0,len(c),2500): open('$f.p%02d'%(i//2500),'w').write(''.join('### '+x for x in c[i:i+2500]))"
for p in $f.p??; do python3 ../w/one/judge.py $p; rm -f $p.dump*; done; cat $f.p??.j > $f.j; rm -f $f.p*; echo done > $f.jdone
