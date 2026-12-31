#!/bin/bash
# make2.sh: the programs of the second count, in verify/.work/two
R=$(cd "$(dirname "$0")" && pwd); V=$(dirname "$R"); G=$V/lean/patterns/gen; T=$V/.work/two; mkdir -p "$T"; cd "$T"
for f in fm two new same ways; do xz -dkc "$R/c1_$f.txt.xz" > c1_$f.txt; done
python3 "$G/more.py" more.txt
python3 - <<'P'
l=[x for x in open('more.txt').read().split('### ')[1:] if '値の無い要素' in x.split('\n')[0]]; open('c2_unset.txt','w').write(''.join('### '+x for x in l)); print('c2_unset',len(l))
P
python3 "$G/wrap.py" 1 c2_wrap.txt c1_fm.txt c1_two.txt c1_new.txt c1_same.txt c1_ways.txt
python3 "$G/try.py" 0,1,2,3,4,5,6,7,8,9,10,11 0.3 c2_near.txt 7 > try.out; grep -c '^###' c2_near.txt
rm -f c1_*.txt more.txt
