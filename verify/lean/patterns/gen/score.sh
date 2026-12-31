# score.sh DIR: makes the data and says how good it is (score.py). CNT is the compiler with its judgments that can be put out (../mut.py), judge.py is optional.
G=$(cd $(dirname $0); pwd); W=$1; mkdir -p $W; cd $G
python3 more.py $W/more.txt; python3 try.py R 0 $W/ranges.txt | tail -1 | cut -c1-60; [ -s $W/triples.txt ] || python3 try.py 0,1,2,3,4,5,6,7,8,9,10,11 0 $W/triples.txt | cut -c1-60
python3 - $W/triples.txt $W/mixed.txt <<'P'
import sys,random
c=open(sys.argv[1]).read().split('### ')[1:]; random.Random(5).shuffle(c); open(sys.argv[2],'w').write(''.join('### '+x for x in c if '範囲の知識' not in x and '番号を変える' not in x))
P
python3 - $W/more.txt $W/few.txt <<'P'
import sys
c=open(sys.argv[1]).read().split('### ')[1:]; open(sys.argv[2],'w').write(''.join('### '+x for x in c if '範囲' in x.split('\n')[0])) # the few with two calls come first: the tries are counted
P
cd ${CNT:-../cnt}; B=$(ls -t target/release/build/ku/*/out/both-* | grep -v '\.d$' | head -1)
MAX=${MAX:-4} TRY=${TRY:-3000} PROBE="$W/few.txt $W/ranges.txt $W/more.txt $W/mixed.txt" $B kills --exact --nocapture 2>/dev/null | grep -a '^KILL\|^ALL' > $W/k.txt
python3 $G/score.py $W/k.txt -- $W/more.txt $W/ranges.txt $W/triples.txt | tee $W/score.txt
