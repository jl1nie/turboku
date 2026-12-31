# fam.sh: the families and the ways through the judge and the machine
python3 - <<'P'
c=open('/tmp/more.txt').read().split('### ')[1:]; f=lambda x:x.split('\n')[0]
open('/tmp/fm.txt','w').write(''.join('### '+x for x in c if 'unsafeの関数' not in f(x)))
P
for f in ${FILES:-ways ways2 ways3 fm r1}; do python3 ../w/one/judge.py /tmp/$f.txt; cp /tmp/$f.txt.j /tmp/$f.${U:-0}.j; done
