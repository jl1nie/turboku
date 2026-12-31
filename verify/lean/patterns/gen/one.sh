# one.sh KEY OUT: the programs of /tmp/more.txt with KEY in the name, through judge.py, and what came out
python3 - "$1" "$2" <<'E'
import sys
k,o=sys.argv[1:]; l=[x for x in open('/tmp/more.txt').read().split('### ')[1:] if k in x.split('\n')[0]]; open(f'/tmp/{o}.txt','w').write(''.join('### '+x for x in l)); print(o,len(l))
E
python3 ../w/one/judge.py /tmp/$2.txt; python3 - $2 <<'E'
import re,collections,sys
f=sys.argv[1]; L=[l.rstrip('\n').split('\t') for l in open(f'/tmp/{f}.txt.j')]; B=lambda r: bool(re.search(r'changed [1-9]|lost [1-9]|bad .*\] [1-9]',r[3]))
print(f,collections.Counter((r[2][:7],B(r)) for r in L))
print('no tree:',collections.Counter(re.sub(r'^! \d+: ',' ',r[1])[:110] for r in L if r[2]=='no tree').most_common(8))
print('refused but fine, 乙:',collections.Counter((re.sub(r"'\w+'\d* |#\d+",'',r[4])[:90]) for r in L if r[2]=='refused' and r[0][0]=='乙').most_common(8))
b=[r for r in L if r[2]=='taken' and B(r)]; print('LEAK',len(b)); c=collections.Counter()
for r in b:
    for w in re.findall(r'\S+=\S+',r[0]): c[w]+=1
print(c.most_common(40)); print('comp takes&bad',sum(r[1]=='=' and B(r) for r in L)); print('comp refuses, judge takes, fine',sum(r[1]!='=' and r[2]=='taken' for r in L))
E
