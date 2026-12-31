# errs.py FILE: what is not a program at all, with the line
import sys,re,collections
P={}
for x in open(sys.argv[1]).read().split('### ')[1:]: n,t=x.split('\n',1); P[n]=t.split('\n')
C=collections.defaultdict(list)
B=re.compile(r"used later|nobody said that|would keep a view|is gone where|given away|gives back|cannot put a view|taken out|no value|only lent for reading|does not change|would lead|leads into|cannot be moved|may outlive|last longer|stays longer|cannot be kept|static|which is used|two marks|integers, not")
for l in open(sys.argv[1]+'.m'):
    n,s,m=l.rstrip('\n').split('\t')
    if s!='=' and not B.search(s): k=re.sub(r"\d+",'_',s[2:]); C[k].append((n,P[n][int(re.match(r'! (\d+)',s)[1])-1] if re.match(r'! \d+',s) else ''))
for k,v in sorted(C.items(),key=lambda x:-len(x[1]))[:int((sys.argv[2:]+['30'])[0])]: print(len(v),k[:150],'\n     ',v[0][0][:120],'\n     ',v[0][1][:160])
