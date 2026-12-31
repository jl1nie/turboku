# jsum.py FILE.j [N]: compiler, judge of Lean, machine: where they do not agree
import re,sys,collections
B=re.compile(r"used later|is gone where|given away|gives back|cannot put a view|would keep a view|nobody said that|taken out|no value yet|would lead|cannot be moved|later, which may|looks at that and is used|used by what is lent|may lead where|changes '|which may not|is gone after")
C=collections.Counter(); ex=collections.defaultdict(list); N=int((sys.argv[2:]+['3'])[0])
for l in open(sys.argv[1]):
    n,s,j,m,w=(l.rstrip('\n').split('\t')+['']*5)[:5]
    ku='通す' if s=='=' else '断る' if B.search(s) else '型で断る'
    ju={'no tree':'木が無い','taken':'通す','refused':'断る'}.get(j,'読めない')
    ma='-' if 'bad' not in m else re.sub(r'.*bad \[(.*?)\].*',r'\1',m) if 'bad []' not in m else '替わる' if 'changed 0' not in m else '忘れる' if 'lost 0' not in m else '無事'
    k=(ku,ju,'壊れる' if ma not in('-','替わる','忘れる','無事') else ma); C[k]+=1; ex[k].append((n,s,w,ma))
for k,v in C.most_common():
    print(v,'コンパイラ',k[0],'判定',k[1],'機械',k[2])
    if k[0]!='型で断る' and (k[0]!=k[1] or k[1]=='通す' and k[2]!='無事'):
        G=collections.defaultdict(list)
        for e in ex[k]: G[re.sub(r"'[^']*'\d*|\d+",'_',(e[1] if k[0]=='断る' else '')+' // '+e[2].split(' ; ')[0]+(' // '+e[3] if k[2]=='壊れる' else ''))].append(e)
        for g,x in sorted(G.items(),key=lambda x:-len(x[1]))[:N]: print('   ',len(x),g[:200],'\n        ',min((q[0] for q in x),key=len)[:120])
