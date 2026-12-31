# wsum.py FILE...: the tables of ways: for each thing done the ways on which the compiler takes what the machine breaks (漏れ), what the judge takes and the machine breaks (判定の漏れ), and what the judge alone refuses though nothing happens (断りすぎ)
import sys,collections
C={k:collections.defaultdict(set) for k in('漏れ','判定の漏れ','断りすぎ')}; why={}; none=0
for f in sys.argv[1:]:
    for l in open(f+'.j'):
        x=l.rstrip('\n').split('\t'); e,w,_=x[0].split('|')
        if x[2]=='no tree': none+=1; continue
        ok='changed 0 lost 0 bad [] 0' in x[3]
        if x[1]=='=' and not ok: C['漏れ'][e].add(w)
        if x[2]=='taken' and not ok: C['判定の漏れ'][e].add(w)
        if x[2]=='refused' and ok and x[1]=='=': C['断りすぎ'][e].add(w); why[e]=x[4][:150]
for k,v in C.items():
    print('##',k)
    for e,w in v.items(): print(' ',e,len(w),' '.join(sorted(w)),'|',why.get(e,'') if k=='断りすぎ' else '')
print('木が無い',none)
