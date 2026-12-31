# cnt.py FILE.j...: the count. What the judge takes: memory breaks (bad, lost), only the value changes, stops each time (never to its end), no tree; one name of each kind
import sys,re,collections
T=collections.Counter(); K=collections.defaultdict(list)
for f in sys.argv[1:]:
    for l in open(f):
        r=l.rstrip('\n').split('\t'); T['programs']+=1
        if len(r)<4 or r[2] not in('taken','refused'): T['no tree' if len(r)>2 and r[2]=='no tree' else 'not run']+=1; continue
        T[r[2]]+=1
        n=dict(re.findall(r'(ok|stop|changed|lost) (\d+)',r[3])); b=re.search(r'\] (\d+)',r[3]); bad=int(b[1]) if b else 0; g=lambda k:int(n.get(k,0))
        fam=re.sub(r'=.*','',r[0].split(' ')[1]) if ' ' in r[0] else r[0]; two=' '.join(w for w in r[0].split(' ')[1:4])
        if r[2]=='refused': T['refused, breaks']+=bad+g('lost')>0; T['refused, value']+=(bad+g('lost')==0 and g('changed')>0); continue
        if bad or g('lost'): T['LEAK']+=1; K['LEAK '+re.sub(r'\d+','',re.search(r'\[.*?\]',r[3])[0])+(' lost' if g('lost') else '')+(' compiler too' if r[1]=='=' else ' compiler refuses')].append(r[0])
        elif g('changed'): T['value only']+=1; K['value'+(' compiler too' if r[1]=='=' else ' compiler refuses')].append(r[0])
        elif g('ok')==0: T['never to its end']+=1; K['never ends'].append(r[0])
        else: T['fine']+=1
print(dict(T))
for k,v in K.items():
    if k!='never ends': print('=',len(v),k); [print('   ',x[:170]) for x in v[:12]]
    else: c=collections.Counter(re.sub(r'=.*','',x.split(' ')[1]) for x in v); print('=',len(v),k,c.most_common(8))
