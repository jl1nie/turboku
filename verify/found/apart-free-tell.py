# apart-free-tell.py DIR: the two judges beside each other, NAME.old and NAME.new of each corpus
import sys,re,glob,os,collections
D=sys.argv[1]; T=collections.Counter(); bad=[]; took=[]; per={}
def rows(f):
    o=[]
    for l in open(f):
        if '\t' in l and not l.startswith('    '): r=l.rstrip('\n').split('\t'); o.append((r[0],r[1],r[2],r[4] if len(r)>4 else ''))
    return o
def breaks(m): b=re.search(r'\] (\d+)',m); l=re.search(r'lost (\d+)',m); return bool(b and int(b[1])) or bool(l and int(l[1]))
for f in sorted(glob.glob(D+'/*.old')):
    n=os.path.basename(f)[:-4]; q=n.split('@')[0]; a,b=rows(f),rows(D+'/'+n+'.new'); assert [x[0] for x in a]==[x[0] for x in b],n
    c=collections.Counter()
    for x,y in zip(a,b):
        c['machine other']+=x[3]!=y[3]  # what is cleaned up where a variable ends is told by the judge
        c[f'{x[2]} > {y[2]}']+=1
        if y[2]=='taken' and breaks(y[3]): bad.append((n,)+y+(x[2],))
        if x[2]!='taken' and y[2]=='taken': took.append((n,)+y); c['now taken, compiler '+('too' if y[1]=='=' else 'refuses')]+=1; c['now taken, a value changes']+=bool(re.search(r'changed [1-9]',y[3])); c['now taken, comes to its end']+=bool(re.search(r'ok [1-9]',y[3]))
    k=[int(x) for x in re.findall(r'\d+',open(D+'/'+n+'.pick').read())]; assert k[1]==len(a),n
    c['programs']=k[0]; c['with something taken apart']=k[1]
    T.update(c); per.setdefault(q,collections.Counter()).update(c)
say=lambda s: print('::notice title=apart free::'+s.replace('%','%25').replace('\n','%0A'))
say('ALL '+', '.join(f'{k} {v}' for k,v in sorted(T.items()))+f'\ntaken and breaks: {len(bad)}, of these refused before: {sum(b[-1]!="taken" for b in bad)}\n'+'\n'.join(f'{q}: '+', '.join(f'{k} {v}' for k,v in sorted(c.items())) for q,c in per.items()))
if bad: say('BREAKS\n'+'\n'.join(' | '.join(map(str,b)) for b in bad[:60]))
k=collections.Counter((t[0].split('@')[0],' | '.join(t[1].split(' | ')[:1]) if t[0].startswith('apartfree') else '') for t in took)
say('NOW TAKEN\n'+'\n'.join(f'{v} {a} {b}' for (a,b),v in k.most_common(40)))
