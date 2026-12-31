# try.py N WILD OUT: the triples N of axes.TRIPLE as plain programs, through the compiler and the machine
import sys,random,collections,re,subprocess,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import gen,axes
ranges=sys.argv[1]=='R'; which=[] if ranges else [int(x) for x in sys.argv[1].split(',')]; wild=float(sys.argv[2]); out=sys.argv[3]; r=random.Random(int(sys.argv[4]) if len(sys.argv)>4 else 1); C=collections.Counter(); S=[]
for k in which:
    a,b,c=axes.TRIPLE[k]
    for x in axes.AX[a]:
        for y in axes.AX[b]:
            for z in axes.AX[c]:
                p={a:x,b:y,c:z}
                if not axes.ok(p): continue
                why=None
                for _ in range(1 if not wild else 4):
                    q=gen.near(p,r,wild)
                    if not q: why='no point'; continue
                    try: S.append((q,gen.build(q,False),gen.build(q,True))); why=None; break
                    except gen.No as e: why=str(e)
                if why: C[why[:24]]+=1
                else: C['made']+=1
if ranges: # what is known of numbers has few axes: all of them, by chance
    for _ in range(9000):
        q={a:gen.DEF[a] for a in axes.AX}; q['見方']='範囲の知識'; q['中身']='配列'
        for a in('元','だれが','いつ','道の形','数','体','間の事'): q[a]=r.choice(list(axes.AX[a]) if a!='間の事' else ['番号を変える','番号を変える','数が減る','短いリストに替える','何もしない'])
        try: S.append((q,gen.build(q,False),gen.build(q,True))); C['made']+=1
        except gen.No as e: C[str(e)[:24]]+=1
print(C.most_common(30))
name=lambda q: ' '.join(k+'='+v for k,v in q.items() if v!=gen.DEF[k])
seen=set()
with open(out,'w') as f:
    for q,x,y in S:
        for s,t in(('甲',x),('乙',y)):
            if t in seen: continue
            seen.add(t); f.write(f'### {s} {name(q)}\n{t}')
