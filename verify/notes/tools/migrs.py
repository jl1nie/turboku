#!/usr/bin/env python3
# rewrites the programs in tests/rules/*.txt and in the string literals of tests/**/*.rs (from git's 2b3b0b7), with what w/migt holds
import glob,re,difflib,subprocess,sys,os,collections
os.chdir('$HOME/turboku')
P=[]
for f in glob.glob('$HOME/w/migt/*/*'):
    if os.path.isdir(f): continue
    o,n,h=open(f,errors='surrogateescape').read().split('\0',2)
    P.append((o,n,h))
best={}
for o,n,h in P:
    if o not in best or len(n)>len(best[o]): best[o]=n
P=list(best.items())
ops={}
def codes(o,n):
    A,B=o.splitlines(True),n.splitlines(True); r=[]
    pa=[0]; pb=[0]
    for x in A: pa.append(pa[-1]+len(x))
    for x in B: pb.append(pb[-1]+len(x))
    for t,a,b,c,d in difflib.SequenceMatcher(None,A,B,autojunk=False).get_opcodes():
        if t=='equal': r.append((t,pa[a],pa[b],pb[c],pb[d])); continue
        for t2,a2,b2,c2,d2 in difflib.SequenceMatcher(None,o[pa[a]:pa[b]],n[pb[c]:pb[d]],autojunk=False).get_opcodes():
            r.append((t2,pa[a]+a2,pa[a]+b2,pb[c]+c2,pb[c]+d2))
    return r
def mapped(k,i,j):
    o,n=P[k]
    if k not in ops: ops[k]=codes(o,n)
    r=[]
    for t,a,b,c,d in ops[k]:
        if t=='equal':
            x,y=max(a,i),min(b,j)
            if x<y: r.append(n[c+x-a:c+y-a])
        else:
            if a==b:
                if i<=a<=j: r.append(n[c:d])
            elif i<=a and b<=j: r.append(n[c:d])
            elif a<j and b>i: return None
    return ''.join(r)
def old(f): return subprocess.run(['git','show','2b3b0b7:'+f],capture_output=True).stdout.decode(errors='surrogateescape')
stat=collections.Counter()
def new_of(L):
    c=collections.Counter()
    for k,(o,n) in enumerate(P):
        i=o.find(L)
        if i>=0:
            m=mapped(k,i,i+len(L))
            if m is not None:
                bal=lambda t:t.count('{')-t.count('}')
                d=bal(m)-bal(L)
                if d>0: m+=' }'*d
                while d<0 and m.startswith(' }'): m=m[2:]; d+=1
                c[m]+=1
    if not c: return None
    if len(c)>1: stat['several']+=1
    return max(c,key=lambda x:(c[x],len(x)))
if sys.argv[1]=='rules':
    for f in subprocess.run('git ls-files tests/rules',shell=True,capture_output=True,text=True).stdout.split():
        s=old(f); t=s
        for o,n in sorted(P,key=lambda x:-len(x[0])):
            b=o.rstrip('\n')
            if len(b)>20 and b in t: t=t.replace(b,n.rstrip('\n')); stat['ex']+=1
        open(f,'w',errors='surrogateescape').write(t)
else:
    esc={'n':'\n','t':'\t','r':'\r','0':'\0','\\':'\\','"':'"',"'":"'"}
    for f in subprocess.run("git ls-files 'tests/*.rs' 'tests/common/*.rs'",shell=True,capture_output=True,text=True).stdout.split():
        s=old(f); out=[]; p=0
        for m in re.finditer(r'r(#+)"(.*?)"\1|r"([^"]*)"|"((?:[^"\\]|\\.)*)"|\'(?:[^\'\\]|\\.)\'|//[^\n]*',s,re.S):
            raw=m[2] if m[2] is not None else m[3]
            if raw is None:
                if m[4] is None: continue
                x=m[4]
                if '\\x' in x or '\\u' in x: continue
                x=re.sub(r'\\\n\s*','',x)
                L=re.sub(r'\\(.)',lambda q:esc.get(q[1],q[1]),x)
            else: L=raw
            if len(L)<8 or not re.search(r'[&*{(=]',L): continue
            n=new_of(L)
            if n is None: stat['none']+=1; continue
            if n==L: continue
            stat['new']+=1
            if raw is None and '\n' in m[4] and '\\n' not in m[4]: n='"'+n.replace('\\','\\\\').replace('"','\\"')+'"'
            elif raw is None: n='"'+n.replace('\\','\\\\').replace('"','\\"').replace('\n','\\n').replace('\t','\\t').replace('\r','\\r').replace('\0','\\0')+'"'
            else: n=m[0][:m[0].index('"')+1]+n+m[0][m[0].rindex('"'):]
            out.append(s[p:m.start()]+n); p=m.end()
        out.append(s[p:])
        open(f,'w',errors='surrogateescape').write(''.join(out))
print(dict(stat))
