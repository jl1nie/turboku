# library.py ROWS EFF LEAN: ROWS is what `library` in both.rs prints, EFF what LIBSHOW=1 prints; stops when Library.lean
# has not what the source has; prints the table of library-ja.md
import re,sys,collections
R=[l.rstrip('\n').split('|') for l in open(sys.argv[1])]; E=[l.rstrip('\n') for l in open(sys.argv[2])]; L=open(sys.argv[3]).read()
pr={m[1]:m for m in re.finditer(r'\{ name := "([^"]*)", sig := "([^"]*)"(.*?) \}',L)}
par=collections.defaultdict(lambda:collections.defaultdict(set)); glb={}; giv={}
for l in E:
    k,_,r=l.partition(' '); r=r.split('|')
    if k=='PAR': par[r[0]][r[1]].add(r[2])
    elif k=='GLB': glb[r[0]]=r[1:]
    elif k=='GIV': giv[r[0]]=r[1]
def leads(f,s=()):
    # where the result of f leads, but for what it got
    out=set()
    for x in re.findall(r'"([^"]*)"',giv.get(f,'')):
        if x.startswith('global '): out.add('グローバル '+x[7:])
        elif x.startswith('what '):
            g=x.split()[1]
            if g not in s: out|=leads(g,s+(f,)) or {g+' の結果'}
        elif x=='pointer': out.add('ポインタ')
    return out
bad=[]; seen=set(); out=[]; n=collections.Counter()
short=lambda s:s.replace('pub ','').replace('|','\\|')
for r in R:
    f=r[0].split()[1]; m=f.split('/')[-1][:-3]; name=('multicomp.' if 'multicomp' in f else '')+m+'.'+r[3]
    if r[2]=='fn':
        inside=r[5]!='0' or bool(r[4]) or r[7]=='true'; p=pr.get(name); sig=r[8]
        if inside and not p: bad.append('no promise for '+name)
        if p:
            seen.add(name)
            if p[2]!=sig: bad.append(f'{name} is {sig} now, not {p[2]}')
        q=par[m+'.'+r[3]] if 'multicomp' not in f else {}
        w=[a for a in q if 'w' in q[a]]; rd=[a for a in q if a not in w]
        if p:
            i=[int(x) for x in re.findall(r'writes := \[([\d, ]*)\]',p[3])[0].split(',')] if 'writes' in p[3] else []
            args=[a.split(':')[0].strip() for a in re.search(r'\((.*?)\)(?: ->|$)',sig)[1].split(', ')] if '()' not in sig else []
            hidden=[args[k] for k in i if args[k] not in w]
            rd=[a for a in rd if a not in hidden]
            w+=[a+'(コンパイラには見えない)' for a in hidden]
        g=glb.get(m+'.'+r[3],['','',''])if 'multicomp' not in f else ['','','']
        gw=sorted(set((g[0]+','+g[1]).split(','))-{''}); 
        own=re.findall(r'own := \[([^\]]*)\]',p[3]) if p else []
        ret=sig.split('->')[1].strip() if '->' in sig else ''
        view=any(x in ret for x in('[]','&'))
        by=['引数'] if re.search(r'\[\]|&',sig.split('->')[0]) else []
        src='' if not view else 'fromは '+ret.split(' from ')[1] if ' from ' in ret else '、'.join(by+sorted(leads(m+'.'+r[3]))) or '固定の文字列'
        if 'out := .fresh' in (p[3] if p else ''): src='もらったメモリ'
        ends=[a for a in re.findall(r'(\w+): (?:File|Child|Mark|Kept)\b',sig.split('->')[0])]
        kind='約束' if p else 'モデルを通す'; n[('pub ' if r[1]=='pub' else '')+kind]+=1
        out.append((f,f"| `{r[3]}` | `{short(sig)}` | {', '.join(rd)} | {', '.join(w+gw+[x.replace(chr(34),'') +'(コンパイラには見えない)' for x in own])} | {', '.join(ends)} | {src} | {'`unsafe fn`' if r[4] else '中で使う' if inside else ''} | {kind} |"))
    elif r[2] in('struct','enum'): out.append((f,('T',f"| `{r[3]}` | `{short(r[-1])}` | | | | | {'持ち主あり' if r[4] else ''} | 型 |")))
for x in pr:
    if x not in seen: bad.append('nothing in the source for '+x)
if bad: sys.exit('\n'.join(bad))
last=None
for f,t in out:
    if f!=last: print(f'\n### `{f}`\n\n| 名前 | 形 | 読む | 書く | 終わらせる | 結果の参照の元 | `unsafe` | 扱い |\n|---|---|---|---|---|---|---|---|'); last=f
    print(t[1] if isinstance(t,tuple) else t)
print(dict(n),file=sys.stderr)
