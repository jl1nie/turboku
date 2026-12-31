# more.py: the points of four and more axes at once that a judgment of the compiler hangs on, and that pairs and triples miss.
# Each family is a small full product; the names say the axes. python3 more.py OUT [the core as well, by gen.py]
import sys,random,itertools
sys.path.insert(0,__file__.rsplit('/',1)[0]); import gen
H='''let z2: [2]u8 = [7, 7]
let z1: [2]u8 = [1, 2]
struct S { s: []u8, n: u8 }
enum E { N(u16), P([]u8) }
enum Q { A([2]u8), B(u16) }
own struct O { n: u8 } drop fo
fn fo(o: O) { let O(n) = o
 print("o{n} ") }
own struct W { v: []mut u8 } drop fw
fn fw(o: W) { let W(v) = o
 v[0] = 9 }
fn see(s: []u8) { print("{s[0]} ") }
fn run(f: &fn()) { f() }
'''
# type: how it is made, what replaces it, a change of a part, a look, a name inside (pattern, name's look, name's write)
T={'[2]u8':('z2','z1','{x}[0] = 9','see({x}[..])',None),
 'S':('S("ab", 1)','S("cd", 2)','{x}.n = 9','see({x}.s)',None),
 'E':('P("ab")','N(4096)',None,None,('P(ref{m} w)','see(w.*)','w.* = "cd"')),
 'Q':('A(z2)','B(9)',None,None,('A(ref{m} w)','see(w[..])','w[0] = 5')),
 'Option<[2]u8>':('Some(z2)','None',None,None,('Some(ref{m} w)','see(w[..])','w[0] = 5'))}
# place: how it is declared (locals), its name
P={'変数':('var x: {t} = {v}','x'),'欄':('var h = F({v}, 1)','h.x'),'要素':('var h: [2]{t}\n h[0] = {v}\n h[1] = {v}','h[1]'),'グローバル':(None,'x')}
out=[]
def put(n,t,ok):
    if '\nuse arena\n' in t: t='use arena\n'+t.replace('\nuse arena\n','\n')
    out.append((('甲 ' if not ok else '乙 ')+n,t))
def place(p,t,v):
    d,n=P[p]; top=''
    if p=='グローバル': top=f'var x: {t}\n'; d='x = {v}'
    if p=='欄': top=f'struct F {{ x: {t}, k: u8 }}\n'
    return top,d.format(t=t,v=v),n
def main(l): return 'fn main() { '+'\n '.join(l)+' }'
def look(t,x): # a look at the whole
    if T[t][4]: return f'if let {T[t][4][0].format(m="")} = {x} {{ {T[t][4][1]} }}'
    return T[t][3].format(x=x)
def write(t,x): return f'{x} = {T[t][1]}'
# 1. the changing and the use are in one closure (道の形=クロージャの本体)
for t,p,how in itertools.product(T,P,['じか','貸した物を通して','クロージャのクロージャ']):
    top,d,x=place(p,t,T[t][0]); pat=T[t][4]
    ch=write(t,x)
    for mut in('',' mut'):
        if pat: o=f'if let {pat[0].format(m=mut)} = {x} {{'; use=pat[2] if mut else pat[1]; e=' }'
        else:
            o=f'let w = &{mut.strip()+" " if mut else ""}{x}'; use=(T[t][2].format(x='w') if mut else T[t][3].format(x='w')); e=''
        for ok in(0,1):
            a,b=(ch,use) if not ok else (use,ch)
            f=H+top+f'fn wi(p: &mut {t}, f: &fn(&mut {t})) {{ f(p) }}\n'
            if how=='じか': m=f'run(|| {{ {a}\n  {b} }})'
            elif how=='クロージャのクロージャ': m=f'run(|| {{ run(|| {{ {a}\n  {b} }}) }})'
            else: m=f'wi(&mut {x}, |e| {{ {a.replace(x+" = ","e.* = ") if not ok else a}\n  {b.replace(x+" = ","e.* = ") if ok else b} }})'
            put(f'道の形=クロージャの本体 元={p} 中身={t} 見方={"ref" if pat else "&"}{mut} だれが={how}',f+main([d,o,m+e]),ok)
# 2. a function gives a way to a global: by it twice, by it and by the name, in one call and in two sentences
for t,(a,b),one in itertools.product(['[2]u8','S','E','Q'],[('gm()','gm()'),('gm()','&x'),('&mut x','gr()'),('gm()','gr()'),('&mut x','gm()')],(1,0)):
    pat=T[t][4]
    w=(lambda q:T[t][2].format(x=q)) if not pat else (lambda q:f'{q}.* = {T[t][1]}')
    l=(lambda q:T[t][3].format(x=q)) if not pat else (lambda q:f'if let {pat[0].format(m="")} = {q}.* {{ {pat[1]} }}')
    f=H+f'var x: {t}\nfn gm() -> &mut {t} {{ return &mut x }}\nfn gr() -> &{t} {{ return &x }}\nfn f2(a: &mut {t}, b: &{t}) {{ {w("a")}\n {l("b")} }}\nfn f1(a: &mut {t}) {{ {w("a")} }}\n'
    n=f'元=関数がくれる参照 重なり={a}と{b} 中身={t} いつ={"後ろの引数" if one else "次の文"}'
    if one: put(n,f+main([f'x = {T[t][0]}',f'f2({a}, {b})']),0); put(n,f+main([f'x = {T[t][0]}',f'f1({a})',f'let b = {b}',l('b')]),1)
    else:
        put(n,f+main([f'x = {T[t][0]}',f'let b = {b}',f'let a = {a}',w('a'),l('b')]),0)
        put(n+' 逆',f+main([f'x = {T[t][0]}',f'let a = {a}',f'let b = {b}',w('a'),l('b')]),0)
        put(n,f+main([f'x = {T[t][0]}',f'let b = {b}',l('b'),f'let a = {a}',w('a')]),1)
# 3. held to be changed, and a function looks (who x how it looks)
for t,p,who in itertools.product(['[2]u8','S','E','Q'],['&mut','&mut 引数'],['直','先の関数','表','クロージャ','片付け']):
    pat=T[t][4]; lk=look(t,'x')
    w=T[t][2].format(x='w') if not pat else f'w.* = {T[t][1]}'
    f=H+f'var x: {t}\nfn m() {{ {lk} }}\nfn m2() {{ m() }}\nlet tab: [1]fn() = [m]\nown struct D {{ n: u8 }} drop dd\nfn dd(d: D) {{ let D(n) = d\n {lk} }}\nfn mm(w: &mut {t}, k: usize) {{ {w} }}\n'
    c={'直':'m()','先の関数':'m2()','表':'tab[0]()','クロージャ':'run(|| { m() })','片付け':'{ let d = D(1) }'}[who]
    n=f'元=グローバル 見方={p} 間の事=読む だれが={who} 中身={t}'
    if p=='&mut': put(n,f+main([f'x = {T[t][0]}','let w = &mut x',c,w]),0); put(n,f+main([f'x = {T[t][0]}','let w = &mut x',w,c]),1)
    elif who in('直','表'): 
        f=f.replace('fn m() {','fn m() -> usize {').replace(lk+' }\nfn m2',lk+'\n return 0 }\nfn m2').replace('[1]fn()','[1]fn() -> usize')
        put(n,f+main([f'x = {T[t][0]}',f'mm(&mut x, {c})']),0); put(n,f+main([f'x = {T[t][0]}',f'let k = {c}','mm(&mut x, k)']),1)
# 4. an owner that has a []mut inside: replaced, given, and at the end of a block, while what it leads to is looked at
for ev,by in itertools.product(['替える','渡す','ブロックが終わる','return'],['引く名前','元の名前','後で片付く持ち主']):
    pre=['var a = z2','var y = z2','var s: []u8 = "x"']
    f=H+'fn eat(o: W) { }\nown struct K { s: &W } drop fk\nfn fk(k: K) { let K(s) = k\n see(s.v) }\nown struct V { s: []u8 } drop fv\nfn fv(k: V) { let V(s) = k\n see(s) }\n'
    e={'替える':['p = W(&mut a)'],'渡す':['eat(p)'],'ブロックが終わる':[],'return':[]}[ev]
    n=f'元=持ち主の中の[]mut 間の事={ev} 見る物={by}'
    v={'引く名前':'s = p.v[..]','元の名前':'s = y[..]','後で片付く持ち主':'let k = V(p.v[..])'}[by]
    if ev in('替える','渡す'):
        if by=='後で片付く持ち主': put(n,f+main(pre+['var p = W(&mut y)',v]+e),0)
        else: put(n,f+main(pre+['var p = W(&mut y)',v]+e+['see(s)']),0); put(n,f+main(pre+['var p = W(&mut y)',v,'see(s)']+e),1)
    elif ev=='ブロックが終わる':
        if by=='後で片付く持ち主': put(n,f+main(pre+['var z = W(&mut a)','{ var k = V("x")','var p = W(&mut y)','k = V(p.v[..]) }']),0); put(n,f+main(pre+['var p = W(&mut y)','{ let k = V(p.v[..]) }']),1)
        else: put(n,f+main(pre+['{ var p = W(&mut y)',v+' }','see(s)']),0); put(n,f+main(pre+['{ var p = W(&mut y)',v,'see(s) }']),1)
    else:
        b={'引く名前':'return see2(s)','元の名前':'return see2(y[..])','後で片付く持ち主':'return 1'}[by]
        g=f+'fn see2(s: []u8) -> u8 { return s[0] }\nfn go() -> u8 { '+'\n '.join(pre+['var o = O(3)','var k = V("x")','var p = W(&mut y)',v.replace('let k','k'),b])+' }\n'
        put(n,g+main(['print("{go()}")']),0)
# two owners, the later one is cleaned up first
for how in('return','ブロック','ループの回'):
    f=H+'own struct R { v: &O } drop fr\nfn fr(p: R) { let R(v) = p\n print("r{v.n} ") }\n'
    b=['var z = O(1)','var p = R(&z)','var o = O(2)','p.v = &o']; c=['var z = O(1)','var o = O(2)','var p = R(&z)','p.v = &o']
    for ok,q in((0,b),(1,c)):
        s='\n '.join(q)
        t={'return':f+'fn go() -> u8 { '+s+'\n return 1 }\n'+main(['print("{go()}")']),'ブロック':f+main(['if true { '+s+' }','print("e")']),'ループの回':f+main(['for i in 0..2 { '+s+' }','print("e")'])}[how]
        put(f'元=持ち主 見る物=先に作った持ち主 間の事=片付く 道の形={how}',t,ok)
# 5. kept behind a reference to a reference (しまう所=参照の先の欄)
for t,st,nm in itertools.product(['&u8','[]u8','Option<&u8>'],['1段','2段','引数の先','チェーン','for','ref mut'],['欄','要素']):
    if nm=='要素' and t!='Option<&u8>': continue
    v={'&u8':'&{}','[]u8':'{}[..]','Option<&u8>':'Some(&{})'}[t]; ini={'&u8':'1','[]u8':'z2','Option<&u8>':'1'}[t]
    lk={'&u8':'print("{{{}.*}}")','[]u8':'see({})','Option<&u8>':'if let Some(q) = {} {{ print("{{q.*}}") }}'}[t]
    f=H+f'struct RR {{ r: {t}, k: u8 }}\n'
    if st=='引数の先': f+=f'fn se(w: &mut RR, v: {t}) {{ w.r = v }}\n' if nm=='欄' else f'fn se2(w: &mut {t}, v: {t}) {{ w.* = v }}\n'
    def body(ok,x0):
        yy=v.format('y'); d=f'var a = RR({v.format("y0")}, 1)' if nm=='欄' else f'var a: [2]{t}\n a[1] = {v.format("y0")}'
        pl='a.r' if nm=='欄' else 'a[1]'
        if nm=='欄':
            m={'1段':['let q = &mut a',f'q.r = {yy}'],'2段':['let q = &mut a','let w = &mut q.*',f'w.r = {yy}'],'引数の先':[f'se(&mut a, {yy})'],'チェーン':None,'for':None,'ref mut':None}[st]
        else:
            m={'1段':['let q = &mut a',f'q[1] = {yy}'],'2段':['let q = &mut a','let w = &mut q[1]',f'w.* = {yy}'],'引数の先':[f'se2(&mut a[1], {yy})'],'チェーン':[f'for q in (&mut a).filter(|x| true) {{ q.* = {yy} }}'],'for':[f'for q in &mut a {{ q.* = {yy} }}'],'ref mut':None}[st]
        if m is None: return None
        u=lk.format(pl)
        L=[f'var y0 = {ini}' if ini=='z2' else f'var y0: u8 = {ini}',d,'if true { '+(f'var y = {ini}' if ini=='z2' else 'var y: u8 = 2')]+m
        if ok: L+=[u+' }']
        else: L[-1]+=' }'; L+=[u]
        return main(L)
    for ok in(0,1):
        b=body(ok,0)
        if b: put(f'しまう所=参照の先の{nm} 段={st} 中身={t} 間の事=ブロックが終わる',f+b,ok)
# 6. what came out by a pattern, and the same is opened again to be changed; for that changes what a []mut leads to
for t,p,ev in itertools.product(['Q','Option<[2]u8>'],['変数','グローバル','欄'],['ref mutで開いて書く','match で開いて書く','丸ごと書く']):
    top,d,x=place(p,t,T[t][0]); pat=T[t][4]; q=pat[0].format(m=' mut')
    e={'ref mutで開いて書く':f'if let {q} = {x} {{ w[0] = 9 }}','match で開いて書く':f'match {x} {{ {q} => {{ w[0] = 9 }}\n _ => {{ }} }}','丸ごと書く':f'{x} = {T[t][1]}'}[ev]
    o=f'if let {pat[0].format(m="")} = {x} {{ r = w[..] }}'
    n=f'元={p} 中身={t} 見方=ref 出る道=外の変数 間の事={ev}'
    put(n,H+top+main([d,'var r: []u8 = "x"',o,e,'see(r)']),0); put(n,H+top+main([d,'var r: []u8 = "x"',o,'see(r)',e]),1)
for ty,sr,ch in itertools.product(['[]mut u8','&mut [2]u8','[2]u8'],['(&mut s)','(&mut s[..])'],['','.rev()','.filter(|q| true)','.enumerate()']):
    i={'[]mut u8':'var x = z2\n var s: []mut u8 = &mut x','&mut [2]u8':'var x = z2\n let s = &mut x','[2]u8':'var s = z2'}[ty]
    if ty=='&mut [2]u8': sr=sr.replace('&mut s)','&mut s.*)')
    lo=f'for {"(i, v)" if "enum" in ch else "v"} in {sr}{ch} {{ v.* = 9 }}'
    for lf,vw in(('s[..]','s'),('s[..1]','s 一部')):
        n=f'元={ty}の先 見方={vw} 間の事=回して書く 鎖={ch or "なし"} {sr}'
        put(n,H+main([i,f'let r = {lf}',lo,'see(r)']),0); put(n,H+main([i,f'let r = {lf}','see(r)',lo]),1)
# 7. given away in the expression that uses it
for a,b in itertools.product(['a.n','&a','see3(&a)'],['a','W2(a)','id(a)']):
    ty={'a.n':'u8','&a':'&O','see3(&a)':'u8'}[a]; tb={'a':'O','W2(a)':'W2','id(a)':'O'}[b]
    f=H+f'own struct W2 {{ o: O }} drop f2\nfn f2(w: W2) {{ let W2(o) = w }}\nfn id(o: O) -> O {{ return o }}\nfn see3(o: &O) -> u8 {{ return o.n }}\n'
    put(f'中身=持ち主 いつ=後ろの引数 間の事=渡す {b} 見方={a}',f+f'fn two(n: {ty}, o: {tb}) {{ print("two ") }}\n'+main(['let a = O(1)',f'two({a}, {b})','print("e")']),a!='&a')
    put(f'中身=持ち主 いつ=前の引数で渡す {b} 見方={a}',f+f'fn two(o: {tb}, n: {ty}) {{ print("two ") }}\n'+main(['let a = O(1)',f'two({b}, {a})','print("e")']),0)
# 8. two calls with different numbers (範囲)
for k,(g1,g2) in itertools.product(['[]u8','[4]u8'],[(1,200),(3,4),(0,3)]):
    for w in('at','twice','自分'):
        ar='a[..]' if k=='[]u8' else '&a'; ty=k if k=='[]u8' else '&[4]u8'
        f=H+f'let z4: [4]u8 = [1, 2, 3, 4]\nfn at(a: {ty}, i: u8) {{ print("{{a[i]}} ") }}\nfn tw(a: {ty}, i: u8) {{ at(a, i) }}\nfn me(a: {ty}, i: u8) {{ if i < {g1} {{ return }}\n print("{{a[i]}} ")\n if i < {g2} {{ me(a, i + 1) }} }}\n'
        c={'at':[f'at({ar}, {g1})',f'at({ar}, {g2})'],'twice':[f'tw({ar}, {g1})',f'tw({ar}, {g2})'],'自分':[f'me({ar}, {g1})']}[w]
        put(f'範囲 だれが={w} 呼び出し={g1}と{g2} 中身={k}',f+main(['let a = z4']+c),1)
# 9. what is in a node's field, by a function or by itself, while a mark is held; a node that leads to a global enum
AR='''use arena
let y4: [2]u8 = [85, 85]
var room: [400]u8
var trees: arena.Arena
fn tree(n: usize) -> *u8 { return arena.take(&mut trees, n) }
struct ND { line: [2]u8, s: []u8, o: Option<Shared<ND>> } new unsafe tree
fn mark() -> arena.Mark { return unsafe { arena.mark(&mut trees) } }
fn gets(x: Shared<ND>) -> []u8 { return x.s }
fn geto(x: Shared<ND>) -> Option<Shared<ND>> { return x.o }
fn gete(x: Shared<ND>) -> []u8 { if let Some(n) = x.o { return n.line[..] }
 return z2[..] }
'''
GE={'関数で中を見る物':('x.s = y.line[..]','let s = gets(x)','see(s)'),'中を見る物':('x.s = y.line[..]','let s = x.s','see(s)'),'関数でノード':('x.o = Some(y)','let s = geto(x)','if let Some(n) = s { see(n.line[..]) }'),'ノード':('x.o = Some(y)','let s = x.o','if let Some(n) = s { see(n.line[..]) }'),'関数でノードの中':('x.o = Some(y)','let s = gete(x)','see(s)')}
for g,who,flow in itertools.product(GE,['その場','直の関数','渡したクロージャ'],['まっすぐ','whileの次の回']):
    a,b,u=GE[g]; e={'その場':['arena.back(m)'],'直の関数':['bk(m)'],'渡したクロージャ':['gm(|q| { arena.back(q) }, m)']}[who]
    f=H+AR+'fn bk(m: arena.Mark) { arena.back(m) }\nfn gm(f: &fn(arena.Mark), m: arena.Mark) { f(m) }\n'
    for ok in(0,1):
        c=['trees = unsafe { arena.new(&mut room) }','let x = new ND(z2, "x", None)']
        t=['let m = mark()','let y = new ND(z2, "y", None)',a,b]
        if flow=='まっすぐ': c+=t+([u]+e if ok else e+['let z = new ND(y4, "z", None)',u])
        else: c+=['var i = 0','while i < 2 { i += 1']+['if i == 2 { '+GE[g][1].replace('let s','let s')+'\n '+u+' }' if not ok else 'see("t")']+t+([u] if ok else [])+e+['let z = new ND(y4, "z", None) }']
        put(f'元=ノード 見る物={g} 間の事=印が終わる だれが={who} 道の形={flow}',f+main(c),ok)
for t,how,who in itertools.product(['Q','E'],['出す','借り直す','replace','そのまま書く'],['その場','直の関数','クロージャの中']):
    pat=T[t][4]; f=H+AR+f'var g: {t}\nvar h: {t}\nstruct NG {{ q: &mut {t} }} new unsafe tree\n'
    w={'出す':['let p = x.q',f'p.* = {T[t][1]}'],'借り直す':['let p = &mut x.q.*',f'p.* = {T[t][1]}'],'replace':['let p = replace(&mut x.q, &mut h)',f'p.* = {T[t][1]}'],'そのまま書く':[f'x.q.* = {T[t][1]}']}[how]
    if who=='直の関数': f+='fn go(x: Shared<NG>) { '+'\n '.join(w)+' }\n'; w=['go(x)']
    if who=='クロージャの中': w=['run(|| { '+'\n '.join(w)+' })']
    o=f'if let {pat[0].format(m="")} = g {{ s = w[..] }}'
    c=['trees = unsafe { arena.new(&mut room) }',f'g = {T[t][0]}','let x = new NG(&mut g)','var s: []u8 = "x"',o]
    n=f'元=グローバル 見方=ref 替える名前=ノードの中の参照ごし {how} 中身={t} だれが={who}'
    put(n,f+main(c+w+['see(s)']),0); put(n,f+main(c+['see(s)']+w),1)
# 10. what comes out of unsafe code, twice
FAR='''
@ far
pub var cells: [4]u8
var other: [4]u8
pub fn raw() -> []mut u8 from static { let q: *u8 = &mut cells[0] as *u8
 return unsafe { &mut q[0..4] } }
pub fn get() -> []mut u8 from static { return &mut cells[..] }
pub fn at(i: usize) -> &mut u8 from static { return &mut cells[i] }
pub fn read() -> []u8 from static { return cells[..] }
pub fn oth() -> []mut u8 from static { return &mut other[..] }'''
R={'raw':'far.raw()','get':'far.get()','at':'far.at(1)','read':'far.read()','cells':'&mut far.cells[..]','oth':'far.oth()'}
for (a,A_),(b,B_),wh in itertools.product(R.items(),R.items(),['書く','関数へ','読む','見て書く']):
    if a=='read' and wh in('書く','関数へ'): continue
    ix=lambda n,k: k+('.*' if n=='at' else '[1]')
    if wh=='書く' and b!='read': m=[f'let q = {B_}',ix(b,'q')+' = 9',ix(a,'p')+' = 5']
    elif wh=='関数へ' and b not in('read','at'): m=[f'fill({B_})',ix(a,'p')+' = 5']
    elif wh=='読む': m=[f'let q = {B_}',ix(a,'p')+' = 5' if a!='read' else 'print("{p[1]}")','print("{'+ix(b,'q')+'}")']
    elif wh=='見て書く' and b!='read': m=[f'let q = {B_}',ix(b,'q')+' = 9','print("{'+ix(a,'p')+'}")']
    else: continue
    put(f'元=unsafeの関数がくれる参照 重なり={a}と{b} 使い方={wh}','use far\n'+H+'fn fill(v: []mut u8) { v[1] = 9 }\n'+main([f'let p = {A_}']+m)+FAR,'oth' in(a,b) and a!=b or a==b=='read')
# 11. a closure that is handed on, by a function or by a closure
for t,p,how in itertools.product(T,P,['&fを渡す','クロージャで包む','2段','2つもらう','引数のあるクロージャ']):
    top,d,x=place(p,t,T[t][0]); pat=T[t][4]; ch=write(t,x)
    f=H+top+'fn r2(f: &fn()) { run(&f) }\nfn r3(f: &fn()) { run(|| { f() }) }\nfn r4(f: &fn()) { r3(&f) }\nfn r5(f: &fn(), g: &fn()) { g()\n f() }\nfn r6(f: &fn(u8)) { r7(&f) }\nfn r7(f: &fn(u8)) { f(1) }\n'
    c={'&fを渡す':f'r2(|| {{ {ch} }})','クロージャで包む':f'r3(|| {{ {ch} }})','2段':f'r4(|| {{ {ch} }})','2つもらう':f'r5(|| {{ {ch} }}, || {{ }})','引数のあるクロージャ':f'r6(|i| {{ {ch} }})'}[how]
    o,u,e=(f'if let {pat[0].format(m="")} = {x} {{',pat[1],' }') if pat else (f'let w = &{x}',T[t][3].format(x='w'),'')
    n=f'元={p} 中身={t} 見方={"ref" if pat else "&"} 間の事=丸ごと書く だれが=もらったクロージャを{how}'
    put(n,f+main([d,o,c,u+e]),0); put(n,f+main([d,o,u+e,c]),1)
# 12. what is given back is settled, and then what is left is cleaned up, which changes it (a value: the count and the place)
for t,g,ow in itertools.product(['[2]u8','S','Q','E'],['関数の結果','名前から','ブロックの値','ifの値'],['returnで片付く','その前に片付く','引数の持ち主']):
    pat=T[t][4]
    v='gv()' if g=='関数の結果' else ('x[..]' if t=='[2]u8' else 'x.s' if t=='S' else None)
    if v is None: continue
    gv={'[2]u8':'return x[..]','S':'return x.s','Q':'if let A(ref w) = x { return w[..] }\n return z2[..]','E':'if let P(w) = x { return w }\n return "x"'}[t]
    v={'関数の結果':v,'名前から':v,'ブロックの値':f'({v})','ifの値':f'if true {{ {v} }} else {{ {v} }}'}[g]
    f=H+f'var x: {t}\nown struct D {{ n: u8 }} drop dd\nfn dd(d: D) {{ let D(n) = d\n x = {T[t][1]} }}\nfn gv() -> []u8 {{ {gv} }}\n'
    f+={'returnで片付く':f'fn part() -> []u8 {{ let o = D(1)\n return {v} }}\n','その前に片付く':f'fn part() -> []u8 {{ if true {{ let o = D(1) }}\n return {v} }}\n','引数の持ち主':f'fn part() -> []u8 {{ return pp(D(1)) }}\nfn pp(o: D) -> []u8 {{ return {v} }}\n'}[ow]
    put(f'元=グローバル 出る道=return 値={g} 間の事=片付く だれが={ow} 中身={t}',f+main([f'x = {T[t][0]}','see(part())']),ow=='その前に片付く')
# 13. what was made while a mark was held, kept outside by a closure (closure-mark.txt) or by a function
KP={'変数':('var k = o','k = {}','k.line[..]'),'Option':('var k: Option<Shared<ND>> = None','k = Some({})',None),'欄':('var k = KF(o, 1)','k.n = {}','k.n.line[..]'),'要素':('var k: [2]Shared<ND> = [o, o]','k[1] = {}','k[1].line[..]'),'リスト':('var k: [..3]Shared<ND> = []','k.push({})','k[0].line[..]'),'中を見る物':('var k: []u8 = "x"','k = {}.line[..]','k')}
for kp,src,by in itertools.product(KP,['外のノード','中で作る','引数でもらう','関数の結果','クロージャの結果','ノードの欄'],['クロージャ','中のクロージャ','&mut引数','クロージャの&mut引数']):
    d,st,u=KP[kp]; e={'外のノード':'n','中で作る':'new ND(z2, "n", None)','引数でもらう':'q','関数の結果':'id(n)','クロージャの結果':'got(|| n)','ノードの欄':'w.n'}[src]
    if src=='中で作る' and kp=='中を見る物': continue
    kt={'変数':'Shared<ND>','Option':'Option<Shared<ND>>','欄':'KF','要素':'[2]Shared<ND>','リスト':'[..3]Shared<ND>','中を見る物':'[]u8'}[kp]
    f=H+AR+'struct KF { n: Shared<ND>, v: u8 }\nfn id(n: Shared<ND>) -> Shared<ND> { return n }\nfn got(f: &fn() -> Shared<ND>) -> Shared<ND> { return f() }\nfn with(n: Shared<ND>, f: &fn(Shared<ND>)) { f(n) }\n'+f'fn wm(k: &mut {kt}, f: &fn(&mut {kt})) {{ f(k) }}\n'
    x=st.format(e)
    if by=='クロージャの&mut引数':
        if src=='引数でもらう': continue
        x=x.replace('k = ','c.* = ').replace('k.','c.').replace('k[','c['); c=f'wm(&mut k, |c| {{ {x} }})'
    elif by=='&mut引数':
        if src in('引数でもらう','クロージャの結果','ノードの欄'): continue
        x=x.replace('k = ','c.* = ').replace('k.','c.').replace('k[','c['); f+=f'fn ke(c: &mut {kt}, n: Shared<ND>) {{ {x} }}\n'; c='ke(&mut k, n)'
    else: c=f'with(n, |q| {{ {x} }})' if src=='引数でもらう' else f'run(|| {{ {x} }})'; c=f'run(|| {{ {c} }})' if by=='中のクロージャ' else c
    use=f'see({u})' if u else 'if let Some(r) = k { see(r.line[..]) }'
    b=['trees = unsafe { arena.new(&mut room) }','let o = new ND(z2, "o", None)',d,'let m = mark()','let n = new ND(z2, "n", None)']+(['let w = KF(n, 1)'] if src=='ノードの欄' else [])+[c]
    n=f'元=ノード しまう所=外の{kp} しまう物={src} だれが={by} 間の事=印が終わる'
    put(n,f+main(b+['arena.back(m)','let z = new ND(y4, "z", None)',use]),0); put(n,f+main(b+[use,'arena.back(m)']),1)
# 14. a function holds something, and what is given to it (a closure, a function of the table) changes the outer place or the mark (store-node.txt)
HO={'新しいノード':('c: &fn()','let x = new ND(z2, "x", None)','see(x.line[..])',None,''),'グローバルの中':('c: &fn()','let w = &g','see(w[..])','g = z1','g: [2]u8'),'グローバルのenumの中':('c: &fn()','if let A(ref w) = g {','see(w[..]) }','g = B(9)','g: Q'),
 '引数の先':('c: &fn(), w: &[2]u8','','see(w[..])','v = z1','v'),'引数の先のノード':('c: &fn(), x: Shared<ND>','','see(x.line[..])',None,''),'引数の先の中を見る物':('c: &fn(), w: []u8','','see(w)','v = z1','v'),'書く参照':('c: &fn(), w: &mut [2]u8','','w[0] = 9','v = z1','v')}
for h,ev,by,late in itertools.product(HO,['印を替える','印を戻してまた取る','元を替える','元を見る','アリーナを作り直す','しまう'],['クロージャ','クロージャを包む','表の関数'],(0,1)):
    P,a,u,ch,wh=HO[h]; ar='ノード' in h
    if ev in('印を替える','印を戻してまた取る','アリーナを作り直す','しまう') and not ar: continue
    if ev in('元を替える','元を見る') and ar: continue
    if h=='書く参照' and ev=='元を見る' and by=='表の関数' : continue
    e={'印を替える':'m = mark()','印を戻してまた取る':'back2(replace(&mut m, mark()))','元を替える':ch,'元を見る':'see(g[..])' if wh.startswith('g: [') else 'if let A(ref q) = g { see(q[..]) }' if wh.startswith('g') else 'see(v[..])','アリーナを作り直す':'trees = unsafe { arena.new(&mut room) }','しまう':'kg = Some(new ND(z2, "k", None))'}[ev]
    if by=='表の関数' and (' m' in ' '+e or 'v' in e.split('[')[0].split(' ')[0].split('(')[-1]): continue
    top=f'var {wh}\n' if wh.startswith('g') else ''
    churn='let z = new ND(y4, "z", None)' if ar else ''
    q=['c()'+('\n '+churn if churn else ''),u] if not late else [u.rstrip('} ') if 'enum' in h else u,'c()'+(' }' if 'enum' in h else '')]
    f=H+AR+top+'var kg: Option<Shared<ND>>\nfn back2(m: arena.Mark) { arena.back(m) }\n'+f'fn f({P}) {{ '+'\n '.join(x for x in [a]+q if x)+' }\n'
    rest={'c: &fn()':''}.get(P,None); arg={'新しいノード':'','グローバルの中':'','グローバルのenumの中':'','引数の先':', &v','引数の先のノード':', new ND(z2, "p", None)','引数の先の中を見る物':', v[..]','書く参照':', &mut v'}[h]
    g=['trees = unsafe { arena.new(&mut room) }']+(['g = z2'] if wh=='g: [2]u8' else ['g = A(z2)'] if wh.startswith('g') else ['var v = z2'] if wh else ['var m = mark()'])
    if by=='表の関数': f+=f'fn te() {{ {e} }}\nlet tab: [1]fn() = [te]\n'; c='|| { tab[0]() }'
    elif by=='クロージャを包む': f+='fn f0(c: &fn()) { c() }\n'; c=f'|| {{ f0(|| {{ {e} }}) }}'
    else: c=f'|| {{ {e} }}'
    if ev=='アリーナを作り直す' and by!='表の関数': continue
    put(f'元={h} 持つ人=呼んだ関数 間の事={ev} だれが=もらった{by}',f+main(g+[f'f({c}{arg})']),late)
# 15. what was made while a mark was held goes into a node, by a function, and comes out by the node (link, wrap)
for sd,how,two in itertools.product(['古いノード','新しいノード','結果の新しいノード','結果の別名','グローバルのノード','2段の欄'],['その場','関数','クロージャ','表'],(0,1)):
    if two and sd=='新しいノード': continue
    U='UD'; tr='tree2' if two else 'tree'
    f=H+AR+(f'var room2: [300]u8\nvar trees2: arena.Arena\nfn tree2(n: usize) -> *u8 {{ return arena.take(&mut trees2, n) }}\n' if two else '')
    f+=f'struct UD {{ of: Option<Shared<ND>>, u: Option<Shared<UD>> }} new unsafe {tr}\nvar gn: Option<Shared<UD>>\nfn link(x: Shared<UD>, n: Shared<ND>) {{ x.of = Some(n) }}\nfn link2(x: Shared<UD>, n: Shared<ND>) {{ if let Some(q) = x.u {{ q.of = Some(n) }} }}\nfn linkg(x: Shared<UD>, n: Shared<ND>) {{ if let Some(q) = gn {{ q.of = Some(n) }} }}\nlet tl: [1]fn(Shared<UD>, Shared<ND>) = [link]\nfn wrap(n: Shared<ND>) -> Shared<UD> {{ return new UD(Some(n), None) }}\nfn wrap2(n: Shared<ND>) -> Shared<UD> {{ let z = new UD(None, None)\n let w = z\n z.of = Some(n)\n return w }}\nfn uw(x: Shared<UD>) -> Option<Shared<ND>> {{ if let Some(q) = x.u {{ return q.of }}\n return x.of }}\n'
    ini=['trees = unsafe { arena.new(&mut room) }']+(['trees2 = unsafe { arena.new(&mut room2) }'] if two else [])
    X='let x = new UD(None, None)'; M='let m = mark()'; N='let n = new ND(z2, "n", None)'
    if sd=='2段の欄': X='let y = new UD(None, None)\n let x = new UD(None, Some(y))'
    if sd=='グローバルのノード': X+='\n gn = Some(x)'
    lk={'その場':'x.of = Some(n)','関数':'link(x, n)','クロージャ':'run(|| { x.of = Some(n) })','表':'tl[0](x, n)'}[how]
    if sd=='2段の欄': lk={'その場':'y.of = Some(n)','関数':'link2(x, n)','クロージャ':'run(|| { link2(x, n) })','表':None}[how]
    if sd=='グローバルのノード': lk={'その場':'if let Some(q) = gn { q.of = Some(n) }','関数':'linkg(x, n)','クロージャ':'run(|| { linkg(x, n) })','表':None}[how]
    if sd.startswith('結果'):
        w='wrap2' if '別名' in sd else 'wrap'; lk={'その場':f'let x = {w}(n)','関数':f'let x = idu({w}(n))','クロージャ':f'let x = gu(|| {w}(n))','表':None}[how]; f+='fn idu(x: Shared<UD>) -> Shared<UD> { return x }\nfn gu(f: &fn() -> Shared<UD>) -> Shared<UD> { return f() }\n'
        X=''
    if lk is None: continue
    L=[M,X,N,lk] if sd=='新しいノード' else [X,M,N,lk]
    u='if let Some(r) = uw(x) { see(r.line[..]) }'; b='arena.back(m)\n let z = new ND(y4, "z", None)'
    n=f'元=ノード しまう所={sd}の欄 だれが={how} 間の事=印が終わる アリーナ={"2つ" if two else "1つ"}'
    put(n,f+main(ini+[x for x in L if x]+[b,u]),0); put(n,f+main(ini+[x for x in L if x]+[u,b]),1)
# --- the second round: containers, iterators, functions that call each other, owners of marks
# 16. a view inside a container of a general type, taken out in several ways, after its source is gone or changed
IN={'&u8':('&{}[0]','print("{{{}.*}} ")'),'[]u8':('{}[..]','see({})'),'&[2]u8':('&{}','see({}[..])'),'Shared<ND>':('n','see({}.line[..])'),'&mut [2]u8':('&mut {}','see({}[..])')}
CO={'型引数':('B<{t}>','B({v}, 1)',{'欄':('','c.x'),'分解':('let B(q, k9) = c','q'),'関数':('let q = gb(&c)','q')}),'組':('({t}, u8)','({v}, 1)',{'分解':('let (q, k9) = c','q')}),'Option':('Option<{t}>','Some({v})',{'パターン':('if let Some(q) = c {','q'),'ref':('if let Some(ref q0) = c { let q = q0.*','q')}),
 '型引数のOption':('Option<B<{t}>>','Some(B({v}, 1))',{'パターン':('if let Some(q0) = c { let q = q0.x','q')}),'enum':('EC','EA({v})',{'パターン':('if let EA(q) = c {','q'),'match':('match c { EB => { }\n EA(q) => {','q')}),'リスト':('[..2]{t}','L',{'番号':('','c[0]'),'for':('for q in c {','q'),'pop':('if let Some(q) = c.pop() {','q')}),'鎖':('[..2]{t}','L',{'map':('for q in c[..].map(|p| p.*) {','q')})}
for t,co,ev in itertools.product(IN,CO,['丸ごと書く','ブロックが終わる','印が終わる','別の口で書く']):
    CT,CV,OUT=CO[co]
    if (t=='Shared<ND>')!=(ev=='印が終わる'): continue
    for ho,(o,g) in OUT.items():
        if t[:4]=='&mut' and (ho in('欄','番号','for','map','関数') and True) and ho not in('欄','番号'): continue
        f=H+(AR if t=='Shared<ND>' else '')+'struct B<T> { x: T, k: u8 }\n'+(f'enum EC {{ EB, EA({t}) }}\n' if co=='enum' else '')+(f'fn gb(c: &B<{t}>) -> {t} {{ return c.x }}\n' if ho=='関数' else '')+(f'fn wr(p: &mut [2]u8) {{ p[0] = 9 }}\n')
        v=IN[t][0].format('y'); ct=CT.format(t=t)
        mk=[f'var c: {ct} = {CV.format(v=v)}'] if CV!='L' else [f'var c: {ct} = []',f'c.push({v})']
        if co=='型引数' or co=='組': mk=[l.replace(f': {ct}','') for l in mk]
        u=(o+'\n ' if o else '')+IN[t][1].format(g)+' }'*(o.count('{')-o.count('}'))
        if ev=='印が終わる': a=['trees = unsafe { arena.new(&mut room) }','let m = mark()','let n = new ND(z2, "n", None)']; e=['arena.back(m)','let z = new ND(y4, "z", None)']
        elif ev=='ブロックが終わる':
            if CV!='L' and co not in('Option','enum','型引数のOption'): continue
            z={'Option':'None','型引数のOption':'None','enum':'EB'}.get(co)
            L0=[f'var c: {ct} = '+(z or '[]')]; put(f'中身={t} 入れ物={co} 出し方={ho} 間の事={ev}',f+main(L0+['if true { var y = z2\n '+(f'c = {CV.format(v=v)}' if CV!="L" else f'c.push({v})')+' }',u]),0)
            put(f'中身={t} 入れ物={co} 出し方={ho} 間の事={ev}',f+main(L0+['if true { var y = z2\n '+(f'c = {CV.format(v=v)}' if CV!="L" else f'c.push({v})')+'\n '+u+' }']),1); continue
        else: a=['var y = z2']; e=['y = z1' if ev=='丸ごと書く' else 'wr(&mut y)']
        put(f'中身={t} 入れ物={co} 出し方={ho} 間の事={ev}',f+main(a+mk+e+[u]),0); put(f'中身={t} 入れ物={co} 出し方={ho} 間の事={ev}',f+main(a+mk+[u]+e),1)
# 17. an own iterator that holds something, and the body or the next function changes what it holds
IT={'&[2]u8':('w: &[2]u8','&y','i.w[usize(i.n)]','u8'),'&mut [2]u8':('w: &mut [2]u8','&mut y','i.w[usize(i.n)]','u8'),'[]u8を返す':('w: &[2]u8','&y','i.w[..]','[]u8'),'Shared<ND>':('w: Shared<ND>','n','i.w.line[usize(i.n)]','u8'),'Sharedを返す':('w: Shared<ND>','n','i.w','Shared<ND>'),'グローバル':('w: u8','1','gy[..]','[]u8')}
for h,ev,by,ps in itertools.product(IT,['元を替える','元を見る','印が終わる','元を替えて回す'],['その場','関数','クロージャ','nextの中'],['回の中','回した後','前']):
    F,a0,e,r=IT[h]; no='Shared' in h; gl=h=='グローバル'; y='gy' if gl else 'y'
    if (ev=='印が終わる')!=(no and ev not in('元を見る',)) and not(no and ev=='元を見る'): continue
    if by=='nextの中' and (not gl or ev!='元を替える' or ps!='回の中'): continue
    if ev=='元を替えて回す' and ps!='回の中': continue
    f=H+AR+'var gy: [2]u8\n'+f'struct IT {{ {F}, n: u8 }} next nx\nfn nx(i: &mut IT) -> Option<{r}> {{ '+('gy[0] = 9\n ' if by=='nextの中' else '')+f'if i.n > 1 {{ return None }}\n let r = {e}\n i.n += 1\n return Some(r) }}\nfn wr(p: &mut [2]u8) {{ p.* = z1 }}\nfn wg() {{ gy = z1 }}\nfn bk(m: arena.Mark) {{ arena.back(m) }}\n'
    E={'元を替える':{'その場':f'{y} = z1','関数':'wg()' if gl else 'wr(&mut y)','クロージャ':f'run(|| {{ {y} = z1 }})','nextの中':''},'元を替えて回す':{'その場':f'{y} = z1','関数':'wg()' if gl else 'wr(&mut y)','クロージャ':f'run(|| {{ {y} = z1 }})'},'元を見る':dict.fromkeys(['その場','関数','クロージャ'],'see(n.line[..])' if no else f'see({y}[..])'),'印が終わる':{'その場':'arena.back(m)','関数':'bk(m)','クロージャ':None}}[ev].get(by)
    if E is None: continue
    if ev=='元を見る' and by!='その場': continue
    sh={'u8':'print("{q} ")','[]u8':'see(q)','Shared<ND>':'see(q.line[..])'}[r]
    g=(['trees = unsafe { arena.new(&mut room) }','let m = mark()','let n = new ND(z2, "n", None)'] if no else ['gy = z2'] if gl else ['var y = z2'])
    bk=E+('\n let z = new ND(y4, "z", None)' if ev=='印が終わる' else '')
    n=f'見方=自作のnext 持つ物={h} 間の事={ev} だれが={by} どこで={ps}'
    if ps=='回の中':
        if ev=='印が終わる': L=[f'for q in IT({a0}, 0) {{ {sh}\n {bk}\n break }}']; put(n+' 抜ける',f+main(g+L),1); L=['var i = IT('+a0+', 0)','while let Some(q) = nx(&mut i) { '+sh+'\n if i.n == 1 { '+bk+' } }']; put(n,f+main(g+L),0); continue
        put(n,f+main(g+[f'for q in IT({a0}, 0) {{ {bk}\n {sh} }}' if bk else f'for q in IT({a0}, 0) {{ {sh} }}']),0); 
        if bk: put(n+' 見た後',f+main(g+[f'for q in IT({a0}, 0) {{ {sh}\n {bk} }}']),0)
    elif ps=='回した後': put(n,f+main(g+[f'for q in IT({a0}, 0) {{ {sh} }}',bk]),1)
    else: put(n,f+main(g+[f'var i = IT({a0}, 0)',bk,f'for q in i {{ {sh} }}']),0)
# 18. two functions that call each other; the deepest does it
for ev,d,by in itertools.product(['印を替える','ノードをしまう','中をしまう','グローバルを替える','見る','返す','返すグローバル'],[2,3],['名前','&fn','表']):
    if by=='表' and ev not in('グローバルを替える','見る'): continue
    P,A={'印を替える':('m: &mut arena.Mark','m'),'ノードをしまう':('k: &mut Shared<ND>, n: Shared<ND>','k, n'),'中をしまう':('k: &mut []u8, n: Shared<ND>','k, n'),'グローバルを替える':('',''),'見る':('',''),'返す':('a: []u8, b: []u8','a, b'),'返すグローバル':('','')}[ev]
    act={'印を替える':'m.* = mark()','ノードをしまう':'k.* = n','中をしまう':'k.* = n.line[..]','グローバルを替える':'g = z1','見る':'see(g[..])','返す':'return b','返すグローバル':'return g[..]'}[ev]; rt=' -> []u8 from (a, b)' if ev=='返す' else ' -> []u8 from static' if ev=='返すグローバル' else ''
    c=lambda f,i: ('return ' if rt else '')+f'{f}({i}{", " if A else ""}{A})'
    fs=['p1','p2','p3'][:d]; body=''
    for i,x in enumerate(fs):
        nx=fs[(i+1)%d]; pp=f'i: u8{", " if P else ""}{P}'
        if by=='&fn' and i==0 and ev in('グローバルを替える','見る','印を替える'): call=f'run(|| {{ {nx}(i - 1{", " if A else ""}{A}) }})'
        elif by=='&fn': 
            if i==0: body=None; break
            call=c(nx,'i - 1')
        elif by=='表' and i==0: call='tb[0](i - 1)'
        else: call=c(nx,'i - 1')
        if ev=='返す' and i==1: call=c(nx,'i - 1').replace('a, b','b, a')
        body+=f'fn {x}({pp}){rt} {{ '+(f'if i == 0 {{ {act}\n '+('return ' if not rt else '')+' }\n ' if i==d-1 else f'if i == 0 {{ return{" a" if ev=="返す" else " z2[..]" if rt else ""} }}\n ')+call+' }\n'
    if body is None: continue
    f=H+AR+'var g: [2]u8\n'+(f'let tb: [1]fn(u8) = [p2]\n' if by=='表' else '')+body
    ini=['trees = unsafe { arena.new(&mut room) }','g = z2','let o = new ND(z2, "o", None)']; z='let z = new ND(y4, "z", None)'
    q=str(d*2-1)
    X={'印を替える':(['var m = mark()','let n = new ND(z2, "n", None)'],[f'p1({q}, &mut m)',z],['see(n.line[..])']),
       'ノードをしまう':(['var k = o','let m = mark()','let n = new ND(z2, "n", None)',f'p1({q}, &mut k, n)'],['arena.back(m)',z],['see(k.line[..])']),
       '中をしまう':(['var k: []u8 = "x"','let m = mark()','let n = new ND(z2, "n", None)',f'p1({q}, &mut k, n)'],['arena.back(m)',z],['see(k)']),
       'グローバルを替える':(['let w = &g'],[f'p1({q})'],['see(w[..])']),'見る':(['let w = &mut g'],[f'p1({q})'],['w[0] = 5']),
       '返す':(['var a = z2','var b = z2',f'let w = p1({q}, a[..], b[..])'],['b = z1'],['see(w)']),'返すグローバル':([f'let w = p1({q})'],['g = z1'],['see(w)'])}[ev]
    n=f'だれが=互いに呼ぶ{d}つ 先={by} 間の事={ev}'
    put(n,f+main(ini+X[0]+X[1]+X[2]),0); put(n,f+main(ini+X[0]+X[2]+X[1]),1)
# 19. owners that hold a mark, a node or an owner: what the cleaning up of one does to the others
for h,ev,sd in itertools.product(['印','印と物','持ち主の中の持ち主','[]mutと持ち主'],['ブロックが終わる','渡す','替える','returnの前','分解して渡す'],['変数','Option','リスト']):
    f=H+AR+'own struct OM { m: arena.Mark, n: u8 } drop dm\nfn dm(o: OM) { let OM(m, n) = o\n arena.back(m) }\nown struct OB { o: OM } drop db\nfn db(b: OB) { let OB(o) = b\n print("b ") }\nown struct OV { o: O, v: []mut u8 } drop dv\nfn dv(b: OV) { let OV(o, v) = b\n v[0] = 9 }\nfn eat(o: OM) { }\nfn eatb(o: OB) { }\nfn eatv(o: OV) { }\n'
    T_,V,eat={'印':('OM','OM(mark(), 1)','eat'),'印と物':('OM','OM(mark(), 1)','eat'),'持ち主の中の持ち主':('OB','OB(OM(mark(), 1))','eatb'),'[]mutと持ち主':('OV','OV(O(3), &mut y)','eatv')}[h]
    ini=['trees = unsafe { arena.new(&mut room) }','var y = z2','let old = new ND(z2, "o", None)']+(['var k = old'] if h!='[]mutと持ち主' else ['var k: []u8 = "x"'])
    hd={'変数':f'var a = {V}','Option':f'var a: Option<{T_}> = Some({V})','リスト':None}[sd]
    if hd is None: continue
    ge=['let n = new ND(z2, "n", None)','k = n'] if h!='[]mutと持ち主' else ['k = "zz"']
    u='see(k.line[..])' if h!='[]mutと持ち主' else 'see(y[..])'; z='let z = new ND(y4, "z", None)'
    if ev=='ブロックが終わる': A=['if true { '+hd]+ge+['print("in") }',z]; B=['if true { '+hd]+ge+[u+' }',z]; put(f'中身=持ち主({h}) しまう所={sd} 間の事={ev}',f+main(ini+A+[u]),h=='[]mutと持ち主'); put(f'中身=持ち主({h}) しまう所={sd} 間の事={ev}',f+main(ini+B),h!='[]mutと持ち主'); continue
    e={'渡す':f'{eat}(a)' if sd=='変数' else 'if let Some(q) = a { '+eat+'(q) }','替える':('a = '+V if sd=='変数' else 'a = None') if h!='[]mutと持ち主' else ('a = None' if sd=='Option' else None),'returnの前':None,'分解して渡す':{'OM':'let OM(q, r) = a\n arena.back(q)','OB':'let OB(q) = a\n eat(q)','OV':'let OV(q, r) = a\n r[0] = 9'}[T_] if sd=='変数' else None}[ev]
    if e is None: continue
    n=f'中身=持ち主({h}) しまう所={sd} 間の事={ev}'
    put(n,f+main(ini+[hd]+ge+[e,z,u]),h=='[]mutと持ち主'); put(n,f+main(ini+[hd]+ge+([u] if h!='[]mutと持ち主' else [])+[e,z]),1)
# --- the third round: what a function moves from one of its parameters to another, slices of slices, functions kept in places
# 20. (to, from): both behind parameters, the thing is what the one leads to
TO={'&mut':('k: &mut {t}','&mut k','k.* = {}','k'),'[]mut':('k: []mut {t}','&mut ks','k[0] = {}','ks[0]'),'構造体の[]mut':('k: BM','BM(&mut ks)','k.v[0] = {}','ks[0]'),'欄の&mut':('k: &mut KS','&mut kf','k.t = {}','kf.t'),'ノードの欄':('k: Shared<KN>','kn','k.t = Some({})',None),'リスト':('k: &mut [..3]{t}','&mut kl','k.push({})','kl[0]'),'replace':('k: &mut {t}','&mut k','let o9 = replace(k, {})','k'),'グローバル':('z9: u8','1','kg = Some({})',None)}
FR={'そのまま':('w: {t}','{v}','w'),'&の先':('w: &{t}','&s0','w.*'),'&mutの先':('w: &mut {t}','&mut s0','w.*'),'[]の先':('w: []{t}','s1[..]','w[1]'),'欄':('w: &KS','&sf','w.t'),'ノードの欄':('w: Shared<SN>','sn','w.t'),'Optionの中':('w: Option<{t}>','Some({v})','q9'),'クロージャ':('w: &fn() -> {t}','|| {v}','w()')}
for t,to,fr,ev in itertools.product(['Shared<ND>','[]u8','&u8'],TO,FR,['印が終わる','ブロックが終わる','丸ごと書く']):
    if t=='Shared<ND>' and ev!='印が終わる': continue
    if t=='&u8' and (ev!='ブロックが終わる'): continue
    if to in('ノードの欄','グローバル') and ev=='ブロックが終わる' and t!='[]u8': continue
    P,A,S9,g=TO[to]; Q,B,e=FR[fr]
    old={'Shared<ND>':'old','[]u8':'"x"','&u8':'&u0'}[t]
    v={'Shared<ND>':'n','[]u8':{'印が終わる':'n.line[..]'}.get(ev,'y[..]'),'&u8':'&y[0]'}[t]
    lk={'Shared<ND>':'see({}.line[..])','[]u8':'see({})','&u8':'print("{{{}.*}} ")'}[t]
    li=lambda n,x: [f'var {n}: [2]{t}',f'{n}[0] = {x}',f'{n}[1] = {x}'] if t!='&u8' else None
    if t=='&u8' and (to in('[]mut','構造体の[]mut') or fr=='[]の先'): continue
    f=H+AR+f'struct KS {{ t: {t}, u: u8 }}\nstruct BM {{ v: []mut {t} }}\n'.replace(f'struct BM {{ v: []mut {t} }}\n','' if to!='構造体の[]mut' else f'struct BM {{ v: []mut {t} }}\n')+(f'struct KN {{ t: Option<{t}> }} new unsafe tree\n' if to=='ノードの欄' else '')+(f'struct SN {{ t: {t} }} new unsafe tree\n' if fr=='ノードの欄' else '')+(f'var kg: Option<{t}>\n' if to=='グローバル' else '')
    st=S9.format(e); body=f'if let Some(q9) = w {{ {st} }}' if fr=='Optionの中' else st
    f+=f'fn mv({P.format(t=t)}, {Q.format(t=t)}) {{ {body} }}\n'
    ini=['trees = unsafe { arena.new(&mut room) }','let old = new ND(z2, "o", None)','let u0: u8 = 1']
    kd={'&mut':[f'var k: {t} = {old}'],'[]mut':li('ks',old),'構造体の[]mut':li('ks',old),'欄の&mut':[f'var kf = KS({old}, 1)'],'ノードの欄':['let kn = new KN(None)'],'リスト':[f'var kl: [..3]{t} = []'],'replace':[f'var k: {t} = {old}'],'グローバル':[]}[to]
    sd={'&の先':[f'let s0: {t} = {v}'],'&mutの先':[f'var s0: {t} = {v}'],'[]の先':li('s1',v),'欄':[f'let sf = KS({v}, 1)'],'ノードの欄':[f'let sn = new SN({v})']}.get(fr,[])
    call=f'mv({A}, {B.format(v=v)})'
    u=lk.format(g) if g else (f'if let Some(r) = kn.t {{ {lk.format("r")} }}' if to=='ノードの欄' else f'if let Some(r) = kg {{ {lk.format("r")} }}')
    n=f'しまう所={to}(引数) しまう物={fr}(引数) 中身={t} 間の事={ev}'
    if ev=='印が終わる': a=['let m = mark()','let n = new ND(z2, "n", None)']+sd+[call]; e2=['arena.back(m)','let z = new ND(y4, "z", None)','let z8 = new ND(y4, "z", None)']; put(n,f+main(ini+kd+a+e2+[u]),0); put(n,f+main(ini+kd+a+[u]+e2),1)
    elif ev=='ブロックが終わる': a=['if true { var y = z2']+sd+[call]; put(n,f+main(ini+kd+a[:-1]+[a[-1]+' }',u]),0); put(n,f+main(ini+kd+a+[u+' }']),1)
    else: a=['var y = z2']+sd+[call]; put(n,f+main(ini+kd+a+['y = z1',u]),0); put(n,f+main(ini+kd+a+[u,'y = z1']),1)
# 21. a function kept in a place, called later, changes what is looked at
for kp,ev,vw in itertools.product(['変数','欄','Option','enum','グローバルの欄','ノードの欄','表の欄','引数','結果'],['グローバルを替える','グローバルのenumを替える','見る','アリーナを作り直す'],['&','貸した引数']):
    act={'グローバルを替える':'g = z1','グローバルのenumを替える':'ge = B(9)','見る':'see(g[..])','アリーナを作り直す':'trees = unsafe { arena.new(&mut room) }'}[ev]
    f=H+AR+'var g: [2]u8\nvar ge: Q\nfn ch() { '+act+' }\nstruct FF { f: fn(), n: u8 }\nenum EF { F0, F1(fn()) }\nvar gf: Option<fn()>\nstruct NF { f: fn() } new unsafe tree\nlet tf: [1]FF = [FF(ch, 1)]\nfn ap(f: fn()) { f() }\nfn gt() -> fn() { return ch }\n'
    D,C={'変数':('let c = ch','c()'),'欄':('let c = FF(ch, 1)','c.f()'),'Option':('let c: Option<fn()> = Some(ch)','if let Some(q) = c { q() }'),'enum':('let c = F1(ch)','if let F1(q) = c { q() }'),'グローバルの欄':('gf = Some(ch)','if let Some(q) = gf { q() }'),'ノードの欄':('let c = new NF(ch)','c.f()'),'表の欄':('','tf[0].f()'),'引数':('','ap(ch)'),'結果':('let c = gt()','c()')}[kp]
    if ev=='アリーナを作り直す' and kp=='ノードの欄': continue
    ini=['trees = unsafe { arena.new(&mut room) }','g = z2','ge = A(z2)']+([D] if D else [])
    if ev=='アリーナを作り直す': o,u,e=['let n = new ND(z2, "n", None)'],'see(n.line[..])',['let z = new ND(y4, "z", None)','let z9 = new ND(y4, "z", None)']
    elif 'enum' in ev: o,u,e=['var r: []u8 = "x"','if let A(ref w) = ge { r = w[..] }'],'see(r)',[]
    elif ev=='見る': o,u,e=['let w = &mut g'],'w[0] = 5',[]
    else: o,u,e=['let w = &g'],'see(w[..])',[]
    n=f'関数の置き場所={kp} 間の事={ev}'
    if vw=='&': put(n,f+main(ini+o+[C]+e+[u]),0); put(n,f+main(ini+o+[u,C]+e),1)
    elif ev=='グローバルを替える' and kp in('変数','Option','結果'):
        f+=f'fn two(w: &[2]u8, c: {"Option<fn()>" if kp=="Option" else "fn()"}) {{ {C}\n see(w[..]) }}\n'; put(n+' 持つ人=引数',f+main(ini+['two(&g, c)']),0)
# 22. a number that is something else on the next turn (範囲)
for lp,ch,wh in itertools.product(['while','loop','for','continue'],['i += 5','i = i * 3 + 2','i -= 1','i = usize(a[2])'],['使った後','ifの中','使う前']):
    u='print("{a[i]} ")'; c='if j == 1 { '+ch+' }' if wh=='ifの中' else ch
    b=[c,u] if wh=='使う前' else [u,c]
    q={'while':['var j = 0','while j < 3 { j += 1']+b[:1]+[b[1]+' }'],'loop':['var j = 0','loop { j += 1']+b+['if j == 3 { break } }'],'for':['for j in 0..3 { '+b[0],b[1]+' }'],'continue':['var j = 0','while j < 3 { j += 1','if j == 2 { '+ch+'\n continue }',u+' }']}[lp]
    if lp=='continue' and wh!='使った後': continue
    put(f'範囲 見方=範囲の知識 道の形={lp} 間の事=番号を変える {ch.replace(" ","")} どこで={wh}',H+'let z4: [4]u8 = [1, 2, 9, 4]\n'+main(['let a = z4','var i: usize = 1']+q),1)
# --- the fourth round: marks inside marks and in loops, ways that leave early, and more places where a value waits
# 23. two marks, and marks taken and given back in a loop or in a function
MK={'外を戻して中の物を見る':(['let a = mark()','let x = new ND(z2, "x", None)','let b = mark()','let y = new ND(z2, "y", None)'],['arena.back(a)'],'y',0),'外を戻して間の物を見る':(['let a = mark()','let x = new ND(z2, "x", None)','let b = mark()','let y = new ND(z2, "y", None)'],['arena.back(a)'],'x',0),
'中を戻して外の物を見る':(['let a = mark()','let x = new ND(z2, "x", None)','let b = mark()','let y = new ND(z2, "y", None)'],['arena.back(b)'],'x',1),'中を戻して中の物を見る':(['let a = mark()','let x = new ND(z2, "x", None)','let b = mark()','let y = new ND(z2, "y", None)'],['arena.back(b)'],'y',0),
'外、中の順に戻す':(['let a = mark()','let x = new ND(z2, "x", None)','let b = mark()'],['arena.back(a)','let q = new ND(z2, "q", None)','arena.back(b)'],'q',0),'戻した後の物を中の印で戻す':(['let a = mark()','let b = mark()'],['arena.back(b)','let q = new ND(z2, "q", None)','arena.back(a)'],'q',0),
'印の前の物を中から見る':(['let x = new ND(z2, "x", None)','let a = mark()','let y = new ND(z2, "y", Some(x))'],['arena.back(a)'],'x',1)}
for k,(a,e,o,ok) in MK.items():
    for how in('その場','関数','クロージャ','中を見る物'):
        f=H+AR+'fn bk(m: arena.Mark) { arena.back(m) }\nfn gk(f: &fn(arena.Mark), m: arena.Mark) { f(m) }\n'
        e2=[x.replace('arena.back(','bk(') if how=='関数' else 'gk(|k| { arena.back(k) }, '+x[11:-1]+')' if how=='クロージャ' and x.startswith('arena.back') else x for x in e]
        z=['let z1n = new ND(y4, "z", None)','let z2n = new ND(y4, "z", None)','let z3n = new ND(y4, "z", None)']
        u=f'see({o}.line[..])'; h=[]
        if how=='中を見る物':
            if o=='q': continue
            h=[f'let s = {o}.line[..]']; u='see(s)'
        put(f'印=2つ {k} だれが={how}',f+main(['trees = unsafe { arena.new(&mut room) }']+a+h+e2+z+[u]),ok)
for keep,src,lp in itertools.product(['Option','変数','中を見る物','リスト'],['前の回の物を次の回で','回の後で','同じ回で'],['while','for','loop','関数の中']):
    D,S_,U={'Option':('var k: Option<Shared<ND>> = None','k = Some(n)','if let Some(r) = k { see(r.line[..]) }'),'変数':('var k = o','k = n','see(k.line[..])'),'中を見る物':('var k: []u8 = z2[..]','k = n.line[..]','see(k)'),'リスト':('var k: [..4]Shared<ND> = []','k.push(n)','if k.len > 0 { see(k[0].line[..]) }')}[keep]
    f=H+AR; N='let n = new ND(z2, "n", None)'
    b={'前の回の物を次の回で':[U,'let m = mark()',N,S_,'arena.back(m)','let z = new ND(y4, "z", None)'],'回の後で':['let m = mark()',N,S_,'arena.back(m)','let z = new ND(y4, "z", None)'],'同じ回で':['let m = mark()',N,S_,U]+(['k.clear()'] if keep=='リスト' else ['k = None'] if keep=='Option' else ['k = o'] if keep=='変数' else ['k = z2[..]'])+['arena.back(m)','let z = new ND(y4, "z", None)']}[src]
    w={'while':['var j = 0','while j < 2 { j += 1']+b[:-1]+[b[-1]+' }'],'for':['for j in 0..2 { '+b[0]]+b[1:-1]+[b[-1]+' }'],'loop':['var j = 0','loop { j += 1']+b+['if j == 2 { break } }'],'関数の中':None}[lp]
    ini=['trees = unsafe { arena.new(&mut room) }','let o = new ND(z2, "o", None)']
    if w is None: 
        f+='fn go(o: Shared<ND>) { '+'\n '.join([D,'var j = 0','while j < 2 { j += 1']+b[:-1]+[b[-1]+' }']+([U] if src=='回の後で' else []))+' }\n'; put(f'印=回ごと しまう所={keep} いつ見る={src} 道の形={lp}',f+main(ini+['go(o)']),src=='同じ回で')
    else: put(f'印=回ごと しまう所={keep} いつ見る={src} 道の形={lp}',f+main(ini+[D]+w+([U] if src=='回の後で' else [])),src=='同じ回で')
# 24. ways that leave early with something in hand
for out_,t,ev in itertools.product(['break値','?','let elseの後','matchの枝の値','ifの値','while letの中のreturn','continueの後'],['[]u8','Shared<ND>'],['終わる','替わる']):
    no=t[0]=='S'; v='n' if no else 'y[..]'
    if no and ev=='替わる': continue
    f=H+AR; S0=f'let r = '; und='arena.back(m)\n let z = new ND(y4, "z", None)\n let z8 = new ND(y4, "z", None)' if no else 'y = z1'
    src=['let m = mark()','let n = new ND(z2, "n", None)'] if no else ['var y = z2']
    lk='see(r.line[..])' if no else 'see(r)'; old='o' if no else '"x"'
    e={'break値':['var i = 0',f'let r = loop {{ i += 1\n if i == 2 {{ break {v} }} }}'],'matchの枝の値':['var i: Option<u8> = Some(1)',f'let r = match i {{ Some(q) => {v}\n None => {old} }}'],'ifの値':['var i = 1',f'let r = if i == 1 {{ {v} }} else {{ {old} }}'],'let elseの後':[f'let i: Option<{t}> = Some({v})','let Some(r) = i else { return }'],'?':None,'while letの中のreturn':None,'continueの後':[f'var r: {t} = {old}','for i in 0..2 { if i == 0 { r = '+v+'\n continue } }']}[out_]
    if out_=='?': f+=f'fn op(a: {t}) -> Option<{t}> {{ return Some(a) }}\nfn q2(a: {t}) -> Option<{t}> {{ let b = op(a)?\n return Some(b) }}\n'; e=[f'let Some(r) = q2({v}) else {{ return }}']
    if out_=='while letの中のreturn': f+=f'fn op(a: {t}) -> Option<{t}> {{ return Some(a) }}\nfn q2(a: {t}, b: {t}) -> {t} from (a, b) {{ while let Some(c) = op(a) {{ return c }}\n return b }}\n'; e=[f'let r = q2({v}, {old})']
    ini=['trees = unsafe { arena.new(&mut room) }','let o = new ND(z2, "o", None)']
    if ev=='終わる' and not no:
        if out_ in('let elseの後','?','continueの後'): continue
        put(f'出る道={out_} 中身={t} 間の事={ev}',f+main(ini+['var k: []u8 = "k"','if true { var y = z2\n '+'\n '.join(e)+'\n k = r }','see(k)']),0); continue
    put(f'出る道={out_} 中身={t} 間の事={ev}',f+main(ini+src+e+[und,lk]),0); put(f'出る道={out_} 中身={t} 間の事={ev}',f+main(ini+src+e+[lk,und]),1)
# 25. a value that waits while the rest of the expression is worked out, in the places that calls and structs do not cover
for pl,t,by in itertools.product(['配列の値','enumの中身','newの欄','組','2段の呼び出し','入れ子の構造体','鎖の元','replaceの値','スライスの端','範囲の端','比べる','代入の右','returnの値','pushの引数','matchの元','3つ目の引数'],['&[2]u8','[]u8','Shared<ND>'],['関数','クロージャ','表']):
    no=t[0]=='S'; v={'&[2]u8':'&x','[]u8':'x[..]','Shared<ND>':'n'}[t]; lk={'&[2]u8':'see({}[..])','[]u8':'see({})','Shared<ND>':'see({}.line[..])'}[t]
    ef='arena.back(replace(&mut m, mark()))\n let z = new ND(y4, "z", None)\n let z8 = new ND(y4, "z", None)' if no else 'x = z1'
    if by=='表' : continue
    f=H+AR+f'struct TT {{ v: {t}, n: u8 }}\nstruct T3 {{ t: TT, n: u8 }}\nenum ET {{ Z0, Z1({t}, u8) }}\n'+(f'struct NT {{ v: {t}, n: u8 }} new unsafe tree\n' if pl=='newの欄' else '')
    if by=='関数': f+=('fn ev(m: &mut arena.Mark) -> u8 { arena.back(replace(m, mark()))\n let z = new ND(y4, "z", None)\n let z8 = new ND(y4, "z", None)\n return 1 }\n' if no else 'fn ev(x: &mut [2]u8) -> u8 { x.* = z1\n return 1 }\n'); E='ev(&mut '+('m' if no else 'x')+')'
    else: f+='fn gu(f: &fn() -> u8) -> u8 { return f() }\n'; E='gu(|| { '+ef+'\n 1 })'
    f+=f'fn f3(a: u8, b: {t}, c: u8) {{ {lk.format("b")} }}\nfn f1(b: {t}, c: u8) -> {t} {{ return b }}\nfn sl(s: []u8, c: u8) {{ see(s) }}\n'
    S1={'配列の値':None,'enumの中身':[f'let r = Z1({v}, {E})',f'if let Z1(q, _) = r {{ {lk.format("q")} }}'],'newの欄':[f'let r = new NT({v}, {E})',lk.format('r.v')],'組':[f'let r = ({v}, {E})','let (q, _) = r',lk.format('q')],'2段の呼び出し':[f'let r = f1(f1({v}, 1), {E})',lk.format('r')],'入れ子の構造体':[f'let r = T3(TT({v}, 1), {E})',lk.format('r.t.v')],'鎖の元':None if t!='[]u8' else [f'for q in x[..].filter(|p| {E} == 1) {{ print("{{q}} ") }}'],'replaceの値':[f'var h: {t} = '+{'&[2]u8':'&z2','[]u8':'"x"','Shared<ND>':'o'}[t],f'let q = replace(&mut h, f1({v}, {E}))',lk.format('h')],'スライスの端':None if t!='[]u8' else [f'see(x[..][usize({E}) - 1..])'],'範囲の端':None if t!='[]u8' else [f'for i in usize(x[0])..usize({E}) + 7 {{ print("{{i}} ") }}'],'比べる':None if t!='[]u8' else [f'if x[0] == {E} {{ print("y ") }} else {{ print("n ") }}'],'代入の右':[f'var r = TT({v}, 1)',f'r.n = {E}',lk.format('r.v')],'returnの値':None,'pushの引数':[f'var r: [..2]TT = []',f'r.push(TT({v}, {E}))',lk.format('r[0].v')],'matchの元':[f'match TT({v}, {E}) {{ TT(q, _) => {{ {lk.format("q")} }} }}'],'3つ目の引数':[f'f3(1, {v}, {E})']}[pl]
    if S1 is None: continue
    ini=['trees = unsafe { arena.new(&mut room) }','let o = new ND(z2, "o", None)']+(['var m = mark()','let n = new ND(z2, "n", None)'] if no else ['var x = z2'])
    put(f'いつ={pl}で待つ 見方={t} だれが={by}',f+main(ini+S1),pl in('範囲の端','比べる'))
# 26. an owner that looks at something, and its cleaning up looks: what it leads to changes meanwhile (L22), outside or in the cleaning up itself
LK={'&Q':('&{x}','if let A(ref w) = s.* { see(w[..]) }','{x} = B(9)','Q','A(z2)'),'&[2]u8':('&{x}','see(s[..])','{x} = z1','[2]u8','z2'),'[]u8':('{x}[..]','see(s)','{x} = z1','[2]u8','z2'),'&S':('&{x}','see(s.s)','{x} = S("cd", 2)','S','S("ab", 1)'),'&O':('&{x}','print("{s.n} ")','{x} = O(5)','O','O(1)')}
for t,(gv,lk,chg,vt,v0),pl,by,where in [(t,l,p,b,w) for t,l in LK.items() for p,b,w in itertools.product(['グローバル','ノード','変数','引数の先'],['名前','&mut','別の関数の中','クロージャ','表'],['外で','片付けの中で見る前','片付けの中で見た後','引数で渡して片付く'])]:
    if vt=='O' and pl in('グローバル','ノード'): continue
    if pl!='グローバル' and by in('別の関数の中','表') : continue
    if where.startswith('片付けの中') and pl!='グローバル': continue
    x={'グローバル':'g','ノード':'n.f','変数':'y','引数の先':'p.*'}[pl]
    X=x if pl!='引数の先' else 'p.*'
    ct=chg.format(x=x); wr=f'fn wr(q: &mut {vt}) {{ {chg.format(x="q.*")} }}\n'
    e={'名前':ct,'&mut':'wr('+('&mut '+x if pl!='引数の先' else 'p')+')','別の関数の中':'cg()','クロージャ':f'run(|| {{ {ct} }})','表':'tg[0]()'}[by]
    gl=pl=='グローバル'; f=H+AR+(f'var g: {vt}\nfn cg() {{ {chg.format(x="g")} }}\nlet tg: [1]fn() = [cg]\n' if gl else '')+(f'struct NF {{ f: {vt} }} new unsafe tree\n' if pl=='ノード' else '')+wr
    db={'外で':lk,'片付けの中で見る前':e+'\n '+lk,'片付けの中で見た後':lk+'\n '+e,'引数で渡して片付く':lk}[where]
    f+=f'own struct D {{ s: {t} }} drop dd\nfn dd(d: D) {{ let D(s) = d\n {db} }}\nfn ec(d: D) {{ {e if gl else ""} }}\n'
    ini=['trees = unsafe { arena.new(&mut room) }']+{'グローバル':[f'g = {v0}'],'ノード':[f'let n = new NF({v0})'],'変数':[f'var y = {v0}'],'引数の先':[f'var y0 = {v0}','go(&mut y0)']}[pl]
    mk=f'let d = D({gv.format(x=x) if not(t[0]=="&" and pl=="引数の先") else "p"})'
    n=f'中身=持ち主 持つ物={t} 先={pl} 替え方={by} どこで={where}'
    def fin(b): return f+(f'fn go(p: &mut {vt}) {{ '+'\n '.join(b)+' }\n'+main(ini) if pl=='引数の先' else main(ini+b))
    if where=='外で': put(n,fin([mk,e]),0); put(n,fin(['if true { '+mk+' }',e]),1)
    elif where=='引数で渡して片付く':
        if gl: put(n,fin([mk,'ec(d)']),0)
    else: put(n,fin([mk]),where.endswith('後') and 0)
# 27. what is left with a node of a mark that is gone (a global, an older node, a variable outside): read, put in again, on some ways, elsewhere
HB={'グローバル':('kg','kg = Some({})',''),'古いノード':('ob.o','ob.o = Some({})','let ob = new ND(z2, "ob", None)'),'変数':('k','k = Some({})','var k: Option<Shared<ND>> = None')}
for hb,ps,rd in itertools.product(HB,['読む','入れ直して読む','無しにして読む','片方の道だけ入れ直して読む','両方の道で入れ直して読む','ループの中で入れ直して読む','読まない'],['その場','関数で読む','クロージャで読む','関数で入れ直す','クロージャで入れ直す','呼んだ関数が戻す','次の印で入れ直す']):
    x,st,dc=HB[hb]; T_='Option<Shared<ND>>'
    if hb=='変数' and rd in('関数で読む','関数で入れ直す','呼んだ関数が戻す'): P,A=f'k: &mut {T_}','&mut k'
    elif hb=='古いノード': P,A='ob: Shared<ND>','ob'
    else: P,A='z7: u8','1'
    ix='k.*' if P[0]=='k' else x
    L=lambda x: f'if let Some(r) = {x} {{ see(r.line[..]) }}'
    st_=lambda v: (st.format(v) if v else st.replace('Some({})','None'))
    ins=lambda v: st_(v).replace('k = ','k.* = ') if P[0]=='k' else st_(v)
    f=H+AR+'var kg: Option<Shared<ND>>\n'+f'fn rdf({P}) {{ {L(ix)} }}\nfn put2({P}, n: Shared<ND>) {{ {ins("n")} }}\nfn wrk({P}) {{ let m = mark()\n {ins("new ND(z2, chr, None)").replace("chr",chr(34)+"n"+chr(34))}\n arena.back(m) }}\n'
    if P=='z7: u8' and hb=='変数': f=f[:f.index('fn rdf(')]
    a=['trees = unsafe { arena.new(&mut room) }','let old = new ND(z2, "old", None)']+([dc] if dc else [])
    b=[f'wrk({A})'] if rd=='呼んだ関数が戻す' else ['let m = mark()','let n = new ND(z2, "n", None)',st_('n'),'arena.back(m)']
    b+=['let z = new ND(y4, "z", None)']
    re_={'関数で入れ直す':f'put2({A}, old)','クロージャで入れ直す':f'run(|| {{ {st_("old")} }})'}.get(rd,st_('old'))
    if rd=='次の印で入れ直す': re_='let m2 = mark()\n let n2 = new ND(z2, "n2", None)\n '+st_('n2')
    r={'関数で読む':f'rdf({A})','クロージャで読む':f'run(|| {{ {L(x)} }})'}.get(rd,L(x))
    c={'読む':[r],'入れ直して読む':[re_,r],'無しにして読む':[st_(None),r],'片方の道だけ入れ直して読む':[f'if z.s.len == 9 {{ {re_} }}',r],'両方の道で入れ直して読む':[f'if z.s.len == 9 {{ {re_} }} else {{ {st_(None)} }}',r],'ループの中で入れ直して読む':[f'for i in 0..usize(z.line[0]) - 85 {{ {re_} }}',r],'読まない':[]}[ps]
    if ps in('読む','読まない','無しにして読む') and '入れ直す' in rd: continue
    if rd=='次の印で入れ直す': c=c+(['arena.back(m2)'] if ps=='入れ直して読む' else []); 
    if rd=='次の印で入れ直す' and ps!='入れ直して読む': continue
    put(f'元=ノード しまう所={hb} 印の後={ps} だれが={rd}',f+main(a+b+c),ps in('入れ直して読む','無しにして読む','両方の道で入れ直して読む','読まない'))
# 28. a lent place and a place that is read or changed, of the same root: every root, every two steps (the 525 of patterns-ja.md 6, those that one place can have)
FM={'欄':('T1','T1(S("ab", 1), 1)',['{x}','{x}.f','{x}.f.s'],['T1','S','[]u8']),'要素':('[2]S','mk2()',['{x}','{x}[1]','{x}[1].s'],['[2]S','S','[]u8']),'参照の先':('&mut S','&mut y0',['{x}','{x}.*','{x}.*.s'],['&mut S','S','[]u8'])}
LO={'T1':'see({}.f.s)','S':'see({}.s)','[]u8':'see({}{d})','[2]S':'see({}[1].s)'}; NV={'T1':'T1(S("cd", 2), 2)','S':'S("cd", 2)','[]u8':'"cd"','[2]S':'mk3()'}
for rt,(fm,(ty,v0,pa,tp)),a,b,way in itertools.product(['変数','値の引数','&引数の先','&mut引数の先','クロージャの外の変数','グローバル','名前の先'],FM.items(),range(3),range(3),['&で貸す間に書く','&mutで貸す間に読む','&mutで貸す間に書く','&mutで貸す間に関数へ']):
    if fm=='参照の先' and (rt in('グローバル','&引数の先','&mut引数の先','名前の先') or a==0 or b==0): continue
    if rt=='&引数の先' and way!='&で貸す間に書く' : continue
    if rt=='&引数の先': continue
    x={'&mut引数の先':'x.*','名前の先':'x.*'}.get(rt,'x'); P=lambda i: pa[i].format(x=x).replace('x.*.','x.').replace('x.*[','x[')
    mu='mut ' if '&mut' in way else ''; pn=P(a)
    def ref(p,m): return '&'+m+p
    lk=LO[tp[a]].format('w',d='.*'); bk=LO[tp[b]].format(P(b),d='') if way=='&mutで貸す間に読む' else (f'ch{b}(&mut {P(b)})' if '関数' in way else f'{P(b)} = {NV[tp[b]]}')
    f=H+'struct T1 { f: S, g: u8 }\nfn mk2() -> [2]S { var a: [2]S\n a[0] = S("ab", 1)\n a[1] = S("ab", 1)\n return a }\nfn mk3() -> [2]S { var a: [2]S\n a[0] = S("cd", 1)\n a[1] = S("cd", 1)\n return a }\n'.replace('var a: [2]S','var a = [S("", 0), S("", 0)]') if fm=='要素' else H+'struct T1 { f: S, g: u8 }\n'
    if fm=='要素': f=H+'struct T1 { f: S, g: u8 }\nlet s2: [2]S = [S("ab", 1), S("ab", 1)]\nlet s3: [2]S = [S("cd", 1), S("cd", 1)]\nfn mk2() -> [2]S { return s2 }\nfn mk3() -> [2]S { return s3 }\n'
    f+=f'fn ch{b}(q: &mut {tp[b]}) {{ q.* = {NV[tp[b]]} }}\n' if '関数' in way else ''
    L0=[f'let w = {ref(pn,mu)}'] 
    def prog(body):
        J='\n '.join(body); pre='var y0 = S("ab", 1)\n ' if fm=='参照の先' else ''
        if rt=='変数': return f+main([pre+f'var x = {v0}',J])
        if rt=='値の引数': return f+f'fn go(mut x: {ty}) {{ {J} }}\n'+main([pre+f'go({v0})'])
        if rt=='&mut引数の先': return f+f'fn go(x: &mut {ty}) {{ {J} }}\n'+main([pre+f'var y = {v0}','go(&mut y)'])
        if rt=='クロージャの外の変数': return f+main([pre+f'var x = {v0}',f'run(|| {{ {J} }})'])
        if rt=='グローバル': return f+f'var x: {ty}\nfn go() {{ {J} }}\n'+main([f'x = {v0}','go()'])
        return f+main([f'var y = Some({v0})',f'if let Some(ref mut x) = y {{ {J} }}'])
    n=f'借りた所と変えた所 元={rt} 形={fm} 借り={"全体 1段 2段".split()[a]} 変え={"全体 1段 2段".split()[b]} {way}'
    put(n,prog(L0+[bk,lk]),0); put(n,prog(L0+[lk,bk]),1)
# --- the second count: a new axis (what becomes of the name), lists and enums inside nodes seen by two names, Result and what is inside Option twice, owners in arrays
# 29. the name: hidden by a new one of the same name, led elsewhere, cut in two, exchanged
NT={'&[2]u8':('&{0}','&mut {0}','see({}[..])','{}[0] = 9','[2]u8','z2','z1'),'[]u8':('{0}[..]','&mut {0}[..]','see({})','{}[0] = 9','[2]u8','z2','z1'),'&S':('&{0}','&mut {0}','see({}.s)','{}.n = 9','S','S("ab", 1)','S("cd", 2)'),'&E':('&{0}','&mut {0}','if let P(q) = {}.* {{ see(q) }}','{}.* = N(4096)','E','P("ab")','N(4096)')}
for t,nm,hold,ev in itertools.product(NT,['元の名前を隠す','見る名前を隠す','参照を付け替える','付け替えた参照ごしに変える','2つに切る','入れ替える','同じ名前で借り直す','内側のブロックで隠す'],['読む','書く'],['その場','関数','クロージャ']):
    g,gm,lk,wr,ty,v,v2=NT[t]; m=hold=='書く'; G=gm if m else g; rt=lambda: ('&mut ' if m else '&')+ty if t!='[]u8' else ('[]mut u8' if m else '[]u8')
    f=H+f'fn ch(q: &mut {ty}) {{ q.* = {v2} }}\n'; W=lambda n: ({'&[2]u8':'{}[0] = 9','[]u8':'{}[0] = 9','&S':'{}.n = 9','&E':'{}.* = N(4096)'}[t]).format(n)
    chg=lambda n: {'その場':f'{n} = {v2}','関数':f'ch(&mut {n})','クロージャ':f'run(|| {{ {n} = {v2} }})'}[ev]
    L=lk.format('w'); n=f'名前={nm} 持つ={hold} 見方={t} だれが={ev}'
    if nm=='元の名前を隠す':
        put(n,f+main([f'var x = {v}',f'let w = {G.format("x")}',f'var x = {v}',chg('x'),L]),1); put(n,f+main([f'var x = {v}',f'let w = {G.format("x")}',chg('x'),f'var x = {v}',L]),0)
    elif nm=='内側のブロックで隠す':
        put(n,f+main([f'var x = {v}',f'let w = {G.format("x")}','if true { '+f'var x = {v}\n {chg("x")} }}',L]),1); put(n,f+main([f'var x = {v}',f'let w = {G.format("x")}','if true { '+f'let w = {G.format("x") if not m else g.format("x")}\n {chg("x")} }}',L]),0)
    elif nm=='見る名前を隠す':
        put(n,f+main([f'var x = {v}',f'var y = {v}',f'let w = {G.format("x")}',f'let w = {G.format("y")}',chg('x'),L]),1); put(n,f+main([f'var x = {v}',f'var y = {v}',f'let w = {G.format("x")}',f'let w = {G.format("y")}',chg('y'),L]),0)
    elif nm=='参照を付け替える':
        put(n,f+main([f'var x = {v}',f'var y = {v}',f'var w: {rt()} = {G.format("x")}',f'w = {G.format("y")}',chg('x'),L]),1); put(n,f+main([f'var x = {v}',f'var y = {v}',f'var w: {rt()} = {G.format("x")}',f'if y0() {{ w = {G.format("y")} }}',chg('x'),L]).replace('fn main','fn y0() -> bool { return false }\nfn main'),0)
    elif nm=='付け替えた参照ごしに変える':
        if t=='[]u8': continue
        e={'その場':f'p.* = {v2}','関数':'ch(p)','クロージャ':f'run(|| {{ p.* = {v2} }})'}[ev]
        put(n,f+main([f'var x = {v}',f'var y = {v}',f'var p: &mut {ty} = &mut x',f'let w = {"&mut " if m else "&"}p.*',f'p = &mut y',e,L]),1); put(n,f+main([f'var x = {v}',f'var y = {v}',f'var p: &mut {ty} = &mut x',f'p = &mut y',f'let w = {"&mut " if m else "&"}p.*',e,L]),0)
    elif nm=='2つに切る':
        if t!='[]u8': continue
        o='&mut ' if m else ''
        e={'その場':'b[0] = 9','関数':'cs(b)','クロージャ':'run(|| { b[0] = 9 })'}[ev]; f+='fn cs(q: []mut u8) { q[0] = 9 }\n'
        put(n,f+main(['var x = z2',f'let a = {o}x[..1]','let b = &mut x[1..]',e,'see(a)']),0); put(n,f+main(['var x = z2','let b = &mut x[1..]',e,f'let a = {o}x[..1]','see(a)']),1)
        put(n+' 同じスライスから',f+main(['var x = z2','let s = &mut x[..]',f'let a = {o}s[..1]','let b = &mut s[1..]',e,'see(a)']),0)
    elif nm=='入れ替える':
        put(n,f+main([f'var x = {v}',f'var y = {v}',f'var a: {rt()} = {G.format("x")}',f'let b = replace(&mut a, {G.format("y")})',chg('y'),lk.format('b')]),1); put(n,f+main([f'var x = {v}',f'var y = {v}',f'var a: {rt()} = {G.format("x")}',f'let b = replace(&mut a, {G.format("y")})',chg('x'),lk.format('b')]),0)
        put(n+' 残った方',f+main([f'var x = {v}',f'var y = {v}',f'var a: {rt()} = {G.format("x")}',f'let b = replace(&mut a, {G.format("y")})',chg('y'),lk.format('a')]),0)
    elif nm=='同じ名前で借り直す':
        put(n,f+main([f'var x = {v}',f'let w = {G.format("x")}',{'[]u8':f'let w = {"&mut " if m else ""}w[..1]'}.get(t,f'let w = {"&mut " if m else "&"}w.*'),chg('x'),L]),0); put(n,f+main([f'var x = {v}',f'let w = {G.format("x")}',{'[]u8':f'let w = {"&mut " if m else ""}w[..1]'}.get(t,f'let w = {"&mut " if m else "&"}w.*'),L,chg('x')]),1)
# 30. lists, arrays and enums inside nodes, seen by one name and changed by another
NL={'数のリスト':('[..4]u8','n4()','l.push(9)','l.clear()','l = n4()'),'配列':('[2]u8','z2','l[0] = 9','l[1] = 8','l = z1'),'数だけのenum':('Q','A(z2)','l = B(9)','l = A(z1)','l = B(7)'),'スライス':('[]u8','z2[..]','l = "cd"','l = l[..1]','l = z1[..]')}
VW={'数のリスト':[('for v in n.l {','print("{v} ")','}'),('for v in &n.l {','print("{v.*} ")','}'),('let w = n.l[..]','see(w)',''),('let w = &n.l[0]','print("{w.*} ")',''),('for v in &mut n.l {','v.* = 5','}')],'配列':[('for v in n.l {','print("{v} ")','}'),('let w = n.l[..]','see(w)',''),('for v in &mut n.l {','v.* = 5','}')],'数だけのenum':[('if let A(ref w) = n.l {','see(w[..])','}'),('if let A(ref mut w) = n.l {','w[0] = 5','}'),('let w = &n.l','if let A(q) = w.* { see(q[..]) }','')],'スライス':[('for v in n.l {','print("{v} ")','}'),('let w = &n.l','see(w.*)',''),('let w = n.l','see(w)','')]}
for t in NL:
    ty,v0,*cs=NL[t]
    for (o,u,e),c,by in itertools.product(VW[t],range(3),['同じ名前','別の名前','関数','クロージャ','欄から取り出して']):
        f=H+AR+f'struct LN {{ l: {ty}, b: Option<Shared<LN>> }} new unsafe tree\n'+('fn n4() -> [..4]u8 { var a: [..4]u8 = []\n a.push(1)\n a.push(2)\n return a }\n' if t=='数のリスト' else '')
        k=cs[c]; q=lambda n: k.replace('l.',n+'.l.',1).replace('l[',n+'.l[',1) if k[1] in '.[' else k.replace('l = l[',f'{n}.l = {n}.l[') if 'l = l[' in k else n+'.'+k
        f+=f'fn cg(n: Shared<LN>) {{ {q("n")} }}\n'
        E={'同じ名前':q('n'),'別の名前':q('n2'),'関数':'cg(n)','クロージャ':f'run(|| {{ {q("n2")} }})','欄から取り出して':f'if let Some(r) = n3.b {{ {q("r")} }}'}[by]
        ini=['trees = unsafe { arena.new(&mut room) }',f'let n = new LN({v0}, None)','let n2 = n',f'let n3 = new LN({v0}, Some(n))']
        n=f'元=ノード 中身={t} 見方={o.strip("{ ")} 変え方={k} だれが={by}'
        put(n,f+main(ini+[o,E,u+(' '+e if e else '')]),0); put(n,f+main(ini+[o,u+(' '+e if e else ''),E]),1)
# 31. Result, Option in Option, and owners in arrays of Option
for t,wr,out_,ev in itertools.product(['[]u8','&u8','Shared<ND>'],['Result','Option<Option>','(,)のOption','[2]Option'],['?で','matchで','if letで','関数の結果で'],['終わる','替わる']):
    no=t[0]=='S'; 
    if no and ev=='替わる': continue
    v={'[]u8':'y[..]','&u8':'&y[0]','Shared<ND>':'n'}[t]; lk={'[]u8':'see({})','&u8':'print("{{{}.*}} ")','Shared<ND>':'see({}.line[..])'}[t]
    W,mk,pt={'Result':(f'Result<{t}, u8>',f'Ok({v})','Ok({})'),'Option<Option>':(f'Option<Option<{t}>>',f'Some(Some({v}))','Some(Some({}))'),'(,)のOption':(f'Option<({t}, u8)>',f'Some(({v}, 1))','Some(({}, _))'),'[2]Option':(f'[2]Option<{t}>',None,None)}[wr]
    f=H+AR+f'fn th(a: {W}) -> {W} {{ return a }}\n'
    a=['let m = mark()','let n = new ND(z2, "n", None)'] if no else ['var y = z2']; e=['arena.back(m)','let z = new ND(y4, "z", None)','let z8 = new ND(y4, "z", None)'] if no else ['y = z1']
    ini=['trees = unsafe { arena.new(&mut room) }']
    if wr=='[2]Option':
        if out_ in('?で','関数の結果で'): continue
        b=[f'var c: {W}',f'c[1] = Some({v})']; g=[f'if let Some(q) = c[1] {{ {lk.format("q")} }}'] if out_=='if letで' else [f'match c[1] {{ Some(q) => {lk.format("q")}\n None => {{ }} }}']
        if ev=='終わる' and not no: put(f'入れ物={wr} 中身={t} 出し方={out_} 間の事={ev}',f+main(ini+[b[0],'if true { var y = z2\n '+b[1]+' }']+g),0); continue
    else:
        b=[f'let c = {mk}' if wr!='Result' else f'let c: {W} = {mk}']
        if out_=='?で':
            if wr!='Result' and wr!='(,)のOption': continue
            rr=f'Result<{t}, u8>' if wr=='Result' else f'Option<{t}>'
            f+=f'fn un(a: {W}) -> {rr} {{ '+(f'let r = a?\n return Ok(r)' if wr=='Result' else 'let (r, _) = a?\n return Some(r)')+' }\n'; g=[('if let Ok(q) = un(c) { ' if wr=='Result' else 'if let Some(q) = un(c) { ')+lk.format('q')+' }']
        elif out_=='matchで': g=[f'match c {{ {pt.format("q")} => {lk.format("q")}\n _ => {{ }} }}']
        elif out_=='if letで': g=[f'if let {pt.format("q")} = c {{ {lk.format("q")} }}']
        else: g=[f'if let {pt.format("q")} = th(c) {{ {lk.format("q")} }}']
        if ev=='終わる' and not no: continue
    n=f'入れ物={wr} 中身={t} 出し方={out_} 間の事={ev}'
    put(n,f+main(ini+a+b+e+g),0); put(n,f+main(ini+a+b+g+e),1)
for how,look in itertools.product(['replaceで取り出す','渡して無くす','配列ごと入れ替える','片方だけ替える','ループで順に片付ける'],['見ている','見終わった','見る持ち主がいる']):
    f=H+'own struct K { s: &O } drop fk\nfn fk(k: K) { let K(s) = k\n print("k{s.n} ") }\nfn eat(o: O) { }\nfn vw(o: &Option<O>) -> &O from o { if let Some(ref q) = o.* { return q }\n return vw(o) }\n'
    ini=['var a: [2]Option<O>','a[0] = Some(O(1))','a[1] = Some(O(2))']
    e={'replaceで取り出す':'let t = replace(&mut a[0], None)','渡して無くす':'if let Some(q) = replace(&mut a[0], None) { eat(q) }','配列ごと入れ替える':'var b: [2]Option<O>\n let t = replace(&mut a, b)','片方だけ替える':'a[1] = Some(O(5))','ループで順に片付ける':'for i in 0..2 { a[i] = None }'}[how]
    if look=='見る持ち主がいる': put(f'中身=持ち主の配列 間の事={how} {look}',f+main(ini+['let k = K(vw(&a[0]))',e]),0)
    else: L=['let w = vw(&a[0])']; u='print("{w.n} ")'; put(f'中身=持ち主の配列 間の事={how} {look}',f+main(ini+L+([e,u] if look=='見ている' else [u,e])),look!='見ている')
# --- what the judge has learnt and what takes it away (review-ja.md)
# 32. lists whose elements are references or enums: a slice, an element, a loop, and what takes the elements away
LE={'[]u8':('"ab"','"cd"','see({})'),'E':('P("ab")','N(4096)','if let P(q9) = {} {{ see(q9) }}'),'S':('S("ab", 1)','S("cd", 2)','see({}.s)'),'&u8':('&u0','&u1','print("{{{}.*}} ")')}
for t,how,cut,when in itertools.product(LE,['スライス','スライスの一部','要素への参照','スライスの要素','for','関数がくれる要素','名前のenum'],['l.clear()','l = []','l = lk()','l.pop()','l[0] = NEW','push'],['後ろの引数','次の文','関数が','クロージャが']):
    v,v2,lk=LE[t]; T_=t
    if how=='名前のenum' and t!='E' : continue
    if t=='&u8' and how in('スライスの要素','関数がくれる要素','要素への参照'): continue
    Ls='[..4]'+t
    f=H+f'let u1: u8 = 9\nlet u0: u8 = 5\nfn lk() -> {Ls} {{ var l: {Ls} = []\n l.push({v2})\n return l }}\nfn ss(s: []{t}, k: u8) {{ if s.len > 0 {{ {lk.format("s[s.len - 1]")} }} }}\nfn s1(p: {"&"+t}, k: u8) {{ {lk.format("p.*")} }}\nfn dirty() {{ var b: [40]u8\n for i in 0..40 {{ b[i] = 85 }}\n if b[3] == 1 {{ print("?") }} }}\n'
    if t=='&u8': f=f.replace(f'fn s1(p: &{t}, k: u8) {{ {lk.format("p.*")} }}\n','').replace('let u1: u8 = 9\nlet u0: u8 = 5\n','').replace('-> [..4]&u8 { var','-> [..4]&u8 from static { var')
    if t=='&u8': f=f.replace(f'fn lk() -> {Ls} from static {{ var l: {Ls} = []\n l.push({v2})\n return l }}\n','')
    if t=='&u8' and 'lk' in cut: continue
    c=cut.replace('NEW',v2) if cut!='push' else f'l.push({v2})'
    f+=(f'fn cf(l: &mut {Ls}) -> u8 {{ '+(c.replace('l = ','l.* = ') if c.startswith('l = ') else c)+'\n return 1 }\n') if not(t=='&u8' and (v2 in c)) else ''
    if t=='&u8' and v2 in c and when in('後ろの引数','関数が'): continue
    E={'後ろの引数':None,'次の文':c,'関数が':'let k9 = cf(&mut l)','クロージャが':f'run(|| {{ {c} }})'}[when]
    ini=(['let u0: u8 = 5','let u1: u8 = 9'] if t=='&u8' else [])+[f'var l: {Ls} = []',f'l.push({v})',f'l.push({v})']
    if how=='for':
        if when=='後ろの引数': continue
        A=['for p in &l {',E,lk.format('p.*')+' }']; B=['for p in &l { '+lk.format('p.*')+' }',E]
    elif how=='名前のenum':
        if when=='後ろの引数': continue
        A=['if let P(ref w) = l[0] {',E,'see(w.*) }']; B=['if let P(ref w) = l[0] { see(w.*) }',E]
    else:
        g={'スライス':'l[..]','スライスの一部':'l[1..]','要素への参照':'&l[0]','スライスの要素':'&l[..][0]','関数がくれる要素':'el(&l)'}[how]
        if how=='関数がくれる要素': f+=f'fn el(l: &{Ls}) -> &{t} {{ return &l[1] }}\n'
        fn_='ss' if 'スライス'==how or how=='スライスの一部' else 's1'
        if when=='後ろの引数': A=[f'{fn_}({g}, cf(&mut l))']; B=['let k9 = cf(&mut l)',f'if l.len > 1 {{ {fn_}({g}, k9) }}']
        else: A=[f'let w = {g}',E,'dirty()',f'{fn_}(w, 1)']; B=[f'let w = {g}',f'{fn_}(w, 1)',E]
    n=f'中身={t}のリスト 見方={how} 間の事={cut} いつ={when}'
    put(n,f+main(ini+A),0); put(n,f+main(ini+B),1)
# 33. it is broken on the way and right again at the end: kept in a place, what it leads to goes, (read), put right
KP3={'&mut引数の先':('k: &mut {t}','&mut k','k.*'),'引数の欄':('h: &mut HK','&mut h','h.a'),'グローバル':('z9: u8','1','gk'),'ノードの欄':('n9: Shared<NK>','n9','n9.a'),'クロージャの外の変数':(None,None,'k'),'&mutの構造体の&mut':('h: HM','HM(&mut k)','h.a.*'),'要素':('k: []mut {t}','&mut ka','k[0]'),'自分の変数':(None,None,'k')}
SR={'リストの要素':('[]u8',['var l: [..3][]u8 = []','l.push("ab")'],'l[0]','l.clear()'),'リストの要素への参照':('&[]u8',['var l: [..3][]u8 = []','l.push("ab")'],'&l[0]','l = []'),'ブロックの中の配列':('[]u8',None,'b[..]',None),'印の間のノード':('Shared<ND>',['let m = mark()','let n = new ND(z2, "n", None)'],'n','arena.back(m)\n let z = new ND(y4, "z", None)'),'enumの中身':('[]u8',['var x = A(z2)'],None,'x = B(9)'),'配列':('[]u8',['var b = z2'],'b[..]','b = z1'),'参照の先が替わる':('&E',['var e = P("ab")'],'&e','e = N(4096)')}
for kp,sr,rd in itertools.product(KP3,SR,['読む','読まない','関数で読む','片方の道だけ戻す']):
    P,A,x=KP3[kp]; t,mk,gv,ev=SR[sr]; no=t[0]=='S'
    old={'[]u8':'"old"','&[]u8':'&o1','Shared<ND>':'old','&E':'&o2'}[t]; gl=kp=='グローバル'; nd=kp=='ノードの欄'
    if (gl or nd) and t[0]=='&': continue
    gt=f'Option<{t}>' if gl else t; wrap_=(lambda v: f'Some({v})') if gl else (lambda v: v)
    lk={'[]u8':'see({})','&[]u8':'see({}.*)','Shared<ND>':'see({}.line[..])','&E':'if let P(q9) = {}.* {{ see(q9) }}'}[t]
    look=(f'if let Some(q8) = {x} {{ {lk.format("q8")} }}' if gl else lk.format(x)); fl=f'fn rk(v: {t}) {{ {lk.format("v")} }}\n'
    r={'読む':look,'読まない':'','関数で読む':(f'if let Some(q8) = {x} {{ rk(q8) }}' if gl else f'rk({x})'),'片方の道だけ戻す':''}[rd]
    f=H+AR+f'struct HK {{ a: {t}, n: u8 }}\nstruct HM {{ a: &mut {t} }}\n'+fl+(f'var gk: {gt}\n' if gl else '')+(f'struct NK {{ a: {t} }} new unsafe tree\n' if nd else '')+'fn c0() -> bool { return room[399] == 77 }\n'
    if kp!='&mutの構造体の&mut': f=f.replace(f'struct HM {{ a: &mut {t} }}\n','')
    back=f'{x} = {wrap_(old)}'
    if rd=='片方の道だけ戻す': back=f'if c0() {{ {back} }}'
    st=f'{x} = {wrap_(gv)}' if gv else f'if let A(ref w) = x {{ {x} = {wrap_("w[..]")} }}'
    if sr=='ブロックの中の配列': bd=[f'if true {{ var b = z2\n {x} = {wrap_("b[..]")} }}',r,back]
    else: bd=mk+[st,ev,r,back]
    if kp=='クロージャの外の変数': bd2=[f'run(|| {{ '+'\n '.join(b for b in bd if b)+' })']
    else: bd2=[b for b in bd if b]
    ov=['let o1: []u8 = "old"'] if t=='&[]u8' else ['let o2 = P("old")'] if t=='&E' else []
    ini=['trees = unsafe { arena.new(&mut room) }','let old = new ND(z2, "o", None)']
    kd={'&mut引数の先':[f'var k: {t} = {old}'],'引数の欄':[f'var h = HK({old}, 1)'],'グローバル':[f'gk = {wrap_(old)}'],'ノードの欄':[f'let n9 = new NK({old})'],'クロージャの外の変数':[f'var k: {t} = {old}'],'自分の変数':[f'var k: {t} = {old}'],'&mutの構造体の&mut':[f'var k: {t} = {old}'],'要素':[f'var k0: {t} = {old}'] if t[0]!='x' else []}[kp]
    if kp=='要素': 
        if t!='[]u8': continue
        kd=['var ka: [1][]u8','ka[0] = "old"']; f=f; x_='ka[0]'
        continue_=False
    fin={'&mut引数の先':'k','引数の欄':'h.a','グローバル':None,'ノードの欄':'n9.a','クロージャの外の変数':'k','自分の変数':'k','&mutの構造体の&mut':'k','要素':'ka[0]'}[kp]
    end=lk.format(fin) if fin else f'if let Some(q8) = gk {{ {lk.format("q8")} }}'
    if P is None: L=ini+ov+kd+bd2+[end]
    else:
        ps=P.format(t=t); extra=''; 
        if no: ps+=', old: Shared<ND>'; A=A+', old'
        if ov: ps+=', o1: &[]u8' if t=='&[]u8' else ', o2: &E'; A=A+(', &o1' if t=='&[]u8' else ', &o2'); bd2=[b.replace('&o1','o1').replace('&o2','o2') for b in bd2]
        f+=f'fn go({ps}) {{ '+'\n '.join(bd2)+' }\n'; L=ini+ov+kd+[f'go({A})',end]
    put(f'元に戻す しまう所={kp} しまう物={sr} 間の={rd}',f+main(L),rd=='読まない')
# 34. what is known (the variant, None, empty, how many, a bound, that there is a value) and what takes it away
KN={'変わり種':('OE','O0','match x {{ O0 => {{ {b}\n {u} }}\n O1(q) => {{ }} }}','O1(OM2(3))','own'),'None':('Option<OM2>','None','match x {{ None => {{ {b}\n {u} }}\n Some(q) => {{ }} }}','Some(OM2(3))','own'),'if letのelse':('Option<OM2>','None','if let Some(q) = x {{ }} else {{ {b}\n {u} }}','Some(OM2(3))','own'),
 '数の変わり種':('E','P("ab")','if let P(w) = x {{ {b}\n {u} }}','N(4096)','plain'),'refで見た変わり種':('Q','A(z2)','if let A(ref w) = x {{ {b}\n see(w[..]) }}','B(9)','ref'),'空でない':('[..3][]u8','l2()','if x.len > 0 {{ {b}\n see(x[0]) }}','[]','list'),'数の上':('usize','1','if x < 2 {{ {b}\n print("{{z2[x]}} ") }}','200','num'),'空':('[..3][]u8','[]','if x.len == 0 {{ {b}\n x.push("a")\n see(x[0]) }}','l2()','list'),'値がある':('Option<OM2>','Some(OM2(1))','if let Some(ref q) = x {{ {b}\n print("{{q.n}} ") }}','None','ref')}
for k,by,wh in itertools.product(KN,['じか','関数','クロージャ','&mutの名前','構造体の欄','replace','別の関数の先','片付け','next','表','ループの次の回'],['1つ','構造体の中']):
    ty,v,sh,v2,kd=KN[k]; X='x' if wh=='1つ' else 'h.x'
    f=H+f'own struct OM2 {{ n: u8 }} drop d2\nfn d2(o: OM2) {{ let OM2(n) = o\n print("d{{n}} ") }}\nenum OE {{ O0, O1(OM2) }}\nfn l2() -> [..3][]u8 {{ var l: [..3][]u8 = []\n l.push("ab")\n l.push("cd")\n return l }}\nfn ch(p: &mut {ty}) {{ p.* = {v2} }}\nfn ch2(p: &mut {ty}) {{ ch(p) }}\nlet tc: [1]fn(&mut {ty}) = [ch]\nown struct DC {{ p: &mut {ty} }} drop dc\nfn dc(d: DC) {{ let DC(p) = d\n p.* = {v2} }}\nstruct IC {{ p: &mut {ty}, n: u8 }} next nc\nfn nc(i: &mut IC) -> Option<u8> {{ if i.n == 1 {{ return None }}\n i.n = 1\n i.p.* = {v2}\n return Some(1) }}\nstruct FX {{ p: &mut {ty} }}\nfn cx(q: FX) {{ q.p.* = {v2} }}\n'
    ho='own ' if kd=='own' or k=='値がある' else ''
    if wh!='1つ': f+=f'struct HX {{ x: {ty}, n: u8 }}\n'
    b={'じか':f'{X} = {v2}','関数':f'ch(&mut {X})','クロージャ':f'run(|| {{ {X} = {v2} }})','&mutの名前':f'let p = &mut {X}\n p.* = {v2}','構造体の欄':f'cx(FX(&mut {X}))','replace':f'let was = replace(&mut {X}, {v2})','別の関数の先':f'ch2(&mut {X})','片付け':f'if true {{ let d = DC(&mut {X}) }}','next':f'for z9 in IC(&mut {X}, 0) {{ }}','表':f'tc[0](&mut {X})','ループの次の回':None}[by]
    s=sh.replace(' x ',f' {X} ').replace(' x.',f' {X}.').replace('z2[x]',f'z2[{X}]').replace('(x[',f'({X}[').replace('= x ',f'= {X} ')
    u='print("e ")' if kd!='plain' else 'see(w)'
    if b is None:
        if kd in('own','ref','plain'): continue
        body=s.format(b='print("t ")',u=u); body='var j = 0\n while j < 2 { j += 1\n '+body+f'\n {X} = {v2} }}'
    else: body=s.format(b=b,u=u)
    ini=[f'var {"x" if wh=="1つ" else "h"}'+(f': {ty} = {v}' if wh=='1つ' else f' = HX({v}, 1)')]
    put(f'覚えた事={k} 崩し方={by} 場所={wh}',f+main(ini+[body]),k in('変わり種','None','if letのelse','数の変わり種','数の上','空'))
# 35. a function kept somewhere: where it is, who calls it, and what it does to a global while something is held or known
FL={'変数':('fn cl(f: fn()) { f() }','let c = ACT','cl(c)','c()'),'欄':('fn cl(s: FF) { s.f() }','let c = FF(ACT, 1)','cl(c)','c.f()'),'参照の先':('fn cl(s: &FF) { s.f() }','let c = FF(ACT, 1)','cl(&c)','c.f()'),'&mutの先':('fn cl(s: &mut FF) { s.f() }','var c = FF(ACT, 1)','cl(&mut c)','c.f()'),'&mutの先へ入れる':('fn pt(s: &mut FF) { s.f = ACT }\nfn cl(s: &FF) { s.f() }','var c = FF(nop, 1)\n pt(&mut c)','cl(&c)','c.f()'),
'参照の中の参照':('struct FR { t: &FF, n: u8 }\nfn cl(s: &FR) { s.t.f() }','let c0 = FF(ACT, 1)\n let c = FR(&c0, 1)','cl(&c)','c.t.f()'),'スライスの中':('fn cl(s: []fn()) { s[1]() }','var c: [2]fn() = CC','cl(c[..])','c[1]()'),'Optionの中':('fn cl(o: Option<fn()>) { if let Some(f) = o { f() } }','let c: Option<fn()> = Some(ACT)','cl(c)','if let Some(f) = c { f() }'),'グローバル':('var gc: FF = FF(nop, 1)\nfn cl() { gc.f() }','gc = FF(ACT, 1)','cl()','gc.f()'),
'グローバルの表':('let gt: [1]FF = [FF(ACT, 1)]\nfn cl() { gt[0].f() }','','cl()','gt[0].f()'),'ノードの欄':('struct FN { f: fn(), n: u8 } new unsafe tree\nfn cl(s: Shared<FN>) { s.f() }','let c = new FN(ACT, 1)','cl(c)','c.f()'),'結果':('fn gv(k: u8) -> fn() { return ACT }\nfn cl(k: u8) { let f = gv(k)\n f() }','','cl(1)','let f7 = gv(1)\n f7()'),'参照ごしの結果':('fn gv(s: &FF) -> fn() { return s.f }\nfn cl(s: &FF) { let f = gv(s)\n f() }','let c = FF(ACT, 1)','cl(&c)','let f7 = gv(&c)\n f7()'),
'持ち主の欄':('own struct FD { f: fn() } drop fdd\nfn fdd(d: FD) { let FD(f) = d\n f() }\nfn cl(k: u8) { let d = FD(ACT) }','','cl(1)','if true { let d = FD(ACT) }'),'持ち主の中の参照':('own struct FD { s: &FF } drop fdd\nfn fdd(d: FD) { let FD(s) = d\n s.f() }\nfn cl(s: &FF) { let d = FD(s) }','let c = FF(ACT, 1)','cl(&c)','if true { let d = FD(&c) }'),'nextの中':('struct FI { f: fn(), n: u8 } next fnx\nfn fnx(i: &mut FI) -> Option<u8> { if i.n == 1 { return None }\n i.n = 1\n i.f()\n return Some(1) }\nfn cl(k: u8) { for z9 in FI(ACT, 0) { } }','','cl(1)','for z9 in FI(ACT, 0) { }'),'クロージャに渡す':('fn gg(f: &fn(fn()), g: fn()) { f(g) }\nfn cl(k: u8) { gg(|q| { q() }, ACT) }','','cl(1)','gg(|q| { q() }, ACT)')}
AC={'enumを替える':('var ge: Q','ge = B(9)','ge = A(z2)','if let A(ref w) = ge {','see(w[..]) }'),'リストを空にする':('var gl: [..4]u8','gl.clear()','gl.push(7)\n gl.push(7)','let i = gl.len - 1','print("{gl[i]} ")'),'リストを見ている間に消す':('var gl: [..4]u8','gl.clear()','gl.push(7)\n gl.push(7)','for v in &gl {','print("{v.*} ") }'),'印の中で作ってしまう':('var gn: Option<Shared<ND>>','let m = mark()\n gn = Some(new ND(z2, "in", None))\n arena.back(m)','gn = Some(new ND(z2, "g", None))','','let z = new ND(y4, "z", None)\n if let Some(r) = gn { see(r.line[..]) }'),
'アリーナを作り直す':('','trees = unsafe { arena.new(&mut room) }','','let n = new ND(z2, "n", None)','let z = new ND(y4, "z", None)\n see(n.line[..])'),'配列を替える':('var ga: [2]u8','ga = z1','ga = z2','let w = &ga','see(w[..])'),'番号を変える':('var gi: usize','gi = 200','gi = 1','if gi < 2 {','print("{z2[gi]} ") }'),'見る':('var ga: [2]u8','see(ga[..])','ga = z2','let w = &mut ga','w[0] = 9'),'持ち主を入れる':('var go9: Option<O>','go9 = Some(O(3))','','if let Some(ref q) = go9 { print("some ") } else {','print("none ") }')}
for l,by,ac in itertools.product(FL,['その場','呼ばれた関数','クロージャ','互いに呼ぶ関数'],AC):
    d,mk,c1,c2=FL[l]; gd,do,ini0,o,u=AC[ac]
    f=H+AR+(gd+'\n' if gd else '')+f'fn act() {{ {do} }}\nfn nop() {{ }}\nstruct FF {{ f: fn(), n: u8 }}\n'+d.replace('ACT','act')+'\nlet CC: [2]fn() = [act, act]\n'.replace('CC','c0t')
    mk=mk.replace('ACT','act').replace('CC','c0t'); c2=c2.replace('ACT','act')
    e={'その場':c2,'呼ばれた関数':c1,'クロージャ':f'run(|| {{ {c2} }})','互いに呼ぶ関数':None}[by]
    if e is None: continue
    ini=['trees = unsafe { arena.new(&mut room) }']+([ini0] if ini0 else [])+([mk] if mk else [])
    n=f'関数の置き場所={l} だれが={by} する事={ac}'
    put(n,f+main(ini+([o] if o else [])+[e,u]),0)
    put(n,f+main(ini+([o] if o else [])+([u.rstrip('} ')+(' }' if False else ''),e+' }'] if o.endswith('{') and u.endswith(' }') and ac!='印の中で作ってしまう' else [u,e])),1)
# 36. what a bool (or a number) says of another variable: that it has a value; and what changes the bool only
SY={'スライス':('[]u8','"abc"','see(y)',''),'持ち主':('O','O(3)','let k9 = y',''),'配列':('[2]u8','z2','see(y[..])',''),'スライスのある構造体':('S','S("abc", 1)','see(y.s)',''),'enum':('E','P("abc")','if let P(w8) = y { see(w8) }',''),'スライスの配列':('[2][]u8','aa()','see(y[1])',''),'持ち主のある構造体':('SO','SO(O(3), 1)','let k9 = y',''),'持ち主のOption':('Option<O>','Some(O(3))','let k9 = y',''),'スライスのOption':('Option<[]u8>','Some("abc")','if let Some(w8) = y { see(w8) }','')}
SX={'欄でない変数':('var x = {f}','x'),'数':('var x: u8 = {f}','x'),'構造体の欄':('var hx = HX({f}, 1)','hx.b'),'グローバル':('gx = {f}','gx'),'配列の要素':('var ax: [2]BT\n ax[0] = {f}\n ax[1] = {f}','ax[1]')}
SC={'替えない':'','じか':'{x} = {t}','関数が&mutで':'on(&mut {x})','クロージャ':'run(|| {{ {x} = {t} }})','replace':'let w9 = replace(&mut {x}, {t})','&mutの名前':'let p9 = &mut {x}\n p9.* = {t}','&mutの欄':'onx(HP(&mut {x}))','逆にする':'{x} = !{x}','別のboolから写す':'let b8 = {t}\n {x} = b8','関数の結果':'{x} = tr()',
 '参照がくれる&mut':'gp(&mut {x}).* = {t}','ループの中で':'var j = 0\n while j < 2 {{ j += 1\n {x} = {t} }}','片方の道だけ':'if !c0() {{ {x} = {t} }}','持ち主の片付け':'if true {{ let o9 = HO(&mut {x}) }}','nextの中':'for i in IT(&mut {x}, 0) {{ }}','構造体を丸ごと':None,'交換':'var b7 = {t}\n let w9 = replace(&mut {x}, b7)','値の方を無くす':None}
for y,x,c,q in itertools.product(SY,SX,SC,['if','elseの側','whileの条件','andの後','別の名前に写して']):
    ty,v,use,pre=SY[y]; mk,X=SX[x]; num=x=='数'
    if num and (q in('elseの側','andの後') or c=='逆にする'): continue
    if q!='if' and (x in('グローバル','配列の要素') or c not in('替えない','じか','関数が&mutで','クロージャ','&mutの名前')): continue
    F_,T_,bt=('0','1','u8') if num else ('false','true','bool'); neg=q=='elseの側'
    if neg: F_,T_=T_,F_
    if c=='構造体を丸ごと':
        if x!='構造体の欄': continue
        ch=f'hx = HX({T_}, 2)'
    elif c=='値の方を無くす':
        if '持ち主' not in y: continue
        ch='if !c0() { let k7 = y }' if False else f'if {X} {{ let k7 = y }}' if not num else 'if x != 0 { let k7 = y }'
    else: ch=SC[c].format(x=X,t=T_)
    cond=f'{X} != 0' if num else X
    A={'if':f'if {cond} {{ {use} }}','elseの側':f'if {X} {{ }} else {{ {use} }}','whileの条件':f'while {cond} {{ {use}\n break }}','andの後':f'if {X} && c1() {{ {use} }}','別の名前に写して':f'let x3 = {X}\n if x3{" != 0" if num else ""} {{ {use} }}'}[q]
    f=H+pre+f'var room9: [2]u8\nfn c0() -> bool {{ return room9[1] == 77 }}\nfn c1() -> bool {{ return room9[1] == 0 }}\nfn tr() -> {bt} {{ return {T_} }}\nfn on(b: &mut {bt}) {{ b.* = {T_} }}\n'
    if x=='構造体の欄': f+=f'struct HX {{ b: {bt}, n: u8 }}\n'
    if x=='グローバル': f+=f'var gx: {bt}\n'
    if c=='&mutの欄': f+=f'struct HP {{ b: &mut {bt} }}\nfn onx(p: HP) {{ p.b.* = {T_} }}\n'
    if c=='参照がくれる&mut': f+=f'fn gp(b: &mut {bt}) -> &mut {bt} {{ return b }}\n'
    if c=='持ち主の片付け': f+=f'own struct HO {{ b: &mut {bt} }} drop fho\nfn fho(o: HO) {{ let HO(b) = o\n b.* = {T_} }}\n'
    if c=='nextの中': f+=f'struct IT {{ b: &mut {bt}, i: u8 }} next nx9\nfn nx9(t: &mut IT) -> Option<u8> {{ t.b.* = {T_}\n if t.i > 0 {{ return None }}\n t.i += 1\n return Some(1) }}\n'
    if y=='スライスの配列': f+='fn aa() -> [2][]u8 { var a: [2][]u8\n a[0] = "ab"\n a[1] = "cd"\n return a }\n'
    if y=='持ち主のある構造体': f+='struct SO { o: O, n: u8 }\n'
    ini=(['trees = unsafe { arena.new(&mut room) }'] if pre else [])+(['var a9 = z2'] if y=='&mut' else [])
    mk=mk.replace('BT',bt); L=ini+[f'var y: {ty}',mk.format(f=F_),f'if c0() {{ y = {v}\n {X} = {T_} }}']
    n=f'boolが覚える 値={y} boolの場所={x} 替え方={c} 尋ね方={q}'
    put(n,f+main(L+([ch] if ch else [])+[A]),c=='替えない')
    if c in('じか','関数が&mutで','値の方を無くす'):  # the way on which there is a value
        put(n+' 値のある道',f+main(ini+[f'var y: {ty}',mk.format(f=F_),f'if c1() {{ y = {v}\n {X} = {T_} }}']+([ch] if ch else [])+[A]),1)
# 37. how a function ends (comes back, not at all, early) x what it leaves broken x where it reads it itself
EN={'返る':'','panic':'panic("x")','終わらないloop':'loop { }','途中でreturn':None,'panicする関数を呼ぶ':'stop()','whileで終わらない':'while true { }','片方の道だけpanic':'if c1() { panic("y") }'}
KW={ # where: parameters, arguments, what the caller makes, the place, whether it may be None
 'ノードの引数':('z: Shared<NK>','q',['let q = new NK({v})'],'z.a'),'ノードの引数2つ':('z: Shared<NK>, y9: Shared<NK>','q, q',['let q = new NK({v})'],'z.a'),
 '&mutの引数':('k: &mut {t}','&mut q',['var q: {t} = {v}'],'k.*'),'構造体への&mut':('h: &mut HK','&mut q',['var q = HK({v}, 1)'],'h.a'),'グローバル':('i9: u8','1',['gk = {v}'],'gk'),'ノードへの&':('z: &Shared<NK>','&q',['let q = new NK({v})'],'z.a'),
 '構造体の中のノード':('w: HN','HN(q, 1)',['let q = new NK({v})'],'w.s.a'),'自分の変数':('i9: u8','1',[],'k1'),'クロージャの外の変数':(None,None,['var q: {t} = {v}'],'q'),'スライスの&mut':('k: []mut {t}','&mut q[..]',['var q: [2]{t}','q[0] = {v}','q[1] = {v}'],'k[1]')}
BR={'印の間のノード':('Shared<ND>',['{{ let m = mark()\n {x} = {S}(new ND(z2, "v", None)) }}','let g9 = new ND(y4, "g", None)'],AR),
 '持ち主が持つ印の間のノード':('Shared<ND>',['if true {{ let m = MO(mark(), 1)\n {x} = {S}(new ND(z2, "v", None)) }}','let g9 = new ND(y4, "g", None)'],AR),
 '関数が印の中で作る':('Shared<ND>',['if true {{ let m = mark()\n mk9(&mut {x}) }}','let g9 = new ND(y4, "g", None)'],AR),
 'ブロックの中の配列':('[]u8',['if true {{ var b = z2\n {x} = {S}(b[..]) }}','let g9 = dirty()'],''),
 'リストの要素':('[]u8',['var l: [..3][]u8 = []\n l.push("ab")','{x} = {S}(l[0])','l.clear()'],''),
 'リストの範囲':('[]u8',['var l: [..4]u8 = []\n l.push(4)','{x} = {S}(l[..])','l.clear()\n l.push(9)'],''),
 'アリーナの作り直し':('Shared<ND>',['trees = unsafe {{ arena.new(&mut room) }}','let g9 = new ND(y4, "g", None)'],AR)}
for kw,br,en,rd in itertools.product(KW,BR,EN,['関数の中でじかに','別の名前で','写してから','別の関数で','呼んだ側で','読まない','終わりの後ろの片付け']):
    ps,ar,mk,x=KW[kw]; t,st,pre=BR[br]; node=t[0]=='S'; ot=f'Option<{t}>'
    if kw=='自分の変数' and rd in('呼んだ側で','別の名前で'): continue
    if rd=='別の名前で' and kw not in('ノードの引数2つ','クロージャの外の変数'): continue
    look=lambda p: f'if let Some(q8) = {p} {{ see(q8{".line[..]" if node else ""}) }}'
    v='None'
    r={'関数の中でじかに':look(x),'別の名前で':look('y9.a' if kw=='ノードの引数2つ' else x),'写してから':f'let c9 = {x}\n '+look('c9'),'別の関数で':f'rk({x})','呼んだ側で':'','読まない':'','終わりの後ろの片付け':''}[rd]
    if rd=='別の名前で' and kw!='ノードの引数2つ': continue
    e=EN[en]; af=''
    if en=='途中でreturn': r=(r+'\n ' if r else '')+'if c1() { return }'; e=f'{x} = None'
    if en=='返る' and rd in('関数の中でじかに','写してから','別の関数で') : e=f'{x} = None'
    f=H+(pre or AR)+f'var room9: [2]u8\nfn c1() -> bool {{ return room9[1] == 0 }}\nfn stop() {{ panic("s") }}\nfn dirty() -> u8 {{ var b: [24]u8\n b[3] = 85\n return b[2] }}\nfn rk(v: {ot}) {{ {look("v")} }}\nstruct NK {{ a: {ot} }} new unsafe tree\nstruct HK {{ a: {ot}, n: u8 }}\nstruct HN {{ s: Shared<NK>, n: u8 }}\nown struct MO {{ m: arena.Mark, n: u8 }} drop fmo\nfn fmo(o: MO) {{ let MO(m, n) = o }}\nfn mk9(p: &mut {ot}) {{ p.* = Some(new ND(z2, "v", None)) }}\nown struct RD {{ v: &{ot} }} drop frd\nfn frd(o: RD) {{ let RD(v) = o\n {look("v.*")} }}\n'.replace('Some(new ND','Some(new ND')
    if not node: f=f.replace(f'fn mk9(p: &mut {ot}) {{ p.* = Some(new ND(z2, "v", None)) }}\n','')
    if kw=='グローバル': f+=f'var gk: {ot}\n'
    bd=[s_.format(x=x,S='Some') for s_ in st]
    if br=='アリーナの作り直し': bd=[f'{x} = Some(new ND(z2, "v", None))']+bd
    if kw=='自分の変数': bd=[f'var k1: {ot} = None']+bd
    if rd=='終わりの後ろの片付け':
        if kw in('グローバル','クロージャの外の変数') or en=='途中でreturn': continue
        bd=[bd[0]]+[f'let o9 = RD(&{x})']+bd[1:] if kw=='自分の変数' else [f'let o9 = RD(&{x})']+bd
    bd=[b for b in bd+[r,e] if b]
    ini=['trees = unsafe { arena.new(&mut room) }']+[m.format(t=ot,v=v) for m in mk]
    end={'ノードの引数':look('q.a'),'ノードの引数2つ':look('q.a'),'&mutの引数':look('q'),'構造体への&mut':look('q.a'),'グローバル':look('gk'),'ノードへの&':look('q.a'),'構造体の中のノード':look('q.a'),'自分の変数':'','クロージャの外の変数':look('q'),'スライスの&mut':look('q[1]')}[kw] if rd=='呼んだ側で' else ''
    if kw=='クロージャの外の変数': L=ini+['run(|| { '+'\n '.join(bd)+' })',end]
    else: f+=f'fn go({ps.format(t=ot)}) {{ '+'\n '.join(bd)+' }\n'; L=ini+[f'go({ar})',end]
    put(f'関数の終わり方={en} しまう所={kw} 壊れる訳={br} 読む={rd}',f+main([l for l in L if l]),rd=='読まない')
# 38. a node that a parameter leads to (as it is, behind every kind of reference, in a list), and in the function it goes: the arena begins again, or a mark is given back that came as well
RP={'Shared':('z: Shared<N>','q','z'),'&Shared':('z: &Shared<N>','&q','z.*'),'&mut Shared':('z: &mut Shared<N>','&mut q','z.*'),'構造体':('z: HN','HN(q, 1)','z.s'),'&構造体':('z: &HN','&h','z.s'),'&mut構造体':('z: &mut HN','&mut h','z.s'),'スライス':('z: []Shared<N>','a[..]','z[1]'),'書けるスライス':('z: []mut Shared<N>','&mut a[..]','z[1]'),'&リスト':('z: &[..3]Shared<N>','&a','z[1]'),'リスト':('z: [..3]Shared<N>','a','z[1]'),
 '構造体の中の&':('z: RN','RN(&q, 1)','z.r.*'),'&構造体の中の&':('z: &RN','&r','z.r.*'),'&&':('z: & &Shared<N>','&p','z.*.*'),'Option':('z: Option<Shared<N>>','Some(q)','?z'),'&Option':('z: &Option<Shared<N>>','&o','?z.*'),'Optionの中の&':('z: Option<&Shared<N>>','Some(&q)','?*z'),'持ち主の中':('z: ON','ON(q)','z.s'),'&持ち主':('z: &ON','&w','z.s'),'ノードの先':('z: Shared<N>','q','?z.o'),'&の先のノードの先':('z: &Shared<N>','&q','?z.*.o'),'クロージャの外の変数':(None,None,'q'),'グローバル':('z: u8','1','?gn')}
for k,rd,by in itertools.product(RP,['行','&で渡す','名前','関数','for','結果で返す','持ち主の片付け'],['作り直す','関数が作り直す','クロージャが作り直す','片付けが作り直す','replaceで作り直す','もらった印を戻す','もらった印を片付けが戻す','もらった印を関数に渡す']):
    ps,ar,x=RP[k]; mk='印' in by; X=x if x[0]!='?' else 'k9'
    dn={'作り直す':'trees = unsafe { arena.new(&mut room) }','関数が作り直す':'again()','クロージャが作り直す':'run(|| { trees = unsafe { arena.new(&mut room) } })','片付けが作り直す':'if true { let o8 = OA(1) }','replaceで作り直す':'let t8 = replace(&mut trees, unsafe { arena.new(&mut room) })','もらった印を戻す':'if true { let m9 = m }','もらった印を片付けが戻す':'if true { let m9 = MO(m, 1) }','もらった印を関数に渡す':'eat(m)'}[by]
    if mk and k in('クロージャの外の変数',) and by!='もらった印を戻す': continue
    us={'行':f'see({X}.line[..])','&で渡す':f'sr(&{X})' if '.*' not in X and X!='k9' and '[' not in X else None,'名前':f'let c = {X}\n see(c.line[..])','関数':f'sh({X})','for':f'for i in {X}.line {{ print("{{i}} ") }}','結果で返す':None,'持ち主の片付け':None}[rd]
    if rd=='持ち主の片付け':
        if k not in('&Shared','Shared','&構造体'): continue
    elif us is None and rd!='結果で返す': continue
    if rd=='結果で返す' and (x[0]=='?' or ps is None): continue
    if x[0]=='?' and us: us='if let Some(k9) = '+('z' if x=='?*z' else x[1:])+' { '+(us.replace('k9','k9.*') if x=='?*z' else us)+' }'
    f=H+AR.replace('struct ND {','struct ND0 {').split('struct ND0')[0]+'struct N { line: [2]u8, o: Option<Shared<N>> } new unsafe tree\nfn mark() -> arena.Mark { return unsafe { arena.mark(&mut trees) } }\nstruct HN { s: Shared<N>, n: u8 }\nstruct RN { r: &Shared<N>, n: u8 }\nown struct ON { s: Shared<N> } drop fon\nfn fon(o: ON) { let ON(s) = o }\nown struct OA { n: u8 } drop foa\nfn foa(o: OA) { let OA(n) = o\n trees = unsafe { arena.new(&mut room) } }\nown struct MO { m: arena.Mark, n: u8 } drop fmo\nfn fmo(o: MO) { let MO(m, n) = o }\nfn again() { trees = unsafe { arena.new(&mut room) } }\nfn eat(m: arena.Mark) { }\nfn sh(s: Shared<N>) { see(s.line[..]) }\nfn sr(s: &Shared<N>) { see(s.line[..]) }\nvar gn: Option<Shared<N>>\nown struct LS { s: Shared<N> } drop fls\nfn fls(o: LS) { let LS(s) = o\n see(s.line[..]) }\n'
    ini=['trees = unsafe { arena.new(&mut room) }']+(['let m = mark()'] if mk else [])+['var q = new N(z2, Some(new N(z2, None)))']
    if '構造体' in k or k=='構造体': ini+=['var h = HN(q, 1)','let r = RN(&q, 1)'] if '中の' in k else ['var h = HN(q, 1)']
    if 'リスト' in k or 'スライス' in k: ini+=['var a: [..3]Shared<N> = []','a.push(q)','a.push(q)']
    if k=='&Option': ini+=['let o = Some(q)']
    if k=='&&': ini+=['let p = &q']
    if k=='&持ち主': ini+=['let w = ON(q)']
    if k=='グローバル': ini+=['gn = Some(q)']
    g9='let g = new N(y4, None)'
    if rd=='結果で返す': bd=[dn,g9,f'return {X}']; bb=[f'return {X}']; rt=' -> Shared<N>'
    elif rd=='持ち主の片付け': bd=[f'let l9 = LS({X})',dn,g9]; bb=[f'if true {{ let l9 = LS({X}) }}',dn,g9]; rt=''
    else: bd=[dn,g9,us]; bb=[us.replace('let c =','let c0 =').replace('(c.','(c0.'),dn,g9]; rt=''
    n=f'引数の先のノード 渡し方={k} 無くし方={by} 読み方={rd}'
    if ps is None:
        put(n,f+main(ini+['run(|| { '+'\n '.join(bd)+' })']),0); put(n,f+main(ini+['run(|| { '+'\n '.join(bb)+' })']),1); continue
    if mk: ps+=', m: arena.Mark'; ar+=', m'
    call=f'go({ar})' if rd!='結果で返す' else f'see(go({ar}).line[..])'
    put(n,f+f'fn go({ps}){rt} {{ '+'\n '.join(bd)+' }\n'+main(ini+[call]),0)
    if rd=='結果で返す' and mk: continue
    put(n,f+f'fn go({ps}){rt} {{ '+'\n '.join(bb)+' }\n'+main(ini+[call]),1)
# 39. a view of the caller is handed on; the function that gets it changes what it leads to, looks, and never comes back (or does): how deep, what it is, who changes, how it ends
HV={'enumの中':('var g: Q','g = A(z2)','match g {{ A(ref l) => {{ {b} }}\n B(_) => {{ }} }}','l[..]','g = B(21845)'),'リストの範囲':('var g: [..4]u8','g.push(7)','{b}','g[..]','g.clear()\n g.push(9)'),'途中までのリスト':('var g: [..4]u8','g.push(7)\n g.push(8)','{b}','g[..1]','g = []\n g.push(9)'),
 '配列':('var g: [2]u8','g = z2','{b}','g[..]','g[0] = 9'),'Optionの中':('var g: Option<[2]u8>','g = Some(z2)','if let Some(ref l) = g {{ {b} }}','l[..]','g = None\n dirty()'),'構造体のスライス':('var g: S','g = S(z2[..], 1)','{b}','g.s','g.s = "ab"'),'構造体の中のenum':('struct GE { q: Q, n: u8 }\nvar g: GE','g = GE(A(z2), 1)','match g.q {{ A(ref l) => {{ {b} }}\n B(_) => {{ }} }}','l[..]','g.q = B(21845)')}
HC={'じか':'{c}','別の関数':'chg()','クロージャ':'run(|| {{ {c} }})','片付け':'if true {{ let o = CO(1) }}','関数の値':'let f9: fn() = chg\n f9()','もらった関数':'k9()','&mutで':None}
for v,by,dp,en,wh in itertools.product(HV,HC,['じかに呼ぶ','間の関数','間の関数2つ','間のクロージャ','間の関数が条件で','関数の値で呼ぶ','表で呼ぶ','欄の関数を呼ぶ','間の片付け'],['返る','panicで-> !','loopで-> !','-> !の関数を呼んで-> !','返ると書いてpanic','輪の中で読む'],['渡した物','写した物','構造体に入れた物']):
    gd,ini,op,arg,chg=HV[v]; never='-> !' in en
    if by=='&mutで': continue
    if wh!='渡した物' and (by not in('じか','別の関数') or dp not in('じかに呼ぶ','間の関数')): continue
    if by not in('じか','別の関数') and dp not in('じかに呼ぶ','間の関数'): continue
    if by=='もらった関数' and dp!='じかに呼ぶ' : continue
    c=HC[by].format(c=chg); rt=' -> !' if never else ''
    use={'渡した物':'see(s)','写した物':'let t = s\n see(t)','構造体に入れた物':'see(h.s)'}[wh]; pre=f'let h = S(s, 1)' if wh=='構造体に入れた物' else ''
    body=[pre,c,use,{'返る':'','panicで-> !':'panic("x")','loopで-> !':'loop { }','-> !の関数を呼んで-> !':'stop()','返ると書いてpanic':'panic("y")','輪の中で読む':''}[en]]
    if en=='輪の中で読む': body=[pre,f'var i9 = 0\n while i9 < 2 {{ i9 += 1\n {use}\n {c} }}']
    kp=', k9: fn()' if by=='もらった関数' else ''; ka=', chg' if kp else ''
    f=H+f'{gd}\nfn dirty() -> u8 {{ var b: [24]u8\n b[3] = 85\n return b[2] }}\nfn stop() -> ! {{ panic("s") }}\nfn chg() {{ {chg} }}\nown struct CO {{ n: u8 }} drop fco\nfn fco(o: CO) {{ let CO(n) = o\n {chg} }}\nfn q(s: []u8{kp}){rt} {{ '+'\n '.join(b for b in body if b)+' }\n'
    if dp in('関数の値で呼ぶ','表で呼ぶ','欄の関数を呼ぶ') and never: continue
    call={'じかに呼ぶ':f'q({arg}{ka})','間の関数':f'p({arg})','間の関数2つ':f'p2({arg})','間のクロージャ':f'run(|| {{ q({arg}) }})','間の関数が条件で':f'pb({arg}, true)','関数の値で呼ぶ':f'let f8: fn([]u8) = q\n f8({arg})','表で呼ぶ':f'tb[1]({arg})','欄の関数を呼ぶ':f'let h8 = HF(q, 1)\n h8.f({arg})','間の片付け':f'if true {{ let o7 = VO({arg}) }}'}[dp]
    if dp in('間の関数','間の関数2つ'): f+=f'fn p(s: []u8) {{ q(s) }}\n'
    if dp=='間の関数2つ': f+='fn p2(s: []u8) { p(s) }\n'
    if dp=='間の関数が条件で': f+='fn pb(s: []u8, b: bool) { if b { q(s) } }\n'
    if dp=='表で呼ぶ': f+='fn nq(s: []u8) { }\nlet tb: [2]fn([]u8) = [nq, q]\n'
    if dp=='欄の関数を呼ぶ': f+='struct HF { f: fn([]u8), n: u8 }\n'
    if dp=='間の片付け': f+='own struct VO { s: []u8 } drop fvo\nfn fvo(o: VO) { let VO(s) = o\n q(s) }\n'
    n=f'渡した物を替えて読む 物={v} だれが={by} 深さ={dp} 終わり方={en} 読む物={wh}'
    put(n,f+main([ini,op.format(b=call)]),0)
    if en!='輪の中で読む': put(n,f.replace(c+'\n '+use,use+'\n '+c)+main([ini,op.format(b=call)]),1)
# 40. a closure (or a function) that gets a closure and calls it while something is looked at: which parameter, what kind, how many things from outside, how deep
HK4={'1つ目':('f: &fn(&fn())','f({K})','|k| {{ {b} }}'),'2つ目':('f: &fn(u8, &fn())','f(1, {K})','|n, k| {{ {b} }}'),'3つ目':('f: &fn(u8, []u8, &fn())','f(1, "ab", {K})','|n, s, k| {{ {b} }}'),'2つのうち2つ目':('f: &fn(&fn(), &fn())','f(&nop, {K})','|j, k| {{ {b} }}'),'2つのうち1つ目':('f: &fn(&fn(), &fn())','f({K}, &nop)','|k, j| {{ {b} }}'),
 '関数の値':('f: &fn(fn())','f(act)','|k| {{ {b} }}'),'結果を返す':('f: &fn(&fn() -> u8) -> u8','let r = f({K8})','|k| {{ {b}\n return 1 }}'),'欄を持つ構造体':('f: &fn(&FF)','f(&FF(act, 1))','|k| {{ {b} }}'),'数をもらう':('f: &fn(&fn(u8))','f({K1})','|k| {{ {b} }}')}
for h,ac,out_,dp in itertools.product(HK4,['enumを替える','リストを空にする','リストを見ている間に空にする','配列を替える','印の中で作ってしまう','アリーナを作り直す','Optionを空にする'],[0,1,2],['じか','間の関数で','中のクロージャで','もう1つ渡す','変数に入れて','ループの中で','whileの条件で','引数の中で']):
    gd={'リストを見ている間に空にする':'var gl: [..4]u8','アリーナを作り直す':'','Optionを空にする':'var go: Option<[2]u8>','印の中で作ってしまう':'var gn: Option<Shared<ND>>','enumを替える':'var ge: Q','リストを空にする':'var gl: [..4]u8','配列を替える':'var ga: [2]u8'}[ac]
    do={'リストを見ている間に空にする':'gl.clear()\n gl.push(9)','アリーナを作り直す':'trees = unsafe { arena.new(&mut room) }','Optionを空にする':'go = None','印の中で作ってしまう':'let m = mark()\n gn = Some(new ND(y4, "m", None))','enumを替える':'ge = B(9)','リストを空にする':'gl.clear()','配列を替える':'ga = z1'}[ac]
    i0={'リストを見ている間に空にする':'gl.push(7)\n gl.push(7)','アリーナを作り直す':'','Optionを空にする':'go = Some(z2)','印の中で作ってしまう':'','enumを替える':'ge = A(z2)','リストを空にする':'gl.push(7)\n gl.push(7)','配列を替える':'ga = z2'}[ac]
    pa,call,clo=HK4[h]; kc={'結果を返す':'let r9 = k()','欄を持つ構造体':'k.f()','数をもらう':'k(1)'}.get(h,'k()')
    use9={'リストを見ている間に空にする':('let w = gl[..]','see(w)'),'アリーナを作り直す':('let n9 = new ND(z2, "n", None)','let z9 = new ND(y4, "z", None)\n see(n9.line[..])'),'Optionを空にする':('if let Some(ref w) = go {','see(w[..]) }'),'印の中で作ってしまう':('','let z9 = new ND(y4, "z", None)\n if let Some(q9) = gn { see(q9.line[..]) }'),'enumを替える':('if let A(ref w) = ge {','see(w[..]) }'),'リストを空にする':('if gl.len > 1 {','print("{gl[1]} ") }'),'配列を替える':('let w = &ga','see(w[..])')}[ac]
    if dp in('間の関数で','もう1つ渡す') and h in('関数の値','欄を持つ構造体','数をもらう','結果を返す'): continue
    kc2={'じか':kc,'間の関数で':'k2(&k)','中のクロージャで':f'run(|| {{ {kc} }})','もう1つ渡す':'han2(|| { k() })','変数に入れて':None,'ループの中で':f'var j9 = 0\n while j9 < 2 {{ j9 += 1\n {kc} }}','whileの条件で':'while k3(&k) { }','引数の中で':'two9(1, k4(&k))'}[dp]
    if dp in('whileの条件で','引数の中で') and h in('関数の値','欄を持つ構造体','数をもらう','結果を返す'): continue
    if dp=='変数に入れて':
        if h!='関数の値': continue
        kc2='let k5 = k\n k5()'
    if out_ and dp not in('じか','間の関数で'): continue
    o_=['','let e1 = 1','let e1 = 1\n var e2 = z1'][out_]; lk=['','print("{e1} ")','print("{e1} ")\n e2[0] = 3'][out_]
    f=H+AR+(gd+'\n' if gd else '')+f'fn act() {{ {do} }}\nfn nop() {{ }}\nstruct FF {{ f: fn(), n: u8 }}\nfn act8() -> u8 {{ act()\n return 1 }}\nfn act1(n: u8) {{ act() }}\nfn k2(k: &fn()) {{ k() }}\nfn k3(k: &fn()) -> bool {{ k()\n return false }}\nfn k4(k: &fn()) -> u8 {{ k()\n return 1 }}\nfn two9(a: u8, b: u8) {{ }}\nfn han2(f: &fn()) {{ f() }}\n'
    f+=f'fn hand({pa}) {{ '+call.format(K='|| { act() }',K8='|| { return act8() }',K1='|n| { act1(n) }')+' }\n'
    for ok in(0,1):
        a,b=use9; b_=[lk,a,kc2,b] if not ok else [lk,a,b,kc2]
        if ok and b.endswith('}') and a.endswith('{'): b_=[lk,a,b[:-2],kc2+' }']
        put(f'もらったクロージャを呼ぶ 引数={h} する事={ac} 外の変数={out_} 呼び方={dp}',f+main([x for x in ['trees = unsafe { arena.new(&mut room) }',i0,o_,'hand('+clo.format(b='\n '.join(x for x in b_ if x))+')'] if x]),ok)
# 41. what the library gives a view of (its own room), and what else of the library writes there: print and list.print too
LV={'digits':'fmt.digits(123, {w})','long':'fmt.long(70000, {w})','one':"fmt.one('a', {w})",'fill':'fmt.fill("ab", {w})','yes':'fmt.yes(true)','end':'fmt.end(&mut a9, 1)','until':'str.until(a8[..], 66)','format':'format(&mut b6, "{123:{w}}")','自分の関数が返す':'mine()','最後の1文字だけ':'fmt.digits(123, {w})[1..]'}
LW={'printの数':'print("{77} ")','printの幅':'print("{77:5} ")','printの32ビット':'print("{70001 as u32} ")','printのbool':'print("{c1()} ")','printの文字':'print("{33 as u8 as char} ")' if 0 else 'print("{fmt.one(98, 3)} ")','printの文':'print("x ")','printの欄':'print("{h8.n} ")','format':'let t = format(&mut b7, "{77:5}")','同じ所へformat':'let t = format(&mut b6, "{77:5}")','digits':'let t = fmt.digits(45, 5)','long':'let t = fmt.long(71000, 0)','fill':'let t = fmt.fill("cd", 6)','one':'let t = fmt.one(98, 4)','関数の中のprint':'say()','クロージャの中のprint':'run(|| { print("{78} ") })','片付けの中のprint':'if true { let o = O(5) }','nextの中のprint':'for i in PI(0) { }','ループの中のprint':'for i in 0..2 { print("{i} ") }','表の関数のprint':'pt[0]()','ノードを作る':None,'a9を替える':'a9[0] = 9','a8を替える':'a8[0] = 66'}
for v,w,sh,kp in itertools.product(LV,LW,[0,5],['名前','構造体の欄','配列に写す','関数の引数','同じprintの中','関数の結果','クロージャの外の変数','2つ持つ','グローバル']):
    if LW[w] is None or (sh and v in('yes','end','until','自分の関数が返す')) or (w=='a9を替える' and v!='end') or (w=='a8を替える' and v!='until') or (w=='同じ所へformat' and v!='format'): continue
    if kp not in('名前','同じprintの中') and (sh or v not in('digits','long','fill','until')): continue
    e=LV[v].format(w=sh) if v!='format' else LV[v].replace('{w}',str(sh)).replace(':0}','}'); d=LW[w]
    f='use fmt\nuse str\n'+H+'struct HN8 { n: u8 }\nvar room9: [2]u8\nfn c1() -> bool { return room9[1] == 0 }\nfn say() { print("{79} ") }\nlet pt: [1]fn() = [say]\nstruct PI { i: u8 } next npi\nfn npi(p: &mut PI) -> Option<u8> { print("{80} ")\n if p.i > 0 { return None }\n p.i += 1\n return Some(1) }\nfn mine() -> []u8 from static { return fmt.digits(321, 0) }\nfn pass(s: []u8) -> []u8 { return s }\nfn use9(s: []u8) { '+(d if 'a9' not in d and 'a8' not in d and 'h8' not in d and 'b7' not in d and 'b6' not in d else '')+'\n print("{s}") }\n'+('var gs9: []u8\n' if kp=='グローバル' else '')
    if v=='自分の関数が返す' and False: continue
    ini=['var b7: [20]u8','var b6: [20]u8','var a9: [4]u8','a9[0] = 65','var a8: [3]u8','a8[0] = 65\n a8[1] = 66','let h8 = HN8(5)']
    look='print("{s}")'
    B={'名前':[f'let s = {e}',d,look],'構造体の欄':[f'let h = S({e}, 1)',d,'print("{h.s}")'],'配列に写す':['var c9: [2]u8',f'let s = {e}','c9[0] = s[0]',d,'see(c9[..])'],'関数の引数':[f'use9({e})'] if 'a9' not in d and 'a8' not in d and 'h8' not in d and 'b7' not in d and 'b6' not in d else None,'同じprintの中':[f'let s = {e}','print("{s} '+('{77:5}' if w=='printの幅' else '{77}' if w=='printの数' else '{fmt.digits(45, 5)}' if w=='digits' else '')+' {s}")'] if w in('printの幅','printの数','digits') else None,
     '関数の結果':[f'let s = pass({e})',d,look],'クロージャの外の変数':['var s: []u8 = "old"',f'run(|| {{ s = {e} }})',d,look],'2つ持つ':[f'let s = {e}','let s2 = s',d,'print("{s2}")'],'グローバル':[f'gs9 = {e}',d,'print("{gs9}")']}[kp]
    if B is None: continue
    n=f'ライブラリの物を見る 物={v} 次に={w} 幅={sh} 持ち方={kp}'
    put(n,f+main(ini+B),0)
    if kp in('名前','構造体の欄'): put(n,f+main(ini+[B[0],B[2],d]),1)
# --- two arenas (review-ja.md 9 to 11, 13)
AR2="""use arena
let z2: [2]u8 = [7, 7]
let y4: [2]u8 = [85, 85]
var room: [400]u8
var rooz: [400]u8
var trees: arena.Arena
var trez: arena.Arena
var wh: u8
fn tree(n: usize) -> *u8 { return arena.take(&mut trees, n) }
fn trez9(n: usize) -> *u8 { return arena.take(&mut trez, n) }
fn trei(n: usize) -> *u8 { if wh == 0 { return arena.take(&mut trees, n) }
 return arena.take(&mut trez, n) }
struct N { v: [2]u8, o: Option<Shared<N>> } new unsafe tree
struct M { v: [2]u8, o: Option<Shared<N>> } new unsafe trez9
struct C { v: [2]u8, o: Option<Shared<N>> } new unsafe trei
fn see(s: []u8) { print("{s[0]} ") }
fn run(f: &fn()) { f() }
fn mark() -> arena.Mark { return unsafe { arena.mark(&mut trees) } }
fn marz() -> arena.Mark { return unsafe { arena.mark(&mut trez) } }
fn eat(m: arena.Mark) { }
own struct MO { m: arena.Mark, n: u8 } drop fmo
fn fmo(o: MO) { let MO(m, n) = o }
fn c1() -> bool { return wh == 0 }
fn c0() -> bool { return wh == 77 }
"""
IN2=['trees = unsafe { arena.new(&mut room) }','trez = unsafe { arena.new(&mut rooz) }']
# 42. two marks in one value: what holds them, how they come apart, which one goes and how, and a node of the time before the second or after it
HM2={'構造体':('struct P { a: arena.Mark, b: arena.Mark, n: u8 }','P({m1}, {m2}, 1)','let P(a, b, n9) = {p}'),'入れ子':('struct P0 { a: arena.Mark, b: arena.Mark, n: u8 }\nstruct P { p: P0, n: u8 }','P(P0({m1}, {m2}, 1), 1)','let P(p0, n8) = {p}\n let P0(a, b, n9) = p0'),'組':('','({m1}, {m2})','let (a, b) = {p}'),'enum':('enum P { Two(arena.Mark, arena.Mark), No }','Two({m1}, {m2})','match {p} {{ Two(a, b) => {{ {rest} }}\n No => {{ }} }}'),
 'Optionの構造体':('struct P { a: arena.Mark, b: arena.Mark, n: u8 }','Some(P({m1}, {m2}, 1))','if let Some(p1) = {p} {{ let P(a, b, n9) = p1\n {rest} }}'),'2つの入れ子':('struct P1 { m: arena.Mark, n: u8 }\nstruct P { a: P1, b: P1 }','P(P1({m1}, 1), P1({m2}, 2))','let P(a1, b1) = {p}\n let P1(a, n8) = a1\n let P1(b, n9) = b1'),'総称の構造体':('struct P<U> { a: U, b: U, n: u8 }','P({m1}, {m2}, 1)','let P(a, b, n9) = {p}')}
for h,sp,wy,wh_,nd,od in itertools.product(HM2,['じか','関数で入れ替えて','関数が1つ返す','関数の引数で','クロージャの中で','2つ目を別の変数へ','ループの中で'],['back','関数へ','ブロックの終わり','持ち主へ'],['a','b'],['1つ目の後','2つ目の後','3つ目の後'],['順','逆']):
    gd,mk,un=HM2[h]
    if h in('組','総称の構造体') and sp in('関数で入れ替えて','関数が1つ返す','関数の引数で'): ty={'組':'(arena.Mark, arena.Mark)','総称の構造体':'P<arena.Mark>'}[h]
    else: ty='Option<P>' if h=='Optionの構造体' else 'P'
    if od=='逆' and (sp!='じか' or wy not in('back','関数へ')): continue
    if wy=='持ち主へ' and sp not in('じか','関数の引数で'): continue
    if '{rest}' in un and sp in('関数で入れ替えて','関数が1つ返す','2つ目を別の変数へ'): continue
    ot={'a':'b','b':'a'}[wh_]; w=wh_
    go={'back':f'arena.back({w})','関数へ':f'eat({w})','ブロックの終わり':f'if true {{ let k9 = {w} }}','持ち主へ':f'if true {{ let k9 = MO({w}, 1) }}'}[wy]
    n_={'1つ目の後':'n1','2つ目の後':'n2','3つ目の後':'n3'}[nd]
    tail=lambda ok: ([f'see({n_}.v[..])',go,'let z = new N(y4, None)'] if ok else [go,'let z = new N(y4, None)',f'see({n_}.v[..])'])+[f'arena.stay({ot})']
    ms=('m1','m2') if od=='順' else ('m2','m1')
    b0=IN2+['let m1 = mark()','let n1 = new N(z2, None)','let m2 = mark()','let n2 = new N(z2, None)',f'let p = '+mk.format(m1=ms[0],m2=ms[1]),'let n3 = new N(z2, None)']
    for ok in(0,1):
        t=tail(ok); f=AR2+gd+'\n'
        def apart(p,l): return [un.format(p=p,rest='\n '.join(l))] if '{rest}' in un else [un.format(p=p)]+l
        if sp=='じか': L=b0+apart('p',t)
        elif sp=='関数で入れ替えて':
            f+=f'fn flip(p: {ty}) -> {ty} {{ {un.format(p="p")}\n return {mk.format(m1="b",m2="a")} }}\n'; L=b0+['let q = flip(p)']+apart('q',t)
        elif sp=='関数が1つ返す':
            f+=f'fn fst(p: {ty}) -> arena.Mark {{ {un.format(p="p")}\n arena.stay({ot})\n return {w} }}\n'; L=b0+[f'let {w} = fst(p)']+t[:-1]
        elif sp=='関数の引数で':
            f+=f'fn go(p: {ty}, n1: Shared<N>, n2: Shared<N>, n3: Shared<N>) {{ '+'\n '.join(apart('p',t))+' }\n'; L=b0+['go(p, n1, n2, n3)']
        elif sp=='クロージャの中で':
            L=b0[:-2]+['run(|| { '+'\n '.join([b0[-2],b0[-1]]+apart('p',t))+' })']
            L=IN2+['run(|| { '+'\n '.join(b0[2:]+apart('p',t))+' })']
        elif sp=='2つ目を別の変数へ': L=b0+apart('p',[f'let c9 = {w}']+[x.replace(f'({w})','(c9)').replace(f'({w},','(c9,').replace(f'= {w} ','= c9 ') for x in t])
        else: L=IN2+['var j = 0','while j < 2 { j += 1\n '+'\n '.join(b0[2:]+apart('p',t))+' }']
        put(f'印が2つの値 持つ物={h} ばらし方={sp} 戻し方={wy} 戻すのは={wh_} ノード={nd} 順番={od}',f+main(L),ok)
# 43. which arena a node comes from: the function that gives room has two roads, or gets the arena; and which arena the mark is of
AT={'N':'N','M':'M','2つの道':'C'}
MK2={'mark()':'mark()','marz()':'marz()','2つの道の印':'mc(c1())','2つの道の印(もう1つ)':'mc(c0())','引数のアリーナの印':'mo(&mut trees)','引数のアリーナの印(もう1つ)':'mo(&mut trez)','構造体の&mutの印':'mr(MR(&mut trees, 1))','matchの印':'mm(1)','途中で返る印':'me()'}
for a,m,wy,vi,rd in itertools.product(AT,MK2,['back','ブロックの終わり','関数へ','持ち主へ'],['じか','関数が作る','クロージャが作る','結果の中','2段の関数'],['行','関数','中のノード']):
    if wy!='back' and (vi not in('じか','関数が作る') or rd!='行'): continue
    t=AT[a]; f=AR2+'fn mc(c: bool) -> arena.Mark { if c { return mark() }\n return marz() }\nfn mo(a: &mut arena.Arena) -> arena.Mark { return unsafe { arena.mark(a) } }\nstruct MR { a: &mut arena.Arena, n: u8 }\nfn mr(r: MR) -> arena.Mark { return unsafe { arena.mark(r.a) } }\nfn mm(n: u8) -> arena.Mark { match n { 0 => { return mark() }\n _ => { return marz() } } }\nfn me() -> arena.Mark { if wh == 0 { return mark() }\n return marz() }\n'+f'struct K9 {{ s: Shared<{t}>, n: u8 }}\nfn mkn() -> Shared<{t}> {{ return new {t}(z2, Some(new N(z2, None))) }}\nfn mkn2() -> Shared<{t}> {{ let k = mkn()\n return k }}\nfn mkk() -> K9 {{ return K9(mkn(), 1) }}\nfn sn(s: Shared<{t}>) {{ see(s.v[..]) }}\n'
    e={'じか':f'new {t}(z2, Some(new N(z2, None)))','関数が作る':'mkn()','クロージャが作る':None,'結果の中':'mkk().s','2段の関数':'mkn2()'}[vi]
    nl=[f'let n = {e}'] if e else [f'var n = new {t}(y4, None)','run(|| { n = '+f'new {t}(z2, Some(new N(z2, None)))'+' })']
    us={'行':'see(n.v[..])','関数':'sn(n)','中のノード':'if let Some(k7) = n.o { see(k7.v[..]) }'}[rd]
    go={'back':'arena.back(m)','ブロックの終わり':'if true { let k9 = m }','関数へ':'eat(m)','持ち主へ':'if true { let k9 = MO(m, 1) }'}[wy]
    for w in(0,1):
        if w and t!='C' and '道' not in m and '途中' not in m: continue
        nm=f'どのアリーナ ノード={a} 印={m} 戻し方={wy} 作り方={vi} 読み方={rd} 道={w}'; b=IN2+[f'wh = {w}',f'let m = {MK2[m]}']+nl
        put(nm,f+main(b+[go,'let z = new N(y4, None)','let z3 = new M(y4, None)',us]),0)
        if wy=='back': put(nm,f+main(b+[us,go]),1)
# 44. a new node that leads to one of the time of a mark: how it is wrapped, by which way it comes out, how many calls deep
WX={'新しいノード':('new N({n}, Some({x}))','{y}.o'),'もう1つのアリーナのノード':('new M({n}, Some({x}))','{y}.o'),'道の分かれるノード':('new C({n}, Some({x}))','{y}.o')}
for w,ex,dp,ol,rd in itertools.product(WX,['結果','&mutの先','グローバル','ノードの欄','構造体の欄','クロージャの外の変数','クロージャの結果','Optionの結果','後で欄に入れる','リスト'],[1,2,3],['印の時の物','中のノードだけ印の時','前からある物'],['じか','関数','関数の中で印を戻す']):
    t={'新しいノード':'N','もう1つのアリーナのノード':'M','道の分かれるノード':'C'}[w]
    mk=f'new {t}(z2, Some(x))'
    f=AR2+f'fn w1(x: Shared<N>) -> Shared<{t}> {{ return {mk} }}\nfn w2(x: Shared<N>) -> Shared<{t}> {{ let k = w1(x)\n return k }}\nfn w3(x: Shared<N>) -> Shared<{t}> {{ return w2(x) }}\nstruct SX {{ s: Shared<{t}>, n: u8 }}\nstruct NX {{ s: Shared<{t}> }} new unsafe tree\nvar gx: Option<Shared<{t}>>\nfn rd9(y: Shared<{t}>) {{ if let Some(k7) = y.o {{ see(k7.v[..]) }} }}\nfn put9(d: &mut Shared<{t}>, x: Shared<N>) {{ d.* = w{dp}(x) }}\nfn putg(x: Shared<N>) {{ gx = Some(w{dp}(x)) }}\nfn putn(d: Shared<NX>, x: Shared<N>) {{ d.s = w{dp}(x) }}\nfn puts9(d: &mut SX, x: Shared<N>) {{ d.s = w{dp}(x) }}\nfn get(f: &fn() -> Shared<{t}>) -> Shared<{t}> {{ return f() }}\nfn opt(x: Shared<N>) -> Option<Shared<{t}>> {{ return Some(w{dp}(x)) }}\nfn setin(y: Shared<{t}>, x: Shared<N>) {{ y.o = Some(x) }}\n'
    pre=[f'var y = new {t}(y4, None)'] ; ob='let old = new N(z2, None)'
    if ol=='印の時の物': xs=['let m = mark()','let x = new N(z2, None)']
    elif ol=='中のノードだけ印の時': xs=['let x = old','let m = mark()','x.o = Some(new N(z2, None))']
    else: xs=['let m = mark()','let x = old']
    out2={'結果':[f'let y2 = w{dp}(x)'],'&mutの先':['put9(&mut y, x)','let y2 = y'],'グローバル':['putg(x)','var y2 = y','if let Some(k5) = gx { y2 = k5 }'],'ノードの欄':['putn(nx, x)','let y2 = nx.s'],'構造体の欄':['puts9(&mut sx, x)','let y2 = sx.s'],'クロージャの外の変数':[f'run(|| {{ y = w{dp}(x) }})','let y2 = y'],'クロージャの結果':[f'let y2 = get(|| w{dp}(x))'],'Optionの結果':['var y2 = y',f'if let Some(k5) = opt(x) {{ y2 = k5 }}'],'後で欄に入れる':['setin(y, x)','let y2 = y'],'リスト':[f'var l: [..3]Shared<{t}> = []',f'l.push(w{dp}(x))','let y2 = l[0]']}[ex]
    if ex=='後で欄に入れる' and dp>1: continue
    if ex in('ノードの欄',): pre+=['let nx = new NX(y)']
    if ex=='構造体の欄': pre+=['var sx = SX(y, 1)']
    lk='if let Some(k7) = y2.o { '+('see(k7.v[..])' if ol!='中のノードだけ印の時' else 'if let Some(k8) = k7.o { see(k8.v[..]) }')+' }'
    if rd=='関数':
        if ol=='中のノードだけ印の時': continue
        lk='rd9(y2)'
    if rd=='関数の中で印を戻す':
        if ol!='印の時の物': continue
        f+=f'fn bk(m: arena.Mark, y2: Shared<{t}>) {{ arena.back(m)\n let z = new N(y4, None)\n {lk} }}\n'
        put(f'新しいノードの中の古さ 包み={w} 出口={ex} 段={dp} 中={ol} 読み方={rd}',f+main(IN2+pre+[ob]+xs+out2+['bk(m, y2)']),0); continue
    nm=f'新しいノードの中の古さ 包み={w} 出口={ex} 段={dp} 中={ol} 読み方={rd}'
    b=IN2+pre+[ob]+xs+out2
    put(nm,f+main(b+['arena.back(m)','let z = new N(y4, None)','let z3 = new M(y4, None)',lk]),ol=='前からある物'); put(nm,f+main(b+[lk,'arena.back(m)']),1)
# 45. a mark that came from outside, and one of its own on some roads: how the roads meet, whose mark, of which arena, where it lies
JN={'if':'if c1() {{ {a} }}','else':'if c0() {{ }} else {{ {a} }}','起きない道':'if c0() {{ {a} }}','match':'match wh {{ 0 => {{ {a} }}\n _ => {{ }} }}','ループ':'var j = 0\n while j < 2 {{ j += 1\n {a} }}','ループの2回目':'var j = 0\n while j < 2 {{ if j == 1 {{ {a} }}\n j += 1 }}','breakで出る':'loop {{ {a}\n if c1() {{ break }} }}','必ず':'{a}'}
for j,own,gv,pl,nt,wy in itertools.product(JN,['mark()','marz()'],['mark()','marz()'],['引数','&mutの引数','構造体の欄','構造体への&mut','クロージャの外の変数','Optionの中','関数の結果','replaceで'],['N','M','C'],['back','ブロックの終わり']):
    if wy!='back' and pl not in('引数','&mutの引数'): continue
    b9=[f'let n = new {nt}(z2, None)']; g9=['let z = new N(y4, None)','let z3 = new M(y4, None)']; us='see(n.v[..])'
    bk=lambda x: f'arena.back({x})' if wy=='back' else f'if true {{ let k9 = {x} }}'
    f=AR2+'struct H9 { m: arena.Mark, n: u8 }\n'; jo=lambda x: JN[j].format(a=f'{x} = {own}')
    for ok in(0,1):
        e=(lambda x: b9+[us,bk(x)]) if ok else (lambda x: b9+[bk(x)]+g9+[us])
        ff=f
        if pl=='引数': ff+='fn p(m0: arena.Mark) { var m = m0\n '+'\n '.join([jo('m')]+e('m'))+' }\n'; L=IN2+[f'p({gv})']
        elif pl=='&mutの引数': ff+='fn p(k: &mut arena.Mark) { '+jo('k.*')+' }\n'; L=IN2+[f'var m = {gv}','p(&mut m)']+e('m')
        elif pl=='構造体の欄': L=IN2+[f'var h = H9({gv}, 1)',jo('h.m')]+(['let H9(m, n8) = h']+e('m'))
        elif pl=='構造体への&mut': ff+='fn p(k: &mut H9) { '+jo('k.m')+' }\n'; L=IN2+[f'var h = H9({gv}, 1)','p(&mut h)','let H9(m, n8) = h']+e('m')
        elif pl=='クロージャの外の変数': L=IN2+[f'var m = {gv}','run(|| { '+jo('m')+' })']+e('m')
        elif pl=='Optionの中': L=IN2+[f'var o = Some({gv})',jo('o').replace(f'o = {own}',f'o = Some({own})'),'if let Some(m) = o { '+'\n '.join(e('m'))+' }']
        elif pl=='関数の結果':
            if j not in('if','else','起きない道','match'): continue
            ff+='fn p(m: arena.Mark) -> arena.Mark { '+JN[j].format(a=f'arena.stay(m)\n return {own}')+'\n return m }\n'; L=IN2+[f'let m = p({gv})']+e('m')
        else: L=IN2+[f'var m = {gv}',JN[j].format(a=f'let w9 = replace(&mut m, {own})\n arena.stay(w9)')]+e('m')
        put(f'道で替わる印 道={j} 自分の印={own[:4]} もらった印={gv[:4]} 場所={pl} ノード={nt} 戻し方={wy}',ff+main(L),ok)
# 46. one place, written in two ways (misaligned.txt): what is around it, how deep, how it is looked at, how it is changed
TE={'欄1つ目':('struct T9 { e: Q, n: u8 }','T9(A(z2), 1)','.e','T9(B(9), 2)','.n'),'欄2つ目':('struct T9 { n: u8, e: Q }','T9(1, A(z2))','.e','T9(2, B(9))','.n'),'中の1つ目':('struct T8 { e: Q, n: u8 }\nstruct T9 { n: u8, i: T8 }','T9(1, T8(A(z2), 2))','.i.e','T9(1, T8(B(9), 2))','.i.n'),'中の2つ目':('struct T8 { n: u8, e: Q }\nstruct T9 { i: T8, n: u8 }','T9(T8(2, A(z2)), 1)','.i.e','T9(T8(2, B(9)), 1)','.i.n'),'配列の要素':('struct T9 { n: u8, a: [2]Q }\nfn mq() -> [2]Q { var a: [2]Q\n a[0] = A(z2)\n a[1] = A(z2)\n return a }\nfn mb() -> [2]Q { var a: [2]Q\n a[0] = B(9)\n a[1] = B(9)\n return a }','T9(1, mq())','.a[1]','T9(1, mb())','.a[0]')}
RT={'変数':('var x = {v}','x',None,''),'配列':('var x: [2]T9\n x[0] = {v}\n x[1] = {v}','x[1]','x','1'),'リスト':('var x: [..3]T9 = []\n x.push({v})\n x.push({v})','x[1]','x','1'),'構造体のリスト':('var h = HL([], 1)\n h.l.push({v})\n h.l.push({v})','h.l[1]','h.l','1'),'構造体の配列':('var h = HA(ma(), 1)','h.l[1]','h.l','1'),'グローバル':('gx = {v}','gx',None,''),'グローバルの配列':('ga[0] = {v}\n ga[1] = {v}','ga[1]','ga','1'),'スライスの引数':(None,'s[1]','s','1')}
def ways2_(root,base,ix,mut):  # name: (before, the element)
    m='&mut ' if mut else '&'
    w={'じか':('',root),'参照':(f'let r{mut} = {m}{root}',f'r{mut}'),'関数がくれる参照':('',f'f{"m" if mut else "r"}({m}{root})'),'参照の参照':(f'let r{mut} = {m}{root}\n let q{mut} = {m}r{mut}'if False else f'let r{mut} = {m}{root}\n let q{mut} = r{mut}',f'q{mut}')}
    if base: w.update({'スライス':('',f'{base}[..][{ix}]'),'置いたスライス':(f'let v{mut} = {m if mut else ""}{base}[..]',f'v{mut}[{ix}]'),'途中からのスライス':('',f'{base}[1..][0]'),'置いた途中からのスライス':(f'let v{mut} = {m if mut else ""}{base}[1..]',f'v{mut}[0]'),'全体の参照':(f'let r{mut} = {m}{base}',f'r{mut}[{ix}]'),'スライスのスライス':('',f'{base}[..][1..][0]')})
    return w
r46=random.Random(46)
for t,rt in itertools.product(TE,RT):
    td,v,fp,v2,sib=TE[t]; mk,root,base,ix=RT[rt]
    W0=ways2_(root,base,ix,0); W1=ways2_(root,base,ix,1)
    for a,b,lk,ch in itertools.product(W0,W1,['&','matchのref','引数','&mut'],['書く','関数が書く','要素を丸ごと','隣の欄だけ','クロージャが書く']):
        if r46.random()>(.35 if lk=='matchのref' else .06): continue  # one of seven: every two ways and every depth, each with some of the rest
        if rt=='スライスの引数' and ('スライス' in a and '置いた' not in a or 'スライス' in b and '置いた' not in b or '全体の参照' in(a,b)): continue
        (s0,e0),(s1,e1)=W0[a],W1[b]
        if lk=='&mut':
            (s0,e0)=ways2_(root,base,ix,1)[a]; s0=s0.replace('r1','r2').replace('v1','v2').replace('q1','q2'); e0=e0.replace('r1','r2').replace('v1','v2').replace('q1','q2')
        d={'書く':f'{e1}{fp} = B(9)','関数が書く':f'chg(&mut {e1}{fp})','要素を丸ごと':f'{e1}{".*" if e1[0] in "rq" or e1[:2]=="fm" else ""} = {v2}','隣の欄だけ':f'{e1}{sib} = '+('A(z1)' if t=='配列の要素' else '5'),'クロージャが書く':f'run(|| {{ {e1}{fp} = B(9) }})'}[ch]
        if '全体の参照'==b and ch=='要素を丸ごと': d=f'{e1} = {v2}'
        f=H+td+'\nstruct HL { l: [..3]T9, n: u8 }\nstruct HA { l: [2]T9, n: u8 }\n'+f'fn ma() -> [2]T9 {{ var a: [2]T9\n a[0] = {v}\n a[1] = {v}\n return a }}\n'+'fn fr(r: &T9) -> &T9 { return r }\nfn fm(r: &mut T9) -> &mut T9 { return r }\nfn chg(q: &mut Q) { q.* = B(9) }\nfn look(q: &Q) { if let A(ref w) = q.* { see(w[..]) } }\nfn two(q: &Q, n: u8) { look(q) }\nfn cn(q: &mut Q) -> u8 { q.* = B(9)\n return 1 }\n'
        if not 'HL' in (mk or ''): f=f.replace('struct HL { l: [..3]T9, n: u8 }\n','')
        if not 'HA' in (mk or ''): f=f.replace('struct HA { l: [2]T9, n: u8 }\n','')
        if rt=='グローバル': f+='var gx: T9\n'
        if rt=='グローバルの配列': f+='var ga: [2]T9\n'
        if lk=='引数':
            if ch!='関数が書く' : continue
            bd=[s0,s1,f'two(&{e0}{fp}, cn(&mut {e1}{fp}))']; bo=[s0,f'two(&{e0}{fp}, 1)',s1,d]
        elif lk=='matchのref': bd=[s0,f'if let A(ref w) = {e0}{fp} {{ {s1+chr(10) if s1 else ""} {d}\n see(w[..]) }}']; bo=[s0,f'if let A(ref w) = {e0}{fp} {{ see(w[..])\n {s1+chr(10) if s1 else ""} {d} }}']
        elif lk=='&mut': bd=[s0,f'let y = &mut {e0}{fp}',s1,d,'look(y)']; bo=[s0,f'let y = &mut {e0}{fp}','look(y)',s1,d]
        else: bd=[s0,f'let y = &{e0}{fp}',s1,d,'look(y)']; bo=[s0,f'let y = &{e0}{fp}','look(y)',s1,d]
        n=f'同じ場所 根={rt} 欄={t} 見る道={a} 見方={lk} 替える道={b} 替え方={ch}'
        for ok,L in((0,bd),(1,bo)):
            L=[x for x in L if x]
            if ok and ch not in('書く','隣の欄だけ'): continue
            if rt=='スライスの引数': put(n,f+'fn go(s: []mut T9) { '+'\n '.join(L)+' }\n'+main([RT['配列'][0].format(v=v),'go(&mut x[..])']),ok)
            else: put(n,f+main([mk.format(v=v)]+L),ok)
# 47. an array (a struct with one) of which not every element was given a value: what they are, which are set, how they are read
NV={'スライス':('[]u8','"ab"','print("{{{x}.len}} ")'),'enum':('E','P("ab")','if let P(w) = {x} {{ see(w) }}'),'配列のあるenum':('Q','A(z2)','if let A(ref w) = {x} {{ see(w[..]) }}'),'Option':('Option<[]u8>','Some("ab")','if let Some(w) = {x} {{ see(w) }}'),'bool':('bool','true','if {x} {{ print("t ") }}'),'構造体':('S','S("ab", 1)','print("{{{x}.s.len}} ")'),'2段の配列':('[2]E','two()','if let P(w) = {x}[1] {{ see(w) }}'),'構造体のenum':('T47','T47(A(z2), 1)','if let A(ref w) = {x}.q {{ see(w[..]) }}'),'数':('u16','7','print("{{{x}}} ")'),'持ち主':('O','O(1)','')}
for v,(sz,ix),st,rd,wh in itertools.product(NV,[(3,'1'),(3,'k'),(8,'k')],['何も入れない','ほかだけ入れる','全部ループで','片方の道だけ','丸ごと後で','&mutで渡して入れる'],['じか','スライスで','for','関数へ','クロージャ','写してから','replaceで'],['変数','構造体の欄','グローバル']):
    ty,val,use=NV[v]
    if v=='持ち主' and rd!='じか': continue
    if sz==8 and (st not in('何も入れない','ほかだけ入れる') or rd not in('じか','for')): continue
    if ix=='1' and rd in('for','クロージャ'): continue
    a={'変数':'a','構造体の欄':'h.a','グローバル':'ga'}[wh]; own=v=='持ち主'
    f=H+f'struct T47 {{ q: Q, n: u8 }}\nfn two() -> [2]E {{ var a: [2]E\n a[0] = P("ab")\n a[1] = P("cd")\n return a }}\nfn c0(k: usize) -> bool {{ return k > 40 }}\nstruct HV {{ a: [{sz}]{ty}, n: u8 }}\nfn fall(p: &mut [{sz}]{ty}) {{ var i = 0 as usize\n while i < {sz} {{ p[i] = {val}\n i += 1 }} }}\nfn all9() -> [{sz}]{ty} {{ var b: [{sz}]{ty}\n fall(&mut b)\n return b }}\nfn dirty() -> u8 {{ var b: [90]u8\n for p in &mut b {{ p.* = 201 }}\n return b[2] }}\nfn look(p: &{ty}) {{ {use.format(x="p.*") if v not in("構造体","構造体のenum","2段の配列") else use.format(x="p")} }}\n'+(f'var ga: [{sz}]{ty}\n' if wh=='グローバル' else '')
    if own: f=f.replace(f'fn look(p: &{ty}) {{  }}\n','').replace('struct HV','own struct HV' if 0 else 'struct HV')
    d={'変数':f'var a: [{sz}]{ty}','構造体の欄':'var h: HV','グローバル':''}[wh]
    se={'何も入れない':'','ほかだけ入れる':f'{a}[0] = {val}','全部ループで':f'var i = 0 as usize\n while i < {sz} {{ {a}[i] = {val}\n i += 1 }}','片方の道だけ':f'if c0(k) {{ {a}[1] = {val} }}','丸ごと後で':f'{a} = all9()','&mutで渡して入れる':f'fall(&mut {a})'}[st]
    x=f'{a}[{ix}]'
    r={'じか':use.format(x=x),'スライスで':f'let s = {a}[..]\n '+use.format(x=f's[{ix}]'),'for':f'for p in &{a} {{ look(p) }}','関数へ':f'look(&{x})','クロージャ':'run(|| { '+use.format(x=x)+' })','写してから':f'let b = {a}\n '+use.format(x=f'b[{ix}]'),'replaceで':f'let b = replace(&mut {x}, {val})\n '+use.format(x='b')}[rd]
    put(f'値の無い要素 物={v} 数={sz} 番号={ix} 入れ方={st} 読み方={rd} 場所={wh}',f+'fn go(k: usize) { '+'\n '.join(t for t in(d,se,r) if t)+' }\n'+main(['dirty()','go(1)']),1)
if __name__=='__main__':
    bad=0; r=random.Random(3)
    for a,b,c,d in itertools.product(['変数','グローバル','ノード','関数がくれる参照'],['&','&mut','ref','ref mut'],['読む','丸ごと書く','一部を書く','別の形にする','&で貸す','&mutで貸す','渡す','片付く'],list(gen.A['だれが']) if hasattr(gen,'A') else ['その場','直の関数','先の関数','再帰','渡したクロージャ','クロージャの中','表の関数','片付ける関数','nextの関数','ライブラリ']):
        q=None
        try:
            q=gen.near({'元':a,'見方':b,'間の事':c,'だれが':d},r)
            if not q: bad+=1; continue
            n=' '.join(f'{k}={v}' for k,v in q.items() if v!=gen.DEF[k])
            for ok in(0,1): put('芯 '+n,gen.build(q,bool(ok)),ok)
        except gen.No: bad+=1
        except Exception as e: bad+=1; print('X',type(e).__name__,e,a,b,c,d) if bad<5 else 0
    open(sys.argv[1],'w').write(''.join(f'### {n}\n{t.rstrip()}\n' for n,t in out)); print(len(out),'core not made',bad)
