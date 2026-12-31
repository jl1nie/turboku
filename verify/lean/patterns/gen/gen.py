# gen.py: a point of axes.py as two programs. 甲: what was looked at is used behind what happened in between. 乙: before it.
# What a point cannot say in the language raises No(why). Right answers are not here: the machine of Base.lean gives them.
import sys,os,random,itertools
sys.path.insert(0,os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); import axes
AX=axes.AX
class No(Exception): pass
PRE='''use arena
struct ND { v: u16, s: []u8 } new unsafe tree
struct ST { n: u8, s: []u8 }
own struct OW { n: u8 } drop fo
enum EV { N(u16, u16), S([]u8) }
enum E1 { A(u16), B(u8, u8) }
enum E0 { Q, R }
let a1: [3]u8 = [1, 2, 3]
let a2: [3]u8 = [85, 86, 87]
let one: u8 = 1
let two: u8 = 85
var room: [600]u8
var trees: arena.Arena
var ma: [3]u8
var mb: [3]u8
var cc: u8
fn tree(n: usize) -> *u8 { return arena.take(&mut trees, n) }
fn mark() -> arena.Mark { return unsafe { arena.mark(&mut trees) } }
fn fo(o: OW) { let OW(n) = o
 print("o{n} ") }
fn f1(n: u8) -> u8 { return n }
fn f2(n: u8) -> u8 { return n + 80 }
fn c() -> bool { cc += 1
 return cc < 9 && cc & 1 == 1 }
fn dirt() { var d: [80]u8
 for i in 0..80 { d[i] = 0x55 }
 if d[3] == 1 { print("?") } }
fn run(f: &fn()) { f() }
fn s8(s: []u8) { print("{s} ") }
fn n8(s: []u8) { for q in s { print("{q} ") } }
fn ss(s: [][]u8) { for q in s { print("{q} ") } }
'''
# type, a value, another one, how a &T is shown, what [..] of it has and shows, how a part of it is written, (pattern, type of the name, how it is shown)
T={
'整数':('u8','one','two','print("{p.*} ")',None,None,None),
'bool':('bool','true','false','print("{p.*} ")',None,None,None),
'数だけのenum':('E1','A(1)','B(85, 85)','match p.* { A(n) => print("A{n} ")\n  B(n, m) => print("B{n},{m} ") }',None,None,('A','u16','print("{p.*} ")')),
'番号だけのenum':('E0','Q','R','match p.* { Q => print("Q ")\n  R => print("R ") }',None,None,None),
'値のあるenum':('EV','S("ab")','N(21845, 21845)','match p.* { N(n, m) => print("N{n} ")\n  S(s) => print("{s} ") }',None,None,('S','[]u8','print("{p.*} ")')),
'Option参照':('Option<&u8>','Some(&one)','None','if let Some(q) = p.* { print("{q.*} ") } else { print("- ") }',None,None,('Some','&u8','print("{p.*.*} ")')),
'読む参照':('[]u8','"ab"','"UVW"','print("{p.*} ")',('u8','s8'),None,None),
'書ける参照':('[]mut u8','&mut ma[..]','&mut mb[..]','n8(p.*)',('u8','n8'),'@[0] = 85',None),
'配列':('[3]u8','a1','a2','n8(p[..])',('u8','n8'),'@[0] = 85',None),
'数のリスト':('[..4]u8','l1()','l2()','n8(p[..])',('u8','n8'),'@[0] = 85',None),
'ほかのリスト':('[..3][]u8','k1()','k2()','ss(p[..])',('[]u8','ss'),'@[0] = "UVW"',None),
'構造体':('ST','ST(1, "ab")','ST(85, "UVW")','print("{p.n}{p.s} ")',None,'@.s = "UVW"',None),
'持ち主':('OW','OW(1)','OW(85)','print("{p.n} ")',None,'@.n = 85',None),
'Shared':('Shared<ND>','new ND(1, "ab")','new ND(85, "UVW")','print("{p.v} ")',None,'@.v = 85',None),
'関数':('fn(u8) -> u8','f1','f2','print("{p(1)} ")',None,None,None),
'印':('arena.Mark','mark()','mark()','print("m ")',None,None,None),
}
LISTS='''fn l1() -> [..4]u8 { var l: [..4]u8 = []
 l.push(1)
 l.push(2)
 return l }
fn l2() -> [..4]u8 { var l: [..4]u8 = []
 return l }
'''
KISTS='''fn k1() -> [..3][]u8 { var l: [..3][]u8 = []
 l.push("ab")
 l.push("cd")
 return l }
fn k2() -> [..3][]u8 { var l: [..3][]u8 = []
 return l }
'''
CHAINS={'鎖 rev':'.rev()','鎖 enumerate':'.enumerate()','鎖 zip':'.zip(0..9)','鎖 map':'.map(|q| q)','鎖 filter':'.filter(|q| true)','鎖 step_by':'.step_by(1)','鎖 follow':'.follow(|q| None)'}
def steps(st,t,mk):
    # the type around it, a function that makes one, the way in
    if st=='全体': return t,'return @',''
    if st=='欄': return 'W1','return W1(3, @)','.t'
    if st=='欄の欄': return 'W2','return W2(W1(3, @), 4)','.w.t'
    if st=='配列の要素': return f'[2]{t}',f'var c: [2]{t}\n c[0] = @\n c[1] = @\n return c','[1]'
    if st=='リストの要素': return f'[..2]{t}',f'var c: [..2]{t} = []\n c.push(@)\n return c','[0]'
    if st=='enumの中': return 'WE','return H(@)','ENUM'
    if st=='参照の先': return f'&mut {t}',None,'.*'
    if st=='一部': return f'[2]{t}',f'var c: [2]{t}\n c[0] = @\n c[1] = @\n return c','[0..1]'
def build(pt,second):
    pt=dict(pt); pt.pop('もらう',None)
    if pt['だれが']=='もらったクロージャ' and pt['体']!='関数': raise No('もらうのは関数')
    if pt['見方']=='範囲の知識' or pt['間の事']=='番号を変える': return rng(pt,second)
    if pt['間の事'] in('印が終わる','印を替える','印が移る','アリーナを作り直す'): return marks(pt,second)
    g=lambda a: pt[a]
    t,v1,v2,sh,sl,part,pat=T[g('中身')]; root,view,mid,who,when,flow,store,out,use,body,step=[pt[a] for a in ('元','見方','間の事','だれが','いつ','道の形','しまう所','出る道','使い方','体','歩み')]
    if step=='enumの中' and pat: step='全体'
    top=[]; fn=[]
    if '中身' and g('中身')=='数のリスト': fn.append(LISTS)
    if g('中身')=='ほかのリスト': fn.append(KISTS)
    C,mk,way=steps(step,t,v1)
    if step in('欄','欄の欄'): top.append(f'struct W1 {{ a: u8, t: {t} }}\nstruct W2 {{ w: W1, b: u8 }}\n')
    if step=='enumの中': top.append(f'enum WE {{ H({t}), I(u16, u16) }}\n')
    fn.append(f'fn sh(p: {"" if g("中身")=="関数" else "&"}{t}) {{ {sh} }}\n')
    if mk: fn.append(f'fn mkc() -> {C} {{ {mk.replace("@",v1)} }}\nfn mkd() -> {C} {{ {mk.replace("@",v2)} }}\n')
    init=[]        # in main
    pre=[]; post=[]    # around the body
    par=None; arg=None
    glob=False
    # ---- where it is
    if root=='固定の文字列':
        top.append('let tx: [2]u8 = "ab"\n'); R='"ab"'
        if step not in('全体',): raise No('文字列に歩みは無い')
        X=R; C='[]u8'
    elif step=='参照の先':
        if root in('変数','クロージャの外の変数'): pre+=[f'var y = {v1}','var x = &mut y']; R='x'; X='x.*'
        elif root=='グローバル': top.append(f'var gy: {t}\nvar x: &mut {t} = &mut gy\n'); init.append(f'gy = {v1}'); R='x'; X='x.*'; glob=True
        elif root=='&mut引数の先': par=f'x: &mut &mut {t}'; init+=[f'var y = {v1}','var z = &mut y']; arg='&mut z'; R='x.*'; X='x.*.*'
        elif root=='&引数の先': par=f'x: &&mut {t}'; init+=[f'var y = {v1}','var z = &mut y']; arg='&z'; R='x.*'; X='x.*.*'
        elif root=='値の引数': par=f'x: &mut {t}'; init+=[f'var y = {v1}']; arg='&mut y'; R='x'; X='x.*'
        elif root=='ノード': top.append(f'struct NC {{ c: &mut {t} }} new unsafe tree\nvar gy: {t}\n'); init.append(f'gy = {v1}'); pre.append('let x = new NC(&mut gy)'); R='x.c'; X='x.c.*'
        else: raise No('この元に、参照の先は作っていない')
    else:
        if root in('変数','クロージャの外の変数'): pre.append('var x = mkc()'); R='x'
        elif root=='値の引数': par=f'mut x: {C}'; arg='mkc()'; R='x'
        elif root=='&引数の先': par=f'x: &{C}'; init.append('var y = mkc()'); arg='&y'; R='x.*'
        elif root=='&mut引数の先': par=f'x: &mut {C}'; init.append('var y = mkc()'); arg='&mut y'; R='x.*'
        elif root=='[]mut引数の先': par=f'x: []mut {C}'; init+=[f'var y: [2]{C}','y[0] = mkc()','y[1] = mkc()']; arg='&mut y[..]'; R='x[0]'
        elif root=='グローバル': top.append(f'var x: {C}\n'); init.append('x = mkc()'); R='x'; glob=True
        elif root=='ノード': top.append(f'struct NC {{ c: {C} }} new unsafe tree\n'); pre.append('let x = new NC(mkc())'); R='x.c'
        elif root=='関数がくれる参照': top.append(f'var x: {C}\n'); init.append('x = mkc()'); fn.append(f'fn to() -> &mut {C} {{ return &mut x }}\n'+(f'fn to2() -> &mut {C} {{ return to() }}\n' if out=='先の関数へ' else '')); R='to2().*' if out=='先の関数へ' else 'to().*'; glob=True
        elif root=='名前の無い値': R='mkc()'
        elif root=='名前の先': pre+=[f'var y = Some(mkc())','if let Some(ref mut x) = y {']; post.append('}'); R='x.*'
        X=R+way
    p=lambda s: s.replace('.*.','.').replace('.*[','[')
    enum=way=='ENUM'
    if enum:
        X=None
    else: X=p(X)
    # ---- how it is looked at: an expression, or a head that opens a block; the type; how it is used
    head=None; E=None; mut=False
    if enum:
        if view not in('ref','ref mut'): raise No('形の中は ref だけ')
        head=f'if let H({view} v) = {R} {{'; VT='&'+('mut ' if view=='ref mut' else '')+t; mut=view=='ref mut'
    elif view in('&','&mut'):
        if step=='一部': E=view+(' ' if 0 else '')+X; VT=('[]mut ' if view=='&mut' else '[]')+t; mut=view=='&mut'; E=('&mut ' if mut else '')+X
        else: E=('&mut ' if view=='&mut' else '&')+X; VT=('&mut ' if view=='&mut' else '&')+t; mut=view=='&mut'
    elif view in('[a..b]','&mut [a..b]'):
        if view[0]=='&' and g('中身')=='読む参照' and step not in('配列の要素','リストの要素','一部'): raise No('読むだけの先')
        mut=view[0]=='&'
        if step=='一部': E=('&mut ' if mut else '')+X; el=t
        elif sl: E=('&mut ' if mut else '')+X+'[..]'; el=sl[0]
        elif step in('配列の要素','リストの要素'): E=('&mut ' if mut else '')+p(R)+'[..]'; el=t
        else: raise No('切り出す所が無い')
        VT=('[]mut ' if mut else '[]')+el
    elif view in('ref','ref mut'):
        if not pat: raise No('名前を付ける形が無い')
        mut=view=='ref mut'; head=f'if let {pat[0]}({view} v) = {X} {{'; VT='&'+('mut ' if mut else '')+pat[1]
        fn.append(f'fn si(p: &{pat[1]}) {{ {pat[2]} }}\n')
    elif view.startswith('for') or view in CHAINS:
        if step=='一部': S=X; el=t
        elif sl: S=X; el=sl[0]
        elif step in('配列の要素','リストの要素'): S=p(R); el=t
        else: raise No('回す物が無い')
        if view=='for 値' and el in('EV','ST','OW','WE') or view=='for 値' and el[0]=='[' and el[1]!=']': raise No('写せない要素')
        if view=='for 値': head=f'for v in {S} {{'; VT=el
        elif view=='for &': head=f'for v in &{S} {{'; VT='&'+el
        elif view=='for &mut': head=f'for v in &mut {S} {{'; VT='&mut '+el; mut=True
        elif view=='鎖 enumerate': head=f'for (vi, v) in (&{S}).enumerate() {{'; VT='&'+el
        elif view=='鎖 zip': head=f'for (v, vi) in (&{S}).zip(a2) {{'; VT='&'+el
        elif view=='鎖 follow': raise No('follow は別に作る')
        elif view=='鎖 map': head=f'for v in (&{S}).map(|q| q) {{'; VT='&'+el
        else: head=f'for v in (&{S}){CHAINS[view]} {{'; VT='&'+el
    elif view in('Sharedの写し','値の写し'): E=X; VT=t; mut=False
    elif view in('クロージャが使う','見ない(元を後で使う)'): E=None; VT=None
    elif view=='next':
        if sl: E=X+'[..]'; el=sl[0]
        elif step in('配列の要素','リストの要素'): E=p(R)+'[..]'; el=t
        else: raise No('回す物が無い')
        top.append(f'struct NX {{ s: []{el}, i: usize }} next step\n'); fn.append(f'fn step(it: &mut NX) -> Option<&{el}> {{ if it.i == it.s.len {{ return None }}\n it.i += 1\n return Some(&it.s[it.i - 1]) }}\n')
        head=f'for v in NX({E}, 0) {{'; VT='&'+el
        if who=='nextの関数': raise No('next は1つ')
    elif view=='途中の住所':
        if when=='番号の中':
            if step in('配列の要素','リストの要素'): E=p(R); el=t
            elif sl: E=X; el=sl[0]
            else: raise No('番号が無い')
            VT='[]'+el
        else: E='&'+X; VT='&'+t
    elif view=='番地':
        if step=='一部': raise No('番地は1つの物')
        E=f'(&mut {X}) as *{t}'; VT='*'+t
    elif view=='範囲の知識': raise No(view+'は別に作る')
    # ---- how what was seen is shown
    def show(v,vt=None):
        vt=vt or VT
        if vt.startswith('&mut '): vt='&'+vt[5:]
        vt=vt.replace('[]mut ','[]',1) if vt.startswith('[]mut') and vt!=t else vt
        if g('中身')=='関数' and vt in(t,'&'+t): return f'sh({v}{".*" if vt!=t else ""})'
        if vt=='*'+t: return f'unsafe {{ sh(&{v}.*) }}'
        if vt=='&'+t: return f'sh({v})'
        if pat and vt=='&'+pat[1] and head and not enum: return f'si({v})'
        if vt==t: return f'sh(&{v})'
        if vt=='[]'+t: return f'for q in &{v} {{ sh(q) }}'
        if sl and vt=='[]'+sl[0]: return f'{sl[1]}({v})'
        if sl and vt=='&'+sl[0]: return f'print("{{{v}.*}} ")'
        if sl and vt==sl[0]: return f'print("{{{v}}} ")'
        raise No('見せ方が無い '+vt)
    # ---- what happens in between, done to a place
    whole=lambda q,qt: q+' = mkd()' if qt=='C' else q+f' = {v2}'
    def op(q):    # q: the place of the T
        if mid=='何もしない': return ''
        if mid in('丸ごと書く','片付く'): return f'{q} = {v2}'
        if mid=='別の形にする':
            if not pat and g('中身') not in('番号だけのenum','bool'): raise No('形が無い')
            return f'{q} = {v2}'
        if mid=='一部を書く':
            if not part: raise No('一部が無い')
            return part.replace('@',q)
        if mid=='足す代入':
            if g('中身')!='整数': raise No('数でない')
            return f'{q} += 84'
        if mid=='数が減る':
            if g('中身') not in('数のリスト','ほかのリスト'): raise No('リストでない')
            return f'{q}.clear()'
        if mid=='数が増える':
            if g('中身') not in('数のリスト','ほかのリスト'): raise No('リストでない')
            return f'{q}.push({"85" if g("中身")=="数のリスト" else chr(34)+"UVW"+chr(34)})'
        if mid=='短いリストに替える':
            if g('中身') not in('数のリスト','ほかのリスト'): raise No('リストでない')
            return f'{q} = {v2}'
        if mid=='replace': return f'let old = replace(&mut {q}, {v2})'
        if mid=='写す':
            if g('中身') in('持ち主','書ける参照','印'): raise No('写せない')
            return f'let r = {q}'
        if mid=='読む':
            k=g('中身')
            if k in('整数','bool'): return f'if {q} == {v2} {{ print("= ") }}'
            if k in('読む参照','書ける参照','配列','数のリスト','ほかのリスト'): return f'if {q}.len == 9 {{ print("= ") }}'
            if k in('番号だけのenum',): return f'match {q} {{ Q => print("q ")\n  R => print("r ") }}'
            if pat: return f'if let {pat[0]}(_) = {q} {{ print("= ") }}'
            if k=='構造体': return f'if {q}.n == 9 {{ print("= ") }}'
            return show(q,t)
        if mid=='自分を見る値を入れる':
            fn.append(f'fn mf(p: &{t}) -> {t} from p {{ return p.* }}\n'); return f'{q} = mf(&{q})'
        if mid=='&で貸す': return f'sh(&{q})' if g('中身')!='関数' else f'sh({q})'
        if mid=='&mutで貸す': return f'chg(&mut {q})'
        if mid=='クロージャを作る': return f'run(|| {{ {q} = {v2} }})'
        if mid=='渡す': return f'eat({q})'
        raise No(mid+'は別に作る')
    if '&mutで貸す'==mid and g('中身')=='関数': raise No('関数の値は、書くために貸せない')
    if '&mutで貸す'==mid: fn.append(f'fn chg(p: &mut {t}) {{ p.* = {v2} }}\n')
    if '渡す'==mid: fn.append(f'fn eat(p: {t}) {{ }}\n')
    Q=None if enum else X
    if step=='一部': Q=p(R)+'[0]'
    VV='I(21845, 21845)'
    def opw(q):
        if mid in('丸ごと書く','別の形にする','片付く'): return f'{q} = {VV}'
        if mid=='replace': return f'let old = replace(&mut {q}, {VV})'
        if mid=='&mutで貸す': fn.append(f'fn chw(p: &mut WE) {{ p.* = {VV} }}\n'); return f'chw(&mut {q})'
        if mid=='&で貸す' or mid=='読む': fn.append('fn rdw(p: &WE) { if let I(a, b) = p.* { print("I ") } }\n'); return f'rdw(&{q})'
        if mid=='クロージャを作る': return f'run(|| {{ {q} = {VV} }})'
        if mid=='渡す': fn.append('fn eaw(p: WE) { }\n'); return f'eaw({q})'
        if mid=='何もしない': return ''
        raise No('形の中へのほかの事')
    if root in('固定の文字列','名前の無い値') and mid!='何もしない': raise No('替える道が無い')
    if mid=='片付く':
        if g('中身')=='持ち主' and root not in('グローバル','ノード') and not par and store not in('しまわない','新しい変数') and who=='その場': mid='ブロックが終わる'
        elif who in('その場','片付ける関数'): who='片付ける関数'
        else: raise No('片付くは、片付ける関数がする')
    if mid=='番号を変える': raise No('番号は rng が作る')
    nm=pt.get('替える名前','同じ'); alias=None
    if nm!='同じ':
        if enum: raise No('形の中は、同じ名前で')
        if step=='参照の先': raise No('参照の先は、同じ名前で')
        if nm=='ノードの中の参照ごし': top.append(f'struct NA {{ p: &mut {C} }} new unsafe tree\n'); pre.append(f'let na = new NA(&mut {p(R)})'); R2='na.p.*'
        else: pre.append(f'let r5 = &mut {p(R)}'); R2='r5.*'
        Q=p(R2+(way if step!='一部' else '[0]')); alias=nm
    # who does it; in an expression it has to be a call that gives 0
    call=when!='次の文'
    n=[0]
    def doer():
        if mid in('何もしない','ブロックが終わる','回が終わる'):
            if who!='その場' or call: raise No('する事が無い')
            return ''
        PT,PL,A=(C,'p.*','&mut '+p(R)) if enum else (t,'p.*','&mut '+Q)
        rd=mid in('読む','&で貸す')
        if rd: A='&'+A[5:]
        inner=opw if enum else op
        amp='&' if rd else '&mut '
        if alias=='ノードの中の参照ごし': sig,ag,pl='na: Shared<NA>','na',Q
        elif glob and not alias: sig,ag,pl='','',p(R) if enum else Q
        elif root=='ノード': sig,ag,pl='x: Shared<NC>','x',p(R) if enum else Q
        else: sig,ag,pl=f'p: {amp}{PT}',A,None
        pl=pl or 'p.*'
        nl=lambda q: p(q)
        if mid=='渡す' and call and not enum and who in('その場','直の関数'): fn.append(f'fn ean(p: {t}) -> usize {{ return 0 }}\n'); return f'ean({Q})'
        if who=='その場' and not call: return inner(p(R) if enum else Q)
        if who in('その場','直の関数'): fn.append(f'fn m({sig}) -> usize {{ {inner(pl)}\n dirt()\n return 0 }}\n'); return f'm({ag})'
        if who=='先の関数':
            fn.append(f'fn m2({sig}) {{ {inner(pl)}\n dirt() }}\nfn m({sig}) -> usize {{ m2({sig.split(":")[0]})\n return 0 }}\n'); return f'm({ag})'
        if who=='再帰':
            s2=(sig+', ' if sig else '')+'n: u8'; a2=(ag+', ' if ag else '')
            fn.append(f'fn m({s2}) -> usize {{ if n > 0 {{ return m({((sig.split(":")[0]+", ") if sig else "")}n - 1) }}\n {inner(pl)}\n dirt()\n return 0 }}\n'); return f'm({a2}2)'
        if who=='表の関数':
            fn.append(f'fn m({sig}) -> usize {{ {inner(pl)}\n dirt()\n return 0 }}\n'); top.append(f'let tab: [1]fn({sig.split(": ",1)[1] if sig else ""}) -> usize = [m]\n'); return f'tab[0]({ag})'
        if who in('渡したクロージャ','クロージャの中'):
            q=p(R) if enum else Q
            if call: fn.append('fn runs(f: &fn() -> usize) -> usize { return f() }\n'); return f'runs(|| {{ {inner(q)}\n  0 }})'
            return f'run(|| {{ {inner(q)} }})'
        if who=='もらったクロージャ':
            if call or alias or not glob or par: raise No('もらうのは、グローバルを替える物')
            pt['もらう']=inner(p(R) if enum else Q); return 'f7()'
        if who=='片付ける関数':
            if not glob or alias:
                if root=='ノード' or alias=='ノードの中の参照ごし': raise No('ノードを持つ持ち主は作っていない')
                top.append(f'own struct DR {{ p: {amp}{PT} }} drop dr\n'); fn.append(f'fn dr(d: DR) {{ let DR(p) = d\n {inner("p.*")} }}\n'); mkdr=f'DR({A})'
            else: top.append('own struct DR { n: u8 } drop dr\n'); fn.append(f'fn dr(d: DR) {{ let DR(n) = d\n {inner(pl)} }}\n'); mkdr='DR(1)'
            if call: raise No('片付けは文の間')
            return f'if true {{ let d = {mkdr} }}'
        if who=='nextの関数':
            if call: raise No('回すのは文')
            if (glob or root=='ノード') and not alias: top.append('struct IT { n: u8'+(', x: Shared<NC>' if root=='ノード' else '')+' } next step\n'); a=pl if glob else 'it.'+pl; mk0='IT(0'+(', x)' if root=='ノード' else ')')
            else: top.append(f'struct IT {{ n: u8, p: {amp}{PT} }} next step\n'); a='it.p.*'; mk0=f'IT(0, {A})'
            fn.append(f'fn step(it: &mut IT) -> Option<u8> {{ if it.n == 1 {{ return None }}\n it.n = 1\n {inner(a)}\n return Some(1) }}\n'); return f'for z8 in {mk0} {{ print(". ") }}'
        if who=='ライブラリ':
            if enum or not(sl and sl[0]=='u8') or g('中身')=='読む参照' or mid not in('丸ごと書く','一部を書く'): raise No('ライブラリが書くのは、数の並び')
            if call: raise No('ライブラリの結果は数でない')
            return f'mem.fill(&mut {Q}[..], 85)'
        raise No(who+'は別に作る')
    M=doer()
    D=['dirt()'] if M and when=='次の文' else []
    # ---- how it goes on its way, and where it is put
    solo=mut or VT in('[]mut u8',)
    if view=='見ない(元を後で使う)':
        if mid in('何もしない','ブロックが終わる','回が終わる'): raise No('する事が無い')
        U=show(X,t)
        if when!='次の文':
            fn.append(f'fn se3(p: &{t}, n: usize, q: &{t}) -> usize {{ {show("p","&"+t)}\n return n }}\n')
            a,b=f'&{X}',f'&{X}'
            x={'後ろの引数':f'let r3 = se3(&dd, {M}, {b})','二項の右':f'let r3 = {M} + se3({a}, 0, {b})','printの中':f'print("{{{M}}} {{se3({a}, 0, {b})}}")' if '\n' not in M else None,'条件の中':f'if {M} == 0 && se3({a}, 0, {b}) == 0 {{ print("c ") }}','&&の右':f'if c() && {M} == 0 {{ print("c ") }}\n '+U}.get(when)
            if x is None: raise No('この時には作っていない')
            if when=='後ろの引数': pre.insert(0,f'let dd = {v1}')
            L=[x] if not second else [U,f'let r3 = {M}']
        else: L=wrap(flow,[],[M],[U],second)
        return done(pt,top,fn,init,pre,post,L,par,arg,body,root,glob)
    if view=='クロージャが使う':
        if root not in('変数','クロージャの外の変数','名前の先','&mut引数の先','値の引数'): raise No('クロージャの外の変数でない')
        if when!='次の文' or flow!='まっすぐ' or store not in('しまわない','新しい変数'): raise No('クロージャは渡すだけ')
        # the closure looks; who gets it does the rest by a reference
        fn.append(f'fn both(f: &fn(), p: &mut {t}) {{ {"" if second else "f()"}\n {op("p.*") if mid not in("何もしない","ブロックが終わる","回が終わる") else ""}\n f() }}\n')
        lines=[f'both(|| sh(&{Q}), &mut {Q})'] if not second else [f'run(|| sh(&{Q}))',M]
        return done(pt,top,fn,init,pre,post,lines,par,arg,body,root,glob)
    N='v'
    if head and store in('新しい変数','しまわない') : N='v'
    pass_=lambda e: e
    if out=='なし': pass
    elif out in('fromの結果','fromに無い物を返す','return','先の関数へ','&fnの引数','fnの値','クロージャ','ifやmatchの値','break値','replaceの値','分解','?','let else','片付ける関数','ライブラリ','クロージャの本体の値','&mut引数'):
        if head and out not in('&mut引数',): e0='v'
        if out in('fromの結果','return','先の関数へ'):
            fn.append(f'fn idf(p: {VT}) -> {VT} {{ return p }}\n'); pass_=lambda e: f'idf({e})'
            if out=='fromの結果': fn[-1]=f'fn idf(p: {VT}, q: {VT}) -> {VT} from p {{ return p }}\n'; pass_=lambda e: f'idf({e}, {other()})'
            if out=='先の関数へ': fn.append(f'fn ide(p: {VT}) -> {VT} {{ return idf(p) }}\n'); pass_=lambda e: f'ide({e})'
        elif out=='fromに無い物を返す': fn.append(f'fn idg(p: {VT}, q: {VT}) -> {VT} from q {{ return p }}\n'); pass_=lambda e: f'idg({e}, {other()})'
        elif out in('fnの値',):
            fn.append(f'fn idf(p: {VT}) -> {VT} {{ return p }}\n'); pre.append(f'let fv: fn({VT}) -> {VT} = idf'); pass_=lambda e: f'fv({e})'
        elif out=='&fnの引数': fn.append(f'fn ask(p: {VT}, f: &fn({VT}) -> {VT}) -> {VT} from (p, f) {{ return f(p) }}\n'); pass_=lambda e: f'ask({e}, |q| q)'
        elif out in('クロージャ','クロージャの本体の値'): fn.append(f'fn got(f: &fn() -> {VT}) -> {VT} {{ return f() }}\n'); pass_=lambda e: f'got(|| {e})'
        elif out in('ifやmatchの値','break値','ライブラリ','片付ける関数','if letで受ける','matchで受ける','while letで受ける'): pass
        elif out=='ifやmatchの値': pass_=lambda e: f'if c() {{ {e} }} else {{ {e} }}'
        elif out=='break値': pass_=lambda e: f'loop {{ break {e} }}'
        elif out=='let else': pass
        elif out=='?': fn.append(f'fn qq(p: {VT}) -> Option<{VT}> {{ let q = Some(p)?\n return Some(q) }}\n')
        elif out=='分解': top.append(f'struct TW {{ v: {VT}, n: u8 }}\n')
        elif out=='replaceの値': pass
        elif out=='&mut引数': fn.append(f'fn put(to: &mut {VT}, p: {VT}) {{ to.* = p }}\n')
        else: raise No(out+'は別に作る')
    # a value to begin with, for who gets another one later
    def other():
        if VT.startswith('[]'): el=VT[2:].replace('mut ','',1) if VT.startswith('[]mut') else VT[2:]; pre.insert(0,f'var dd: [1]{el}'); return ('&mut ' if mut else '')+'dd[..]'
        if VT[0]=='&': tt=VT[5:] if mut else VT[1:]; pre.insert(0,f'var dd: {tt} = {v1 if tt==t else ("one" if tt=="u8" else chr(34)+"zz"+chr(34) if tt=="[]u8" else "3" if tt=="u16" else "&one")}'); return ('&mut ' if mut else '&')+'dd'
        return v1 if VT==t else 'one' if VT=='u8' else '"zz"'
    e='v' if head else E; lead=[]
    get='w'
    REC={'if letで受ける':('if let Some(h1) = oid(@) {','}'),'matchで受ける':('match oid(@) { Some(h1) => {',' }\n  None => { } }'),'while letで受ける':('while let Some(h1) = oid(@) {','break }')}
    rec=None
    if out in REC:
        if head: raise No('もう形の中')
        fn.append(f'fn oid(p: {VT}) -> Option<{VT}> {{ return Some(p) }}\n'); rec=(REC[out][0].replace('@',e),REC[out][1])
        if store in('しまわない','新しい変数') and when=='次の文' and use!='片付けが使う': head,tail_=rec; get='h1'; rec=None
        elif use=='片付けが使う' or when!='次の文' and store in('しまわない','新しい変数'): raise No('形で受けた物は、文で使う')
        e='h1'
    if out in REC: pass
    elif out=='replaceの値': o=other(); lead=[f'var h0 = {pass_(e)}']; e=f'replace(&mut h0, {o})'
    elif out=='分解': lead=[f'let TW(h1, h2) = TW({e}, 1)']; e='h1'
    elif out=='ライブラリ':
        if VT!='[]u8': raise No('ライブラリは文字の並び')
        e=f'str.trim({e})'
    elif out=='片付ける関数':
        top.append(f'own struct HP {{ v: {VT} }} drop hp\n'); fn.append('fn hp(o: HP) { let HP(v) = o\n print("- ") }\n'); pre.append(f'var hh = HP({other()})'); lead=[f'hh.v = {e}']; e='hh.v' if not mut else ('&mut hh.v.*' if VT[0]=='&' else '&mut hh.v[..]')
    elif out=='let else': lead=[f'let Some(h1) = Some({e}) else {{ return }}']; e='h1'
    elif out=='ifやmatchの値': lead=[f'let h1 = if c() {{ {e} }} else {{ {e} }}']; e='h1'
    elif out=='break値': lead=[f'let h1 = loop {{ break {e} }}']; e='h1'
    elif out=='?': lead=[f'let Some(h1) = qq({e}) else {{ return }}']; e='h1'
    else: e=pass_(e)
    if out in REC and rec is None: pass
    elif store=='しまわない':
        if when!='次の文':get=e
        elif head and out=='なし': get='v'
        else: lead.append(f'let w = {e}')
    elif store=='新しい変数':
        if head and out=='なし': get='v'
        else: lead.append(f'let w = {e}')
    elif store in('前からある変数','ループの前の変数'): pre.append(f'var w = {other()}'); lead.append(f'w = {e}')
    elif store=='値の無い変数':
        if VT[0]=='&': raise No('参照に、値の無い変数は無い')
        pre.append(f'var w: {VT}'); lead.append(f'w = {e}')
    elif store=='欄': top.append(f'struct HW {{ v: {VT}, n: u8 }}\n'); pre.append(f'var h = HW({other()}, 1)'); lead.append(f'h.v = {e}'); get='h.v'
    elif store=='配列の要素':
        if VT[0]=='&': raise No('参照の配列は、初めの値が要る')
        o=other(); pre+=[f'var h: [2]{VT}',f'h[0] = {o}']; lead.append(f'h[0] = {e}'); get='h[0]'
    elif store=='リスト': pre.append(f'var h: [..2]{VT} = []'); lead.append(f'h.push({e})'); get='h[0]'
    elif store=='enumの中': pre.append(f'var h: Option<{VT}> = None'); lead.append(f'h = Some({e})'); get='OPT'
    elif store=='外の変数': pre.append(f'var w = {other()}'); lead.append(f'run(|| {{ w = {e} }})')
    elif store=='&mut引数の先':
        if out!='&mut引数': fn.append(f'fn put(to: &mut {VT}, p: {VT}) {{ to.* = p }}\n')
        o=other()
        if glob and not head and out=='&mut引数': fn[-1]=f'fn put(to: &mut {VT}) {{ to.* = {e} }}\n'; lead.append('put(&mut w)')
        else: lead.append(f'put(&mut w, {e})')
        pre.append(f'var w = {o}')
    elif store=='クロージャの引数の先': fn.append(f'fn putf(to: &mut {VT}, f: &fn(&mut {VT})) {{ f(to) }}\n'); pre.append(f'var w = {other()}'); lead.append(f'putf(&mut w, |q| {{ q.* = {e} }})')
    elif store=='グローバル': top.append(f'var gw: {VT}\n' if VT[0]!='&' else f'var h: Option<{VT}>\n'); lead.append(f'gw = {e}' if VT[0]!='&' else f'h = Some({e})'); get='gw' if VT[0]!='&' else 'OPT'
    elif store=='ノードの欄': top.append(f'struct NW {{ v: {VT} }} new unsafe tree\n'); o=other(); pre.remove(pre[0]) if VT[0] in '&[' and o.endswith(('dd','dd[..]')) else None; top.append(f'var dd: '+((VT[5:] if mut else VT[1:]) if VT[0]=='&' else '[1]'+(VT[6:] if VT.startswith('[]mut') else VT[2:]))+'\n') if o.endswith(('dd','dd[..]')) else None; pre.append(f'let h = new NW({o})'); lead.append(f'h.v = {e}'); get='h.v'
    if rec: lead=[rec[0]]+lead+[rec[1]]
    # ---- the last use
    def used(v,vt=None):
        s=None; vt=vt or VT
        if use=='読む': s=show(v,vt)
        elif use=='関数へ': s=show(v,vt)
        elif use=='長さを見る':
            if not vt.startswith('[]'): raise No('長さが無い')
            s=f'print("{{{v}.len}} ")'
        elif use=='番号にする':
            if vt not in('&u8','u8','&mut u8','[]u8','[]mut u8'): raise No('番号にならない')
            pre.insert(0,'let tt = a1'); s=f'print("{{tt[usize({v}{".*" if vt[0]=="&" else "[0]" if vt[0]=="[" else ""} & 1)]}} ")'
        elif use=='形を見る':
            if vt.lstrip('&').replace('mut ','')!=t or not pat: raise No('形が無い')
            s=f'if let {pat[0]}(_) = {v}{".*" if vt[0]=="&" else ""} {{ print("y ") }} else {{ print("n ") }}'
        elif use=='書く':
            if not mut: raise No('書けない')
            el=vt.replace('[]mut ','').replace('&mut ','')
            val=v2 if el==t else {'u8':'85','u16':'85','[]u8':'"UVW"','&u8':'&two'}.get(el)
            if not val: raise No('書く値が無い')
            s=f'{v}{".*" if vt[0]=="&" else "[0]"} = {val}'
        elif use=='貸し直す':
            if vt[0]=='&': s=show(f'&{v}.*',vt)
            elif vt.startswith('[]'): s=show(f'{v}[..]',vt)
            else: raise No('参照でない')
        elif use=='回す':
            if not vt.startswith('[]'): raise No('回せない')
            el=vt[2:].replace('mut ','') if vt.startswith('[]mut') else vt[2:]
            s=f'for r in &{v} {{ {"sh(r)" if el==t else "print("+chr(34)+"{r.*} "+chr(34)+")"} }}'
        elif use=='比べる':
            if vt not in('&u8','&u16','u8','[]u8','bool'): raise No('比べない')
            s=f'if {v}{".*" if vt[0]=="&" else ""} == {"1" if "[" not in vt and vt!="bool" else chr(34)+"ab"+chr(34) if vt!="bool" else "true"} {{ print("y ") }} else {{ print("n ") }}'
        elif use in('fold','any','all','find','position','sum','count'):
            if vt not in('[]u8','[]mut u8'): raise No('鎖にならない')
            s={'fold':'print("{%s.fold(0, |a, b| a + b)} ")','sum':'print("{%s.sum()} ")','count':'print("{%s.count()} ")','any':'if %s.any(|q| q == 1) { print("y ") }','all':'if %s.all(|q| q != 1) { print("y ") }','find':'if let Some(q) = %s.find(|q| q != 0) { print("{q} ") }','position':'if let Some(q) = %s.position(|q| q == 1) { print("{q} ") }'}[use]%(v if vt=='[]u8' else v+'[..]')
        elif use=='返す': s=show(v,vt)
        elif use=='片付けが使う':
            s=None
        else: raise No(use+'は別に作る')
        return s
    def last():
        if get=='OPT':
            if use=='片付けが使う': raise No('片付け')
            return f'if let Some(r9) = h {{ {used("r9")} }}' if not solo else f'if let Some(ref mut r9) = h {{ {used("r9.*")} }}'
        return used(get)
    if use=='片付けが使う' and mid in('ブロックが終わる','回が終わる') and not head and not par and root=='変数' and store in('前からある変数','欄'):
        inner=pre_only(pre,'x','y'); outer=[l for l in pre if l not in inner and not l.startswith(('var w','var h '))]
        o='&mut dd' if VT.startswith('&mut') else '&dd' if VT[0]=='&' else '&mut dd[..]' if VT.startswith('[]mut') else 'dd[..]' if VT[0]=='[' else None
        if not o: raise No('参照でない')
        if not any(l.startswith('var dd') for l in outer): other(); outer=[pre[0]]+outer
        top.append(f'own struct HO {{ v: {VT} }} drop ho\n'); fn.append(f'fn ho(o: HO) {{ let HO(v) = o\n {show("v")} }}\n')
        ho=[f'var o3 = HO({o})']; put=[f'o3.v = {E}']
        if flow=='return の手前': return done(pt,top,fn,init,outer,[],(ho+inner if not second else inner+ho)+put+['if c() { return }'],par,arg,body,root,glob)
        return done(pt,top,fn,init,outer,[],['if true {' if mid=='ブロックが終わる' else 'for i in 0..2 {']+(ho+inner if not second else inner+ho)+put+['}'],par,arg,body,root,glob)
    if use=='片付けが使う':
        if head or store not in('新しい変数','しまわない') or when!='次の文': raise No('持ち主が持つのは、式で作れる物だけ')
        top.append(f'own struct HO {{ v: {VT} }} drop ho\n'); fn.append(f'fn ho(o: HO) {{ let HO(v) = o\n {show("v")} }}\n')
        lead[-1]=lead[-1].replace('let w = ','let w = HO(',1)+')'
        U=''
        lines=(lead+[M]+D) if not second else ['if true {']+lead+['}',M]
        return done(pt,top,fn,init,pre,post,wrap(flow,lines,[],[],second),par,arg,body,root,glob)
    U=last()
    # ---- when it happens
    if when!='次の文':
        if not M: raise No('する事が無い')
        if VT is None: raise No('')
        fn.append(f'fn see2(v: {VT}, n: usize) -> usize {{ {show("v")}\n return n }}\nfn see1(v: {VT}) -> usize {{ {show("v")}\n return 0 }}\n')
        if get=='OPT': raise No('Optionの中は、文で')
        if VT=='&fn(u8) -> u8': raise No('関数の値')
        gv=get
        if when=='渡した先の中':
            if head or enum or alias or Q is None: raise No('渡した先の中')
            q='p.*' if not glob else Q
            fn.append(f'fn in2(v: {VT}'+('' if glob else f', p: &mut {t}')+f') {{ {show("v")}\n {op(q)}\n dirt()\n {show("v")} }}\n')
            L=lead+([f'in2({gv}'+('' if glob else f', &mut {Q}')+')'] if not second else [show(gv),f'let r4 = {M}'])
            return done(pt,top,fn,init,pre,post,L,par,arg,body,root,glob)
        if store!='しまわない' or head: pass
        if when=='後ろの引数': x=f'let r3 = see2({gv}, {M})'
        elif when=='二項の右': x=f'let r3 = see1({gv}) + {M} + see1({gv})' if not solo else f'let r3 = see1({gv}) + {M}'
        elif when=='printの中' and '\n' in M: raise No('printの中に、行は入らない')
        elif when=='printの中': x=f'print("{{see1({gv})}}{{{M}}}{{see1({gv})}} ")'
        elif when=='条件の中': x=f'if see1({gv}) == {M} && see1({gv}) == 0 {{ print("c ") }}'
        elif when=='&&の右': x=f'if see1({gv}) == 0 && {M} == 0 && see1({gv}) == 0 {{ print("c ") }}'
        elif when=='構造体の値の後ろ':
            top.append(f'struct SV {{ v: {VT}, n: usize }}\n'); x=f'let r3 = SV({gv}, {M})\n '+show('r3.v')
        elif when=='番号の中':
            if not VT.startswith('[]'): raise No('番号が無い')
            el=VT[2:].replace('mut ','',1) if VT.startswith('[]mut') else VT[2:]
            x=f'let r3 = {gv if get!=E or not mut else "("+gv+")"}[{M}]\n '+(f'sh(&r3)' if el==t else 'print("{r3} ")')
        elif when=='代入の右':
            if not mut: raise No('書けない')
            if VT.startswith('[]mut'): x=f'{gv}[0] = '+('two' if 0 else '')+'u8('+M+')' if VT=='[]mut u8' else None
            else: x=f'{gv}.* = u8({M})' if VT=='&mut u8' else None
            if not x: raise No('右が数でない')
        if second:
            # the same with the call on a line of its own, after it
            x=x.replace(M,'0',1) if when!='番号の中' else x.replace(M,'0',1); mid_=['let r4 = '+M]
        else: mid_=[]
        lines=lead+[x]+mid_
        L=lines
        if flow!='まっすぐ': L=wrap(flow,lead,[x],mid_,second,simple=True)
        if head: L=[head]+L+['}']
        return done(pt,top,fn,init,pre,post,L,par,arg,body,root,glob)
    if mid=='ブロックが終わる' and out=='return' and root=='変数' and not head and store in('前からある変数','値の無い変数','グローバル'):
        inner=pre_only(pre,'x','y'); outer=[l for l in pre if l not in inner]
        if second: return done(pt,top,fn,init,[],[],inner+[f'let w = {E}',show('w')],par,arg,body,root,glob)
        fn.append(f'fn rr() -> {VT} {{ '+'\n '.join(inner+[f'return {E}'])+' }\n')
        return done(pt,top,fn,init,outer,[],[l.replace(f'idf({E})','rr()') for l in lead]+['dirt()',U],par,arg,body,root,glob)
    if mid=='ブロックが終わる':
        if root in('グローバル','ノード') or store in('しまわない','新しい変数') or par: raise No('終わる物でないか、外に置かない')
        inner=pre_only(pre,'x','y'); outer=[l for l in pre if l not in inner]
        L=['if true {']+inner+([head] if head else [])+lead+(['}'] if head else [])+([U] if second else [])+post+['}','dirt()']+([] if second else [U])
        return done(pt,top,fn,init,outer,[],L,par,arg,body,root,glob)
    if mid=='回が終わる':
        if root in('グローバル','ノード') or store in('しまわない','新しい変数') or par: raise No('終わる物でないか、外に置かない')
        inner=pre_only(pre,'x','y'); outer=[l for l in pre if l not in inner]
        L=['for i in 0..2 {']+([] if second else ['if i == 1 {',U,'}'])+['dirt()']+inner+([head] if head else [])+lead+(['}'] if head else [])+([U] if second else [])+post+['}']
        return done(pt,top,fn,init,outer,[],L,par,arg,body,root,glob)
    L=wrap(flow,lead,[M]+D,[U],second,inside=bool(head))
    if head:
        if out in REC: L=[head]+L+[tail_]
        elif store in('新しい変数','しまわない'): L=[head]+L+['}']
        else: L=[head]+lead+['}']+wrap(flow,[],[M]+D,[U],second)
    return done(pt,top,fn,init,pre,post,L,par,arg,body,root,glob)
def rng(pt,second):
    # what is known of a number: how it stood when it was looked at, and what it is when it is used
    g=lambda a: pt[a]
    root,mid,who,when,flow,body,num=[pt[a] for a in('元','間の事','だれが','いつ','道の形','体','数')]
    if mid not in('番号を変える','数が減る','短いリストに替える','何もしない'): raise No('番号には関わらない')
    if root in('固定の文字列','名前の無い値','ノード','&引数の先','名前の先') and mid=='番号を変える': raise No('番号の変数でない')
    top=[]; fn=[LISTS]; pre=[]; init=[]; par=None; arg=None
    V={'普通':'3','0':'0','いっぱい':'3','いっぱいの1つ外':'4','型の端':'65535','空':'1','1':'1'}.get(num)
    if V is None: raise No('この数は無い')
    L=mid!='番号を変える'; t='[..4]u8' if L else 'usize'; v='l4()' if L else '0'
    fn.append('fn l4() -> [..4]u8 { var l: [..4]u8 = []\n l.push(1)\n l.push(2)\n l.push(3)\n return l }\n')
    if root in('変数','クロージャの外の変数'): pre.append(f'var x: {t} = {v}'); X='x'; A='&mut x'
    elif root=='値の引数': par=f'mut x: {t}'; arg=v; X='x'; A='&mut x'
    elif root=='&mut引数の先': par=f'x: &mut {t}'; init.append(f'var y: {t} = {v}'); arg='&mut y'; X='x.*'; A='&mut x.*'
    elif root=='グローバル': top.append(f'var x: {t}\n'); init.append(f'x = {v}'); X='x'; A='&mut x'
    elif root=='ノード': top.append(f'struct NC {{ c: {t} }} new unsafe tree\n'); pre.append(f'let x = new NC({v})'); X='x.c'; A='&mut x.c'
    else: raise No('この元に、番号は作っていない')
    P=lambda q: q.replace('.*.','.').replace('.*[','[')
    op=lambda q: '' if mid=='何もしない' else P(f'{q} = {V}' if not L else f'{q}.clear()' if mid=='数が減る' else f'{q} = l2()')
    if not op('x'): M='' 
    elif who=='その場' and when=='次の文': M=op(X)
    elif who=='再帰' and root=='値の引数' and when=='次の文': M=''
    elif who in('その場','直の関数','先の関数'):
        s_,a_,q=('','',X) if root=='グローバル' else (f'p: &mut {t}',A,'p.*')
        fn.append(f'fn m({s_}) -> usize {{ {op(q)}\n return 0 }}\n'); M=f'm({a_})'
        if who=='先の関数': fn.append(f'fn m2({s_}) -> usize {{ return m({"p" if s_ else ""}) }}\n'); M=f'm2({a_})'
    elif who in('渡したクロージャ','クロージャの中'):
        fn.append('fn runs(f: &fn() -> usize) -> usize { return f() }\n'); M=f'run(|| {{ {op(X)} }})' if when=='次の文' else f'runs(|| {{ {op(X)}\n  0 }})'
    else: raise No(who+'は番号には作っていない')
    if L: C=P(f'2 < {X}.len'); U='print("{'+P(X+'[2]')+'} ")'; E=P(X+'[2]')
    elif num=='0': fn.append('fn no() -> usize { return 0 }\n'); C=f'{X} < s0.len'; U=f'let j = {X} / no()\n print("{{s0[j]}} ")'; E=f'a[{X}]'; pre[:0]=['let a = a1','let s0 = a[..]']
    else: C=f'{X} < 3'; U=f'print("{{a[{X}]}} ")'; E=f'a[{X}]'; pre.insert(0,'let a = a1')
    if who=='その場' and when=='条件の中' and not L and not second: # the right side changes it
        return done(pt,top,fn,init,pre,[],[f'if {X} < (replace(&mut {X}, {V}) & 0) + 3 {{',U,'}'],par,arg,body,root,root=='グローバル')
    if when!='次の文':
        if not M: raise No('する事が無い')
        if when=='条件の中' or when=='&&の右': B=[f'if {C} && {M} == 0 {{',U,'}'] if not second else [f'if {M} == 0 && {C} {{',U,'}']
        elif when=='二項の右': B=[f'if {C} {{',f'print("{{usize({E}) + {M} + usize({E})}} ")' if not second else U,'}']+([M] if second else [])
        elif when=='後ろの引数': fn.append('fn s2(a: u8, n: usize, b: u8) { print("{a}{b} ") }\n'); B=[f'if {C} {{',f's2({E}, {M}, {E})' if not second else U,'}']+(['let z7 = '+M] if second else [])
        elif when=='番号の中': B=[f'if {C} {{',f'print("{{{P(X+"[2 + "+M+"]") if L else "a["+M+" + "+X+"]"}}} ")','}']
        else: raise No('この時には作っていない')
    else: B=[f'if {C} {{']+wrap(flow,[],[M],[U],second)+['}']
    return done(pt,top,fn,init,pre,[],B,par,arg,body,root,root=='グローバル')
def marks(pt,second):
    # what was made while a mark was held, and the mark that goes
    g=lambda a: pt[a]
    root,mid,who,when,flow,store,out,body,view=[pt[a] for a in('元','間の事','だれが','いつ','道の形','しまう所','出る道','体','見方')]
    top=[]; fn=['fn churn() { for i in 0..3 { let q = new ND(21845, "UVW") } }\n']; init=[]; pre=[]; par=None; arg=None
    if when!='次の文': raise No('印は文で')
    # the mark
    if root in('変数','ノード','クロージャの外の変数'): pre.append('var m = mark()'); K='m'
    elif root=='値の引数': par='mut m: arena.Mark'; arg='mark()'; K='m'
    elif root=='&mut引数の先': par='m: &mut arena.Mark'; init.append('var y = mark()'); arg='&mut y'; K='m.*'
    else: raise No('印は置けない')
    VS={'&':('&u16','&n0.v'),'[a..b]':('[]u8','n0.s[..]'),'Sharedの写し':('Shared<ND>','n0'),'値の写し':('Shared<ND>','kq.k')}
    if view not in VS: raise No('印の間の物は、写しか、中を見る物')
    VT,E=VS[view]; sh='ss1'
    if view=='[a..b]': top.append('struct NL { line: [3]u8 } new unsafe tree\n'); pre.append('let n1 = new NL(a1)'); E='n1.line[..]'; fn[0]='fn churn() { for i in 0..3 { let q = new NL(a2) } }\n'
    else: pre.append('let n0 = new ND(1, "ab")')
    if view=='値の写し' and pt.get('アリーナ','1つ')=='1つ': top.append('struct NQ { k: Shared<ND> } new unsafe tree\n'); pre=['let nz = new ND(9, "old")','let kq = new NQ(nz)']+pre+['kq.k = n0']
    fn.append(f'fn ss1(p: {VT}) {{ '+{'&u16':'print("{p.*} ")','[]u8':'n8(p)','Shared<ND>':'print("{p.v} ")'}[VT]+' }\n')
    two=pt.get('アリーナ','1つ')
    if two!='1つ':
        if view not in('Sharedの写し','値の写し'): raise No('2つのアリーナは、ノードの写しで')
        top.append('var room2: [300]u8\nvar trees2: arena.Arena\nfn tree2(n: usize) -> *u8 { return arena.take(&mut trees2, n) }\nfn mark2() -> arena.Mark { return unsafe { arena.mark(&mut trees2) } }\nstruct OD { m: Shared<ND>, v: u16 } new unsafe tree2\n'); init.append('trees2 = unsafe { arena.new(&mut room2) }')
        VT,E='Shared<OD>','o0'; pre.append('let o0 = new OD(n0, 1)'); fn[-1]='fn ss1(p: Shared<OD>) { print("{p.m.v} ") }\n'
        if two=='印が別のアリーナ': pre=[l.replace('mark()','mark2()') for l in pre]; init=[l.replace('mark()','mark2()') for l in init]; arg=arg and arg.replace('mark()','mark2()'); fn[0]='fn churn() { let n = new ND(85, "UVW")\n for i in 0..3 { let q = new OD(n, 85) } }\n'
        n9='let n9 = new OD(new ND(9, "old"), 9)'
    else: n9='let n9 = new ND(9, "old")'
    e=E; lead=[]; old=[]
    REC={'if letで受ける':('if let Some(h1) = oid(@) {','}'),'matchで受ける':('match oid(@) { Some(h1) => {',' }\n  None => { } }'),'while letで受ける':('while let Some(h1) = oid(@) {','break }')}; rec=None
    if out in REC:
        fn.append(f'fn oid(p: {VT}) -> Option<{VT}> {{ return Some(p) }}\n'); rec=(REC[out][0].replace('@',e),REC[out][1])
    if view=='[a..b]' and out=='return': fn.append('fn fr(n: Shared<NL>) -> []u8 { return n.line[..] }\n'); e='fr(n1)'
    elif out in('fromの結果','return','先の関数へ'): fn.append(f'fn idf(p: {VT}) -> {VT} {{ return p }}\n'); e=f'idf({e})'
    elif out in('クロージャ','&fnの引数'): fn.append(f'fn got(f: &fn() -> {VT}) -> {VT} {{ return f() }}\n'); e=f'got(|| {e})'
    elif out=='replaceの値': old.append(f'var h0: {VT} = {E}'); lead=[f'let h1 = replace(&mut h0, {E})']; e='h1'
    elif out=='分解': top.append(f'struct TW {{ v: {VT}, n: u8 }}\n'); lead=[f'let TW(h1, h2) = TW({e}, 1)']; e='h1'
    elif out=='ifやmatchの値': lead=[f'let h1 = if c() {{ {e} }} else {{ {e} }}']; e='h1'
    elif out in REC: e='h1'
    elif out=='なし': pass
    else: raise No(out+'は印には作っていない')
    get='w'
    if store in('しまわない','新しい変数'): lead.append(f'let w = {e}')
    elif store in('前からある変数','ループの前の変数') and VT[0]=='S': init_=[n9,'var w = n9']; pre=init_+pre; lead.append(f'w = {e}')
    elif store=='グローバル': top.append(f'var kw: Option<{VT}>\n'); lead.append(f'kw = Some({e})'); get='OPT'; var='kw'
    elif store=='enumの中': pre.insert(0,f'var kw: Option<{VT}> = None'); lead.append(f'kw = Some({e})'); get='OPT'
    elif store=='ノードの欄': top.append(f'struct NK {{ k: Option<{VT}> }} new unsafe tree\n'); pre.insert(0,'let kn = new NK(None)'); lead.append(f'kn.k = Some({e})'); get='NK'
    elif store=='外の変数': pre.insert(0,f'var kw: Option<{VT}> = None'); lead.append(f'run(|| {{ kw = Some({e}) }})'); get='OPT'
    elif store=='&mut引数の先' and VT[0]=='S': fn.append(f'fn put(to: &mut {VT}, p: {VT}) {{ to.* = p }}\n'); pre=[n9,'var w = n9']+pre; lead.append(f'put(&mut w, {e})')
    else: raise No('印の間の物を、ここには作っていない')
    inside=rec and store in('しまわない','新しい変数')
    if rec and not inside: lead=[rec[0]]+lead+[rec[1]]
    U={'OPT':'if let Some(r9) = kw { ss1(r9) }','NK':'if let Some(r9) = kn.k { ss1(r9) }'}.get(get,'ss1(w)')
    end=lambda q: {'印が終わる':f'arena.back({q})','印を替える':f'{q} = mark()','印が移る':f'let m5 = {q}','アリーナを作り直す':'trees = unsafe { arena.new(&mut room) }','何もしない':''}.get(mid)
    if end('x') is None: raise No('印には関わらない')
    if K=='m.*' and mid in('印が終わる','印が移る'): raise No('借りた印は渡せない')
    own_=mid in('印が終わる','印が移る')
    P,A,q=('k: arena.Mark',K,'k') if own_ else ('k: &mut arena.Mark','&mut '+K,'k.*')
    if mid=='アリーナを作り直す': P,A,q='','','x'
    if mid=='何もしない': M=''
    elif who=='その場': M=end(K) if mid!='印が移る' else 'if true { '+end(K)+' }'
    elif who in('直の関数','先の関数','表の関数'):
        fn.append(f'fn m1({P}) {{ {end(q)} }}\n'); M=f'm1({A})'
        if who=='先の関数': fn.append(f'fn m2({P}) {{ m1({"k" if P else ""}) }}\n'); M=f'm2({A})'
        if who=='表の関数': top.append(f'let tab: [1]fn({P.split(": ",1)[1] if P else ""}) = [m1]\n'); M=f'tab[0]({A})'
    elif who in('渡したクロージャ','クロージャの中'):
        if own_: fn.append('fn getm(f: &fn(arena.Mark), k: arena.Mark) { f(k) }\n'); M=f'getm(|q3| {{ {end("q3")} }}, {K})'
        else: M=f'run(|| {{ {end(K)} }})'
    elif who=='片付ける関数' and own_: top.append('own struct DM { k: arena.Mark } drop dm\n'); fn.append(f'fn dm(d: DM) {{ let DM(k) = d\n {end("k")} }}\n'); M=f'if true {{ let d = DM({K}) }}'
    else: raise No(who+'は印には作っていない')
    B=wrap(flow,old+lead,[M,'churn()'],[U],second)
    if inside: B=[rec[0]]+B+[rec[1]]
    return done(pt,top,fn,init,pre,[],B,par,arg,body,root,False)
def pre_only(pre,*names): return [l for l in pre if any(l.startswith(k+n+' ') or l.startswith(k+n+':') for k in('var ','let ') for n in names) or l.startswith('if let')]
def wrap(flow,a,m,u,second,inside=False,simple=False):
    a,m,u=[[l for l in x if l] for x in(a,m,u)]
    if simple:
        if flow=='ifの片側': return a+['if c() {']+m+['}']+u
        if flow in('whileの次の回','loopとbreak','continue','forの中'): return a+['for i7 in 0..2 {']+m+['}']+u
        if flow=='matchの枝': return a+['match c() { true => {']+m+[' }','  false => { } }']+u
        return a+m+u
    if second:
        if flow=='ifの片側': return a+u+['if c() {']+m+['}']
        if flow=='matchの枝': return a+u+['match c() { true => {']+m+[' }','  false => { } }']
        if flow in('whileの次の回','loopとbreak','continue'): return a+['while c() {']+u+['}']+m
        if flow=='forの中': return a+['for i7 in 0..2 {']+u+['}']+m
        return a+u+m
    if flow=='まっすぐ': return a+m+u
    if flow=='ifの片側': return a+['if c() {']+m+['}']+u
    if flow=='matchの枝': return a+['match c() { true => {']+m+[' }','  false => { } }']+u
    if flow=='whileの次の回': return a+['while c() {']+u+m+['}']
    if flow=='loopとbreak': return a+['loop {']+m+['if c() { break }','}']+u
    if flow=='continue': return a+['for i7 in 0..3 {','if i7 == 1 { continue }']+u+m+['}']
    if flow=='forの中': return a+['for i7 in 0..2 {']+u+m+['}']
    if flow=='return の手前': return a+m+u+['if c() { return }']+u
def done(pt,top,fn,init,pre,post,L,par,arg,body,root,glob):
    L=[l for l in L if l]
    if root=='クロージャの外の変数' or body=='クロージャ':
        k=[l for l in pre]
        inner=['run(|| {']+L+['})']
        if root!='クロージャの外の変数' and not par: inner=['run(|| {']+k+L+post+['})']; k=[]; post=[]
        B=k+inner+post
    elif body=='片付ける関数':
        if par: raise No('片付ける関数は、引数を取らない')
        top.append('own struct BO { n: u8 } drop bo\n'); fn.append('fn bo(o: BO) { let BO(n) = o\n '+'\n '.join(pre+L+post)+' }\n'); B=['let bb = BO(1)']
    elif body=='鎖のクロージャ':
        if par: raise No('鎖の本体は、引数を取らない')
        if any('return' in l for l in L): raise No('鎖の本体は、途中で返れない')
        B=['for z9 in a1.map(|q9| {']+pre+L+post+[' q9 }) { print("{z9} ") }']
    else: B=pre+L+post
    body_=' '.join(L+pre+fn); uses=''.join(f'use {m}\n' for m in('mem','str') if m+'.' in body_)
    s=uses+PRE+''.join(top)+''.join(dict.fromkeys(fn))
    I=['trees = unsafe { arena.new(&mut room) }']+init
    if par:
        s+=f'fn body({par}) {{ '+'\n '.join(B)+' }\n'; I.append(f'body({arg})')
        if par=='mut x: usize' and pt['だれが']=='再帰': I.append('body(300)')
    elif pt.get('もらう'): s+='fn body(f7: &fn()) { '+'\n '.join(B)+' }\n'; I.append('body(|| { '+pt['もらう']+' })')
    elif body in('関数',): s+='fn body() { '+'\n '.join(B)+' }\n'; I.append('body()')
    else: I+=B
    return s+'fn main() { '+'\n '.join(I)+' }\n'
DEF=dict(替える名前='同じ',アリーナ='1つ',歩み='全体',中身='構造体',見方='&',しまう所='新しい変数',出る道='なし',間の事='丸ごと書く',だれが='その場',いつ='次の文',道の形='まっすぐ',使い方='読む',数='普通',体='関数',元='変数')
def near(pt,r,wild=0.0):
    # the point with these values that is as plain as it can be
    q=dict(pt); rest=[a for a in AX if a not in q]
    if wild: r.shuffle(rest)
    likes=dict(DEF)
    w,m=q.get('見方',''),q.get('間の事','')
    if m=='渡す': likes['中身']='持ち主'
    if m in('数が減る','数が増える','短いリストに替える'): likes['中身']='ほかのリスト'
    elif m=='別の形にする' or w.startswith('ref'): likes['中身']='数だけのenum' if q.get('元') in('グローバル','関数がくれる参照') or q.get('替える名前','同じ')=='ノードの中の参照ごし' or q.get('だれが')=='もらったクロージャ' else '値のあるenum'
    if w.startswith('ref') and q.get('替える名前')=='ノードの中の参照ごし': likes['元']='グローバル'
    elif m=='足す代入': likes['中身']='整数'
    elif w[:3]=='for' or w[:1]=='鎖' or w=='next' or '..' in w: likes['中身']='配列'
    u=q.get('使い方','')
    if u in('fold','any','all','find','position','sum','count','回す','長さを見る') or q.get('元')=='固定の文字列' or 'ライブラリ' in(q.get('出る道'),q.get('だれが')):
        if not w: likes['見方']='&mut [a..b]' if q.get('だれが')=='ライブラリ' and u in('書く','貸し直す') else '[a..b]'; w=likes['見方']
        if likes['中身'] in(DEF['中身'],): likes['中身']='配列'
    elif u in('番号にする','比べる') and likes['中身']==DEF['中身']: likes['中身']='整数'
    elif u=='形を見る' and likes['中身']==DEF['中身']: likes['中身']='値のあるenum'
    elif u in('書く','貸し直す') and not w: likes['見方']='&mut'; w='&mut'
    if q.get('しまう所') in('値の無い変数','配列の要素') and not w: likes['見方']='値の写し'; w='値の写し'; likes['中身']='整数' if likes['中身']==DEF['中身'] else likes['中身']
    k=q.get('中身',likes['中身'])
    if k not in('読む参照','書ける参照','配列','数のリスト','ほかのリスト') and w!='途中の住所': likes['歩み']='配列の要素' if w[:3]=='for' or w[:1]=='鎖' or w=='next' or '..' in w else '全体'
    if m in('印が終わる','印を替える','印が移る','アリーナを作り直す'): likes['見方']='Sharedの写し'; likes['中身']='Shared'; likes['元']='ノード'
    if q.get('使い方')=='片付けが使う' and m not in('ブロックが終わる','回が終わる'): likes['しまう所']='新しい変数'
    if q.get('だれが')=='もらったクロージャ': likes['元']='グローバル'
    if m in('ブロックが終わる','回が終わる'): likes['しまう所']='前からある変数'
    for a in rest:
        c=[v for v in AX[a] if axes.ok({**q,a:v})]
        if likes[a] in c and r.random()>=wild: q[a]=likes[a]
        elif c: q[a]=r.choice(c)
        else: return None
    return q if axes.ok(q) else axes.whole(pt,r)
