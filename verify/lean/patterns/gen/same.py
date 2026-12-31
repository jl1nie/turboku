# same.py OUT: the ways to say the same of same-meaning-ja.md, each as two programs. cmp_same.py runs them and compares what is printed and what is refused.
import sys,itertools
PRE='''use con
use fmt
own struct F { n: u8 } drop shut
fn shut(f: F) { let F(n) = f
 print("-{n} ") }
fn open(n: u8) -> F { print("+{n} ")
 return F(n) }
fn t(n: u8) -> u8 { print("<{n}>")
 return n }
fn u(n: usize) -> usize { print("<{n}>")
 return n }
fn w(n: u16) -> u16 { print("<{n}>")
 return n }
fn b(x: bool) -> bool { print("<b>")
 return x }
let a3: [3]u8 = [5, 6, 7]
let a5: [5]u8 = [1, 2, 3, 4, 5]
let a1: [1]u8 = [9]
fn l0() -> [..4]u8 { var l: [..4]u8 = []
 return l }
fn l2() -> [..4]u8 { var l: [..4]u8 = []
 l.push(8)
 l.push(9)
 return l }
struct N { v: u8, next: Option<Shared<N>> } new unsafe take
var room: [200]u8
var low: usize = 200
fn take(n: usize) -> *u8 { low -= n
 return (&mut room[low]) as *u8 }
fn li(n: u8) -> Option<Shared<N>> { var l: Option<Shared<N>> = None
 for i in 0..usize(n) { l = Some(new N(u8(i) + 1, l)) }
 return l }
fn op(n: u8) -> Option<u8> { print("?{n} ")
 if n == 0 { return None }
 return Some(n) }
fn rs(n: u8) -> Result<u8, u8> { print("?{n} ")
 if n == 0 { return Err(77) }
 return Ok(n) }
struct S3 { i: u8, n: u8 } next step
fn step(s: &mut S3) -> Option<u8> { print(".")
 if s.i == s.n { return None }
 s.i += 1
 return Some(s.i) }
var g: u8
var gu: u16
'''
P=[]
def pair(name,left,right,top=''): P.append((name,top,left,right))
SRC=[('配列','let xs = a3',3),('5つ','let xs = a5',5),('1つ','let xs = a1',1),('スライス','let ys = a5\n let xs = ys[1..4]',3),('空のスライス','let ys = a5\n let xs = ys[2..2]',0),('空のリスト','let xs = l0()',0),('リスト','let xs = l2()',2)]
BODY=[('そのまま','print("{v} ")'),('break','if v == 6 { break }\n print("{v} ")'),('continue','if v == 6 || v == 2 { continue }\n print("{v} ")'),('片付け','let f = open(v)\n if v == 6 { break }\n print("{v} ")')]
# 1
for a,e in [('0','3'),('2','2'),('3','1'),('0','1'),('253','255')]:
    for bn,bd in BODY: pair(f'1 {a}..{e} {bn}',f'for v in t({a})..t({e}) {{ {bd} }}',f'var i = t({a})\n let e = t({e})\n while i < e {{ let v = i\n i += 1\n {bd} }}')
pair('1 上限まで','for v in 65533..65535 { print("{u(v)} ") }','var i: usize = 65533\n while i < 65535 { print("{u(i)} ")\n i += 1 }')
# 2, 3
for sn,s,n in SRC:
    for bn,bd in BODY: pair(f'2 {sn} {bn}',f'{s}\n for v in xs {{ {bd} }}',f'{s}\n var i: usize = 0\n while i < xs.len {{ let v = xs[i]\n i += 1\n {bd} }}')
    if 'スライス' not in sn:
        m=s.replace('let xs','var xs')
        pair(f'3 {sn}',f'{m}\n for p in &mut xs {{ p.* = t(p.*) + 1 }}\n for v in xs {{ print("{{v}} ") }}',f'{m}\n var i: usize = 0\n while i < xs.len {{ xs[i] = t(xs[i]) + 1\n i += 1 }}\n for v in xs {{ print("{{v}} ") }}')
# 4
for n in (0,3):
    for bn,bd in BODY: pair(f'4 {n} {bn}',f'for v in S3(0, {n}) {{ {bd} }}',f'var s = S3(0, {n})\n loop {{ let Some(v) = step(&mut s) else {{ break }}\n {bd} }}')
# 5 to 11
MAPS=[('式','|x| t(x) + 1','let v = t(x) + 1'),('ブロック','|x| { let y = t(x)\n  y + 1 }','let y = t(x)\n let v = y + 1'),('配列のブロック','|x| { var q: [2]u8\n  q[0] = x\n  q[1] = t(x)\n  q[0] + q[1] }','var q: [2]u8\n q[0] = x\n q[1] = t(x)\n let v = q[0] + q[1]')]
for sn,s,n in SRC:
    for mn,l,r in MAPS:
        for bn,bd in BODY: pair(f'5 {sn} {mn} {bn}',f'{s}\n for v in xs.map({l}) {{ {bd} }}',f'{s}\n for x in xs {{ {r}\n {bd} }}')
    for fn_,c in [('半分','x & 1 == 1'),('0個','x == 99'),('全部','x != 99')]:
        for bn,bd in BODY: pair(f'6 {sn} {fn_} {bn}',f'{s}\n for v in xs.filter(|x| b({c})) {{ {bd} }}',f'{s}\n for x in xs {{ if b({c}) {{ let v = x\n {bd} }} }}')
    for s2,l2 in [('a3',3),('a5',5),('a1',1)]:
        pair(f'7 {sn} {s2}',f'{s}\n let zs = {s2}\n for (v, z) in xs.zip(zs) {{ print("{{v}},{{z}} ") }}',f'{s}\n let zs = {s2}\n var i: usize = 0\n while i < xs.len && i < zs.len {{ print("{{xs[i]}},{{zs[i]}} ")\n i += 1 }}')
    pair(f'8 {sn} 分けて',f'{s}\n for (i, v) in xs.enumerate() {{ print("{{i}}:{{v}} ") }}',f'{s}\n var i: usize = 0\n for v in xs {{ print("{{i}}:{{v}} ")\n i += 1 }}')
    pair(f'8 {sn} 1つで',f'{s}\n for p in xs.enumerate() {{ print("{{p.0}}:{{p.1}} ") }}',f'{s}\n var i: usize = 0\n for v in xs {{ print("{{i}}:{{v}} ")\n i += 1 }}')
    pair(f'8 {sn} 1つでmap',f'{s}\n for v in xs.enumerate().map(|p| p.1) {{ print("{{v}} ") }}',f'{s}\n for v in xs {{ print("{{v}} ") }}')
    for e,l,r in [('sum','let r = xs.sum()','var r: u8 = 0\n for x in xs { r += x }'),('count','let r = xs.count()','var r: usize = 0\n for x in xs { r += 1 }'),('fold','let r = xs.fold(3, |a, x| a * 2 + t(x))','var r: u8 = 3\n for x in xs { r = r * 2 + t(x) }'),
      ('any','let r = xs.any(|x| t(x) == 6)','var r = false\n for x in xs { if t(x) == 6 { r = true\n  break } }'),('all','let r = xs.all(|x| t(x) < 6)','var r = true\n for x in xs { if !(t(x) < 6) { r = false\n  break } }')]:
        pair(f'10 {sn} {e}',f'{s}\n {l}\n print("{{r}}")',f'{s}\n {r}\n print("{{r}}")')
    pair(f'10 {sn} find',f'{s}\n if let Some(q) = xs.find(|x| t(x) > 5) {{ print("{{q}}") }} else {{ print("-") }}',f'{s}\n var r: Option<u8> = None\n for x in xs {{ if t(x) > 5 {{ r = Some(x)\n  break }} }}\n if let Some(q) = r {{ print("{{q}}") }} else {{ print("-") }}')
    pair(f'10 {sn} position',f'{s}\n if let Some(q) = xs.position(|x| t(x) > 5) {{ print("{{q}}") }} else {{ print("-") }}',f'{s}\n var r: Option<usize> = None\n var i: usize = 0\n for x in xs {{ if t(x) > 5 {{ r = Some(i)\n  break }}\n i += 1 }}\n if let Some(q) = r {{ print("{{q}}") }} else {{ print("-") }}')
    pair(f'9 {sn} rev',f'{s}\n for v in xs.rev() {{ print("{{v}} ") }}',f'{s}\n var i = xs.len\n while i > 0 {{ i -= 1\n print("{{xs[i]}} ") }}')
    for k in (1,2,3): pair(f'9 {sn} step_by {k}',f'{s}\n for v in xs.step_by({k}) {{ print("{{v}} ") }}',f'{s}\n var i: usize = 0\n while i < xs.len {{ print("{{xs[i]}} ")\n i += {k} }}')
for a,e in [(0,3),(2,2),(3,1),(65533,65535),(0,1)]:
    pair(f'9 ({a}..{e}).rev',f'for i in (u({a})..u({e})).rev() {{ print("{{i}} ") }}',f'let a = u({a})\n var i = u({e})\n while i > a {{ i -= 1\n print("{{i}} ") }}')
    for k in (1,2,5):
        if a<60000: pair(f'9 ({a}..{e}).step_by({k})',f'for i in (u({a})..u({e})).step_by({k}) {{ print("{{i}} ") }}',f'var i = u({a})\n let e = u({e})\n while i < e {{ print("{{i}} ")\n i += {k} }}')
for n in (0,1,3):
    pair(f'9b {n}',f'for v in li({n}).follow(|q| q.next) {{ print("{{v.v}} ") }}',f'var l = li({n})\n while let Some(q) = l {{ print("{{q.v}} ")\n l = q.next }}')
    pair(f'9b {n} break',f'for v in li({n}).follow(|q| q.next) {{ if v.v == 2 {{ break }}\n print("{{v.v}} ") }}',f'var l = li({n})\n while let Some(q) = l {{ if q.v == 2 {{ break }}\n print("{{q.v}} ")\n l = q.next }}')
# 11: two and three steps
ST={'map':('.map(|x| t(x) + 1)','let x{j} = t(x{i}) + 1',''),'filter':('.filter(|x| t(x) & 1 == 1)','if !(t(x{i}) & 1 == 1) {{ continue }}\n let x{j} = x{i}',''),'step_by':('.step_by(2)','k{j} += 1\n if k{j} & 1 == 0 {{ continue }}\n let x{j} = x{i}','var k{j}: u8 = 0'),'rev':('.rev()',None,'')}
for sn,s,n in SRC[:4]+SRC[5:6]:
    for k in (2,3):
        for c in itertools.product(['map','filter','step_by'],repeat=k):
            for rv in ('','rev'):
                L=('.rev()' if rv else '')+''.join(ST[q][0] for q in c); R=''; V=''
                for i,q in enumerate(c): R+=ST[q][1].format(i=i,j=i+1)+'\n '; V+=ST[q][2].format(j=i+1)+'\n ' if ST[q][2] else ''
                if 'step_by' in c[1:] or k==3 and sn!='5つ': continue
                pair(f'11 {sn} {rv} {" ".join(c)}',f'{s}\n for v in xs{L} {{ print("{{v}} ") }}',f'{s}\n {V}for x0 in xs{".rev()" if rv else ""} {{ {R}print("{{x{k}}} ") }}')
# 12, 13
for o in ['+','-','*','/','%','&','|','^','<<','>>']:
    for v,x in [('200','100'),('3','2'),('0','7')]:
        if o in('<<','>>') and x=='100': x='4'
        pair(f'12 {o} {v} {x}',f'var a = a3\n a[1] = {v}\n a[u(1)] {o}= t({x})\n print("{{a[1]}}")',f'var a = a3\n a[1] = {v}\n let v = t({x})\n let i = u(1)\n a[i] = a[i] {o} v\n print("{{a[1]}}")')
        for pn,l,pl in [('参照','var y: u8 = %s\n let p = &mut y'%v,'p.*'),('グローバル','g = %s'%v,'g'),('欄','var s = S3(%s, 1)'%v,'s.i'),('変数','var y: u8 = %s'%v,'y')]:
            pair(f'13 {pn} {o} {v} {x}',f'{l}\n {pl} {o}= t({x})\n print("{{{pl}}}")',f'{l}\n let v = t({x})\n {pl} = {pl} {o} v\n print("{{{pl}}}")')
        if o not in('<<','>>'): pair(f'13 u16 {o} {v}',f'gu = 65{v.zfill(3)}\n gu {o}= w(1000)\n print("{{gu}}")',f'gu = 65{v.zfill(3)}\n let v = w(1000)\n gu = gu {o} v\n print("{{gu}}")')
# 14 to 17
for n in (0,3):
    q=lambda e,none: f'fn qq(n: u8) -> Option<u8> {{ let f = open(1)\n {e}\n let h = open(2)\n return Some(v + 1) }}\n'
    R='if let Some(r) = qq(%d) { print("{r}") } else { print("none") }'%n
    pair(f'14 Option {n}',R,R,(q('let v = op(n)?',0),q('var v: u8 = 0\n match op(n) { Some(z) => { v = z }\n  None => { return None } }',0)))
    q=lambda e: f'fn qq(n: u8) -> Result<u8, u8> {{ let f = open(1)\n {e}\n let h = open(2)\n return Ok(v + 1) }}\n'
    R='match qq(%d) { Ok(r) => print("{r}")\n  Err(e) => print("e{e}") }'%n
    pair(f'14 Result {n}',R,R,(q('let v = rs(n)?'),q('var v: u8 = 0\n match rs(n) { Ok(z) => { v = z }\n  Err(e) => { return Err(e) } }')))
    pair(f'15 {n}','qq(%d)'%n,'qq(%d)'%n,(f'fn qq(n: u8) {{ let f = open(1)\n let Some(v) = op(n) else {{ let k = open(3)\n return }}\n print("{{v}}") }}\n',f'fn qq(n: u8) {{ let f = open(1)\n match op(n) {{ Some(v) => {{ print("{{v}}") }}\n  None => {{ let k = open(3)\n return }} }} }}\n'))
    for c in ('true','false'):
        for el in ('','else { print("else") }'):
            pair(f'16 {n} {c} {el[:4]}',f'if let Some(v) = op({n}) && b({c}) {{ print("{{v}}") }} {el}',f'var done = false\n match op({n}) {{ Some(v) => {{ if b({c}) {{ print("{{v}}")\n done = true }} }}\n  None => {{ }} }}\n if !done {{ {"print("+chr(34)+"else"+chr(34)+")" if el else ""} }}')
pair('16 持ち主','if let Some(f) = mko(1) && b(false) { print("in") } else { print("else") }','var done = false\n match mko(1) { Some(f) => { if b(false) { print("in")\n done = true } }\n  None => { } }\n if !done { print("else") }','fn mko(n: u8) -> Option<F> { return Some(open(n)) }\n')
for bn,bd in BODY:
    pair(f'17 {bn}',f'var s = S3(0, 3)\n while let Some(v) = step(&mut s) {{ {bd} }}',f'var s = S3(0, 3)\n loop {{ match step(&mut s) {{ Some(v) => {{ {bd} }}\n  None => {{ break }} }} }}')
pair('17 持ち主','var i: u8 = 0\n while let Some(f) = mko(i) { print("{f.n} ")\n i += 1 }','var i: u8 = 0\n loop { match mko(i) { Some(f) => { print("{f.n} ")\n i += 1 }\n  None => { break } } }','fn mko(n: u8) -> Option<F> { if n == 3 { return None }\n return Some(open(n)) }\n')
# 18, 19
pair('18 順番','print("{t(1)} {t(2):4}|{w(300)}{b(true)}")','let a = t(1)\n print("{a}")\n print(" ")\n let c = t(2)\n print("{c:4}")\n print("|")\n let d = w(300)\n print("{d}")\n let e = b(true)\n print("{e}")')
for v in ('0','9','10','255'): pair(f'18 幅 {v}',f'let q: u8 = {v}\n print("[{{q:4}}]")',f'let q: u8 = {v}\n print("[")\n if q < 10 {{ print("   ") }} else if q < 100 {{ print("  ") }} else {{ print(" ") }}\n print("{{q}}]")')
for n in (0,3,5,9): pair(f'19 {n}',f'var buf: [{max(n,1)}]u8\n let s = format(&mut buf[..{n}], "a{{t(12)}}bc{{t(3)}}")\n print("{{s}}|{{s.len}}")',f'var big: [20]u8\n let s = format(&mut big, "a{{t(12)}}bc{{t(3)}}")\n if s.len > {max(n,1)-1} {{ print("{{s[..{max(n,1)-1}]}}|{max(n,1)-1}") }} else {{ print("{{s}}|{{s.len}}") }}')
# 20 to 24
for ops in itertools.product(['push','pop','clear'],repeat=4):
    if ops[0]!='push' and ops!=('pop','push','push','pop'): continue
    L='var l: [..2]u8 = []\n '; R='var d: [2]u8\n var n: usize = 0\n '
    for i,o in enumerate(ops):
        if o=='push': L+=f'if l.len < 2 {{ l.push(t({i})) }}\n '; R+=f'if n < 2 {{ d[n] = t({i})\n n += 1 }}\n '
        elif o=='pop': L+='if let Some(q) = l.pop() { print("p{q} ") } else { print("p- ") }\n '; R+='if n > 0 { n -= 1\n print("p{d[n]} ") } else { print("p- ") }\n '
        else: L+='l.clear()\n '; R+='n = 0\n '
    pair('20 '+' '.join(ops),L+'print("{l.len}:")\n for v in l { print("{v} ") }',R+'print("{n}:")\n for i in 0..n { print("{d[i]} ") }')
for x,y in [('3','4'),('255','0'),('7','7')]:
    pair(f'21 min {x} {y}',f'print("{{min(t({x}), t({y}))}}")',f'let x = t({x})\n let y = t({y})\n if x < y {{ print("{{x}}") }} else {{ print("{{y}}") }}')
    pair(f'21 max {x} {y}',f'print("{{max(t({x}), t({y}))}}")',f'let x = t({x})\n let y = t({y})\n if x > y {{ print("{{x}}") }} else {{ print("{{y}}") }}')
for x in ('5','-5','0','-32767','-32768'): pair(f'21 abs {x}',f'let x: i16 = {x}\n print("{{abs(x)}}")',f'let x: i16 = {x}\n if x < 0 {{ print("{{0 - x}}") }} else {{ print("{{x}}") }}')
for a,e in [('0','5'),('2','2'),('1','4'),('5','5'),('3','2'),('1','6')]:
    pair(f'22 {a}..{e}',f'let x = a5\n let s = x[u({a})..u({e})]\n print("{{s.len}}:")\n for v in s {{ print("{{v}} ") }}',f'let x = a5\n let a = u({a})\n let e = u({e})\n if a > e || e > 5 {{ print("index out of range") }} else {{ print("{{e - a}}:")\n var i = a\n while i < e {{ print("{{x[i]}} ")\n i += 1 }} }}')
pair('22 端を省く','let x = a5\n for v in x[..2] { print("{v} ") }\n for v in x[3..] { print("{v} ") }\n for v in x[..] { print("{v} ") }','let x = a5\n print("1 2 4 5 1 2 3 4 5 ")')
for c in ('true','false'):
    pair(f'23 if {c}',f'let v = if b({c}) {{ t(1) }} else {{ t(2) }}\n print("{{v}}")',f'var v: u8 = 0\n if b({c}) {{ v = t(1) }} else {{ v = t(2) }}\n print("{{v}}")')
    pair(f'23 if 持ち主 {c}',f'let v = if b({c}) {{ open(1) }} else {{ open(2) }}\n print("{{v.n}}")',f'if b({c}) {{ let v = open(1)\n print("{{v.n}}") }} else {{ let v = open(2)\n print("{{v.n}}") }}')
    pair(f'23 match {c}',f'let v = match b({c}) {{ true => t(1)\n  false => t(2) }}\n print("{{v}}")',f'var v: u8 = 0\n match b({c}) {{ true => {{ v = t(1) }}\n  false => {{ v = t(2) }} }}\n print("{{v}}")')
pair('23 loop','var i: u8 = 0\n let v = loop { let f = open(i)\n i += 1\n if i == 3 { break t(i) } }\n print("{v}")','var i: u8 = 0\n var v: u8 = 0\n loop { let f = open(i)\n i += 1\n if i == 3 { v = t(i)\n break } }\n print("{v}")')
pair('24','let x = new N(t(4), li(1))\n print("{x.v}")','let a = t(4)\n let c = li(1)\n let x = new N(a, c)\n print("{x.v}")')
pair('24 値','let s = S3(t(4), t(5))\n print("{s.i}{s.n}")','let a = t(4)\n let c = t(5)\n let s = S3(a, c)\n print("{s.i}{s.n}")')
def out(f):
    with open(f,'w') as h:
        for n,top,l,r in P:
            tl,tr=top if isinstance(top,tuple) else (top,top)
            for side,tp,x in(('左',tl,l),('右',tr,r)): h.write(f'### {side} {n}\n{PRE}{tp}fn go() {{ {x} }}\nfn main() {{ go()\n print(" end") }}\n')
if __name__=='__main__': out(sys.argv[1]); print(len(P),'pairs')
