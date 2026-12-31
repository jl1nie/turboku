# ord.py: the address of a place is worked out in part, then something is called that changes what is on the way there
D='''enum E { A([]u8)
 B(u16) }
struct S { a: [2][]u8, n: u8 }
struct R { p: &[2][]u8, n: u8 }
fn dirt() -> u16 { var d: [80]u8
 for i in 0..80 { d[i] = 0x55 }
 return u16(d[3]) }
fn two(a: []u8, b: []u8) -> [2][]u8 from (a, b) { var e: [2][]u8
 e[0] = a
 e[1] = b
 return e }
fn eq(a: [2][]u8, n: usize) { print("{a[1]} {n}") }
fn es(a: S, n: usize) { print("{a.a[1]} {n}") }
fn ee(a: E, n: usize) { match a { A(s) => print("{s} {n}")
 B(m) => print("n{m} {n}") } }
struct PP { a: [2][]u8, n: usize }
'''
out=[]
def c(n,t): out.append(f'### {n}\n{t.strip()}\n')
# base: (name, type, start, place of the pair, what else)
L='[..4][2][]u8'
bases=[('リストの要素の配列',L,'y = []\n y.push(two("ab", "cd"))','y[0]',''),
 ('リストの要素の欄','[..4]S','y = []\n y.push(S(two("ab", "cd"), 1))','y[0].a',''),
 ('配列の要素','[2][2][]u8','y[0] = two("ab", "cd")\n y[1] = two("ef", "gh")','y[0]',''),
 ('欄','S','y = S(two("ab", "cd"), 1)','y.a',''),
 ('参照の先','&[2][]u8','','y.*','var h = two("ab", "cd")\n var h2 = two("ij", "kl")\n '),
 ('欄の参照の先','R','','y.p.*','var h = two("ab", "cd")\n var h2 = two("ij", "kl")\n '),
 ('参照のリスト','[..4]&[2][]u8','y = []\n y.push(&h)','y[0].*','var h = two("ab", "cd")\n var h2 = two("ij", "kl")\n '),
]
# interruptions as an expression that gives 1, by type
def ways(ty):
    fr=f'fn fresh() -> {ty} {{ var l: {ty} = []\n return l }}\n'
    if ty.startswith('[..4]&'): yield 'clear','fn w(y: &mut %s) -> usize { y.clear()\n return 1 }\n'%ty,'w(&mut y)'; return
    if ty.startswith('[..'):
        yield '丸ごと',fr+'fn w(y: &mut %s) -> usize { let _ = dirt()\n y.* = fresh()\n return 1 }\n'%ty,'w(&mut y)'
        yield 'クロージャ',fr+'fn run(f: &fn() -> usize) -> usize { return f() }\n','run(|| { let _ = dirt()\n y = fresh()\n return 1 })'
        yield 'replace',fr,'replace(&mut y, fresh()).len'
        yield 'pop','fn w(y: &mut %s) -> usize { let _ = y.pop()\n return 1 }\n'%ty,'w(&mut y)'
    elif ty=='S': yield '丸ごと','fn w(y: &mut S) -> usize { y.* = S(two("x", "y"), 1)\n return 1 }\n','w(&mut y)'
    elif ty=='R' or ty[0]=='&':
        t='[2][]u8'; to='y.p' if ty=='R' else 'y'
        chg='fn chg(h: &mut [2][]u8) -> usize { h[1] = "RR"\n return 0 }\n'
        yield '行き先',chg+'fn w(y: &mut &[2][]u8, q: &[2][]u8) -> usize { y.* = q\n return 1 }\n','w(&mut %s, &h2) + chg(&mut h)'%to
        yield '行き先クロージャ',chg+'fn run(f: &fn() -> usize) -> usize { return f() }\n','run(|| { %s = &h2\n h[1] = "RR"\n return 1 })'%to
    else: yield '丸ごと','fn w(y: &mut [2][2][]u8) -> usize { y[0] = two("x", "y")\n return 1 }\n','w(&mut y)'
uses=[('読む','let s = {P}[{W}]\n print("{{s}}")'),('長さ','print("{{{P}[{W}].len}}")'),('借りる','let s = &{P}[{W}]\n print("{{s.*}}")'),
 ('要素の要素','print("{{{P}[{W}][0]}}")'),('書く','{P}[{W}] = "zz"\n print("w")'),('足す','{P}[{W}][0] += 1\n print("w")'),('replace','let s = replace(&mut {P}[{W}], "q")\n print("{{s}}")'),
 ('for','for x in {P}[{W}] {{ print("{{x}} ") }}'),('比べる','print("{{{P}[{W}][0] == 3}}")'),
 ('引数に値で','eq({P}, {W})'),('構造体に値で','let k = PP({P}, {W})\n print("{{k.a[1]}} {{k.n}}")'),('変数に','let k = {P}\n let n = {W}\n print("{{k[1]}} {{n}}")')]
for bn,ty,st,pl,pre in bases:
    for wn,fs,w in ways(ty):
        for un,u in uses:
            if '&' in ty and un in('書く','足す','replace'): continue
            var=f'var y: {ty}' if st else ('var y = &h' if ty[0]=='&' else 'var y = R(&h, 1)')
            c(f'{bn} / {wn} / {un}',D+fs+f'fn c() -> bool {{ return true }}\nfn main() {{ {pre}{var}\n {st}\n '+u.format(P=pl,W=w)+' }')
open('../w/lend/new/ord.txt','w').write(''.join(out)); print(len(out))
