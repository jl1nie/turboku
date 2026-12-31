# 入れる値が、入れ先の中身への参照を持つ形。軸: 参照の形 × 入れ先と入れ方 × その後どこで使うか
H='''use arena
use mem
fn begin() { }
fn over() { }
var bad: bool
%%
'''
SH={ # 型、初めの値、参照を取る式（refで受けた名前 n から）、別の値の作り方
 'slice': ('enum E_@ { A([]u8), B([2]u8) }','E_@.B(ar)','E_@.B(ref n)','E_@.A(n[..])','E_@.A(s) => { out_@ = s[0] }, E_@.B(n) => { }','E_@.A(s) => { }','[]u8','n[..]'),
 'one':   ('enum E_@ { A(&u8), B(u8, u32) }','E_@.B(1, 2)','E_@.B(ref n, k)','E_@.A(n)','E_@.A(s) => { out_@ = s.* }, E_@.B(n, k) => { }','E_@.A(s) => { }','&u8','n'),
 'same':  ('enum E_@ { A([]u8, [2]u8), B }','E_@.A("ab", ar)','E_@.A(q, ref n)','E_@.A(n[..], ar)','E_@.A(s, m) => { out_@ = s[0] }, E_@.B => { }','E_@.B => { }','[]u8','n[..]'),
 'other': ('enum E_@ { A([]u8, [2]u8), B, C([]u8) }','E_@.A("ab", ar)','E_@.A(q, ref n)','E_@.C(n[..])','E_@.C(s) => { out_@ = s[0] }, E_@.A(q, m) => { }, E_@.B => { }','E_@.B => { }, E_@.C(s) => { }','[]u8','n[..]'),
}
PL={ # 入れ先: 宣言、場所、代入の文
 'var':    ('', 'var y = INIT','y','y = NEW'),
 'field':  ('struct S_@ { e: E_@, v: u8 }','var y = S_@(INIT, 1)','y.e','y.e = NEW'),
 'elem':   ('', 'var y: [2]E_@\n y[0] = INIT','y[0]','y[0] = NEW'),
 'whole':  ('struct S_@ { e: E_@, v: u8 }','var y = S_@(INIT, 1)','y.e','y = S_@(NEW, 2)'),
 'replace':('', 'var y = INIT','y','let o = replace(&mut y, NEW)'),
 'replfield':('struct S_@ { e: E_@, v: u8 }','var y = S_@(INIT, 1)','y.e','let o = replace(&mut y.e, NEW)'),
 'result': ('fn mk_@(n: VIEW) -> E_@ { var ar: [2]u8\n return MADE }','var y = INIT','y','y = mk_@(REF)'),
 'closure':('fn run_@(f: &fn()) { f() }', 'var y = INIT','y','run_@(|| { y = NEW })'),
 'later':  ('', 'var y = INIT','y','let t = NEW; y = t'),
}
import re
out=[]
for s,(ty,init,pat,new,use,rest,view,ref) in SH.items():
    for p,(decl,var,at,put) in PL.items():
        f=lambda t:t.replace('INIT',init).replace('NEW',new).replace('VIEW',view).replace('MADE',new.replace('n[..]','n')).replace('REF',ref)
        d=f(decl)
        out.append(f'''### self|{s}|{p}
{ty}
{d+chr(10) if d else ''}var out_@: u8
fn t_@(i: bool) {{ var ar: [2]u8
 {f(var)}
 match {at} {{ {pat} => {{ {f(put)} }}, {rest} }}
 match {at} {{ {use} }} }}
''')
print(H+''.join(out),end='')
