H='''use arena
use mem
fn begin() { }
fn over() { }
var bad: bool
%%
'''
T='''enum E_@ { A([]u8), B(u16) }
struct I_@ { e: E_@, n: u8 }
struct O_@ { n: u8, i: I_@ }
struct J_@ { n: u8, e: E_@ }
struct K_@ { j: J_@, n: u8 }
fn show_@(x: []u8) { print("{x}") }
fn see_@(r: &E_@, n: u8) { match r.* { E_@.A(t) => show_@(t), E_@.B(n) => print("{n}") } }
fn seem_@(r: &mut E_@, n: u8) { match r.* { E_@.A(t) => show_@(t), E_@.B(n) => print("{n}") } }
fn w_@(l: &mut E_@) -> u8 { l.* = E_@.B(7)
 return 1 }
'''
out=H
P=[('list direct slice','O','[..4]O_@','O_@(1, I_@(E_@.A("abc"), 2))','i.e'),('list0','K','[..4]K_@','K_@(J_@(1, E_@.A("abc")), 2)','j.e')]
for n,s,t,mk,pa in P:
  for kind in('list','arr'):
    if kind=='list': decl=f' var l: {t} = []\n l.push({mk})\n l.push({mk})\n'
    else: decl=f' var l: [2]{s}_@ = [{mk}, {mk}]\n'
    ways={'let &':f' let r = &l[..][0].{pa}\n l[0].{pa} = E_@.B(7)\n see_@(r, 1)\n','let slice':f' let v = l[..]\n let r = &v[0].{pa}\n l[0].{pa} = E_@.B(7)\n see_@(r, 1)\n',
     'let &mut':f' let v = &mut l[..]\n let r = &mut v[0].{pa}\n l[0].{pa} = E_@.B(7)\n seem_@(r, 1)\n',
     'arg':f' let v = &mut l[..]\n seem_@(&mut v[0].{pa}, w_@(&mut l[0].{pa}))\n',
     'match':f' let v = l[..]\n match v[0].{pa} {{ E_@.A(t) => {{ l[0].{pa} = E_@.B(7)\n show_@(t) }}, E_@.B(n) => print("{{n}}") }}\n',
     'match2':f' let v = &mut l[..]\n match l[0].{pa} {{ E_@.A(t) => {{ v[0].{pa} = E_@.B(7)\n show_@(t) }}, E_@.B(n) => print("{{n}}") }}\n',
     'rev':f' let v = &mut l[..]\n let r = &l[0].{pa}\n v[0].{pa} = E_@.B(7)\n see_@(r, 1)\n',
     'for':f' for x in l[..] {{ l[0].{pa} = E_@.B(7)\n see_@(&x.{pa}, 1) }}\n',
     }
    for w,b in ways.items(): out+=f'### {n} {kind} {w}\n{T}fn t_@(c9: bool) {{\n{decl}{b} }}\n'
open('/tmp/ex/misaligned.txt','w').write(out)
