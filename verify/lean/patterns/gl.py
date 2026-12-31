pre='''use arena
use mem
fn begin() { }
fn over() { }
var bad: bool
%%
'''
base='''struct W_@ { a: []u8, n: u8 }
enum E_@ { A([]u8), B(u16) }
var e_@: E_@
var es_@: [2]E_@
var ev_@: []E_@
fn fl_@() -> [..4][]u8 { var l: [..4][]u8 = []
 return l }
fn fh_@() -> [..4]E_@ { var l: [..4]E_@ = []
 return l }
struct V_@ { a: []E_@ }
fn wipe_@(l: &mut [..4]E_@) { l.* = [] }
fn pick_@(l: []E_@) -> &E_@ { return &l[0] }
fn pick2_@(l: &[..4]E_@) -> &E_@ { return &l[0] }
fn both_@(l: &mut [..4]E_@, r: []E_@) { l.* = []
 see_@(&r[0]) }
fn show_@(x: []u8) { print("{x}") }
fn see_@(r: &E_@) { match r.* { E_@.A(t) => show_@(t), E_@.B(n) => print("{n}") } }
'''
out=pre
def ex(name,body):
    global out
    out+=f'### {name}\n{base}fn t_@(c9: bool) {{ {body} }}\n'
a=' es_@ = [E_@.A("abc"), E_@.B(1)]\n ev_@ = es_@[..]\n'
for wn,w in {'elem':' es_@[0] = E_@.B(7)\n','all':' es_@ = [E_@.B(7), E_@.B(1)]\n'}.items():
    ex(f'A r=&ev0 {wn}',a+' let r = &ev_@[0]\n'+w+' see_@(r)')
    ex(f'A ref {wn}',a+' match ev_@[0] { E_@.A(ref t) => {\n'+w+' show_@(t.*) }, E_@.B(n) => print("{n}") }')
    ex(f'A &t {wn}',a+' match ev_@[0] { E_@.A(t) => { let k = &t\n'+w+' show_@(k.*) }, E_@.B(n) => print("{n}") }')

for wn,w in {'empty':' l = []\n','fh':' l = fh_@()\n','clear':' l.clear()\n','wipe':' wipe_@(&mut l)\n'}.items():
    b=' var l: [..4]E_@ = []\n l.push(E_@.A("abc"))\n'
    ex(f'L r=&v0 {wn}',b+' let v = l[..]\n let r = &v[0]\n'+w+' see_@(r)')
    ex(f'L c {wn}',b+' let v = V_@(l[..])\n let r = &v.a[0]\n'+w+' see_@(r)')
    ex(f'L pick {wn}',b+' let r = pick_@(l[..])\n'+w+' see_@(r)')
    ex(f'L pick2 {wn}',b+' let r = pick2_@(&l)\n'+w+' see_@(r)')
    ex(f'L in {wn}',b+' both_@(&mut l, l[..])\n')
open('/tmp/gl.txt','w').write(out)
