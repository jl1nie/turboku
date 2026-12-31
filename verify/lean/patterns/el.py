pre='''use arena
use mem
fn begin() { }
fn over() { }
var bad: bool
%%
'''
base='''enum E_@ { A([]u8), B(u16) }
struct W_@ { a: []u8, n: u8 }
fn fh_@() -> [..4]E_@ { var l: [..4]E_@ = []
 return l }
fn show_@(x: []u8) { print("{x}") }
fn see_@(r: &E_@, n: u8) { match r.* { E_@.A(t) => show_@(t), E_@.B(n) => print("{n}") } }
fn seem_@(r: &mut E_@, n: u8) { match r.* { E_@.A(t) => show_@(t), E_@.B(n) => print("{n}") } }
fn sees_@(r: []E_@, n: u8) { see_@(&r[0], n) }
fn seesm_@(r: []mut E_@, n: u8) { see_@(&r[0], n) }
fn wipe_@(l: &mut [..4]E_@) { l.* = [] }
fn wipen_@(l: &mut [..4]E_@) -> u8 { l.* = []
 return 1 }
fn cln_@(l: &mut [..4]E_@) -> u8 { l.clear()
 return 1 }
fn eln_@(l: &mut [..4]E_@) -> u8 { l[0] = E_@.B(7)
 return 1 }
fn seln_@(l: []mut E_@) -> u8 { l[0] = E_@.B(7)
 return 1 }
fn whn_@(l: &mut E_@) -> u8 { l.* = E_@.B(7)
 return 1 }
fn one_@(l: []mut E_@) -> &mut E_@ { return &mut l[0] }
fn onel_@(l: &mut [..4]E_@) -> &mut E_@ { return &mut l[0] }
fn some_@(l: &mut [..4]E_@) -> []mut E_@ { return &mut l[..] }
'''
out=pre
def ex(name,body):
    global out
    out+=f'### {name}\n{base}fn t_@(c9: bool) {{ {body} }}\n'
b=' var l: [..4]E_@ = []\n l.push(E_@.A("abc"))\n'
A={'elem of slice':('let v = &mut l[..]\n','seem_@(&mut v[0], '),'elem':('','seem_@(&mut l[0], '),'slice':('','seesm_@(&mut l[..], '),'slice of slice':('let v = &mut l[..]\n','seesm_@(&mut v[0..], '),
 'one':('','seem_@(one_@(&mut l[..]), '),'onel':('','seem_@(onel_@(&mut l), '),'some':('','seesm_@(some_@(&mut l), '),'some elem':('','seem_@(&mut some_@(&mut l)[0], '),'slice elem':('','seem_@(&mut (&mut l[..])[0], '),
 'r elem of slice':('let v = l[..]\n','see_@(&v[0], '),'r slice':('','sees_@(l[..], '),'r elem':('','see_@(&l[0], '),'v itself':('let v = &mut l[..]\n','seesm_@(v, ')}
W={'wipe':'wipen_@(&mut l)','clear':'cln_@(&mut l)','elem':'eln_@(&mut l)','selem':'seln_@(&mut l[..])','whole':'whn_@(&mut l[0])'}
for an,(p,c) in A.items():
    for wn,w in W.items():
        ex(f'{an} | {wn}',b+p+c+w+')')
open('/tmp/el.txt','w').write(out)
