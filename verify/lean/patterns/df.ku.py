pre='''use arena
use mem
fn begin() { }
fn over() { }
var bad: bool
%%
'''
base='''enum E_@ { A([]u8), B(u16) }
struct N_@ { v: u16 } new unsafe tree_@
var room_@: [300]u8
var trees_@: arena.Arena
fn tree_@(n: usize) -> *u8 { return arena.take(&mut trees_@, n) }
fn mark_@() -> arena.Mark { return unsafe { arena.mark(&mut trees_@) } }
var ge_@: E_@
var gn_@: Option<Shared<N_@>>
fn seen_@() { if let Some(x) = gn_@ { print("{x.v}") } }
fn show_@(x: []u8) { print("{x}") }
own struct D_@ { f: fn(), n: u8 } drop done_@
own struct M_@ { m: arena.Mark, n: u8 } drop donem_@
fn done_@(d: D_@) { let D_@(f, n) = d
 f() }
fn donem_@(d: M_@) { let M_@(m, n) = d
 seen_@() }
fn turn_@() { ge_@ = E_@.B(7) }
var gl_@: [..4]u8
fn clear_@() { gl_@.clear() }
fn give_@() -> D_@ { return D_@(new_@, 1) }
fn old_@() { let m = mark_@()
 gn_@ = Some(new N_@(2)) }
fn new_@() { gn_@ = Some(new N_@(5)) }
'''
out=pre
def ex(name,body):
    global out
    out+=f'### {name}\n{base}fn t_@(c9: bool) {{ trees_@ = unsafe {{ arena.new(&mut room_@) }}\n gn_@ = Some(new N_@(1))\n {body} }}\n'
ex('drop fn turns','var e = E_@.A("abc")\n { let d = D_@(turn_@, 1)\n }\n seen_@()')
ex('drop fn new','{ let m = mark_@()\n { let d = D_@(new_@, 1)\n } }\n let z = new N_@(777)\n seen_@()')
ex('drop fn new after','{ let d = D_@(new_@, 1)\n let m = mark_@()\n }\n let z = new N_@(777)\n seen_@()')
ex('drop fn new before','{ let m = mark_@()\n let d = D_@(new_@, 1)\n }\n let z = new N_@(777)\n seen_@()')
ex('drop fn mark','let k = new N_@(9)\n { let d = D_@(old_@, 1)\n }\n let z = new N_@(777)\n seen_@()')
ex('drop fn clears','gl_@.push(1)\n let v = gl_@[..]\n { let d = D_@(clear_@, 1)\n }\n print("{v[0]}")')
ex('drop fn given','{ let d = give_@()\n let m = mark_@()\n gn_@ = Some(new N_@(4))\n }\n seen_@()')
ex('drop looks','{ let m = M_@(mark_@(), 1)\n gn_@ = Some(new N_@(3))\n }\n gn_@ = Some(new N_@(4))\n')
open('/tmp/dfn.txt','w').write(out)
