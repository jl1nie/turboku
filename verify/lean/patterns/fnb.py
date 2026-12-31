exec(open('/tmp/df.ku.py').read().split("out=pre")[0])
base=base+'''struct T_@ { f: fn(), n: u8 }
struct TT_@ { t: &T_@, n: u8 }
struct NF_@ { f: fn(), n: u8 } new unsafe tree_@
var gt_@: T_@ = T_@(nop_@, 1)
var gf_@: fn() = nop_@
fn nop_@() { }
fn byref_@(s: &T_@) { s.f() }
fn bycopy_@(s: T_@) { s.f() }
fn bylocal_@(s: &T_@) { let g = s.f
 g() }
fn byderef_@(s: &T_@) { let t = s.*
 t.f() }
fn byfn_@(s: &fn()) { s() }
fn bymut_@(s: &mut T_@) { s.f() }
fn byslice_@(s: []fn()) { s[0]() }
fn byslicet_@(s: []T_@) { s[0].f() }
fn bytwo_@(s: &TT_@) { s.t.f() }
fn bycopy2_@(s: TT_@) { s.t.f() }
fn bynode_@(s: Shared<NF_@>) { s.f() }
fn byglob_@() { gt_@.f() }
fn byglobf_@() { gf_@() }
fn putt_@(s: &mut T_@) { s.f = new_@ }
fn putg_@() { gt_@ = T_@(new_@, 1) }
fn ret_@(s: &T_@) -> fn() { return s.f }
fn out_@(s: &T_@, d: &mut T_@) { d.f = s.f }
fn runs_@(f: &fn(fn()), s: &T_@) { f(s.f) }
fn pick_@(s: &T_@) -> &T_@ { return s }
'''
out=pre
def ex(name,body):
    global out
    out+=f'### {name}\n{base}fn t_@(c9: bool) {{ trees_@ = unsafe {{ arena.new(&mut room_@) }}\n gn_@ = Some(new N_@(1))\n {body}\n let z = new N_@(777)\n seen_@() }}\n'
C={'ref':'byref_@(&s)','copy':'bycopy_@(s)','local':'bylocal_@(&s)','deref':'byderef_@(&s)','mut':'bymut_@(&mut s)','direct':'s.f()','let':'let g = s.f\n g()','slice':'let a: [1]fn() = [s.f]\n byslice_@(a[..])','slicet':'let a: [1]T_@ = [s]\n byslicet_@(a[..])',
 'two':'let tt = TT_@(&s, 1)\n bytwo_@(&tt)','copy2':'bycopy2_@(TT_@(&s, 1))','glob':'gt_@ = s\n byglob_@()','globf':'gf_@ = s.f\n byglobf_@()','ret':'let g = ret_@(&s)\n g()','out':'var d = T_@(nop_@, 1)\n out_@(&s, &mut d)\n d.f()','outref':'var d = T_@(nop_@, 1)\n out_@(&s, &mut d)\n byref_@(&d)',
 'putt':'var d = T_@(nop_@, 1)\n putt_@(&mut d)\n d.f()','puttref':'var d = T_@(nop_@, 1)\n putt_@(&mut d)\n byref_@(&d)','putg':'putg_@()\n byglob_@()','putgref':'putg_@()\n byref_@(&gt_@)','clo':'let c = || s.f()\n c()','cloref':'let r = &s\n runc_@(|| r.f())','runs':'runs_@(|g| g(), &s)','pick':'let r = pick_@(&s)\n r.f()','pickref':'byref_@(pick_@(&s))'}
base=base+"fn runc_@(f: &fn()) { f() }\n"
for cn,c in C.items(): ex(cn,'{ let m = mark_@()\n var s = T_@(new_@, 1)\n '+c+'\n }')
ex('node','let q = new NF_@(new_@, 1)\n { let m = mark_@()\n q.f()\n }')
ex('nodep','let q = new NF_@(new_@, 1)\n { let m = mark_@()\n bynode_@(q)\n }')
open('/tmp/fnb.txt','w').write(out)
