# same axes for owners/refs held: values reached through struct in &mut etc: views kept
exec(open('/tmp/df.ku.py').read().split("out=pre")[0])
base='''enum E_@ { A([]u8), B(u16) }
struct K_@ { v: []u8, n: u8 }
struct R_@ { k: &K_@, n: u8 }
struct RR_@ { r: &R_@, n: u8 }
fn show_@(x: []u8) { print("{x}") }
fn getk_@(r: &R_@) -> &K_@ { return r.k }
fn getv_@(r: &R_@) -> []u8 { return r.k.v }
fn getkk_@(r: &RR_@) -> &K_@ { return r.r.k }
fn copyr_@(r: &R_@) -> R_@ { return r.* }
fn wrapr_@(k: &K_@) -> R_@ { return R_@(k, 1) }
fn setr_@(r: &mut R_@, k: &K_@) { r.k = k }
fn setrr_@(d: &mut R_@, r: &RR_@) { d.k = r.r.k }
fn same_@(k: &K_@) -> &K_@ { return k }
fn runc_@(f: &fn()) { f() }
fn getc_@(f: &fn() -> &K_@) -> &K_@ { return f() }
'''
out=pre
def ex(name,body):
    global out
    out+=f'### {name}\n{base}fn t_@(c9: bool) {{ let o = K_@("xyz", 1)\n {body}\n }}\n'
G={'getk':'getk_@(&r)','field':'r.k','getkk':'getkk_@(&RR_@(&r, 1))','copy':'copyr_@(&r).k','wrap':'wrapr_@(r.k).k','same':'same_@(r.k)','clo':'getc_@(|| r.k)','clo2':'getc_@(|| getk_@(&r))'}
for gn,g in G.items():
    ex(f'end {gn}',f'var q = &o\n {{ let k = K_@("abc", 2)\n let r = R_@(&k, 1)\n q = {g}\n }}\n let z = K_@("111", 3)\n show_@(q.v)')
    ex(f'fine {gn}',f'var q = &o\n let k = K_@("abc", 2)\n {{ let r = R_@(&k, 1)\n q = {g}\n }}\n let z = K_@("111", 3)\n show_@(q.v)')
    ex(f'param {gn}',f'var d = R_@(&o, 1)\n {{ let k = K_@("abc", 2)\n let r = R_@(&k, 1)\n setr_@(&mut d, {g})\n }}\n let z = K_@("111", 3)\n show_@(d.k.v)')
    ex(f'clo {gn}',f'var d = R_@(&o, 1)\n {{ let k = K_@("abc", 2)\n let r = R_@(&k, 1)\n runc_@(|| {{ d = R_@({g}, 1) }})\n }}\n let z = K_@("111", 3)\n show_@(d.k.v)')
ex('setrr','var d = R_@(&o, 1)\n { let k = K_@("abc", 2)\n let r = R_@(&k, 1)\n setrr_@(&mut d, &RR_@(&r, 1))\n }\n let z = K_@("111", 3)\n show_@(d.k.v)')
open('/tmp/ctx.txt','w').write(out)
