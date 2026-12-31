exec(open('/tmp/df.ku.py').read().split('out=pre')[0])
base='''struct N_@ { v: u16 } new unsafe tree_@
struct U_@ { of: Shared<N_@>, n: u8 } new unsafe tree2_@
struct V_@ { of: Shared<U_@>, n: u8 } new unsafe tree2_@
struct S_@ { a: Shared<U_@>, n: u8 }
var room_@: [300]u8
var room2_@: [300]u8
var trees_@: arena.Arena
var trees2_@: arena.Arena
var gu_@: Option<Shared<U_@>>
fn tree_@(n: usize) -> *u8 { return arena.take(&mut trees_@, n) }
fn tree2_@(n: usize) -> *u8 { return arena.take(&mut trees2_@, n) }
fn mark_@() -> arena.Mark { return unsafe { arena.mark(&mut trees_@) } }
fn wrap_@(n: Shared<N_@>) -> Shared<U_@> { return new U_@(n, 1) }
fn wrap2_@(n: Shared<N_@>) -> Shared<U_@> { return wrap_@(n) }
fn wrap3_@(n: Shared<N_@>) -> Shared<U_@> { let k = wrap2_@(n)
 return k }
fn get_@(f: &fn() -> Shared<U_@>) -> Shared<U_@> { return f() }
fn get2_@(f: &fn() -> Shared<U_@>) -> Shared<U_@> { return get_@(|| f()) }
fn out_@(d: &mut Shared<U_@>, n: Shared<N_@>) { d.* = new U_@(n, 1) }
fn out2_@(d: &mut Shared<U_@>, n: Shared<N_@>) { out_@(d, n) }
fn glob_@(n: Shared<N_@>) { gu_@ = Some(wrap_@(n)) }
fn fromg_@(o: Shared<U_@>) -> Shared<U_@> { if let Some(x) = gu_@ { return x }
 return o }
fn setin_@(u: Shared<U_@>, n: Shared<N_@>) { u.of = n }
fn setin2_@(u: Shared<U_@>, n: Shared<N_@>) { setin_@(u, n) }
fn made_@() -> Shared<U_@> { let n = new N_@(6)
 return wrap_@(n) }
fn made2_@() -> Shared<U_@> { return made_@() }
fn vv_@(n: Shared<N_@>) -> Shared<V_@> { return new V_@(wrap_@(n), 1) }
fn vofu_@(u: Shared<U_@>) -> Shared<V_@> { return new V_@(u, 1) }
fn ss_@(n: Shared<N_@>) -> S_@ { return S_@(wrap_@(n), 1) }
fn ofs_@(s: S_@) -> Shared<U_@> { return s.a }
fn ofv_@(v: Shared<V_@>) -> Shared<U_@> { return v.of }
fn second_@(a: Shared<U_@>, b: Shared<U_@>) -> Shared<U_@> { return b }
fn runc_@(f: &fn()) { f() }
'''
out=pre
W={'wrap':'let x = wrap_@(n)','wrap2':'let x = wrap2_@(n)','wrap3':'let x = wrap3_@(n)','get':'let x = get_@(|| wrap_@(n))','get2':'let x = get2_@(|| wrap_@(n))','get22':'let x = get2_@(|| wrap3_@(n))','getnew':'let x = get2_@(|| new U_@(n, 1))',
 'out':'var x = w\n out_@(&mut x, n)','out2':'var x = w\n out2_@(&mut x, n)','clo':'var x = w\n runc_@(|| { x = wrap_@(n) })','clout':'var x = w\n runc_@(|| { out2_@(&mut x, n) })','glob':'glob_@(n)\n let x = fromg_@(w)','globclo':'runc_@(|| glob_@(n))\n let x = fromg_@(w)',
 'setin':'let x = w\n setin_@(w, n)','setin2':'let x = w\n setin2_@(x, n)','setclo':'let x = w\n runc_@(|| setin2_@(w, n))','v':'let v = vv_@(n)\n let x = v.of','vofu':'let v = vofu_@(wrap2_@(n))\n let x = ofv_@(v)','vclo':'let v = vofu_@(get_@(|| wrap_@(n)))\n let x = ofv_@(v)',
 's':'let s = ss_@(n)\n let x = ofs_@(s)','sclo':'let x = ofs_@(S_@(get_@(|| wrap2_@(n)), 1))','second':'let x = second_@(w, wrap_@(n))','secondclo':'let x = second_@(w, get_@(|| wrap_@(n)))','fresh':'let x = made_@()','fresh2':'let x = made2_@()','freshclo':'let x = get2_@(|| made2_@())','freshg':'let x = second_@(w, made2_@())'}
def ex(name,body):
    global out
    out+=f'### {name}\n{base}fn t_@(c9: bool) {{ trees_@ = unsafe {{ arena.new(&mut room_@) }}\n trees2_@ = unsafe {{ arena.new(&mut room2_@) }}\n gu_@ = None\n let w = new U_@(new N_@(1), 1)\n {body}\n }}\n'
R={'read':'print("{x.of.v}")','fnread':'setg_@(x)','not':'print("{x.n}")'}
base+='fn setg_@(x: Shared<U_@>) { let n = x.of\n print("{n.v}") }\n'
for wn,w in W.items():
  for rn,r in R.items():
    ex(f'{wn} {rn}',f'let m = mark_@()\n let n = new N_@(5)\n {w}\n arena.back(m)\n let z = new N_@(7)\n {r}')
  ex(f'{wn} old',f'let n = new N_@(5)\n let m = mark_@()\n {w}\n arena.back(m)\n let z = new N_@(7)\n print("{{x.of.v}}")')
  ex(f'{wn} infn',f'let x = q_@(w)\n let z = new N_@(7)\n print("{{x.of.v}}")')
  i=out.rindex('fn t_@('); out=out[:i]+f'fn q_@(w: Shared<U_@>) -> Shared<U_@> {{ let m = mark_@()\n let n = new N_@(5)\n {w}\n arena.back(m)\n return x }}\n'+out[i:]
open('/tmp/nd.txt','w').write(out)
