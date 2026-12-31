exec(open('/tmp/df.ku.py').read().split("out=pre")[0])
import re
base=base.replace("struct N_@ { v: u16 } new unsafe tree_@","struct N_@ { v: u16, next: Option<Shared<N_@>> } new unsafe tree_@")
base=re.sub(r"new N_@\((\d)\)",r"new N_@(\1, None)",base)+'''fn end_@(z: Shared<N_@>) { if let Some(x) = z.next { print("{x.v}") } }
fn same_@(z: Shared<N_@>) -> Shared<N_@> { return z }
struct W_@ { s: Shared<N_@>, n: u8 }
'''
out=pre
def ex(name,fns,body):
    global out
    out+=f'### {name}\n{base}{fns}\nfn t_@(c9: bool) {{ trees_@ = unsafe {{ arena.new(&mut room_@) }}\n {body}\n }}\n'
main='let q = new N_@(1, None)\n p_@(q)\n let z = new N_@(777, None)\n '
P={'z':('z: Shared<N_@>','z','p_@(q)'),'&z':('z: &Shared<N_@>','z.*','p_@(&q)'),'w':('z: W_@','z.s','p_@(W_@(q, 1))'),'&w':('z: &W_@','z.s','let w = W_@(q, 1)\n p_@(&w)'),'opt':('z: Option<Shared<N_@>>','k','p_@(Some(q))'),'two':('z: Shared<N_@>, y: Shared<N_@>','z','p_@(q, q)'),'loc':('z: Shared<N_@>','j','p_@(q)')}
U={'read':('','end_@(R)'),'copy':(' let x = R.next\n','if let Some(k9) = x { print("{k9.v}") }'),'yread':('','end_@(y)'),'caller':('',''),'before':(' let x = same_@(R)\n','end_@(x)'),'ycopy':(' let x = y.next\n','if let Some(k9) = x { print("{k9.v}") }')}
for pn,(ps,r,call) in P.items():
  for un,(b,u) in U.items():
    if 'y' in u.split('@')[-1] and pn!='two' or 'y.' in b and pn!='two': continue
    pre2='' if pn!='loc' else ' let j = z\n'
    inner=f' {{ let m = mark_@()\n {r}.next = Some(new N_@(5, None))\n{b.replace("R",r)} }}\n let h = new N_@(9, None)\n {u.replace("R",r)}'
    if pn=='opt': inner=' if let Some(k) = z {'+inner+' }'
    ex(f'{pn} {un}',f'fn p_@({ps}) {{{pre2}{inner} }}',main.replace('p_@(q)',call)+('end_@(q)' if un=='caller' else ''))
    # the mark is one of the caller
    inner=f' {r}.next = Some(new N_@(5, None))\n'
    if pn=='opt': inner=' if let Some(k) = z {'+inner+' }'
    if un in('read','before'): ex(f'{pn} {un} out',f'fn p_@({ps}) {{{pre2}{inner} }}','let q = new N_@(1, None)\n { let m = mark_@()\n '+call+'\n }\n let z = new N_@(777, None)\n end_@(q)')
open('/tmp/sp.txt','w').write(out)
for pn,(ps,r,call) in P.items():
  for en,e in {'panic':'\n panic("x")','loop':'\n loop { }'}.items():
    for un,(b,u) in {'read':('','end_@(R)'),'copy':(' x = same_@(R)\n','end_@(x)'),'copyn':(' if let Some(k9) = R.next { x = k9 }\n','print("{x.v}")'),'yread':('','end_@(y)')}.items():
      if un=='yread' and pn!='two': continue
      pre2='' if pn!='loc' else ' let j = z\n'
      inner=f' var x = new N_@(3, None)\n {{ let m = mark_@()\n {r}.next = Some(new N_@(5, None))\n{b.replace("R",r)} }}\n let h = new N_@(9, None)\n {u.replace("R",r)}'
      if pn=='opt': inner=' if let Some(k) = z {'+inner+' }'
      ex(f'{pn} {un} {en}',f'fn p_@({ps}) {{{pre2}{inner}{e} }}',main.replace('p_@(q)',call))
open('/tmp/sp.txt','w').write(out)
