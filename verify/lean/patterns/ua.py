exec(open('/tmp/df.ku.py').read().split('out=pre')[0])
base='''struct N_@ { v: u16 } new unsafe tree_@
struct M_@ { v: u16 } new unsafe tree2_@
var room_@: [300]u8
var room2_@: [300]u8
var trees_@: arena.Arena
var trees2_@: arena.Arena
fn tree_@(n: usize) -> *u8 { return arena.take(&mut trees_@, n) }
fn tree2_@(n: usize) -> *u8 { return arena.take(&mut trees2_@, n) }
fn mark_@() -> arena.Mark { return unsafe { arena.mark(&mut trees_@) } }
fn mark2_@() -> arena.Mark { return unsafe { arena.mark(&mut trees2_@) } }
fn runc_@(f: &fn()) { f() }
'''
out=pre
def ex(name,fns,body):
    global out
    out+=f'### {name}\n{base}{fns}\nfn t_@(c9: bool) {{ trees_@ = unsafe {{ arena.new(&mut room_@) }}\n trees2_@ = unsafe {{ arena.new(&mut room2_@) }}\n {body}\n }}\n'
J={'if':'if c {{ m = {k}() }}','else':'if c {{ }} else {{ m = {k}() }}','loop':'for i in 0..2 {{ if c {{ m = {k}() }} }}'}
P={'param':('m0: arena.Mark','var m = m0','{k}()'),'ref':('m: &mut arena.Mark','','&mut q')}
for jn,j in J.items():
  for own in ('mark_@','mark2_@'):
    for giv in ('mark_@','mark2_@'):
      for nn in 'NM':
        for c in ('true','false'):
          tail=f'let n = new {nn}_@(5)\n arena.back(m)\n let z = new {nn}_@(7)\n print("{{n.v}}")'
          ex(f'{jn} own={own[:5]} given={giv[:5]} {nn} {c}',f'fn p_@(m0: arena.Mark, c: bool) {{ var m = m0\n {j.format(k=own)}\n {tail} }}',f'p_@({giv}(), {c})')
          ex(f'ref {jn} own={own[:5]} given={giv[:5]} {nn} {c}',f'fn p_@(k: &mut arena.Mark, c: bool) {{ {j.format(k=own).replace("m = "+own+"()","k.* = "+own+"()")} }}',f'var m = {giv}()\n p_@(&mut m, {c})\n {tail}')
open('/tmp/ua.txt','w').write(out)
