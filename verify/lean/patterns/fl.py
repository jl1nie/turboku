exec(open('/tmp/df.ku.py').read().split("out=pre")[0])
base=base+'''fn on_@(b: &mut bool) { b.* = true }
fn runc_@(f: &fn()) { f() }
struct B_@ { b: bool, n: u8 }
var gb_@: bool
'''
out=pre
def ex(name,body):
    global out
    out+=f'### {name}\n{base}fn t_@(c9: bool) {{ trees_@ = unsafe {{ arena.new(&mut room_@) }}\n gn_@ = Some(new N_@(1))\n {body}\n }}\n'
S={'fn':'on_@(&mut x)','clo':'runc_@(|| { x = true })','ref':'let r = &mut x\n r.* = true','rep':'let w = replace(&mut x, true)','direct':'x = true','none':'','not':'x = !x','glob':'x = gb_@'}
T={'slice':('var y: []u8','y = "abc"','show_@(y)'),'mark':('var y: arena.Mark','y = mark_@()','let k = y'),'shared':('var y: Shared<N_@>','y = new N_@(3)','print("{y.v}")')}
for tn,(d,s,u) in T.items():
  for sn,w in S.items():
    ex(f'{tn} {sn}',f'{d}\n var x = false\n if c9 {{ {s}\n x = true }}\n {w}\n if x {{ {u} }}')
    ex(f'{tn} {sn} moved',f'{d}\n var x = false\n if c9 {{ {s}\n x = true }}\n if x {{ {w}\n }} else {{ }}\n if x {{ {u} }}')
open('/tmp/fl.txt','w').write(out)
