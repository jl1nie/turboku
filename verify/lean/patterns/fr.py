pre='''use arena
use mem
fn begin() { }
fn over() { }
var bad: bool
%%
'''
base='''struct N_@ { v: u16 } new unsafe tree_@
var room_@: [300]u8
var trees_@: arena.Arena
fn tree_@(n: usize) -> *u8 { return arena.take(&mut trees_@, n) }
fn mark_@() -> arena.Mark { return unsafe { arena.mark(&mut trees_@) } }
enum O_@ { A(arena.Mark), B }
struct H_@ { o: O_@, n: u8 }
fn set_@(e: &mut O_@) { let was = replace(e, O_@.A(mark_@())) }
fn seth_@(e: &mut H_@) { let was = replace(&mut e.o, O_@.A(mark_@())) }
fn run_@(f: &fn()) { f() }
fn eat_@(o: O_@) { }
'''
out=pre
def ex(name,body):
    global out
    out+=f'### {name}\n{base}fn t_@(c9: bool) {{ trees_@ = unsafe {{ arena.new(&mut room_@) }}\n {body} }}\n'
S={'set':' set_@(&mut e)\n','repl':' let w = replace(&mut e, O_@.A(mark_@()))\n','assign':' e = O_@.A(mark_@())\n','clo':' run_@(|| { let w = replace(&mut e, O_@.A(mark_@())) })\n','ref':' let r = &mut e\n let w = replace(r, O_@.A(mark_@()))\n'}
for sn,s in S.items():
  for an,a in {'':'','drop':' drop(e)\n','again':' e = O_@.B\n','eat':' eat_@(e)\n'}.items():
    ex(f'{sn} {an}',' var e = O_@.B\n match &e { O_@.B => {\n'+s+a+' }, O_@.A(m) => { } }\n')
    ex(f'own {sn} {an}',' var e = O_@.B\n match e { O_@.B => {\n'+s+a+' }, O_@.A(m) => { } }\n')
    ex(f'iflet {sn} {an}',' var e = O_@.B\n if let O_@.A(m) = e { } else {\n'+s+a+' }\n')
    ex(f'after {sn} {an}',' var e = O_@.B\n if let O_@.A(m) = e { return } else { }\n'+s+a+'\n')
open('/tmp/fr.txt','w').write(out)
