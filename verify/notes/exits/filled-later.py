# every way in which it is learnt that a variable has nothing to clean up, by every way to fill it, by what comes behind: as many cleaned up as made
P='''own struct Q { n: u8 } drop dq
var made: u8
var gone: u8
fn dq(q: Q) { let Q(n) = q
 gone += 1 }
fn mk() -> Q { made += 1
 return Q(7) }
enum O { A(Q), B }
struct H { o: O, n: u8 }
fn set(e: &mut O) { let was = replace(e, O.A(mk())) }
fn seth(e: &mut H) { let was = replace(&mut e.o, O.A(mk())) }
fn seto(e: &mut Option<Q>) { let was = replace(e, Some(mk())) }
fn run(f: &fn()) { f() }
fn eat(o: O) { }
fn eato(o: Option<Q>) { }
fn no() -> bool { return made == 100 }
'''
T={'O':('O.B','O.A(mk())','set','eat'),'P':('None','Some(mk())','seto','eato')}
out=''
for t,(empty,full,setf,eat) in T.items():
    pat='O.A(m)' if t=='O' else 'Some(m)'; nil='O.B' if t=='O' else 'None'
    ty='O' if t=='O' else 'Option<Q>'
    learn={'match':'match e { %s => { X }, %s => { } }'%(nil,pat),'matchrev':'match e { %s => { }, %s => { X } }'%(pat,nil),'any':'match e { %s => { }, _ => { X } }'%pat,
     'iflet':'if let %s = e { } else { X }'%pat,'after':'if let %s = e { return } else { }\n X'%pat,'letelse':'X0','given':eat+'(e)\n e = %s\n X'%empty,'moved':eat+'(e)\n if no() { e = %s\n X }'%empty,'plain':'X','while':'while let %s = e { e = %s }\n X'%(pat,empty),
     'loop':'loop { if let %s = e { } else { X\n break }\n e = %s }'%(pat,empty),'tagref':'match e { %s => { X }, %s => { } }'%(nil,pat.replace('(m)','(ref m)')),'fresh':'var e2: %s\n e2 = e\n e = %s\n X'%(ty,empty)}
    learn.pop('letelse')
    fill={'set':setf+'(&mut e)','repl':'let w = replace(&mut e, %s)'%full,'assign':'e = %s'%full,'clo':'run(|| { e = %s })'%full,'clo2':'run(|| { run(|| { %s(&mut e) }) })'%setf,'ref':'{ let r = &mut e\n %s(r) }'%setf,'refset':'{ let r = &mut e\n r.* = %s }'%full,'cond':'if made == 0 { %s(&mut e) }'%setf,'loop':'for i in 0..2 { %s(&mut e) }'%setf}
    then={'':'','eat':eat+'(e)','again':'e = '+empty,'ret':'if made > 0 { return }','twice':setf+'(&mut e)'}
    for l,L in learn.items():
        for f,F in fill.items():
            for h,H in then.items():
                if '%s'%'X' not in L: continue
                b=L.replace('X',F+'\n '+H)
                out+=f'### {t} {l} | {f} | {h}\n{P}fn go() {{ var e: {ty} = {empty}\n {b} }}\nfn main() {{ go()\n print("{{made}} {{gone}}") }}\n'
open('cmpset/lostq.txt','w').write(out)
