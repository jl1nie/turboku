exec(open('/tmp/df.ku.py').read().split("out=pre")[0])
base=base+'''struct P_@ { a: arena.Mark, b: arena.Mark, n: u8 }
struct Q_@ { p: P_@, n: u8 }
enum X_@ { Two(arena.Mark, arena.Mark), No }
fn eat_@(m: arena.Mark) { }
fn eatp_@(p: P_@) { }
fn fst_@(p: P_@) -> arena.Mark { let P_@(a, b, n) = p
 arena.stay(b)
 return a }
fn snd_@(p: P_@) -> arena.Mark { let P_@(a, b, n) = p
 arena.stay(a)
 return b }
fn both_@(a: arena.Mark, b: arena.Mark) -> P_@ { return P_@(a, b, 1) }
fn flip_@(p: P_@) -> P_@ { let P_@(a, b, n) = p
 return P_@(b, a, n) }
fn see_@(n: Shared<N_@>) { print("{n.v}") }
'''
out=pre
def ex(name,body):
    global out
    out+=f'### {name}\n{base}fn t_@(c9: bool) {{ trees_@ = unsafe {{ arena.new(&mut room_@) }}\n let m1 = mark_@()\n let n1 = new N_@(1)\n let m2 = mark_@()\n let n2 = new N_@(2)\n {body}\n }}\n'
use=' let z = new N_@(777)\n see_@(%s)'
W={'back':'arena.back(%s)','eat':'eat_@(%s)','let':'{ let q = %s\n }'}
M={'struct':('let p = P_@(m1, m2, 1)','let P_@(a, b, n) = p'),'both':('let p = both_@(m1, m2)','let P_@(a, b, n) = p'),'nested':('let q9 = Q_@(P_@(m1, m2, 1), 1)','let Q_@(p, k) = q9\n let P_@(a, b, n) = p'),
 'turned':('let p = flip_@(P_@(m1, m2, 1))','let P_@(b, a, n) = p')}
for mn,(mk,op) in M.items():
  for wn,w in W.items():
    for who in 'ab':
      for see in ('n1','n2'):
        other='b' if who=='a' else 'a'
        ex(f'{mn} {wn} {who} {see}',mk+'\n '+op+'\n '+(w%who)+'\n'+(use%see)+f'\n arena.stay({other})')
for who in 'ab':
  for see in ('n1','n2'):
    other='b' if who=='a' else 'a'
    ex(f'enum {who} {see}',f'let p = X_@.Two(m1, m2)\n match p {{ X_@.Two(a, b) => {{ arena.back({who})\n {use%see}\n arena.stay({other}) }}, X_@.No => {{ }} }}')
for f,ff in {'fst':'fst_@','snd':'snd_@'}.items():
  for see in ('n1','n2'):
    ex(f'{f} {see}',f'let p = P_@(m1, m2, 1)\n let k = {ff}(p)\n arena.back(k)\n{use%see}')
for see in ('n1','n2'): ex(f'all {see}',f'let p = P_@(m1, m2, 1)\n eatp_@(p)\n{use%see}')

base=base+'''fn keepa_@(p: P_@) -> arena.Mark { let P_@(a, b, n) = p
 arena.back(b)
 return a }
fn keepb_@(p: P_@) -> arena.Mark { let P_@(a, b, n) = p
 arena.back(a)
 return b }
fn one_@(p: P_@) -> P_@ { let P_@(a, b, n) = p
 arena.back(b)
 return P_@(a, mark_@(), 1) }
'''
for f in ('keepa_@','keepb_@'):
    ex(f'{f} later',f'let p = P_@(m1, m2, 1)\n let k = {f}(p)\n let n3 = new N_@(3)\n arena.back(k)\n{use%"n3"}')
    ex(f'{f} n1',f'let p = P_@(m1, m2, 1)\n let k = {f}(p)\n{use%"n1"}')
ex('one later',f'let p = one_@(P_@(m1, m2, 1))\n let n3 = new N_@(3)\n eatp_@(p)\n{use%"n3"}')
ex('one later n1',f'let p = one_@(P_@(m1, m2, 1))\n let n3 = new N_@(3)\n {use%"n1"}')
open('/tmp/tm.txt','w').write(out)
