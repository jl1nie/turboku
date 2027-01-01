# apartfree.py OUT: a struct (or tuple) is taken apart and is still looked at, written, lent or given away afterwards.
# What has no owner in it stays there; what has one (a mark, an own struct) does not.
import sys,itertools
pre='''use arena
struct St { n: u8, s: []u8 }
struct N { v: [2]u8 } new unsafe tree
own struct Ow { n: u8 } drop fo
var log: [8]u8
fn fo(o: Ow) { let Ow(n) = o
 log[0] = n }
let z2: [2]u8 = [7, 7]
let y4: [2]u8 = [85, 85]
var gl: []u8 = ""
var room: [400]u8
var trees: arena.Arena
fn tree(n: usize) -> *u8 { return arena.take(&mut trees, n) }
fn mark() -> arena.Mark { return unsafe { arena.mark(&mut trees) } }
fn see(s: []u8) { print("{s[0]} ") }
fn hit(s: []mut u8) { s[0] = 85 }
fn sh(p: &St) { print("{p.n}{p.s} ") }
fn ch(p: &mut St) { p.* = St(85, "UV") }
'''
S='var b: St = St(1, "ab")\n var b2: St = St(2, "cd")\n'
B='var b: [2]u8 = z2\n var b2: [2]u8 = z2\n'
# field a: declarations, its type, what it is made from, made, another one made, looked at, written through, what it is of changes
kinds={
 'a number':('','u8','var b: u8 = 3\n var b2: u8 = 4\n','b','b2','print("{A} ")',None,'b = 9'),
 'bytes lent':('','[]u8',B,'b[..]','b2[..]','see(A)',None,'b = y4'),
 'bytes lent to write':('','[]mut u8',B,'&mut b[..]','&mut b2[..]','see(A)','hit(A)','b = y4'),
 'lent':('','&St',S,'&b','&b2','sh(A)',None,'b = St(9, "xy")'),
 'lent to write':('','&mut St',S,'&mut b','&mut b2','sh(A)','ch(A)','b = St(9, "xy")'),
 'a node':('','Shared<N>','','new N(z2)','new N(y4)','see(A.v[..])',None,None),
 'an Option of bytes':('','Option<[]u8>',B,'Some(b[..])','Some(b2[..])','if let Some(q) = A { see(q) }',None,'b = y4'),
 'an Option lent to write':('','Option<&mut St>',S,'Some(&mut b)','Some(&mut b2)','if let Some(q) = A { sh(q) }','if let Some(q) = A { ch(q) }','b = St(9, "xy")'),
 'one in it, lent to write':('struct Q { p: &mut St, k: u8 }\n','Q',S,'Q(&mut b, 1)','Q(&mut b2, 2)','sh(A.p)','ch(A.p)','b = St(9, "xy")'),
 'a list':('','[..4]u8','','[1, 2]','[3]','print("{A} ")',None,None),
 'a string':('','St',B,'St(1, b[..])','St(2, b2[..])','sh(&A)',None,'b = y4'),
 'a mark':('','arena.Mark','','mark()','mark()','arena.stay(A)','arena.back(A)',None),
 'an own struct':('','Ow','','Ow(1)','Ow(2)','print("{A.n} ")',None,None),
 'an Option of an own one':('','Option<Ow>','','Some(Ow(1))','Some(Ow(2))','if let Some(q) = A { print("{q.n} ") }',None,None),
}
# where x is: functions, main; T: its type, D: what is done with x
def local(T,mk,base,do): return '',base+f'var x: {T} = {mk}\n {do}'
def param(T,mk,base,do): return f'fn f(x: {T}) {{ {do} }}\n',base+f'f({mk})'
def glob(T,mk,base,do): return None
def inner(T,mk,base,do): return f'struct O {{ q: {T}, k: u8 }}\n',base+f'var o = O({mk}, 1)\n '+do.replace('x.','o.q.').replace('= x','= o.q').replace('x =','o.q =').replace('(x)','(o.q)').replace('&x','&o.q').replace('mut x','mut o.q')
def elem(T,mk,base,do): return '',base+f'var l: [..2]{T} = [{mk}]\n '+do.replace('x.','l[0].').replace('= x','= l[0]').replace('x =','l[0] =').replace('(x)','(l[0])').replace('&x','&l[0]').replace('mut x','mut l[0]')
def lentm(T,mk,base,do): return f'fn f(x: &mut {T}) {{ {do.replace("= x","= x.*").replace("x =","x.* =").replace("(x)","(x.*)").replace("&x","&x.*").replace("mut x","mut x.*")} }}\n',base+f'var y: {T} = {mk}\n f(&mut y)'
def clos(T,mk,base,do): return 'fn run(f: &fn()) { f()\n f() }\n',base+f'var x: {T} = {mk}\n run(|| {{ {do} }})'
def loop(T,mk,base,do): return '',base+f'var x: {T} = {mk}\n for i in 0..2 {{ {do} }}'
wheres={'a variable':local,'an argument':param,'in another':inner,'an element':elem,'lent to write':lentm,'out of a closure':clos,'in a loop':loop}
# after it: A is name a, X.a the field
def acts(k,look,wr,change,mk,mk2,T,pat):
    L=lambda a:look.replace('A',a); Wr=(lambda a:wr.replace('A',a)) if wr else None
    r={'nothing':'','x looked at':L('x.a'),'x again':f'let {pat("c","d")} = x\n {L("c")}','x copied':f'let y = x\n {L("y.a")}','x given away':'eat(x)','x lent':'eye(&x)','x lent to write':'put(&mut x)',
       'the field put':f'x.a = {mk2}','x put':f'x = {mk(mk2)}','the number put':'x.b = 7','moved and put':f'let y = x\n x = {mk(mk2)}\n {L("y.a")}'}
    if Wr: r['x written through']=Wr('x.a'); r['x again, written']=f'let {pat("c","d")} = x\n {Wr("c")}'
    if change: r['what it leads to changes']=change
    return r
out=[]
for (kn,(decl,ty,base,m1,m2,look,wr,change)),(wn,where),tup in itertools.product(kinds.items(),wheres.items(),[False,True]):
  if tup and wn not in('a variable','an argument','in another'): continue
  T=f'({ty}, u8)' if tup else 'P'; d=decl+('' if tup else f'struct P {{ a: {ty}, b: u8 }}\n')
  mk=(lambda v:f'({v}, 1)') if tup else (lambda v:f'P({v}, 1)'); pat=(lambda a,b:f'({a}, {b})') if tup else (lambda a,b:f'P({a}, {b})')
  fa=(lambda s:s.replace('x.a','x.0').replace('y.a','y.0').replace('p.a','p.0').replace('x.b','x.1').replace('p.b','p.1')) if tup else (lambda s:s)
  help_=f'fn eat(p: {T}) {{ {look.replace("A","p.a")} }}\nfn eye(p: &{T}) {{ print("{{p.b}} ") }}\nfn put(p: &mut {T}) {{ p.b = 8 }}\n'
  A=acts(kn,look,wr,change,mk,m2,T,pat)
  names={'looked at':look.replace('A','a'),'not used':'print("{b} ")'}
  if wr: names['written']=wr.replace('A','a')
  for (an,ac),(un,us),order,kw in itertools.product(A.items(),names.items(),['before','after','both'],['let','var']):
    if kw=='var' and not(an in('x put','x written through','nothing') and order=='both'): continue
    if an=='nothing' and order!='before': continue
    if order=='both' and wn not in('a variable','an argument','lent to write'): continue
    seq={'before':[ac,us],'after':[us,ac],'both':[us,ac,us]}[order]
    do='\n '.join([f'{kw} {pat("a","b")} = x']+[s for s in seq if s])
    r=where(T,mk(m1),base,fa(do))
    fns,main=r
    out.append(f'### {kn} | {wn} | {an} {order} | {un}{" | tuple" if tup else ""}{" | var" if kw=="var" else ""}\n{pre}{d}{fa(help_)}{fns}fn main() {{ trees = unsafe {{ arena.new(&mut room) }}\n {main} }}\n')
open(sys.argv[1],'w').write(''.join(out)); print(len(out))
