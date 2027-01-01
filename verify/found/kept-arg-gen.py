# Forms of: a function changes what its one argument leads to, and gives back or puts away another argument that leads into it.
import itertools,sys
HEAD='let z0: [3]u8 = [7, 8, 9]\n'
# what is turned: type, how it is made, how it is made something else
L=dict(list=('[..3][]u8','var e: [..3][]u8 = []\n e.push(z0[1..])\n e.push(z0[2..])',['e.* = []','e.clear()','e.pop()','e.* = [z0[..]]','e.push(z0[..])','t(e)']),
       field=('B','var e = B([], 1)\n e.l.push(z0[1..])\n e.l.push(z0[2..])',['e.l = []','e.* = B([], 2)','e.l.clear()','e.n = 3','t(e)']))
DECL=dict(list='',field='struct B { l: [..3][]u8, n: u8 }\n')
SRC=dict(list='r.*',field='r.l')
# the argument that is kept: type, expression, how main looks at it
P={'slice':('[][]u8','%s[..]','{q%s[1][0]} '),'one':('&[]u8','&%s[1]','{q%s.*[0]} '),'part':('[][]u8','%s[1..]','{q%s[0][0]} '),'mut':('&mut []u8','&mut %s[1]','{q%s.*[0]} '),'behind':('&[][]u8','&%s[..]','{q%s[1][0]} ')}
# the way out: callee's extra params, return type, statement, caller text
def forms(pt,pe,pl,src):
    b='.*' if False else ''
    yield 'ret',f'-> {pt} from p','return p','let q = f({a})',''
    yield 'ret struct',f'-> S from p','return S(p, 1)','let q = f({a})','.p'
    yield 'ret option',f'-> Option<{pt}> from p','return Some(p)','let w = f({a})\n if let Some(q) = w {{',''
    yield 'ret call',f'-> {pt} from p','return g(p)','let q = f({a})',''
    yield 'ret two',f'-> {pt} from p','let t = p\n let u = S(t, 2)\n return u.p','let q = f({a})',''
    yield 'store arg','','o.* = p','f({a}, &mut q)',''
    yield 'store field','','o.p = p','f({a}, &mut q)','.p'
    yield 'store struct','','o.* = S(p, 3)','f({a}, &mut q)','.p'
    yield 'store list','','o.push(p)','f({a}, &mut q)','[0]'
    yield 'store glob','','k = p','f({a})','GLOB'
    yield 'store call','','put(p, o)','f({a}, &mut q)',''
    yield 'store behind','','o.* = p','f({a}, &mut q)',''
M='var m0: [..3][]u8 = []\n m0.push(z0[..])\n m0.push(z0[..])\n '
for kind,(ty,make,turns) in L.items():
  for pn,(pt,pex,look) in P.items():
    for turn in turns:
      for order in (0,1):
        for where in ('param','local'):
          src=SRC[kind]
          for name,ret,stmt,call,sel in forms(pt,pex,look,src):
            if pn=='behind' : 
                ptt='&[][]u8'
            extra=''
            o=''
            T={'store arg':pt,'store field':'S','store struct':'S','store list':f'[..3]{pt}','store call':pt,'store behind':pt}.get(name)
            if T: o=f', o: &mut {T}'
            decl=f'struct S {{ p: {pt}, n: u8 }}\nfn g(p: {pt}) -> {pt} from p {{ return p }}\nfn put(p: {pt}, o: &mut {pt}) {{ o.* = p }}\n'
            if name=='store glob': decl+=f'var k: {pt}\n' if not pt.startswith('&') else f'var k: Option<{pt}>\n'
            if name=='store glob' and pt.startswith('&'): stmt='k = Some(p)'
            ps=[f'e: &mut {ty}',f'p: {pt}']; ar=['r',pex%src]
            if order: ps.reverse(); ar.reverse()
            lk=look
            pre=''
            init={'slice':'m0[..]','one':'&m0[1]','part':'m0[1..]','mut':'&mut m0[1]','behind':'&m1'}[pn]
            if T:
                pre=M+'let m1 = m0[..]\n ' if pn=='behind' else M
                iv={'store field':f'S({init}, 0)','store struct':f'S({init}, 0)','store list':'[]'}.get(name,init)
                pre+=(f'var q: [..3]{pt} = []\n ' if name=='store list' else f'var q = {iv}\n ')
            use='print("'+ (lk%sel).replace('q.p.*','q.p.*') +'")'
            if sel=='GLOB':
                use='print("'+(lk%'').replace('q','k')+'")' if not pt.startswith('&') else 'if let Some(q) = k { print("'+(lk%'')+'") }'
            body=pre+call.format(a=', '.join(ar))+'\n '+use+(' }' if name=='ret option' else '')
            decl+=f'fn t(e: &mut {ty}) {{ {turns[0]} }}\n' if turn=='t(e)' else ''
            f=f'fn f({", ".join(ps)}{o}) {ret} {{ {turn}\n {stmt} }}\n'.replace('  ',' ')
            if where=='param': prog=f'fn h(r: &mut {ty}) {{ {body} }}\nfn main() {{ {make}\n h(&mut e) }}'
            else: prog=f'fn main() {{ {make}\n let r = &mut e\n {body} }}'
            print(f'### {kind} {pn} {turn.replace(" ","")} {order} {where} {name}\n{HEAD}{DECL[kind]}{decl}{f}{prog}')
