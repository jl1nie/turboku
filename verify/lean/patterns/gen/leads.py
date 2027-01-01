# leads.py OUT: two references in one value, one leads to something whose shape can change, the other one into it. (They are one name to the judge.)
import sys,itertools
# what is changed: type, before, the reference into it, ways to change it (name, text; A: the reference), and ways that keep the shape
owned='''fn show(s: &[]u8) { print("{s.*} ") }
'''
places={ # name: (declarations, type of l, how l is made, the other reference, its type, changes)
 'list of slices': ('', '[..3][]u8', 'var l: [..3][]u8 = []\n l.push("ab")', '&l[0]', '[]u8',
   [('empty','A.* = []'),('pop','A.pop()'),('clear','A.clear()'),('replace','{ var z: [..3][]u8 = []\n  z.push("cd")\n  A.* = z }'),('push','A.push("ef")'),('element','A[0] = "gh"')]),
 'Option': ('', 'Option<[]u8>', 'var l: Option<[]u8> = Some("ab")', None, '[]u8',
   [('None','A.* = None'),('Some again','A.* = Some("cd")')]),
 'enum': ('enum E { N(u32), P([]u8) }\n', 'E', 'var l: E = P("ab")', None, '[]u8',
   [('another variant','A.* = N(9)'),('same variant','A.* = P("cd")')]),
 'field of a struct': ('struct L { l: [..3][]u8, n: u8 }\n', 'L', 'var l = L([], 1)\n l.l.push("ab")', '&l.l[0]', '[]u8',
   [('the whole struct','A.* = L([], 2)'),('only the list','A.l = []'),('only the number','A.n = 5')]),
 'list of lists': ('', '[..2][..3][]u8', 'var k: [..3][]u8 = []\n k.push("ab")\n var l: [..2][..3][]u8 = []\n l.push(k)', '&l[0][0]', '[]u8',
   [('outer empty','A.* = []'),('inner empty','A[0] = []'),('inner pop','A[0].pop()')]),
}
# how the two are held: (declarations, type of what is held, made from X and Y, the two as seen from h)
holds={
 'a struct': ('struct H { a: &mut T, b: &U }\n','H','H(X, Y)','h.a','h.b'),
 'the other order': ('struct H { b: &U, a: &mut T }\n','H','H(Y, X)','h.a','h.b'),
 'a struct in a struct': ('struct A { a: &mut T }\nstruct B { b: &U }\nstruct H { x: A, y: B }\n','H','H(A(X), B(Y))','h.x.a','h.y.b'),
 'three deep': ('struct A { a: &mut T, b: &U }\nstruct B { x: A, n: u8 }\nstruct H { y: B, n: u8 }\n','H','H(B(A(X, Y), 1), 2)','h.y.x.a','h.y.x.b'),
}
# how it goes there: (the parameter, the argument, before, in the callee)
ways={
 'by a reference': ('h: &mut H','&mut v'), 'by value': ('h: H','v'), 'an Option': ('o: Option<H>','Some(v)'),
 'an element': ('o: []mut H','q[..]'), 'a closure': None }
where=['here','one who is called writes','one who is called looks','one more between']
order=['written first','looked at first']
out=[]
for (pn,p),(hn,h),wn,at,od,same in itertools.product(places.items(),holds.items(),ways,where,order,[True,False]):
  decl,T,mk,ref,U,changes=p; hd,H,made,a,b=h
  # A whole product only for the first way to hold them; of the others, what is next to it
  far=(hn!='a struct')+(at!='here')+(od!='written first')+(wn!='by a reference')
  for cn,ch in changes:
    if far>2 or not same and far>1: continue
    c=ch.replace('A.*',a+'.*').replace('A.',a+'.').replace('A[',a+'[')
    look=f'print("{{{b}.*}} ")'
    fns=''
    if at=='one who is called writes': fns=f'fn one(h: &mut H) {{ {c} }}\n'; c='one(R)'
    if at=='one who is called looks': fns=f'fn see(h: &H) {{ {look} }}\n'; look='see(S)'
    body=(c,look) if od=='written first' else (look,c)
    inner=body[0]+'\n '+body[1]
    vmake=mk; src=ref or 'w'
    other=''
    if not same:
      other=mk.replace('var l','var m').replace(' l.',' m.').replace('var k','var j').replace(' k.',' j.').replace('(k)','(j)').replace('"ab"','"yz"')+'\n '
      src=src.replace('l','m',1) if ref else src
    d=hd.replace('&mut T','&mut '+T).replace('&U','&'+U)
    V=made.replace('X','&mut l').replace('Y',src)
    if wn=='a closure':
      if at=='one more between': continue
      inner=inner.replace('one(R)','one(&mut v)').replace('see(S)','see(&v)').replace('h.','v.')
      call=f'var v = {V}\n run(|| {{ {inner} }})'; two='fn run(f: &fn()) { f() }\n'
    else:
      par,arg=ways[wn]
      ref_='h' if wn=='by a reference' else '&mut h'; sh='h' if wn=='by a reference' else '&h'
      if wn=='an element': inner=inner.replace('h.','o[0].').replace('one(R)','one(&mut o[0])').replace('see(S)','see(&o[0])')
      elif wn=='an Option': inner='if let Some(h) = o { '+inner.replace('one(R)','one(&mut h)').replace('see(S)','see(&h)')+' }'
      else: inner=inner.replace('one(R)',f'one({ref_})').replace('see(S)',f'see({sh})')
      two=f'fn two({par}) {{ {inner} }}\n'
      if at=='one more between': two+=f'fn mid({par}) {{ two({par[0]}) }}\n'
      fn='mid' if at=='one more between' else 'two'
      var='let' if wn in('by value','an Option') else 'var'
      call=f'{var} v = {V}\n '+(f'var q: [..1]H = []\n q.push(v)\n {fn}(&mut q[..])' if wn=='an element' else f'{fn}({arg})')
    if ref is None:
      pat='Some' if pn=='Option' else 'P'; x='l' if same else 'm'
      call=f'if let {pat}(ref w) = {x} {{ '+call+' }'
    out.append(f'### {"same" if same else "two"} | {pn} | {cn} | {hn} | {wn} | {at} | {od}\n{decl}{d}{fns}{two}fn main() {{ {vmake}\n {other}{call} }}\n')
open(sys.argv[1],'w').write(''.join(out)); print(len(out))
