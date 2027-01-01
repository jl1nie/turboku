# A global variable that is an Option or an enum with something in it, set while running; one who is called sets it anew and gives back, or puts away, what leads into it.
H='let z: [3]u8 = [7, 8, 9]\nvar n: u8 = 5\nlet zz: [2]u8 = [7, 8]\n'
# payload: type, value, other value; the lent thing: (type, expr of a), look
PAY={
 'slice':('[]u8','z[..]','z[1..]','',[('&[]u8','a','{q%s.*[1]}'),]),
 'ref':('&u8','&n','&z[1]','',[('& &u8','a','{q%s.*.*}')]),
 'arr':('[2]u8','y','y','',[('&u8','&a[1]','{q%s.*}'),('[]u8','a[..]','{q%s[1]}')]),
 'arrsl':('[2][]u8','ys','ys','',[('&[]u8','&a[1]','{q%s.*[0]}'),('[][]u8','a[..]','{q%s[1][0]}')]),
 'strct':('P','P(z[..], 3)','P(z[1..], 4)','struct P { s: []u8, n: u8 }\n',[('&[]u8','&a.s','{q%s.*[1]}'),('&u8','&a.n','{q%s.*}'),('&P','a','{q%s.*.s[1]}')]),
}
YS=' let y = zz\n var ys: [2][]u8\n ys[0] = z[..]\n ys[1] = z[1..]\n'
def YY(an): return YS if 'y' in an else ''
KIND={ # decl of type with %T; global type; some value; anew; pattern head/tail
 'opt':('','Option<%s>','Some(%s)',['None','Some(%s)'],'if let Some(ref a) = %s {','}'),
 'enum':('enum E { B(u8), A(u8, %s) }\n','E','A(1, %s)',['B(200)','A(2, %s)'],'match %s { A(_, ref a) => {','}, B(_) => {} }'),
 'fld':('struct W { k: u8, o: Option<%s> }\n','W','W(1, Some(%s))',['W(2, None)'],'if let Some(ref a) = %s.o {','}'),
}
k=0
for kn,(kd,gt,some,anews,ph,pt) in KIND.items():
  for pn,(ty,val,val2,pd,lends) in PAY.items():
    for an in anews:
      an=an%val2 if '%s' in an else an
      for (lt,le,look) in lends:
        for how in ('direct','via','deep','ptr','argmut','argptr'):
          for out in ('ret','store','struct','opt','glob'):
            g='g'; gdecl=f'var g: {gt%ty if "%s" in gt else gt}\n'
            pre=f' let y = zz\n var ys: [2][]u8\n ys[0] = z[..]\n ys[1] = z[1..]\n g = {some%val}\n'
            turn={'direct':f'g = {an}','via':'t()','deep':'t2()','ptr':f'let r = &mut g\n r.* = {an}','argmut':f'e.* = {an}','argptr':f'e.* = {an}'}[how]
            if 'y' in an.replace('ys','') : turn=' let y = zz\n '+turn
            if 'ys' in an: turn=' var ys: [2][]u8\n ys[0] = z[..]\n ys[1] = z[1..]\n '+turn
            td=f'fn t() {{ {YY(an)} g = {an} }}\nfn t2() {{ t() }}\n' if how in('via','deep') else ''
            arg='e: &mut '+(gt%ty if '%s' in gt else gt)+', ' if how.startswith('arg') else ''
            src='g'; av=''; bind=''
            if how=='argmut': av='&mut g, '
            if how=='argptr': bind=' let r = &mut g\n'; av='r, '; src='r.*'
            sd=f'struct S {{ p: {lt}, n: u8 }}\n'
            i0={'&[]u8':'&i0','& &u8':'&i1','&u8':'&z[0]','[]u8':'z[..]','[][]u8':'i2[..]','&P':'&i3'}[lt]
            loc=' let i0 = z[..]\n let i1 = &n\n var i2: [2][]u8\n i2[0] = z[..]\n i2[1] = z[..]\n'+(' let i3 = P(z[..], 1)\n' if pn=='strct' else '')
            if out=='ret': f=f'fn f({arg}p: {lt}) -> {lt} from p {{ {turn}\n return p }}'; c=f'let q = f({av}{le})'; u=look%''
            if out=='struct': f=f'fn f({arg}p: {lt}) -> S from p {{ {turn}\n return S(p, 1) }}'; c=f'let q = f({av}{le})'; u=look%'.p'
            if out=='opt': f=f'fn f({arg}p: {lt}) -> Option<{lt}> from p {{ {turn}\n return Some(p) }}'; c=f'let w = f({av}{le})\n if let Some(q) = w {{'; u=look%''
            if out=='store': f=f'fn f({arg}p: {lt}, o: &mut {lt}) {{ {turn}\n o.* = p }}'; pre+=loc+f' var q: {lt} = {i0}\n'; c=f'f({av}{le}, &mut q)'; u=look%''
            if out=='glob': f=f'fn f({arg}p: {lt}) {{ {turn}\n gg = Some(p) }}'; c=f'f({av}{le})\n if let Some(q) = gg {{'; u=look%''; gdecl+=f'var gg: Option<{lt}>\n'
            k+=1
            print(f'### {kn} {pn} {an.replace(" ","")} {lt.replace(" ","")} {how} {out}\n{H}{pd}{sd}{kd%ty if kd else ""}{gdecl}{td}{f}\nfn main() {{\n{pre}{bind} {ph%src} {c}\n print("{u}"){" }" if out in("opt","glob") else ""} {pt} }}')
