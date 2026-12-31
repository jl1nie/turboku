pre='''use arena
use mem
fn begin() { }
fn over() { }
var bad: bool
%%
'''
base='''enum E_@ { A([]u8), B(u16) }
struct S_@ { a: []u8, n: u8 }
var ge_@: E_@
fn show_@(x: []u8) { print("{x}") }
fn at_@(x: &[]u8) { print("{x.*}") }
'''
out=pre
def ex(name,fns,body):
    global out
    out+=f'### {name}\n{base}{fns}\nfn t_@(c9: bool) {{ {body} }}\n'
main=""" let o: []u8 = "xyz"
 var l: [..4][]u8 = []
 l.push("abc")
 var k = &o
 p_@(&mut k, &mut l, &o)
 at_@(k)"""
sig='fn p_@(k: &mut &[]u8, l: &mut [..4][]u8, o: &[]u8) { '
uses={'at':' at_@(k.*)\n','let':' let j = k.*\n k.* = o\n at_@(j)\n','deref':' let j = k.*.*\n k.* = o\n show_@(j)\n','inner':' print("{k.*.*}")\n','not':''}
for un,u in uses.items():
  for wn,w in {'B':' l.* = []\n','fl':' l.* = fl_@()\n','none':''}.items():
    for en,e in {'back':' k.* = o\n','stay':''}.items():
      ex(f'elem {un} {wn} {en}',sig+' k.* = &l[0]\n'+w+u+e+'}',main)
      ex(f'struct {un} {wn} {en}',sig.replace('k: &mut &[]u8','k: &mut K_@')+' k.a = &l[0]\n'+(w+u+e).replace('k.*','k.a')+'}',main.replace('var k = &o','var k = K_@(&o)').replace('at_@(k)','at_@(k.a)'))
      ex(f'slice {un} {wn} {en}','fn p_@(k: &mut [][]u8, l: &mut [..4][]u8, o: [][]u8) { '+' k.* = l[..]\n'+w+u.replace('at_@(k.*)','show_@(k.*[0])').replace('at_@(j)','show_@(j[0])').replace('k.*.*','k.*[0]')+e+'}',main.replace('var k = &o','let oo: [1][]u8 = [o]\n var k = oo[..]').replace('&o)','oo[..])').replace('at_@(k)','show_@(k[0])'))
open('/tmp/ob.txt','w').write(out.replace("struct S_@ {","struct K_@ { a: &[]u8 }\nfn fl_@() -> [..4][]u8 { var l: [..4][]u8 = []\n return l }\nstruct S_@ {"))
