E={}
# how a stack that is too deep shows itself: what is lost first, by what lies next to it
E['global enum is lost']='''enum Q { A([]u8), B(u16) }
var pad: [50]u8
var q: Q
var pad2: [50]u8
fn f(n: u16) -> u16 { var a: [20]u8
 a[n & 15] = n as u8
 if n == 0 { return 0 }
 return f(n - 1) + a[n & 15] as u16 }
fn main() { q = Q.A("abc")
 let r = f(2168)
 match q { Q.A(s) => print("A len {s.len}"), Q.B(n) => print("B{n}") } }
'''
for n in (2160,2164,2168,2172,2176,2180):
    E[f'global enum {n}']=E['global enum is lost'].replace('2168',str(n))
for n,t in E.items(): open('../w/kinds/e_'+n.replace(' ','_')+'.ku','w').write(t)
