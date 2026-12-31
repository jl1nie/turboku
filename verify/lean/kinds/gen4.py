import re
exec(open('gen2.py').read().split("for n,t in E.items()")[0])
F={}
for k in E: pass
E={}
for n in(100,300,600,1000,2000,3000): 
    E[f'mrec{n}']=CK.replace('2000','500')+f'''fn f(n: u16) -> u16 {{ var a: [20]u8
 a[n & 15] = n as u8
 if n == 0 {{ return 0 }}
 return f(n - 1) + a[n & 15] as u16 }}
fn main() {{ fill()
 let r = f({n})
 print("r {{r}} ")
 check() }}
'''
for n,t in E.items(): open('m/p_'+n+'.ku','w').write(t)
