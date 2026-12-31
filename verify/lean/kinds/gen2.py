CK='''var g: [2000]u8
fn fill() { var i = 0 as u16
 while i < 2000 { g[i] = 7
 i += 1 } }
fn check() { var bad = 0 as u16
 var i = 0 as u16
 while i < 2000 { if g[i] != 7 { bad += 1 }
 i += 1 }
 print("broken bytes {bad}\\n") }
'''
E={}
for n in(2100,2150,2200,2250,2300,2350):
    E[f'rec{n}']=CK+f'''fn f(n: u16) -> u16 {{ var a: [20]u8
 a[n & 15] = n as u8
 if n == 0 {{ return 0 }}
 return f(n - 1) + a[n & 15] as u16 }}
fn main() {{ fill()
 let r = f({n})
 print("r {{r}} ")
 check() }}
'''
for n in(53500,54000,54500,55000):
    E[f'big{n}']=CK+f'''fn f(k: u16) -> u8 {{ var a: [{n}]u8
 a[k] = 3
 return a[k] }}
fn main() {{ fill()
 let r = f(1)
 var j = 0 as u16
 while j < 2000 {{ let q = f(j)
 j += 1 }}
 print("r {{r}} ")
 check() }}
'''
for n in(3000,3100,3200,3300,3400,3600):
    E[f'clo{n}']=CK+f'''fn go(n: u16, f: &fn(u16) -> u16) -> u16 {{ if n == 0 {{ return f(1) }}
 let b = n
 return go(n - 1, |k| f(k) + b - b) }}
fn main() {{ fill()
 let r = go({n}, |k| k)
 print("r {{r}} ")
 check() }}
'''
for n in(6000,7000,8000):
    E[f'drop{n}']=CK+f'''own struct D {{ n: u16 }} drop dd
fn dd(d: D) {{ let D(n) = d
 if n > 0 {{ let e = D(n - 1) }} }}
fn main() {{ fill()
 if true {{ let d = D({n}) }}
 check() }}
'''
for n,t in E.items(): open('p_'+n+'.ku','w').write(t)
