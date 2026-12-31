E={'args':'fn f(a: u8, b: u8) -> u8 { return a }\nfn main() { print("{f(1)}") }\n','write const':'let t: [2]u8 = [1, 2]\nfn main() { t[0] = 3 }\n','write text':'fn main() { let s = "abc"\n s[0] = 1 }\n','print var':'fn main() { let s = "abc"\n print(s) }\n','no option':'fn f(o: Option<fn()>) { o() }\nfn main() { f(None) }\n','fn from number':'fn main() { let f = 5 as fn()\n f() }\n','owner twice':'own struct O { n: u8 } drop d\nfn d(o: O) { let O(n) = o }\nfn main() { let a = O(1)\n let b = a\n let c = a }\n'}
for n in (9000,20000,40000,60000): E[f'drop{n}']=f'''own struct D {{ n: u16 }} drop dd
fn dd(d: D) {{ let D(n) = d
 if n > 0 {{ let e = D(n - 1) }} }}
fn main() {{ if true {{ let d = D({n}) }}
 print("fine") }}
'''
for n in (2400,2600,2700,2800): E[f'clo{n}']=open('gen2.py').read() and ''
for n,t in E.items():
    if t: open('n_'+n.replace(' ','_')+'.ku','w').write(t)
