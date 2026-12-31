# wrap.py SEED OUT FILE...: each program again with the whole of main inside something: a loop (twice), a closure, a function that is called twice, one way of an if, a function of a table, what cleans up. What is right once can be wrong the second time, or in a closure. One wrapping for each program, by the seed
import sys,random
r=random.Random(int(sys.argv[1])); out=[]
W={'2回まわる':lambda b:('',f'var j77 = 0\n while j77 < 2 {{ j77 += 1\n {b} }}'),'クロージャの中':lambda b:('fn w77(f: &fn()) { f() }\n',f'w77(|| {{ {b} }})'),'2回呼ばれる関数':lambda b:(f'fn w77() {{ {b} }}\n','w77()\n w77()'),'ifの片側':lambda b:('fn w77() -> bool { return true }\n',f'if w77() {{ {b} }}'),
 '表の関数':lambda b:(f'fn w77() {{ {b} }}\nlet t77: [1]fn() = [w77]\n','t77[0]()'),'2回呼ぶクロージャ':lambda b:('fn w77(f: &fn()) { f()\n f() }\n',f'w77(|| {{ {b} }})'),'片付けの中':lambda b:(f'own struct O77 {{ n: u8 }} drop w77\nfn w77(o: O77) {{ let O77(n77) = o\n {b} }}\n','if true { let o77 = O77(1) }'),'forの中':lambda b:('',f'for i77 in 0..2 {{ {b} }}')}
for f in sys.argv[3:]:
    for c in open(f).read().split('### ')[1:]:
        n,p=c.split('\n',1); i=p.rfind('fn main() {')
        if i<0: continue
        b=p[i+11:].rstrip()
        if not b.endswith('}') or 'panic' in b: continue
        k=r.choice(list(W)); t,m=W[k](b[:-1].strip()); out.append(f'### {n} 包み={k}\n{p[:i]}{t}fn main() {{ {m} }}\n')
open(sys.argv[2],'w').write(''.join(out)); print(len(out))
