# who is called without a call in the source, by what that does: a view into a global enum is held over it
P='use arena\nenum Q { A([2]u8), B(u32) }\nvar g: Q\nlet z7: [2]u8 = [7, 7]\nfn set() { g = B(0x55555555) }\nstruct N { v: u16 } new unsafe tree\nvar room: [400]u8\nvar trees: arena.Arena\n'
T0='fn tree(n: usize) -> *u8 { return arena.take(&mut trees, n) }\n'
T1='fn tree(n: usize) -> *u8 { set()\n return arena.take(&mut trees, n) }\n'
D='own struct O { n: u8 } drop fo\nfn fo(o: O) { let O(n) = o\n set() }\n'
I='struct I { n: u8 } next nn\nfn nn(i: &mut I) -> Option<u8> { if i.n == 1 { return None }\n i.n = 1\n set()\n return Some(1) }\n'
W={
'call':(T0,'set()'),
'room':(T1,'let n = new N(1)'),
'end':(T0+D,'if true { let o = O(1) }'),
'discard':(T0+D,'_ = O(1)'),
'replace':(T0+D+'var go: Option<O>\n','go = None'),
'local put':(T0+D,'var o = O(1)\n o = O(2)'),
'opt':(T0+D,'if true { let o = Some(O(1)) }'),
'tuple':(T0+D,'if true { let o = (O(1), 2) }'),
'return':(T0+D+'fn e() { let o = O(1)\n return }\n','e()'),
'break':(T0+D,'loop { let o = O(1)\n break }'),
'arg':(T0+D+'fn e(o: O) { }\n','e(O(1))'),
'open':(T0+D+'struct H { a: u8, o: u8 }\n','if let Some(_) = Some(O(1)) { }'),
'next':(T0+I,'for z in I(0) { }'),
'map':(T0,'for z in (0..1).map(|i| { set()\n i }) { }'),
'filter':(T0,'for z in (0..1).filter(|i| { set()\n true }) { }'),
'fnval':(T0+'let tb: [1]fn() = [set]\n','tb[0]()'),
'closure':(T0,'let c = || { set() }\n c()'),
}
out=''
for w,(d,b) in W.items():
    for k in('over','before'):
        m=f'match g {{ A(ref l) => {{ {b}\n print("{{l[0]}}") }}\n B(_) => {{ }} }}' if k=='over' else f'match g {{ A(ref l) => {{ print("{{l[0]}} ")\n {b} }}\n B(_) => {{ }} }}'
        out+=f'### {w}|{k}\n'+P+d+'fn main() { trees = unsafe { arena.new(&mut room) }\n g = A(z7)\n '+m+' }\n'
open('d3.txt','w').write(out)
