exec(open('/tmp/df.ku.py').read().split("out=pre")[0])
import re
i=base.index("struct N_@"); 
base='''struct N_@ { v: u16 } new unsafe tree_@
struct M_@ { v: u16 } new unsafe tree2_@
struct C_@ { v: u16 } new unsafe treec_@
struct T_@ { v: u16 } new unsafe treet_@
var room_@: [300]u8
var room2_@: [300]u8
var trees_@: arena.Arena
var trees2_@: arena.Arena
var pools_@: [2]arena.Arena
var which_@: u8
struct H_@ { a: arena.Arena, n: u8 }
var hold_@: H_@
struct R_@ { a: &mut arena.Arena, n: u8 }
fn tree_@(n: usize) -> *u8 { return arena.take(&mut trees_@, n) }
fn tree2_@(n: usize) -> *u8 { return arena.take(&mut trees2_@, n) }
fn treec_@(n: usize) -> *u8 { if which_@ == 0 { return arena.take(&mut trees_@, n) }
 return arena.take(&mut trees2_@, n) }
fn from_@(a: &mut arena.Arena, n: usize) -> *u8 { return arena.take(a, n) }
fn treet_@(n: usize) -> *u8 { return from_@(&mut trees_@, n) }
fn mark_@() -> arena.Mark { return unsafe { arena.mark(&mut trees_@) } }
fn markof_@(a: &mut arena.Arena) -> arena.Mark { return unsafe { arena.mark(a) } }
fn markr_@(r: R_@) -> arena.Mark { return unsafe { arena.mark(r.a) } }
fn markc_@(c: bool) -> arena.Mark { if c { return unsafe { arena.mark(&mut trees_@) } }
 return unsafe { arena.mark(&mut trees2_@) } }
fn seen_@(n: Shared<N_@>) { print("{n.v}") }
'''
out=pre
def ex(name,fns,body):
    global out
    out+=f'### {name}\n{base}{fns}\nfn t_@(c9: bool) {{ trees_@ = unsafe {{ arena.new(&mut room_@) }}\n trees2_@ = unsafe {{ arena.new(&mut room2_@) }}\n {body}\n }}\n'
MK={'direct':'mark_@()','of':'markof_@(&mut trees_@)','of2':'markof_@(&mut trees2_@)','r':'markr_@(R_@(&mut trees_@, 1))','c1':'markc_@(true)','c0':'markc_@(false)','c':'markc_@(c9)'}
NW={'N':'new N_@(5)','M':'new M_@(5)','C':'new C_@(5)','T':'new T_@(5)'}
for mk,m in MK.items():
  for nk,n in NW.items():
    ex(f'{mk} {nk}','',f'which_@ = 0\n let m = {m}\n let n = {n}\n arena.back(m)\n let z = {n[:-2]}7)\n print("{{n.v}}")')
    ex(f'{mk} {nk} 1','',f'which_@ = 1\n let m = {m}\n let n = {n}\n arena.back(m)\n let z = {n[:-2]}7)\n print("{{n.v}}")')
    ex(f'{mk} {nk} param',f'fn p_@(a: &mut arena.Arena) {{ let m = markof_@(a)\n let n = {n}\n arena.back(m)\n let z = {n[:-2]}7)\n print("{{n.v}}") }}',f'which_@ = 0\n p_@(&mut trees{"2" if "2" in mk else ""}_@)') if mk in('of','of2') else None
    ex(f'{mk} {nk} clo',f'fn runc_@(f: &fn()) {{ f() }}',f'which_@ = 0\n let m = {m}\n let first = {n}\n var k = first\n runc_@(|| {{ k = {n} }})\n arena.back(m)\n let z = {n[:-2]}7)\n print("{{k.v}}")')
    ex(f'{mk} {nk} made',f'fn mk_@() -> Shared<{nk}_@> {{ return {n} }}',f'which_@ = 0\n let m = {m}\n let k = mk_@()\n arena.back(m)\n let z = {n[:-2]}7)\n print("{{k.v}}")')
open('/tmp/ar.txt','w').write(out)
