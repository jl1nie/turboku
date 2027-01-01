import Ku.Base
/-! What the first Base.lean got wrong (base-review-ja.md): each has to come out like this from now on. -/
open Ku.Base
def ev (l : List Do) : List Ev := l.zipIdx.map fun (d, i) => { what := d, to := if i + 1 < l.length then [i+1] else [] }
def f1 (ps : List Nat) (l : List Do) (z : Val := .int 0) : Fun := { params := ps, evs := ev (l ++ [.ret .none]), zero := z }
def v (x : Nat) (w : List Step := []) : Place := ⟨.var x, w⟩
def gl (x : Nat) (w : List Step := []) : Place := ⟨.glob x, w⟩
def say (r : Got (Val × St)) : String := match r with | .ok (_, s) => s!"ok changed={s.changed}" | .bad w => s!"BAD {repr w}" | .stop => "stop"
def go (fs : List Fun) (gs : List Val := []) (orc : List Nat := []) : String := say (Prog.go ⟨fs, gs⟩ 60 0 orc)
def n (k : Int) : Part := .num (.lit k)
-- 1 `var a: [2]u8  a[0] = 7`
#guard (go [f1 [] [.begin_ 0 (.tup [.junk, .junk]), .def_ 1 .same [n 7], .put (v 0 [.elem .any]) 1]]) = "ok changed=false"
-- 2 `var l: [..4]u8 = []  let p = &mut l  p.push(7)  p[0]`
#guard (go [f1 [] [.def_ 0 (.empty 4) [], .def_ 1 .same [.lend (v 0) true .one], .def_ 2 .same [n 7], .put (v 1 [.to, .elem .any]) 2]]) = "ok changed=false"
-- 2b push before, lend, then two more; element 2 by p
#guard (go [f1 [] [.def_ 0 (.empty 4) [], .def_ 2 .same [n 7], .put (v 0 [.elem .any]) 2, .change (v 0) .any, .def_ 1 .same [.lend (v 0) true .one],
  .put (v 0 [.elem .any]) 2, .change (v 0) .any, .def_ 3 .same [n 1], .look (v 1 [.to, .elem (.var 3 true)]) true]] [] [0, 2, 1, 4, 0]) = "ok changed=false"
-- 3 `var x = 1  var q = &mut x  let p = &q  *q = 2 (through q)  read p.*.*`
#guard (go [f1 [] [.def_ 0 .same [n 1], .def_ 1 .same [.lend (v 0) true .one], .def_ 2 .same [.lend (v 1) false .one], .def_ 3 .same [n 2], .put (v 1 [.to]) 3, .look (v 2 [.to, .to]) true]]) = "ok changed=true"
-- 3b the same with `&&T` in between
#guard (go [f1 [] [.def_ 0 .same [n 1], .def_ 1 .same [.lend (v 0) false .one], .def_ 2 .same [.lend (v 1) false .one], .def_ 3 .same [n 2], .put (v 0) 3, .look (v 2 [.to, .to]) true]]) = "ok changed=true"
-- 4 `if let QA(ref w) = g { g = QB(9)  look w }`
#guard (go [f1 [] [.open_ (gl 0) [(0, .lend (gl 0 [.in_ 0 0 (some .num)]) false .one)] false, .def_ 1 (.alt 1) [n 9], .put (gl 0) 1, .look (v 0 [.to]) true]] [.alt 0 [.int 5]]) = "ok changed=true"
-- 5 `"abc"[2]`, check left out
#guard (go [f1 [] [.def_ 0 .same [.text 3], .def_ 1 .same [n 2], .look (v 0 [.to, .elem (.var 1 true)]) true]]) = "ok changed=false"
-- 6 global list of integers: `let s = gl[..]  gl = []  s[1]`
#guard (go [f1 [] [.def_ 0 .same [.lend (gl 0) false .all], .def_ 1 (.empty 4) [], .put (gl 0) 1, .def_ 2 .same [n 1], .look (v 0 [.to, .elem (.var 2 false)]) true]] [.list [.int 1, .int 2] 2] [0, 2]) = "ok changed=true"
-- 7 the same with a list of slices of one's own: the last one was popped, then read by an old view
#guard (go [f1 [] [.def_ 0 .same [.lend (gl 0) false .all], .change (gl 0) .any, .def_ 2 .same [n 1], .look (v 0 [.to, .elem (.var 2 false)]) true]] [.list [.alt 0 [], .alt 1 []] 2] [0, 2, 0]) = "ok changed=true"
-- 8 a division by 0
#guard (go [f1 [] [.def_ 0 .tup [n 1, n 2], .def_ 1 .same [.num (.bin 3 (.lit 9) (.lit 0))], .look (v 0 [.elem (.var 1 true)]) true]] [] [7]) = "BAD Ku.Base.Why.outside"
-- 9 a bool that is 7
#guard (go [f1 [] [.def_ 0 .tup [n 1, n 2], .def_ 1 .same [.num .any], .look (v 0 [.elem (.var 1 true)]) true]] [] [7]) = "BAD Ku.Base.Why.outside"
-- 10 the hole: `y[0][wipe(&mut y)]` as events of the compiler (after the call), and as the machine code does it
def wipe : Fun := f1 [9] [.def_ 8 (.empty 4) [], .put (v 9 [.to]) 8]
#guard (go [f1 [] [.def_ 1 .same [.lend (gl 0) true .one], .call 2 (.fn 1) [1], .look (gl 0 [.elem .any, .elem .any]) true], wipe] [.list [.tup [.int 1, .int 2]] 1]) = "stop"
#guard (go [f1 [] [.def_ 3 .same [.lend (gl 0 [.elem .any]) false .one], .def_ 1 .same [.lend (gl 0) true .one], .call 2 (.fn 1) [1], .look (v 3 [.to, .elem .any]) true], wipe] [.list [.tup [.int 1, .int 2]] 1]) = "BAD Ku.Base.Why.shape"
-- 11 written through a view that only reads
#guard (go [f1 [] [.def_ 0 .same [n 1], .def_ 1 .same [.lend (v 0) false .one], .def_ 3 .same [n 2], .put (v 1 [.to]) 3, .look (v 1 [.to]) true]]
) = "ok changed=true"