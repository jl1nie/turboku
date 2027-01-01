import Ku.Load
open Ku Ku.Base

def x0 : Place := ⟨.var 0, []⟩
def arrSlot : Place := ⟨.var 0, [.elem (.lit 0 false)]⟩
def innerSlot : Place := ⟨.var 0, [.elem (.lit 0 false), .elem (.lit 1 false)]⟩
def copiedSlot : Place := ⟨.var 2, [.elem (.lit 1 false)]⟩
def mkEv (l : List Do) : List Ev :=
  l.zipIdx.map fun (w,i) => { what := w, to := if i+1 < l.length then [i+1] else [] }
def trial (copy shaped : Bool) : Got (Val × St) :=
  let d := Mean.machineWhat default #[.list 2 (.arr 3 .u8)] (.def_ 0 (.empty 2) [])
  let a := if shaped then d else .def_ 0 (.empty 2) []
  let ws := [a, .change x0 (.lit 1)] ++
    (if copy then [.def_ 2 .same [.take arrSlot false], .def_ 1 .same [.num (.at_ copiedSlot)]]
     else [.def_ 1 .same [.num (.at_ innerSlot)]]) ++ [.ret none]
  let pr : Prog := { funs := [{params := [], evs := mkEv ws}], globs := [] }
  pr.go 100 0 []
def status : Got (Val × St) → String
  | .ok _ => "ok"
  | .bad w => reprStr w
  | .stop => "stop"
#eval status (trial false false)
#eval status (trial false true)
#eval status (trial true false)
#eval status (trial true true)
