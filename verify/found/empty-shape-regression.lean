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
#guard status (trial false false) == "Ku.Base.Why.shape"
#eval status (trial false false)
#guard status (trial false true) == "ok"
#eval status (trial false true)
#guard status (trial true false) == "Ku.Base.Why.shape"
#eval status (trial true false)
#guard status (trial true true) == "ok"
#eval status (trial true true)

def P : Defs := { (default : Defs) with structs := #[{ (default : StructDef) with name := "P", fields := [("a", .u8), ("b", .u16)] }] }
def globalP := Mean.globalSlots P Defs.deep (.list 2 (.struct 0 [])) (.list [.tup [.int 5,.int 9],.junk] 1)
#guard reprStr globalP == reprStr (Val.list [.tup [.int 5, .int 9], .tup [.junk, .junk]] 1)
#guard reprStr (Mean.zero P Defs.deep (.list 2 (.struct 0 []))) ==
  reprStr (Val.list [.tup [.junk,.junk], .tup [.junk,.junk]] 0)
#guard reprStr (Mean.zero P Defs.deep (.list 2 (.slice .u8 false))) ==
  reprStr (Val.list [.none,.none] 0)

-- An inconsistent dump must not lose a field.
#guard reprStr (Mean.globalSlots P Defs.deep (.struct 0 []) (.tup [.junk,.junk,.int 17])) ==
  reprStr (Val.tup [.junk,.junk,.int 17])
