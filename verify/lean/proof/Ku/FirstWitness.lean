import Ku.FirstInt

/-! # `first_right`, all the way for one program

`var x = 1; x = 2` as `load` gives it, with what `certify` found (written out here, so that Lean computes only the checks). Nothing is assumed:
`accepts`, `Scope` and `intOk` are computed, `Left` comes from `int_left`. The machine is run to its end once, so that the theorem is not
about one that always stops. -/
namespace Ku.First.Witness
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event.Revised Ku.First
set_option autoImplicit false

def mainFn : FunI := { name := "main", types := #[.i32,.i32], mine := #[true,true], params := [], evs := #[
    {what := .def_ 0 .same [.num (.lit 1)], to := [1]},
    {what := .def_ 1 .same [.num (.lit 2)], to := [2]},
    {what := .put ⟨.var 0,[]⟩ 1, to := [3]},
    {what := .ret none, to := []}] }

def p : Loaded := ⟨"two numbers","=",{structs := #[],enums := #[],globals := #[],sigs := #[]},#[mainFn],id,
  { name := "", said := "=", pr := { funs := [{ params := [], evs := [] }], globs := [rawObj] }, fnames := [], main := 0 },#[{}]⟩

def known (a b : Has) (span : List (Num.Key × Int × Int)) (lit : Option (Nat × Int) := none) : Option Fact :=
  some {vs := #[{has := a},{has := b}],marks := [⟨START,[],[],[],[]⟩],nums := {span},lit}

def C : Cert := {
  t := { sums := #[{ res := { has := .full, free := true }, idle := true, comes := true }], globs := #[{}], gets := #[[]], given := #[none] }
  fns := #[{
    facts := #[known .none .none [],
      known .full .none [(.var 0,1,1)] (some (0,1)),
      known .full .full [(.var 1,2,2),(.var 0,1,1)] (some (1,2)),
      known .full .full [(.var 0,2,2)] (some (1,2))]
    gone := #[[],[],[],[]], dead := #[[],[],[],[]], bound := #[[],[0],[0,1],[0,1]], lit := #[none,some (0,1),some (1,2),none] }] }

theorem takes : accepts p C = true := by decide +kernel
theorem scope : Scope p = true := by decide +kernel
theorem ints : intOk p C = true := by decide +kernel

/-- **It does not break**, with nothing left open. -/
theorem right : Right (pr p C) (main p) := first_int takes scope ints

theorem ends : (match (pr p C).go 10 (main p) [] with | .ok (_,s) => s.objs.filterMap (fun b => match b.val with | .int n => some n | _ => none) | _ => []) = [2,2] := by
  decide +kernel

#print axioms right

end Ku.First.Witness
