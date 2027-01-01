import Ku.EventIntRight

/-! # The conditions of F can be met

Four small programs with all that `FLocalContracts` asks for (`IntProg.contracts`), so that `Right` follows from `f_scoped_right` with no
hypothesis left. Each ends with a run, so that the theorem is not about a machine that always stops. What stands in `facts` is what the
judge says at each event; `decide` goes through its computations again. -/

namespace Ku.Event.Revised.Witness
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

def v (x : Nat) : NumE := .at_ ⟨.var x,[]⟩

def i32 (a : NumE) : Part := .num (.cut (-2147483648) 2147483647 a)

def any32 : Int × Int := (-2147483648,2147483647)

/-- What is known: which variables have a value, and the numbers. -/
def known (has : List Has) (span : List (Num.Key × Int × Int)) (lit : Option (Nat × Int) := none)
    (gap : List ((Num.Key × Num.Key) × Int) := []) : Fact :=
  {vs := (has.map fun h => {has := h}).toArray,marks := [⟨START,[],[],[],[]⟩],nums := {span,gap},lit}

/-- The numbers in memory when it has come to its end. -/
def after (p : IntProg) (steps : Nat) : Option (List Int) := match p.pr.go steps 0 [] with
  | .ok (_,s) => some (s.objs.filterMap fun b => match b.val with | .int n => some n | _ => none)
  | _ => none

/-! ## `let mut x = 1; x = 2;` -/

def main : IntProg := [{
  types := #[.i32,.i32]
  evs := [
    {what := .def_ 0 .same [.num (.lit 1)], to := [1]},
    {what := .def_ 1 .same [.num (.lit 2)], to := [2]},
    {what := .put ⟨.var 0,[]⟩ 1, to := [3]},
    {what := .ret none, to := []}]
  facts := [
    known [.none,.none] [],
    known [.full,.none] [(.var 0,1,1)] (some (0,1)),
    known [.full,.full] [(.var 1,2,2),(.var 0,1,1)] (some (1,2)),
    known [.full,.full] [(.var 0,2,2)] (some (1,2))]
  bound := [[],[0],[0],[]]
  lit := [none,none,some (1,2)] }]

theorem main_right : Right main.pr 0 := int_right (by decide +kernel)

theorem main_runs : after main 10 = some [2,2] := by decide +kernel

/-! ## `let mut x = 0; while x < 3 { x = x + 1; }`

The value on its way (variable 1) gets its second value in the second turn: that is a definition of a name that has a slot already. -/

def loop : IntProg := [{
  types := #[.i32,.i32]
  evs := [
    {what := .def_ 0 .same [.num (.lit 0)], to := [1]},
    {what := .head, to := [2]},
    {what := .either, by_ := .when [] false (.bin 6 (v 0) (.lit 3)), to := [3,6]},
    {what := .def_ 1 .same [i32 (.bin 0 (v 0) (.lit 1))], to := [4]},
    {what := .put ⟨.var 0,[]⟩ 1, to := [5]},
    {what := .turn [], to := [1]},
    {what := .out, to := [7]},
    {what := .ret none, to := []}]
  facts := [
    known [.none,.none] [],
    known [.full,.maybe] [(.var 0,0,3)],
    known [.full,.maybe] [(.var 0,0,3)],
    known [.full,.maybe] [(.var 0,0,2)],
    known [.full,.full] [(.var 1,1,3),(.var 0,0,2)] none [((.var 0,.var 1),1),((.var 1,.var 0),-1)],
    known [.full,.full] [(.var 0,1,3)],
    known [.full,.maybe] [(.var 0,3,3)],
    known [.full,.maybe] [(.var 0,3,3)]]
  bound := [[],[0],[0],[0],[0],[0],[0],[]] }]

theorem loop_right : Right loop.pr 0 := int_right (by decide +kernel)

theorem loop_runs : after loop 40 = some [3,3] := by decide +kernel

/-! ## `fn inc(n: i32) -> i32 { n + 1 }`, and `let x = 1; let y = inc(x);` -/

def calls : IntProg := [
  { types := #[.i32,.i32]
    evs := [
      {what := .def_ 0 .same [.num (.lit 1)], to := [1]},
      {what := .call 1 (.fn 1) [0], to := [2]},
      {what := .ret none, to := []}]
    facts := [
      known [.none,.none] [],
      known [.full,.none] [(.var 0,1,1)] (some (0,1)),
      known [.full,.full] [(.var 1,any32)] (some (0,1))] },
  { params := [0]
    types := #[.i32,.i32]
    ret := some .i32
    sum := {comes := true,res := {has := .full}}
    evs := [
      {what := .def_ 1 .same [i32 (.bin 0 (v 0) (.lit 1))], to := [1]},
      {what := .ret (some 1), to := []}]
    facts := [
      known [.full,.none] [(.var 0,any32)],
      known [.full,.full] [(.var 1,any32),(.var 0,any32)]] }]

theorem calls_right : Right calls.pr 0 := int_right (by decide +kernel)

theorem calls_runs : after calls 10 = some [1,1,2,2] := by decide +kernel

/-! ## `let mut y = 1; let old = replace(&mut y, 2);` -/

def swaps : IntProg := [{
  types := #[.i32,.i32,.i32]
  evs := [
    {what := .def_ 0 .same [.num (.lit 1)], to := [1]},
    {what := .def_ 1 .same [.num (.lit 2)], to := [2]},
    {what := .swap 2 ⟨.var 0,[]⟩ 1, to := [3]},
    {what := .ret none, to := []}]
  facts := [
    known [.none,.none,.none] [],
    known [.full,.none,.none] [(.var 0,1,1)] (some (0,1)),
    known [.full,.full,.none] [(.var 1,2,2),(.var 0,1,1)] (some (1,2)),
    known [.full,.full,.full] [(.var 2,any32),(.var 0,any32),(.var 1,2,2)]]
  bound := [[],[0],[0],[]] }]

theorem swaps_right : Right swaps.pr 0 := int_right (by decide +kernel)

theorem swaps_runs : after swaps 10 = some [2,2,1] := by decide +kernel

#print axioms main_right

#print axioms loop_right

#print axioms calls_right

#print axioms swaps_right

end Ku.Event.Revised.Witness
