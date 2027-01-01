import Ku.EventOpenBind
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def openPartsFromJ (asked : Option (Place × List Nat × List Loc))
    (names : List (Nat × Part)) (acc : Bool × List (Nat × Judge.Got)) :
    J (Bool × List (Nat × Judge.Got)) :=
  forIn names acc fun x acc => do
    upd fun f => { f with asked := asked }
    match x.2 with
    | .take _ true => do
      let g ← part x.2 true
      pure (.yield (true, acc.2 ++ [(x.1,g)]))
    | _ => do
      let g ← part x.2 true
      pure (.yield (acc.1, acc.2 ++ [(x.1,g)]))

def openPartW (asked : Option (Place × List Nat × List Loc)) (w : W) : W :=
  { w with f := {w.f with asked} }

def tookPart (p : Part) : Bool := match p with | .take _ true => true | _ => false

theorem openPartsJ_eq (asked : Option (Place × List Nat × List Loc)) (names : List (Nat × Part)) :
    openPartsJ asked names = openPartsFromJ asked names (false,[]) := rfl

theorem openPartsFrom_cons (c : Cx) (asked : Option (Place × List Nat × List Loc))
    (x : Nat) (p : Part) (names : List (Nat × Part)) (acc : Bool × List (Nat × Judge.Got)) (w : W) :
    openPartsFromJ asked ((x,p)::names) acc c w =
      let step := part p true c (openPartW asked w)
      openPartsFromJ asked names (acc.1 || tookPart p,acc.2 ++ [(x,step.1)]) c step.2 := by
  unfold openPartsFromJ tookPart openPartW
  rw [List.forIn_cons]
  obtain ⟨took,gs⟩ := acc
  cases took <;> cases p <;> try rfl
  all_goals rename_i q mv
  all_goals cases mv <;> rfl

theorem openPartsFrom_nil (c : Cx) (asked : Option (Place × List Nat × List Loc))
    (acc : Bool × List (Nat × Judge.Got)) (w : W) :
    openPartsFromJ asked [] acc c w = (acc,w) := rfl

theorem openPartsFrom_names (c : Cx) (asked : Option (Place × List Nat × List Loc))
    (names : List (Nat × Part)) (acc : Bool × List (Nat × Judge.Got)) (w : W) :
    (openPartsFromJ asked names acc c w).1.2.map Prod.fst =
      acc.2.map Prod.fst ++ names.map Prod.fst := by
  induction names generalizing acc w with
  | nil => simp [openPartsFrom_nil]
  | cons x xs ih =>
    obtain ⟨x,p⟩ := x
    rw [openPartsFrom_cons]
    simp only [ih,List.map_append,List.map_cons,List.map_nil,List.append_assoc]
    rfl

theorem openPartsFrom_took (c : Cx) (asked : Option (Place × List Nat × List Loc))
    (names : List (Nat × Part)) (acc : Bool × List (Nat × Judge.Got)) (w : W) :
    (openPartsFromJ asked names acc c w).1.1 =
      (acc.1 || names.any (fun x => tookPart x.2)) := by
  induction names generalizing acc w with
  | nil => simp [openPartsFrom_nil]
  | cons x xs ih =>
    obtain ⟨x,p⟩ := x
    rw [openPartsFrom_cons]
    simp only [ih,List.any_cons,Bool.or_assoc]

#print axioms openPartsJ_eq
#print axioms openPartsFrom_cons
#print axioms openPartsFrom_nil
#print axioms openPartsFrom_names
#print axioms openPartsFrom_took
end Ku.Event.Revised
