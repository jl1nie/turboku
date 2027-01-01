import Ku.EventOpenHead
import Ku.EventPriorSound
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 400000

/-- The judge computes every Part before installing any destination.
The machine installs each result immediately; later proofs must bridge
this precise scheduling difference. -/
def openPartsJ (asked : Option (Place × List Nat × List Loc))
    (names : List (Nat × Part)) : J (Bool × List (Nat × Judge.Got)) :=
  forIn names (false,[]) fun x acc => do
    upd fun f => { f with asked := asked }
    match x.2 with
    | .take _ true => do
      let g ← part x.2 true
      pure (.yield (true, acc.2 ++ [(x.1,g)]))
    | _ => do
      let g ← part x.2 true
      pure (.yield (acc.1, acc.2 ++ [(x.1,g)]))

def openBindJ (c : Cx) (r : Found) (marks : List Nat)
    (all : List (Nat × Judge.Got)) : J Unit :=
    let holds := all.filter fun (x, _) => marky c.D (c.f.types.getD x .void)
    -- Each name that has marks in it may have any of them.
    forIn all PUnit.unit fun x _ => do
      if holds.any (·.1 == x.1) then
        upd fun f => { f with marks := (f.marks.filter fun (m : MF) => marks.contains m.var).map (fun m => { m with var := 1000005 }) ++ f.marks }
        -- An enum of which no mark is known has none: nobody gets here.
        if marks.isEmpty && (match r.ty with | .enum .. => true | _ => false) then upd fun f => { f with marks := ⟨1000005, [], [], [], []⟩ :: f.marks }
        gets x.1 { x.2 with marks := [1000005] }
        pure (.yield PUnit.unit)
      else do
        gets x.1 { x.2 with marks := [] }
        pure (.yield PUnit.unit)

def openFinishJ (c : Cx) (r : Found) (v : Option Nat)
    (asked : Option (Place × List Nat × List Loc)) (names : List (Nat × Part))
    (took apart : Bool) (gone : List (Nat × Bool)) : J Unit := do
    if took || apart then
      if let some x := v then
        -- What has an owner of its own and got no name.
        let mvs := names.filterMap fun (_, q) => match q with | .take q true => (q.way.getLast?).map (fun | .in_ t n _ => .in_ t n none | s => s) | _ => none
        let fields : List (Step × Ty) := match r.ty with
          | .struct i a => (c.D.fields i a).mapIdx fun n t => (.part n, t)
          | .enum i a => match asked with | some (_, [t], _) => ((c.D.variants i a).getD t []).mapIdx fun n u => (.in_ t n none, u) | _ => []
          | _ => []
        for (s, t) in fields do if c.D.own t && !mvs.contains s then err "R2 a part with an owner gets no name"
        moveOut x
        upd fun f => { f with marks := f.marks.filter (·.var != x) }
      else if ← isOwned r.ty then err "R2 a part is taken out of what is somewhere else"
    modify fun w => {w with gone := gone}
    gone.forM fun (x,m) => Ku.Judge.clean x m
    modify fun w => {w with held := []}

def openFullJ (p : Place) (names : List (Nat × Part)) (apart : Bool) (gone : List (Nat × Bool)) : J Unit := do
    let c ← read
    let r ← there p
    -- A variable outside of a closure stays as it is, if it has no owner in it.
    let owned ← isOwned r.ty
    let v := match p.root, p.way with | .var x, [] => if c.f.mine.getD x true || owned then some x else none | _, _ => none
    let ms : List MF := (← get).f.marks
    let marks : List Nat := match v with | some x => ms.filterMap fun (m : MF) => if m.var == x then some x else none | none => []
    let asked := (← get).f.asked
    let got ← openPartsJ asked names
    let took := got.1
    let all := got.2
    openBindJ c r marks all
    openFinishJ c r v asked names took apart gone

theorem open_judge {node : Ku.Mean.Node} {p : Place} {names : List (Nat × Part)} {apart : Bool}
    (h : node.what = .open_ p names apart) (gone : List (Nat × Bool)) :
    Ku.Judge.does node (some gone) = openFullJ p names apart gone := by
  unfold Ku.Judge.does openFullJ openPartsJ openBindJ openFinishJ
  rw [h]
  simp only [pure_bind]
  rfl

#print axioms open_judge
end Ku.Event.Revised
