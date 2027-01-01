import Ku.EventSwapBind
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def swapMarksJ (old : Nat) (r : Found) (G : Judge.Got) : J Unit := do
  if ← ofD (marky · r.ty) then
    for a in r.at_ do match a.loc.mark with
      | none => err "R5 a mark is taken out of what nobody follows"
      | some y =>
        if !(← mine a.loc) then tell fun s => { s with swaps := un s.swaps [a.loc] }
        let was ← pure ((← get).f.marks.find? (·.var == y))
        if let some m := was then
          let m := { m with var := old }
          upd fun f => { f with marks := m :: (if a.way.isEmpty then f.marks.filter (·.var != y) else f.marks) }
        G.marks.forM fun n => renames n y

theorem swap_marks_plain {c : Cx} {r : Found} {G : Judge.Got} {old : Nat}
    {w : W} (h : marky c.D r.ty = false) :
    swapMarksJ old r G c w = ((),w) := by
  unfold swapMarksJ
  simp only [ofD,bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,
    pure,ReaderT.pure,StateT.pure,h,Bool.false_eq_true,ite_false]

/-- H is only needed for the actual mark-relabeling stage (no concrete
write or assignment is included in this premise). It must preserve the
same concrete state and the carried old value. -/
def SwapMarkRule (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W)
    (old : Nat) (r : Found) (G was : Judge.Got) (u : Val) : Prop :=
  AtMore c g ρ st w.f → w.f.more = none → Said g ρ st u r.ty was.v →
    Ok c (swapMarksJ old r G c w).2 →
    AtMore c g ρ st (swapMarksJ old r G c w).2.f ∧
      (swapMarksJ old r G c w).2.f.more = none ∧ Said g ρ st u r.ty was.v

theorem swap_mark_rule_plain {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {old : Nat} {r : Found} {G was : Judge.Got} {u : Val}
    (h : marky c.D r.ty = false) :
    SwapMarkRule c g ρ st w old r G was u := by
  intro at_ hn said _
  rw [swap_marks_plain h]
  exact ⟨at_,hn,said⟩

#print axioms swap_marks_plain
#print axioms swap_mark_rule_plain
end Ku.Event.Revised
