import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem ends_fold_same {α : Type} {f : St → α → St}
    (h : ∀ s x, Same s (f s x)) (l : List α) (st : St) :
    Same st (l.foldl f st) := by
  induction l generalizing st with
  | nil => exact Same.rfl_
  | cons x xs ih => exact (h st x).trans (ih (f st x))

theorem ends_losses_same (st : St) (l : List Nat) :
    Same st (l.foldl (fun s o => match s.objs[o]? with
      | some b => if b.live then s.loses b.val else s
      | none => s) st) := by
  apply ends_fold_same
  intro s o
  split
  · split
    · exact same_loses
    · exact Same.rfl_
  · exact Same.rfl_

theorem same_kill {s s' : St} (h : Same s s') (p : Nat → Obj → Bool) :
    Same (s.kill p) (s'.kill p) :=
  ⟨by simp [St.kill,h.objs],h.now,h.last,h.asked,h.small⟩

def endKill (st : St) (ρ : Env) (l : List Nat) : St :=
  st.kill fun i _ => (l.filterMap fun x => ρ.lookup x).contains i

theorem ends_same_kill (st : St) (ρ : Env) (l : List Nat) :
    Same (endKill st ρ l) (ρ.ends st l) :=
  same_kill (ends_losses_same st (l.filterMap (fun x => ρ.lookup x))) _

theorem forIn_unit_event {α : Type} (l : List α) (m : α → J Unit) :
    (do for x in l do m x : J Unit) = l.forM m := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons,bind_assoc,pure_bind]
    have he := congrArg (fun n : J Unit => m x >>= fun _ => n) ih
    change _ = (do m x; xs.forM m)
    simpa only [bind_assoc] using he

end Ku.Event
