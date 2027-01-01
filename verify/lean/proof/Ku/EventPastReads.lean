import Ku.EventFindBeforeReset
import Ku.EventInLocCore
import Ku.EventPastUse
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true

/-- The part of Fact on which passed depends. Read actions can spoil
a value fact but do not change either of these pieces. -/
def PastFrame (f f' : Fact) : Prop := f'.old = f.old ∧ f'.renew = f.renew

theorem PastRecorded.frame {c : Cx} {l : Loc} {f f' : Fact}
    (h : PastRecorded c f l) (frame : PastFrame f f') :
    PastRecorded c f' l := by
  unfold PastRecorded PastExempt at *
  rw [frame.1,frame.2]
  exact h

theorem PastFrame.symm {f f' : Fact} (h : PastFrame f f') : PastFrame f' f :=
  ⟨h.1.symm,h.2.symm⟩

theorem read_past_frame {c : Cx} {a : Loan} {by_ : List Nat} {busy : Option (List Loc)}
    {f : Fact} : Tri c (fun w => PastFrame f w.f) (act a .read by_ busy) fun _ w =>
      PastFrame f w.f ∧ PastRecorded c f a.loc := by
  have frame : Tri c (fun w => PastFrame f w.f) (act a .read by_ busy) fun _ w =>
      PastFrame f w.f := by
    apply tri_act
    intro now f' h
    cases hb : busy.all (·.contains a.loc) <;> simpa [Cx.actOn,PastFrame,hb] using h
  refine ⟨frame.mono,fun w h ok => ⟨frame.spec w h ok,?_⟩⟩
  have record := (tri_act_past (c := c) (f := w.f) (a := a) (how := .read)
    (by_ := by_) (busy := busy)).spec w rfl ok
  exact record.frame h.symm

/-- Exactly the final read loop in there. Every returned loan is
checked, and its past evidence is relative to the initial Fact,
even when earlier reads spoil variable facts. -/
theorem read_loans_past {c : Cx} {f : Fact} {ls : List Loan} {by_ : List Nat} :
    Tri c (fun w => PastFrame f w.f)
      (ls.forM fun a => do usableAt a.loc; act a .read by_)
      fun _ w => PastFrame f w.f ∧ ∀ a ∈ ls, PastRecorded c f a.loc := by
  refine tri_forM fun a _ => ?_
  exact by_seq usableAt_f fun _ => read_past_frame

/-- A non-dereference preserves the location of every loan. A
dereference invokes inLoc on each actual input loan, which records
past. This is on the real stepOn program, not a graph approximation. -/
theorem step_records_or_forwards {c : Cx} {f : Fact} {p : Place}
    {names : Bool} {k : Nat} {r : Found} {s : Step} :
    Tri c (fun w => w.f = f) (stepOn p names k r s) fun r' w =>
      w.f = f ∧ ∀ a ∈ r.at_, PastRecorded c f a.loc ∨ ∃ b ∈ r'.at_, b.loc = a.loc := by
  have on (q : S) (t : Ty) : ∀ a ∈ r.at_,
      PastRecorded c f a.loc ∨ ∃ b ∈ (r.on q t).at_, b.loc = a.loc :=
    fun a ha => .inr ⟨_,List.mem_map_of_mem ha,rfl⟩
  unfold stepOn
  refine by_read ?_
  cases s with
  | part n => exact tri_pure fun _ h => ⟨h,on _ _⟩
  | elem i =>
    cases i
    all_goals first
      | exact by_seq idx_f fun _ => tri_pure fun _ h => ⟨h,on _ _⟩
      | (refine tri_pure fun _ h => ⟨h,fun a ha => .inr ⟨_,List.mem_map_of_mem ha,?_⟩⟩; split <;> rfl)
  | in_ i n raw =>
    exact by_get fun k => tri_ite
      (fun _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun _ h => h.elim)
      fun _ => tri_pure fun _ h => ⟨h.2,on _ _⟩
  | to =>
    dsimp only
    split
    · exact tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun _ h => h.elim
    · refine tri_bind (tri_mapM (Z := fun a _ => PastRecorded c f a.loc) fun a _ => ?_) fun ms => ?_
      · refine tri_bind (tri_inLoc_recorded (c := c) (f := f) (l := a.loc)) fun _ => tri_pure fun _ h => h
      · exact tri_pure fun _ h => ⟨h.1,fun a ha => .inl ((h.2 a ha).choose_spec.2)⟩

/-- The real continuation after the current step: follow the remainder,
touch its final loans (find), and read them (there). At every input
loan either the next dereference or the final act must have recorded
past, with the exact renewal exception. -/
theorem steps_then_read_records {c : Cx} {f : Fact} {p : Place} {names : Bool}
    {k : Nat} {r : Found} {l : List Step} :
    Tri c (fun w => w.f = f) (do
      let r' ← stepsOn p names k r l
      r'.at_.forM fun a => touch a.loc
      r'.at_.forM fun a => do usableAt a.loc; act a .read r'.by_
      pure r') fun _ w => PastFrame f w.f ∧ ∀ a ∈ r.at_, PastRecorded c f a.loc := by
  induction l generalizing k r with
  | nil =>
    simp only [stepsOn,pure_bind]
    refine by_seq (forM_touch.post fun _ _ h => h.1) fun _ => ?_
    refine tri_bind ((read_loans_past (c := c) (f := f) (ls := r.at_) (by_ := r.by_)).pre fun w e => ?_) fun _ =>
      tri_pure fun _ h => h
    rw [e]; exact ⟨rfl,rfl⟩
  | cons s l ih =>
    simp only [stepsOn,bind_assoc]
    refine tri_bind (step_records_or_forwards (c := c) (f := f)) fun r' => ?_
    refine tri_pull (ih (k := k+1) (r := r')) fun h => ?_
    exact (ih (k := k+1) (r := r')).post fun _ w hw => ⟨hw.1,fun a ha => by
      rcases h a ha with h | ⟨b,hb,eq⟩
      · exact h
      · rw [← eq]; exact hw.2 b hb⟩

#print axioms step_records_or_forwards
#print axioms steps_then_read_records
#print axioms PastRecorded.frame
#print axioms read_past_frame
#print axioms read_loans_past
end Ku.Cover
