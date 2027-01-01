import Ku.Moves
import Ku.EventPastContract
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true

/-- The call-entry obligation is requested at an actual action, before
actOn changes the Fact. This captures exactly the moment at which
passed checks old and the renewal exception. -/
theorem tri_act_past {c : Cx} {f : Fact} {a : Loan} {how : Hit}
    {by_ : List Nat} {busy : Option (List Loc)} :
    Tri c (fun w => w.f = f) (act a how by_ busy)
      (fun _ _ => PastRecorded c f a.loc) := by
  unfold act
  refine by_seq (tri_told (c := c) (a := a) (how := how) (F := (· = f))) fun _ => ?_
  have h : Tri c (fun w => w.f = f) (passed a.loc)
      (fun _ w => w.f = f ∧ PastRecorded c f a.loc) :=
    (tri_passed (· = f)).post fun _ w h => ⟨h.1,by rw [← h.1]; exact h.2⟩
  refine tri_bind h fun _ => by_read (by_get fun w0 => ?_)
  refine tri_bind (Q := fun _ _ => PastRecorded c f a.loc)
      (tri_upd fun _ hw => hw.2.2) fun _ => ?_
  exact tri_ite (fun _ => tri_holders) fun _ => tri_pure fun _ h => h

/-- In the store/return paths the passed loop records every outgoing
loan, retaining its original fact and no assumption on the value
written. -/
theorem tri_past_loans {c : Cx} {f : Fact} {ls : List Loan} :
    Tri c (fun w => w.f = f) (ls.forM fun a => passed a.loc)
      (fun _ w => w.f = f ∧ ∀ a ∈ ls, PastRecorded c f a.loc) := by
  refine tri_forM fun a _ => ?_
  exact (tri_passed (· = f)).post fun _ w h => ⟨h.1,by rw [← h.1]; exact h.2⟩

/-- If an actual entry origin is tested after reset and no renewal
exception applies, the corresponding real object cannot be a node.
This uses the direct-entry contract, not a prohibition on contents
at the time of writing. -/
theorem past_recorded_entry_nonnode {c : Cx} {f : Fact} {g : Call} {st : St}
    {x d : Nat} {r : Ref} (recorded : PastRecorded c f (.out x d))
    (old : f.old = true) (notExempt : ¬ PastExempt f x d)
    (entry : EntryPast c g) (origin : g.outs x d r)
    (typed : Typed g.S g.T st) : ¬ OfNode st r :=
  entry.nonnode typed ((recorded old x d rfl).resolve_left notExempt) origin

#print axioms tri_act_past
#print axioms tri_past_loans
#print axioms past_recorded_entry_nonnode
end Ku.Cover
