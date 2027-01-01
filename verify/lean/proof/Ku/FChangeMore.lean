import Ku.EventPastDefLend
import Ku.FChange

/-! # Not used yet by `f_scoped_right`: what G, H and I need to give it what it asks for -/

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem More.exact_of_live {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {d : List Nat} {p : Place} (h : More g ρ st f) (hm : f.more = some p)
    (live : Live S g k ρ st d) (ty : Typ c g ρ st) : ListPlaceExact ρ st p := by
  obtain ⟨clean,hw⟩ := h p hm
  obtain ⟨a,l,n,room,t,v,hp,hr,ht,hb,hv,hn,hfit⟩ := hw st rfl
  exact exact_list_of_read (stable_steps_of_live live ty clean.no_random (fun i hi => (clean.no_index i hi).elim)) hp hr

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

theorem tri_lendAt_more {c : Cx} {m : Option Place} {wr : Bool} {by_ : List Nat} {q : Loan} :
    Tri c (fun w => MoreFrame m w.f) (lendAt (if wr then .value else .read) by_ q)
      fun _ w => MoreFrame m w.f := by
  unfold lendAt
  refine by_seq (usableAt_f (F := MoreFrame m)) fun _ => ?_
  refine by_seq ?_ fun _ => ?_
  · cases wr
    · apply (tri_act (c := c) (a := q) (how := .read) (by_ := by_) (F := MoreFrame m) (G := MoreFrame m))
      intro now f h
      simpa [MoreFrame,Cx.actOn] using h
    · exact (tri_write_more_none (P := fun w => MoreFrame m w.f) (c := c) (q := q) (by_ := by_)).post fun _ _ h => .inr h
  · unfold lone
    exact tri_ite (fun _ => tri_err) (fun _ => tri_pure fun _ h => h)

theorem tri_lend_more_named {names still : Bool} {c : Cx} {m : Option Place} {p : Place} {wr : Bool} {as : View} :
    Tri c (fun w => MoreFrame m w.f) (lend p wr names as still) fun _ w => MoreFrame m w.f := by
  unfold lend
  have hf : Tri c (fun w => MoreFrame m w.f) (find p names) fun _ w => MoreFrame m w.f :=
    tri_fix (F := MoreFrame m) (find_f (f := default)) fun f h => find_f.post (fun _ w hh => hh.symm ▸ h)
  refine by_seq hf fun r => by_read ?_
  refine by_seq ((tri_forM (P := fun w => MoreFrame m w.f) (Z := fun _ => True) (l := (viewed c.D as r).at_)
    (fun q _ => (tri_lendAt_more (m := m) (wr := wr && as != .other && !still) (q := q) (by_ := (viewed c.D as r).by_)).post fun _ _ h => ⟨h,trivial⟩)).post fun _ _ h => h.1) fun _ => ?_
  refine by_seq ((tri_forM (P := fun w => MoreFrame m w.f) (Z := fun _ => True) (l := (viewed c.D as r).at_)
    (fun q _ => (tri_insider_more (m := m) (q := q)).post fun _ _ h => ⟨h,trivial⟩)).post fun _ _ h => h.1) fun _ => ?_
  refine by_get fun z => ?_
  unfold ages
  refine by_seq (by_read (by_get fun _ => tri_pure fun _ h => h.2)) fun _ => tri_pure fun _ h => h.2

theorem tri_lend_more {still : Bool} {c : Cx} {m : Option Place} {p : Place} {wr : Bool} {as : View} :
    Tri c (fun w => MoreFrame m w.f) (lend p wr false as still) fun _ w => MoreFrame m w.f :=
  tri_lend_more_named

end Ku.Event.Revised
