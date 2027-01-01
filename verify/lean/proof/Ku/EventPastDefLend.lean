import Ku.EventLendCore
import Ku.EventPastDef
import Ku.EventDefLendFull
import Ku.EventPastLook
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

def MoreFrame (m : Option Place) (f : Fact) : Prop := f.more = m ∨ f.more = none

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

theorem tri_insider_more {c : Cx} {m : Option Place} {q : Loan} :
    Tri c (fun w => MoreFrame m w.f) (insider q) fun _ w => MoreFrame m w.f := by
  unfold insider
  refine by_mineB (tri_ite (fun _ => ?_) (fun _ => tri_pure fun _ h => h))
  exact tri_tell (fun s => ⟨fun _ h => h,fun _ h => mem_un.mpr (.inl h),fun _ h => h,fun _ h => h,fun _ h => h⟩) fun _ h _ => h

theorem tri_lend_more {c : Cx} {m : Option Place} {p : Place} {wr : Bool} {as : View} :
    Tri c (fun w => MoreFrame m w.f) (lend p wr false as) fun _ w => MoreFrame m w.f := by
  unfold lend
  have hf : Tri c (fun w => MoreFrame m w.f) (find p false) fun _ w => MoreFrame m w.f :=
    tri_fix (F := MoreFrame m) (find_f (f := default)) fun f h => find_f.post (fun _ w hh => hh.symm ▸ h)
  refine by_seq hf fun r => by_read ?_
  refine by_seq ((tri_forM (P := fun w => MoreFrame m w.f) (Z := fun _ => True) (l := (viewed c.D as r).at_)
    (fun q _ => (tri_lendAt_more (m := m) (wr := wr && as != .other && !false) (q := q) (by_ := (viewed c.D as r).by_)).post fun _ _ h => ⟨h,trivial⟩)).post fun _ _ h => h.1) fun _ => ?_
  refine by_seq ((tri_forM (P := fun w => MoreFrame m w.f) (Z := fun _ => True) (l := (viewed c.D as r).at_)
    (fun q _ => (tri_insider_more (m := m) (q := q)).post fun _ _ h => ⟨h,trivial⟩)).post fun _ _ h => h.1) fun _ => ?_
  refine by_get fun z => ?_
  unfold ages
  refine by_seq (by_read (by_get fun _ => tri_pure fun _ h => h.2)) fun _ => tri_pure fun _ h => h.2

theorem part_lend_one_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {d : List Nat} {p : Place} {wr b : Bool} {u t : Ty} {l : List (Val × Ty × VF)}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (ty : ReadType c g ρ p u b) (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (path : .to ∉ p.way ∨ w.f.old = false)
    (shape : Shape.part g.S k t (.lend p wr .one) = true)
    (view : views g.S.D t = true)
    (ok : Ok c (defPartJ false false (.lend p wr .one) c w).2)
    (numbers : ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .one) c w).2.f.nums ν) :
    Safe (Part.make st ρ none (.lend p wr .one)) fun (v,s) =>
      AtCore c g ρ s (defPartJ false false (.lend p wr .one) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,t,(defPartJ false false (.lend p wr .one) c w).1.v)]) := by
  have jEq : defPartJ false false (.lend p wr .one) = lend p wr false .one := rfl
  rw [jEq] at ok numbers ⊢
  obtain ⟨hr,ht,hi⟩ := ty
  obtain ⟨lent,r,find,firm,hfull,_,loans⟩ := (tri_lend_core h.tab h.typ h.cov hr ht path hi full (w := wr) (as := .one)).spec w rfl ok
  have cov := lent.cov h.cov numbers
  rw [lend_one_machine]
  refine Safe.bind (readP_safe_core h.typ find) fun (a,s,v) he hs => ?_
  have made : Part.make st ρ none (.lend p wr .one) = .ok (lentVal a s wr,s) := by
    rw [lend_one_machine,he]; rfl
  obtain ⟨_,_,val⟩ := lend_val_core h.typ find (.inl rfl) firm hfull loans made
  obtain ⟨U,le,mem,_,fit⟩ := part_keeps live.fine.mem live.fine.env live.fine.glob (by simp [AskT]) shape made
  have size : U.n = g.T.n := by rw [← mem.size,hs.objs,live.fine.mem.size]
  have ul : Objs.le U g.T := ⟨by omega,fun n hn => (le.2 n (by rwa [← size])).symm⟩
  have fit' : Fits g.S false g.T (lentVal a s wr) t := ref_fit_strict (fits_le ul fit)
  have got : Said g ρ st (lentVal a s wr) t (lend p wr false .one false c w).1.v :=
    ⟨val,by intro _ hv; rw [view] at hv; cases hv⟩
  have hm := (tri_lend_more (c := c) (m := w.f.more) (p := p) (wr := wr) (as := .one)).spec w (.inl rfl) ok
  have more : More g ρ st (lend p wr false .one false c w).2.f := by
    intro q hq
    rcases hm with e | e
    · exact h.more q (e.symm.trans hq)
    · rw [e] at hq; cases hq
  exact ⟨⟨hs.cov cov,h.typ.same hs,hs.tab h.tab,more.same hs⟩,live.same hs,
    carried_append (carry.same hs) fit' (same_said hs got) hfull⟩


theorem dead_core_part_lend_one_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat} {p : Place} {wr b : Bool} {u t : Ty} {w : W} {prior : List Judge.Got}
    (path : .to ∉ p.way ∨ w.f.old = false)
    (shape : Shape.part S k t (.lend p wr .one) = true) (view : views S.D t = true)
    (rules : ∀ (g : Call) (st : St), AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p u b ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .one) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr .one) t d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ty,num⟩ := rules g st h live
  have shape' : Shape.part g.S k t (.lend p wr .one) = true := by rw [live.world]; exact shape
  have view' : views g.S.D t = true := by rw [live.world]; exact view
  have full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full :=
    fun _ root => lend_one_root_full root ok
  exact (part_lend_one_core h live carry ty full path shape' view' ok num).map fun (v,s) ⟨ha,hl,hc⟩ =>
    ⟨g,Grown.refl _,ha,hl,hc⟩


#print axioms tri_lendAt_more
#print axioms tri_insider_more
#print axioms tri_lend_more
#print axioms part_lend_one_core
#print axioms dead_core_part_lend_one_rule
end Ku.Event.Revised
