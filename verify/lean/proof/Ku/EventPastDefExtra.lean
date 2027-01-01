import Ku.FAllMore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- Mean.hold creates an actual .one or .all reference but Judge uses
.other for the extra event. For .all the found source must be bare;
then the two views have exactly the same loan paths. -/
def ExtraViewReady (c : Cx) (w : W) (p : Place) (as : View) : Prop :=
  as = .one ∨ as = .all ∧ (find p false c w).1.bare = true

theorem extra_view_paths {c : Cx} {w : W} {p : Place} {as : View}
    (h : ExtraViewReady c w p as) :
    (viewed c.D as (find p false c w).1).at_ = (viewed c.D .other (find p false c w).1).at_ := by
  rcases h with rfl | ⟨rfl,h⟩
  · rfl
  · unfold viewed
    cases e : (find p false c w).1.ty <;> simp [h]

/-- Actual extra def part: the read-only Judge check uses the same
loan paths as the reference that Base constructs. No write is presumed
to happen at address-taking time. -/
theorem part_lend_extra_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {d : List Nat} {p : Place} {wr b ptr : Bool} {u t : Ty} {l : List (Val × Ty × VF)} {as : View}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (ty : ReadType c g ρ p u b) (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (path : FindReady c g ρ st w.f p)
    (ready : ExtraViewReady c w p as)
    (see : as = .all → ∃ n t, u = .arr n t ∨ u = .list n t ∨ b = true)
    (shape : Shape.part g.S k t (.lend p wr as) = true) (view : views g.S.D t = true)
    (ok : Ok c (defPartJ true ptr (.lend p wr as) c w).2)
    (numbers : ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ true ptr (.lend p wr as) c w).2.f.nums ν) :
    Safe (Part.make st ρ none (.lend p wr as)) fun (v,s) =>
      AtCore c g ρ s (defPartJ true ptr (.lend p wr as) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,t,(defPartJ true ptr (.lend p wr as) c w).1.v)]) := by
  have jEq : defPartJ true ptr (.lend p wr as) = lend p wr false .other := rfl
  rw [jEq] at ok numbers ⊢
  obtain ⟨hr,ht,hi⟩ := ty
  let r := (find p false c w).1
  obtain ⟨lent,find,firm,hfull,_,loans⟩ := lend_core_exact h.tab h.typ h.cov hr ht path hi full (w := wr) (as := .other) ok
  have cov := lent.cov h.cov numbers
  have paths := extra_view_paths ready
  change (viewed c.D as r).at_ = (viewed c.D .other r).at_ at paths
  have firm' : ∀ l ∈ (viewed c.D as r).at_, Firmly c l := by rw [paths]; exact firm
  have loans' : ∀ l ∈ (viewed c.D as r).at_, ∃ l' ∈ (lend p wr false .other false c w).1.v.loans, l'.loc = l.loc ∧ l'.way = l.way := by rw [paths]; exact loans
  have kind : as = .one ∨ (as = .all ∨ as = .cut) ∧ ∃ n t, u = .arr n t ∨ u = .list n t ∨ b = true := by
    rcases ready with e | ⟨e,_⟩
    · exact .inl e
    · exact .inr ⟨.inl e,see e⟩
  have safe : Safe (Part.make st ρ none (.lend p wr as)) fun _ => True := by
    rcases kind with rfl | ⟨kind,see⟩
    · rw [lend_one_machine]
      exact Safe.bind (readP_safe_core h.typ find) fun (a,s,v) _ _ => by trivial
    · exact lend_slice_machine_safe_core (wr := wr) h.typ find kind see
  cases made : Part.make st ρ none (.lend p wr as) with
  | stop => trivial
  | bad why => rw [made] at safe; exact safe.elim
  | ok vs =>
    obtain ⟨v,s⟩ := vs
    obtain ⟨same,hn,val⟩ := lend_val_core h.typ find kind firm' hfull loans' made
    obtain ⟨U,le,mem,_,fit⟩ := part_keeps live.fine.mem live.fine.env live.fine.glob (by simp [AskT]) shape made
    have size : U.n = g.T.n := by rw [← mem.size,same.objs,live.fine.mem.size]
    have ul : Objs.le U g.T := ⟨by omega,fun n hn => (le.2 n (by rwa [← size])).symm⟩
    have ref : ∃ o way wr sl born node, v = .ref o way wr sl born node := by
      unfold Part.make at made
      obtain ⟨⟨a,s'⟩,ha,made⟩ := Got.bind_ok made
      obtain ⟨u,hu,made⟩ := Got.bind_ok made
      rcases kind with rfl | ⟨(rfl | rfl),_⟩
      · cases made; exact ⟨_,_,_,_,_,_,rfl⟩
      · obtain ⟨sl,hs,made⟩ := Got.bind_ok made; cases made; exact ⟨_,_,_,_,_,_,rfl⟩
      · obtain ⟨sl,hs,made⟩ := Got.bind_ok made; cases made; exact ⟨_,_,_,_,_,_,rfl⟩
    obtain ⟨o,way,wr',sl,born,node,rfl⟩ := ref
    have fit' := ref_fit_strict (fits_le ul fit)
    have got : Said g ρ st (.ref o way wr' sl born node) t (lend p wr false .other false c w).1.v :=
      ⟨val,by intro _ hv; rw [view] at hv; cases hv⟩
    have hm := (tri_lend_more (c := c) (m := w.f.more) (p := p) (wr := wr) (as := .other)).spec w (.inl rfl) ok
    have more : More g ρ st (lend p wr false .other false c w).2.f := by
      intro q hq
      rcases hm with e | e
      · exact h.more q (e.symm.trans hq)
      · rw [e] at hq; cases hq
    exact ⟨⟨same.cov cov,h.typ.same same,same.tab h.tab,more.same same⟩,live.same same,
      carried_append (carry.same same) fit' (Ku.Event.same_said same got) hfull⟩

theorem dead_core_part_lend_extra_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr b ptr : Bool} {u t : Ty} {w : W} {prior : List Judge.Got} {as : View}
    (path : ∀ (g : Call) (st : St), AtCore c g ρ st w.f → Live S g k ρ st d → FindReady c g ρ st w.f p) (ready : ExtraViewReady c w p as)
    (see : as = .all → ∃ n t, u = .arr n t ∨ u = .list n t ∨ b = true)
    (shape : Shape.part S k t (.lend p wr as) = true) (view : views S.D t = true)
    (rules : ∀ g st, AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p u b ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ true ptr (.lend p wr as) c w).2.f.nums ν) :
    DeadCorePartRule S c k true ptr ρ (.lend p wr as) t d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ty,num⟩ := rules g st h live
  have shape' : Shape.part g.S k t (.lend p wr as) = true := by rw [live.world]; exact shape
  have view' : views g.S.D t = true := by rw [live.world]; exact view
  have full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full := fun _ root => lend_other_root_full root rfl ok
  exact (part_lend_extra_core h live carry ty full (path g st h live) ready see shape' view' ok num).map fun (v,s) ⟨ha,hl,hc⟩ => ⟨g,Grown.refl _,ha,hl,hc⟩

#print axioms extra_view_paths
#print axioms part_lend_extra_core
#print axioms dead_core_part_lend_extra_rule
end Ku.Event.Revised
