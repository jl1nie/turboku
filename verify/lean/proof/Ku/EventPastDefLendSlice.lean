import Ku.EventPastDefLend
import Ku.EventDefLendSlice
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

theorem lend_slice_machine_safe_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {p : Place} {r : Found} {t : Ty} {b wr : Bool} {as : View}
    (ht : TypCore c g ρ st) (find : Finds g ρ st p r t b)
    (kind : as = .all ∨ as = .cut)
    (view : ∃ n u, t = .arr n u ∨ t = .list n u ∨ b = true) :
    Safe (Part.make st ρ none (.lend p wr as)) fun _ => True := by
  unfold Part.make
  simp only [St.find]
  rcases find with stop | ⟨a,s,hs,hp,fnd⟩
  · simp [stop,bind,Got.bind,Safe]
  · obtain ⟨v,hv⟩ := found_read_core (ht.same hs) fnd
    have cnt : ∃ i n, (match a.s with | some q => .ok q | none => do .ok (0, ← count v) : Base.Got (Nat × Nat)) = .ok (i,n) := by
      cases he : a.s with
      | some q => exact ⟨q.1,q.2,by cases q; rfl⟩
      | none =>
        rcases fnd with found | ⟨_,zero⟩
        · obtain ⟨u,hu,hn,hfit⟩ := found.here
          rw [hv] at hu; cases hu
          cases b with
          | true => simp [he] at hfit
          | false =>
            simp only [he] at hfit
            obtain ⟨n,u,h⟩ := view
            have ht : ∃ n u, t = .arr n u ∨ t = .list n u := ⟨n,u,h.elim Or.inl (fun e => Or.inr (e.resolve_right (by simp)))⟩
            obtain ⟨n,hn⟩ := fits_count hfit.2 ht
            exact ⟨0,n,by simp [bind,Got.bind,hn]⟩
        · unfold Ku.Cover.Zero at zero; rw [he] at zero; simp at zero
    obtain ⟨i,n,hn⟩ := cnt
    simp only [bind,Got.bind] at hn
    rcases kind with rfl | rfl
    · cases he : a.s <;> cases hc : count v <;> simp_all [bind,Got.bind,Safe]
    · cases he : a.s <;> cases hc : count v <;> simp_all [bind,Got.bind,Safe]

theorem part_lend_slice_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {d : List Nat} {p : Place} {wr b : Bool} {u t : Ty} {l : List (Val × Ty × VF)} {as : View}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (ty : ReadType c g ρ p u b) (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (path : .to ∉ p.way ∨ w.f.old = false)
    (kind : as = .all ∨ as = .cut)
    (see : ∃ n t, u = .arr n t ∨ u = .list n t ∨ b = true)
    (shape : Shape.part g.S k t (.lend p wr as) = true)
    (view : views g.S.D t = true)
    (ok : Ok c (defPartJ false false (.lend p wr as) c w).2)
    (numbers : ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr as) c w).2.f.nums ν) :
    Safe (Part.make st ρ none (.lend p wr as)) fun (v,s) =>
      AtCore c g ρ s (defPartJ false false (.lend p wr as) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,t,(defPartJ false false (.lend p wr as) c w).1.v)]) := by
  have jEq : defPartJ false false (.lend p wr as) = lend p wr false as := rfl
  rw [jEq] at ok numbers ⊢
  obtain ⟨hr,ht,hi⟩ := ty
  obtain ⟨lent,r,find,firm,hfull,_,loans⟩ := (tri_lend_core h.tab h.typ h.cov hr ht path hi full (w := wr) (as := as)).spec w rfl ok
  have cov := lent.cov h.cov numbers
  have safe := lend_slice_machine_safe_core (wr := wr) h.typ find kind see
  cases made : Part.make st ρ none (.lend p wr as) with
  | stop => trivial
  | bad why => rw [made] at safe; exact safe.elim
  | ok vs =>
    obtain ⟨v,s⟩ := vs
    obtain ⟨same,hn,val⟩ := lend_val_core h.typ find (.inr ⟨kind,see⟩) firm hfull loans made
    obtain ⟨U,le,mem,_,fit⟩ := part_keeps live.fine.mem live.fine.env live.fine.glob (by simp [AskT]) shape made
    have size : U.n = g.T.n := by rw [← mem.size,same.objs,live.fine.mem.size]
    have ul : Objs.le U g.T := ⟨by omega,fun n hn => (le.2 n (by rwa [← size])).symm⟩
    have ref : ∃ o way wr sl born node, v = .ref o way wr sl born node := by
      -- Both views return a reference, never a non-reference value.
      unfold Part.make at made
      obtain ⟨⟨a,s'⟩,ha,made⟩ := Got.bind_ok made
      obtain ⟨u,hu,made⟩ := Got.bind_ok made
      rcases kind with rfl | rfl
      · obtain ⟨sl,hs,made⟩ := Got.bind_ok made
        cases made; exact ⟨_,_,_,_,_,_,rfl⟩
      · obtain ⟨sl,hs,made⟩ := Got.bind_ok made
        cases made; exact ⟨_,_,_,_,_,_,rfl⟩
    obtain ⟨o,way,wr',sl,born,node,rfl⟩ := ref
    have fit' := ref_fit_strict (fits_le ul fit)
    have got : Said g ρ st (.ref o way wr' sl born node) t (lend p wr false as false c w).1.v :=
      ⟨val,by intro _ hv; rw [view] at hv; cases hv⟩
    have hm := (tri_lend_more (c := c) (m := w.f.more) (p := p) (wr := wr) (as := as)).spec w (.inl rfl) ok
    have more : More g ρ st (lend p wr false as false c w).2.f := by
      intro q hq
      rcases hm with e | e
      · exact h.more q (e.symm.trans hq)
      · rw [e] at hq; cases hq
    exact ⟨⟨same.cov cov,h.typ.same same,same.tab h.tab,more.same same⟩,live.same same,
      carried_append (carry.same same) fit' (Ku.Event.same_said same got) hfull⟩


theorem dead_core_part_lend_slice_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr b : Bool} {u t : Ty} {w : W} {prior : List Judge.Got} {as : View}
    (path : .to ∉ p.way ∨ w.f.old = false) (kind : as = .all ∨ as = .cut)
    (see : ∃ n t, u = .arr n t ∨ u = .list n t ∨ b = true)
    (shape : Shape.part S k t (.lend p wr as) = true) (view : views S.D t = true)
    (rules : ∀ (g : Call) (st : St), AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p u b ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr as) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr as) t d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ty,num⟩ := rules g st h live
  have shape' : Shape.part g.S k t (.lend p wr as) = true := by rw [live.world]; exact shape
  have view' : views g.S.D t = true := by rw [live.world]; exact view
  have full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full :=
    fun _ root => lend_slice_root_full root kind ok
  exact (part_lend_slice_core h live carry ty full path kind see shape' view' ok num).map fun (v,s) ⟨ha,hl,hc⟩ =>
    ⟨g,Grown.refl _,ha,hl,hc⟩


#print axioms lend_slice_machine_safe_core
#print axioms part_lend_slice_core
#print axioms dead_core_part_lend_slice_rule
end Ku.Event.Revised
