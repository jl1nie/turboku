import Ku.GMono
/-! # G 17: what the callee puts somewhere, the caller puts there (`callStore`) -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit true

/-! ## What was taken out of a global variable or a node (`Loan.far`) leads to one -/
def FarL (l : List Loan) : Prop := ∀ a ∈ l, a.far = true → Still a.loc
/-- To be looked up in the facts that the judge has. It is not so for who follows a pointer of the source. -/
structure FarOk (f : Fact) : Prop where
  vs : ∀ x, FarL (f.vs.getD x {}).loans
  outs : ∀ l u, (l, u) ∈ f.outs → FarL u.loans
section
variable {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact}
theorem far_in (hb : Tab c g ρ st) (hf : FarOk f) (l : Loc) : FarL (inVal c f l) := by
  intro a ha far
  cases l with
  | var x => exact hf.vs x a ha far
  | glob n => obtain ⟨b, h1, rfl⟩ := List.mem_map.mp ha; exact hb.only n b h1
  | node => obtain ⟨b, h1, rfl⟩ := List.mem_map.mp ha; exact hb.onlyN b h1
  | text => cases ha
  | raw => rw [List.mem_singleton.mp ha] at far; cases far
  | out x d =>
    rcases loans_un.mp ha with h1 | ⟨u, h1, h2⟩
    · rw [List.mem_singleton.mp h1] at far; cases far
    · obtain ⟨⟨l, u⟩, h3, rfl⟩ := List.mem_map.mp h1
      exact hf.outs _ _ (List.mem_filter.mp h3).1 a h2 far
theorem far_ahead (hb : Tab c g ρ st) {w : W} (hf : FarOk w.f) {l : List Loan} : FarL ((ahead l) c w).1 := by
  intro m hm far
  have e : ((ahead l) c w).1 = (((l.mapM step_) c w).1).foldl un [] := rfl
  rw [e] at hm
  rcases mem_uns.mp hm with h1 | ⟨x, hx, h1⟩
  · cases h1
  · obtain ⟨a, _, rfl⟩ := (mapM_mono (fun _ => only_step) (fun a c w w' h => step_mono c w w' h)).1 x hx
    rw [step_val] at h1
    unfold stepVal at h1
    split at h1
    · cases h1
    · split at h1
      · obtain ⟨n, h2, rfl⟩ := List.mem_map.mp h1; exact far_in hb hf _ n h2 far
      · exact far_in hb hf _ m h1 far
theorem far_aheadBy (hb : Tab c g ρ st) : ∀ {n : Nat} {l : List Loan} {w : W}, FarOk w.f → FarL l → FarL ((aheadBy n l) c w).1
  | 0, _, _, _, h => h
  | n + 1, l, w, hf, _ => far_aheadBy (n := n) (l := ((ahead l) c w).1) (w := ((ahead l) c w).2) hb (by rw [(only_ahead c).2]; exact hf) (far_ahead hb hf)
theorem far_aheadAll (hb : Tab c g ρ st) : ∀ {n : Nat} {l : List Loan} {w : W}, FarOk w.f → FarL l → FarL ((aheadAll n l) c w).1
  | 0, _, _, _, _ => fun _ h => by cases h
  | n + 1, l, w, hf, h => by
    have next : FarL (un l ((ahead l) c w).1) := fun m hm => (mem_un.mp hm).elim (h m) (far_ahead hb hf m)
    have e : ((aheadAll (n + 1) l) c w).1 = ((if (un l ((ahead l) c w).1).all l.contains then (pure l : J (List Loan)) else aheadAll n (un l ((ahead l) c w).1)) c ((ahead l) c w).2).1 := rfl
    rw [e]
    split
    · exact h
    · exact far_aheadAll hb (by rw [(only_ahead c).2]; exact hf) next
/-- So it is of the places of the callee, behind a parameter. -/
theorem far_places (hb : Tab c g ρ st) (hf : FarOk f) {as_ : List (Nat × Judge.Got)} {via : List Loan} {fn : FunI} {way : List S} {w : Bool} (hw : FarL (whence as_ via x d).1) :
    FarL (places_ c f as_ via fn { loc := .out x d, way, w }) := by
  intro a ha far
  have e : places_ c f as_ via fn { loc := .out x d, way, w } = (((aheadFrom (whence as_ via x d).2 d (whence as_ via x d).1) c { f := f }).1).map fun a => { a.then_ { loc := .out x d, way, w } with w := a.w && w } := rfl
  rw [e] at ha
  obtain ⟨b, h1, rfl⟩ := List.mem_map.mp ha
  show Still b.loc
  refine (?_ : FarL ((aheadFrom (whence as_ via x d).2 d (whence as_ via x d).1) c { f := f }).1) b h1 far
  unfold aheadFrom
  let R0 := ((aheadBy (whence as_ via x d).2 (whence as_ via x d).1) c { f := f })
  have h0 : FarL R0.1 := far_aheadBy hb hf hw
  have h1 : R0.2.f = f := (only_aheadBy c).2 _
  show FarL ((if d ≥ 3 then (do aheadAll (← places) R0.1) else return R0.1 : J (List Loan)) c R0.2).1
  split
  · show FarL ((aheadAll _ R0.1) c _).1
    exact far_aheadAll hb (by show FarOk ((places c R0.2).2).f; rw [(only_places c).2, h1]; exact hf) h0
  · exact h0

/-! ## The stores -/
theorem tri_store_wide {a : Loan} {G : Got} {t : Ty} {b : Base} : Tri c (fun w => Wide f w.f) (store a G t sure false b) fun _ w => Wide f w.f ∧ Kept c a (fitG c.D t G).v :=
  ⟨(tri_store (f := f)).mono, fun w hw ok => ⟨hw.trans (grow_store c w), (tri_store.spec w rfl ok).2⟩⟩
/-- This loan is in what the caller says of itself, or in the tables, as what lies there. Whether it is for writing makes no difference. -/
def KeptW (c : Cx) (a m : Loan) : Prop := match a.loc with
  | .var x => mineB c (.var x) = true ∨ ∃ w, (Loc.var x, { m with w := w }) ∈ c.said.stores
  | .out x d => ∃ w, (Loc.out x d, { m with w := w }) ∈ c.said.stores
  | .glob n => (∃ w, (Loc.glob n, { m with w := w }) ∈ c.said.stores) ∨ ∃ w, { m with w := w } ∈ (c.t.globs.getD n {}).loans
  | .node => (∃ w, (Loc.node, { m with w := w }) ∈ c.said.stores) ∨ ∃ w, { m with w := w } ∈ c.t.nodes.loans
  | .text => False
  | .raw => True
/-- What the judge has looked up of the stores. `B`: what each place stood for when the call began. -/
def StoredTold (c : Cx) (g : Call) (ρ : Env) (st : St) (s : Judge.Sum) (first : Nat → Ref → Prop) (B : Loan → List Loan) : Prop :=
  ∀ p ∈ s.stores, ∃ bl bm, (∀ a ∈ B { loc := p.1 }, a ∈ bl) ∧ (∀ a ∈ B p.2, a ∈ bm) ∧ Covers c g ρ st first { loc := p.1 } bl ∧ Covers c g ρ st first p.2 bm ∧ ∀ a ∈ bl, a.loc ≠ .text ∧ ∀ m ∈ bm, KeptW c a m
theorem kept_fit {D : Defs} {a : Loan} {G : Got} (h : Kept c a (fitG D (.lent .void false) G).v) : a.loc ≠ .text ∧ ∀ m ∈ G.v.loans, KeptW c a m := by
  have v : views D (.lent .void false) = true := by rfl
  have mem : ∀ m ∈ G.v.loans, ∃ w, ({ m with w := w } : Loan) ∈ (fitG D (.lent .void false) G).v.loans := fun m hm => by
    refine ⟨m.w && writes D (.lent .void false), ?_⟩
    unfold fitG
    exact mem_un.mpr (.inr (List.mem_filterMap.mpr ⟨m, hm, by simp [v]⟩))
  unfold Kept at h
  refine ⟨fun e => by rw [e] at h; exact h, fun m hm => ?_⟩
  obtain ⟨w, hw⟩ := mem m hm
  unfold KeptW
  cases e : a.loc <;> rw [e] at h <;> dsimp only at h ⊢
  · exact h.imp id fun h => ⟨w, h _ hw⟩
  · exact (h _ hw).imp (fun h => ⟨w, h⟩) fun h => ⟨w, h⟩
  · exact ⟨w, h _ hw⟩
  · exact (h _ hw).imp (fun h => ⟨w, h⟩) fun h => ⟨w, h⟩
theorem tri_callStore {s : Judge.Sum} {fn : FunI} {args : List (Nat × Got)} {known : Bool} {lost : Loc → Bool} (lose : ∀ l, lost l = false)
    (own : Own c g ρ) (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) {as_ : List (Nat × Judge.Got)} {via : List Loan}
    {ρ' : Env} {first : Nat → Ref → Prop} (hh : Handed g ρ st as_ via ρ' first) :
    Tri c (fun w => Wide f w.f) (callStore c s fn args known lost (callAs as_ via true fn)) fun _ w => Wide f w.f ∧ StoredTold c g ρ st s first (places_ c f as_ via fn) := by
  have at_ : ∀ {a : Loan}, Tri c (fun w => Wide f w.f) (callAs as_ via true fn a) fun _ w => Wide f w.f := (tri_seenAs_wide own ht hb hc hh).post fun _ _ h => h.1
  have ages_ : ∀ {l}, Tri c (fun w => Wide f w.f) (ages l) fun _ w => Wide f w.f := ⟨fun _ h => h, fun _ h _ => h⟩
  have marks_ : Tri c (fun w => Wide f w.f) allMarks fun _ w => Wide f w.f := ⟨fun _ h => h, fun _ h _ => h⟩
  let Z (p : Loc × Loan) : Prop := ∃ bl bm, (∀ a ∈ places_ c f as_ via fn { loc := p.1 }, a ∈ bl) ∧ (∀ a ∈ places_ c f as_ via fn p.2, a ∈ bm) ∧ Covers c g ρ st first { loc := p.1 } bl ∧ Covers c g ρ st first p.2 bm ∧ ∀ a ∈ bl, a.loc ≠ .text ∧ ∀ m ∈ bm, KeptW c a m
  unfold callStore
  dsimp only
  simp only [lose, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
  refine tri_bind (tri_each (I := fun w => Wide f w.f) (Z := Z) fun p _ _ => ?_) fun _ => ?_
  · refine tri_bind (Q := fun bm w => Wide f w.f ∧ (Covers c g ρ st first p.2 bm ∧ ∀ a ∈ places_ c f as_ via fn p.2, a ∈ bm)) ((both (tri_seenAs_wide own ht hb hc hh) tri_callAs_mono).post fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩) fun bm => ?_
    refine tri_bind (Q := fun _ w => Wide f w.f ∧ (Covers c g ρ st first p.2 bm ∧ ∀ a ∈ places_ c f as_ via fn p.2, a ∈ bm)) (Tri.frame ?_) fun y => ?_
    · refine by_seq ((tri_each (I := fun w => Wide f w.f) (Z := fun _ => True) fun m _ b => ?_).post fun _ _ h => h.1) fun _ => tri_pure fun _ h => h
      repeat' first | (exact at_) | (exact ages_) | (exact tri_pure fun _ h => ⟨h, trivial, _, rfl⟩) | (exact tri_pure fun _ h => h) | (refine by_seq ?_ fun _ => ?_) | (refine tri_ite (fun _ => ?_) fun _ => ?_) | split
    refine tri_bind (Q := fun bl w => (Wide f w.f ∧ (∀ a ∈ places_ c f as_ via fn { loc := p.1 }, a ∈ bl) ∧ Covers c g ρ st first { loc := p.1 } bl) ∧ (Covers c g ρ st first p.2 bm ∧ ∀ a ∈ places_ c f as_ via fn p.2, a ∈ bm))
      (Tri.frame ((both (tri_seenAs_wide own ht hb hc hh) tri_callAs_mono).post fun _ _ h => ⟨h.1.1, h.2, h.1.2⟩)) fun bl => ?_
    refine tri_bind (tri_each (I := fun w => (Wide f w.f ∧ (∀ a ∈ places_ c f as_ via fn { loc := p.1 }, a ∈ bl) ∧ Covers c g ρ st first { loc := p.1 } bl) ∧ (Covers c g ρ st first p.2 bm ∧ ∀ a ∈ places_ c f as_ via fn p.2, a ∈ bm))
      (Z := fun a => a.loc ≠ .text ∧ ∀ m ∈ bm, KeptW c a m) fun a _ _ => ?_) fun _ => tri_pure fun w h => ⟨h.1.1.1, ⟨bl, bm, h.1.1.2.1, h.1.2.2, h.1.1.2.2, h.1.2.1, h.2⟩, _, rfl⟩
    exact tri_bind (Tri.frame (Tri.frame tri_store_wide)) fun _ => tri_pure fun w h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, kept_fit h.1.1.2, _, rfl⟩
  · refine by_seq (?_ : Tri c (fun w => Wide f w.f ∧ ∀ p ∈ s.stores, Z p) _ fun _ w => Wide f w.f ∧ ∀ p ∈ s.stores, Z p) fun _ => tri_pure fun _ h => h
    refine (tri_each (Z := fun _ => True) fun p _ _ => ?_).post fun _ _ h => h.1
    refine by_seq (Tri.frame at_) fun L => ?_
    refine by_seq ((tri_each (Z := fun _ => True) fun a _ _ => ?_).post fun _ _ h => h.1) fun _ => tri_pure fun _ h => ⟨h, trivial, _, rfl⟩
    exact by_seq (Tri.frame marks_) fun _ => by_seq (Tri.frame (tri_store_wide.post fun _ _ h => h.1)) fun _ => tri_pure fun _ h => ⟨h, trivial, _, rfl⟩
#print axioms far_places
#print axioms tri_callStore
end
end Ku.G
