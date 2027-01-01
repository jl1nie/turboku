import Ku.GPast
/-! # G 16: who knows of more loans finds no place less -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem uns_mono {a b : List (List Loan)} (h : ∀ x ∈ a, ∀ m ∈ x, ∃ y ∈ b, m ∈ y) : ∀ m ∈ a.foldl un [], m ∈ b.foldl un [] := by
  intro m hm
  rcases mem_uns.mp hm with h1 | ⟨x, hx, h1⟩
  · cases h1
  · obtain ⟨y, hy, h2⟩ := h x hx m h1; exact mem_uns.mpr (.inr ⟨y, hy, h2⟩)
theorem mute_val {m : J PUnit} (h : Mute m) {k : PUnit → J β} {c : Cx} {w : W} {V : γ} (π : β → γ) (hk : ∀ w', w'.f = w.f → π ((k ⟨⟩) c w').1 = V) : π ((m >>= k) c w).1 = V := hk _ (h c w)
/-- What one place leads to. -/
def inVal (c : Cx) (f : Fact) : Loc → List Loan
  | .var x => (f.vs.getD x {}).loans
  | .glob g => (c.t.globs.getD g {}).loans.map ({ · with far := true })
  | .out x d => ((f.outs.filter (·.1 == .out x d)).map (·.2)).foldl (fun l v => un l v.loans) [loan (.out x (min (d + 1) 3)) true]
  | .node => c.t.nodes.loans.map ({ · with far := true })
  | .text => []
  | .raw => [loan (.raw) (true)]
theorem inLoc_val {c : Cx} {w : W} {l : Loc} : ((inLoc l) c w).1.1 = inVal c w.f l := by
  unfold inLoc
  refine mute_val mute_touch Prod.fst fun w1 e1 => mute_val mute_looks Prod.fst fun w2 e2 => ?_
  rw [show w.f = w2.f from (e2.trans e1).symm]
  cases l with
  | var x => exact mute_val mute_usable Prod.fst fun w3 e3 => by rw [← e3]; rfl
  | _ => rfl
theorem inLoc_mono {c : Cx} {w w' : W} (h : Wide w.f w'.f) {l : Loc} : ∀ m ∈ ((inLoc l) c w).1.1, m ∈ ((inLoc l) c w').1.1 := by
  rw [inLoc_val, inLoc_val]; unfold inVal
  cases l with
  | var x => exact (h.vs x).1
  | out x d =>
    intro m hm
    rcases loans_un.mp hm with h1 | ⟨u, h1, h2⟩
    · exact loans_un.mpr (.inl h1)
    · obtain ⟨⟨l, u⟩, h3, rfl⟩ := List.mem_map.mp h1
      obtain ⟨h3, h4⟩ := List.mem_filter.mp h3
      obtain ⟨u', h5, h6⟩ := h.outs _ _ h3
      exact loans_un.mpr (.inr ⟨u', List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨h5, h4⟩, rfl⟩, h6 m h2⟩)
  | _ => exact fun _ h => h
/-- All that lie in one of these lie in one of those, place by place. -/
theorem mapM_mono {k : Loan → J (List Loan)} (only : ∀ a, Only (k a)) (mono : ∀ a (c : Cx) (w w' : W), Wide w.f w'.f → ∀ m ∈ ((k a) c w).1, m ∈ ((k a) c w').1) :
    ∀ {l : List Loan} {c : Cx} {w : W}, (∀ x ∈ ((l.mapM k) c w).1, ∃ a ∈ l, x = ((k a) c { f := w.f }).1) ∧ ∀ a ∈ l, ((k a) c { f := w.f }).1 ∈ ((l.mapM k) c w).1 := by
  intro l c w
  induction l generalizing w with
  | nil => exact ⟨fun x h => by simp [List.mapM_nil] at h; exact absurd h (List.not_mem_nil), by simp⟩
  | cons a l ih =>
    have e : ((List.mapM k (a :: l)) c w).1 = ((k a) c w).1 :: ((l.mapM k) c ((k a) c w).2).1 := by rw [List.mapM_cons]; rfl
    have e1 : ((k a) c w).1 = ((k a) c { f := w.f }).1 := (only a c).1 _ _ Sm.refl
    have e2 : ((k a) c w).2.f = w.f := (only a c).2 w
    have ih := ih (w := ((k a) c w).2)
    rw [e2] at ih
    rw [e, e1]
    exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => ⟨a, by simp, h⟩) fun h => let ⟨b, h1, h2⟩ := ih.1 x h; ⟨b, by simp [h1], h2⟩,
      fun b hb => (List.mem_cons.mp hb).elim (fun h => by rw [h]; simp) fun h => List.mem_cons_of_mem _ (ih.2 b h)⟩
def step_ (a : Loan) : J (List Loan) := do
  if a.loc == .text then return []
  let (m, _) ← inLoc a.loc
  return match a.loc with | .var y => m.map fun l => { l with by_ := un l.by_ (y :: a.by_) } | _ => m
theorem only_step : Only (step_ a) := by
  unfold step_; refine only_ite only_pure (only_bind only_inLoc fun r => ?_)
  split <;> exact only_pure
def stepVal (c : Cx) (f : Fact) (a : Loan) : List Loan := if (a.loc == .text) = true then [] else match a.loc with
  | .var y => (inVal c f a.loc).map fun l => { l with by_ := un l.by_ (y :: a.by_) } | _ => inVal c f a.loc
theorem step_val {a : Loan} {c : Cx} {w : W} : ((step_ a) c w).1 = stepVal c w.f a := by
  unfold step_ stepVal
  split
  · rfl
  · rw [← inLoc_val]
    rfl
theorem step_mono {a : Loan} (c : Cx) (w w' : W) (h : Wide w.f w'.f) : ∀ m ∈ ((step_ a) c w).1, m ∈ ((step_ a) c w').1 := by
  intro m hm
  have k := inLoc_mono (c := c) h (l := a.loc)
  rw [inLoc_val, inLoc_val] at k
  rw [step_val] at hm ⊢
  unfold stepVal at hm ⊢
  split at hm
  · cases hm
  · rename_i ht
    rw [ite_eq_right ht]
    split at hm <;> rename_i e
    · obtain ⟨n, h1, h2⟩ := List.mem_map.mp hm; rw [e] at h1 k ⊢; exact List.mem_map.mpr ⟨n, k n h1, h2⟩
    · exact k m hm
theorem ahead_mono {l l' : List Loan} {c : Cx} {w w' : W} (hl : ∀ a ∈ l, a ∈ l') (h : Wide w.f w'.f) : ∀ m ∈ ((ahead l) c w).1, m ∈ ((ahead l') c w').1 := by
  have e : ∀ l : List Loan, ∀ w : W, ((ahead l) c w).1 = (((l.mapM step_) c w).1).foldl un [] := fun _ _ => rfl
  rw [e, e]
  refine uns_mono fun x hx m hm => ?_
  obtain ⟨a, ha, rfl⟩ := (mapM_mono (fun _ => only_step) (fun a c w w' h => step_mono c w w' h)).1 x hx
  exact ⟨_, (mapM_mono (fun _ => only_step) (fun a c w w' h => step_mono c w w' h)).2 a (hl a ha), step_mono c { f := w.f } { f := w'.f } h m hm⟩
theorem aheadBy_mono {c : Cx} : ∀ {n : Nat} {l l' : List Loan} {w w' : W}, (∀ a ∈ l, a ∈ l') → Wide w.f w'.f → ∀ m ∈ ((aheadBy n l) c w).1, m ∈ ((aheadBy n l') c w').1
  | 0, _, _, _, _, hl, _ => hl
  | n + 1, l, l', w, w', hl, h => by
    have e : ∀ l : List Loan, ∀ w : W, ((aheadBy (n + 1) l) c w).1 = ((aheadBy n ((ahead l) c w).1) c ((ahead l) c w).2).1 := fun _ _ => rfl
    rw [e, e]
    exact aheadBy_mono (ahead_mono hl h) (by rw [(only_ahead c).2, (only_ahead c).2]; exact h)
/-- What leads nowhere else holds all that is found from it. -/
theorem aheadAll_in {c : Cx} {R : List Loan} {w' : W} (closed : ∀ m ∈ ((ahead R) c w').1, m ∈ R) : ∀ {n : Nat} {l : List Loan} {w : W}, (∀ a ∈ l, a ∈ R) → Wide w.f w'.f → ∀ m ∈ ((aheadAll n l) c w).1, m ∈ R
  | 0, _, _, _, _ => fun m hm => by cases hm
  | n + 1, l, w, hl, h => by
    have next : ∀ m ∈ un l ((ahead l) c w).1, m ∈ R := fun m hm => (mem_un.mp hm).elim (hl m) fun hm => closed m (ahead_mono hl h m hm)
    have e : ((aheadAll (n + 1) l) c w).1 = ((if (un l ((ahead l) c w).1).all l.contains then (pure l : J (List Loan)) else aheadAll n (un l ((ahead l) c w).1)) c ((ahead l) c w).2).1 := rfl
    rw [e]
    split
    · exact hl
    · exact aheadAll_in closed next (by rw [(only_ahead c).2]; exact h)
theorem tri_aheadAll_closed {c : Cx} : ∀ {n : Nat} {l : List Loan}, Tri c (fun w => w.f = f) (aheadAll n l) fun r w => w.f = f ∧ (∀ w', w'.f = f → ∀ m ∈ ((ahead r) c w').1, m ∈ r) ∧ ∀ a ∈ l, a ∈ r
  | 0, _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun _ h => h.elim
  | n + 1, l => by
    unfold aheadAll
    have one : Tri c (fun w => w.f = f) (ahead l) fun r w => w.f = f ∧ ∀ w', w'.f = f → ((ahead l) c w').1 = r :=
      ⟨(tri_ahead_onto (f := f)).mono, fun w hw _ => ⟨by rw [(only_ahead c).2]; exact hw, fun w' hw' => (only_ahead c).1 _ _ (by rw [hw, hw']; exact Sm.refl)⟩⟩
    refine tri_bind one fun r => tri_ite (fun e => tri_pure fun w hw => ⟨hw.1, fun w' hw' m hm => ?_, fun _ h => h⟩) fun _ =>
      ((tri_aheadAll_closed (n := n) (l := un l r)).pre fun _ h => h.1).post fun _ w h => ⟨h.1, h.2.1, fun a ha => h.2.2 a (mem_un.mpr (.inl ha))⟩
    rw [hw.2 w' hw'] at hm
    exact sub_mem e m (mem_un.mpr (.inr hm))
theorem tri_aheadBy_any {c : Cx} : ∀ {n : Nat} {l : List Loan}, Tri c (fun w => w.f = f) (aheadBy n l) fun _ w => w.f = f
  | 0, _ => tri_pure fun _ h => h
  | _ + 1, _ => tri_bind (tri_ahead_onto.post fun _ _ h => h.1) fun _ => tri_aheadBy_any
theorem tri_aheadFrom_mono {c : Cx} {f f' : Fact} (hf : Wide f f') {n d : Nat} {l : List Loan} :
    Tri c (fun w => w.f = f') (aheadFrom n d l) fun r _ => ∀ m ∈ ((aheadFrom n d l) c { f := f }).1, m ∈ r := by
  unfold aheadFrom
  have pl : ∀ {P : W → Prop}, Tri c P places fun _ w => P w := ⟨fun _ h => h, fun _ h _ => h⟩
  let R0 := ((aheadBy n l) c { f := f }).1
  have by_ : Tri c (fun w => w.f = f') (aheadBy n l) fun r w => w.f = f' ∧ ∀ m ∈ R0, m ∈ r :=
    ⟨(tri_aheadBy_any (f := f')).mono, fun w hw ok => ⟨tri_aheadBy_any.spec w hw ok, aheadBy_mono (fun _ h => h) (by rw [hw]; exact hf)⟩⟩
  refine tri_bind by_ fun r => ?_
  by_cases hd : d ≥ 3
  · rw [ite_eq_left hd]
    refine by_seq pl fun m => ?_
    refine (Tri.frame (H := ∀ m ∈ R0, m ∈ r) (tri_aheadAll_closed (f := f') (n := m) (l := r))).post fun r' w h x hx => ?_
    have e : ((do let r ← aheadBy n l; if d ≥ 3 then aheadAll (← places) r else return r : J (List Loan)) c { f := f }).1 = ((aheadAll ((places c ((aheadBy n l) c { f := f }).2).1) R0) c (places c ((aheadBy n l) c { f := f }).2).2).1 := by
      show ((if d ≥ 3 then (do aheadAll (← places) R0) else return R0 : J (List Loan)) c ((aheadBy n l) c { f := f }).2).1 = _
      rw [ite_eq_left hd]; rfl
    rw [e] at hx
    refine aheadAll_in (w' := { f := f' }) (h.1.2.1 _ rfl) (fun a ha => h.1.2.2 a (h.2 a ha)) ?_ x hx
    have : (places c ((aheadBy n l) c { f := f }).2).2.f = f := by rw [(only_places c).2, (only_aheadBy c).2]
    rw [this]; exact hf
  · rw [ite_eq_right hd]
    refine tri_pure fun w h x hx => h.2 x ?_
    have e : ((do let r ← aheadBy n l; if d ≥ 3 then aheadAll (← places) r else return r : J (List Loan)) c { f := f }).1 = R0 := by
      show ((if d ≥ 3 then (do aheadAll (← places) R0) else return R0 : J (List Loan)) c ((aheadBy n l) c { f := f }).2).1 = _
      rw [ite_eq_right hd]; rfl
    rw [e] at hx; exact hx
/-- **Each place that was found when the call began is found when more is known.** -/
theorem tri_callAs_mono {c : Cx} {f : Fact} {as_ : List (Nat × Judge.Got)} {via : List Loan} {fn : FunI} {a : Loan} :
    Tri c (fun w => Wide f w.f) (callAs as_ via true fn a) fun r w => ∀ m ∈ places_ c f as_ via fn a, m ∈ r := by
  have no : ∀ l : Loan, callAs as_ via true fn l = seenAs as_ via l := fun _ => rfl
  unfold places_ seenOf
  rw [no]
  obtain ⟨loc, way, w0, far, by_⟩ := a
  unfold seenAs
  cases loc with
  | out x d =>
    refine tri_fix (F := fun f' => Wide f f') (P0 := fun _ => False) (Q0 := fun _ _ => True) ?_ fun f' hf => ?_
    · exact tri_bind (Q := fun _ _ => False) (tri_aheadFrom_mono (Wide.refl (f := { vs := #[] }))).no fun _ => tri_pure fun _ h => h.elim
    · refine tri_bind (tri_aheadFrom_mono hf) fun r => tri_pure fun w h m hm => ?_
      obtain ⟨a, h1, h2⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨a, h a h1, h2⟩
  | _ => exact tri_pure fun _ _ m hm => hm
#print axioms tri_callAs_mono
end Ku.G
