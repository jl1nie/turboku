import Ku.GCallUse
/-! # G 6: where somebody else may have led, nobody has a reference into an enum or a list

This is `ApartEntry.noin` of one who is called, from the same of the one who calls: the judge asks (R4) for each place where the callee has such a
reference (`Sum.inner`) whether it is a global variable, a node or a text here, and if it is behind a parameter of the caller, then it is in the
caller's own `Sum.inner`. -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
variable {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact}

/-- What the callee has such references to, this one has too. `B`: what each place of the callee stands for. -/
def Passed (c : Cx) (s : Judge.Sum) (B : Loan → List Loan) : Prop := ∀ p ∈ s.inner, ∀ a ∈ B { loc := p.1 }, mineB c a.loc = true ∨ (a.loc, p.2) ∈ c.said.inner
/-- And what is changed there, this one changes. -/
def Wrote (c : Cx) (s : Judge.Sum) (B : Loan → List Loan) : Prop := ∀ p ∈ s.writes, ∀ a ∈ B { loc := p.1, way := p.2.1, w := true }, Ku.Cover.Told c a (.of p.2.2)
/-- **`callWrite` tells all of it.** -/
theorem tri_callWrite {s : Judge.Sum} {fn : FunI} {args : List (Nat × Got)} {known : Bool} {lost : Loc → Bool} {busy : Option (List Loc)}
    (own : Own c g ρ) (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (late : Renewed c g ρ st f) {as_ : List (Nat × Judge.Got)} {via : List Loan}
    {ρ' : Env} {first : Nat → Ref → Prop} (hh : Handed g ρ st as_ via ρ' first) :
    Tri c (fun w => Sm f w.f) (callWrite c s fn args known lost (callAs as_ via true fn) busy) fun _ w => Sm f w.f ∧ Passed c s (places_ c f as_ via fn) ∧ Wrote c s (places_ c f as_ via fn) := by
  let B := places_ c f as_ via fn
  have at_ : ∀ a : Loan, Tri c (fun w => Sm f w.f) (callAs as_ via true fn a) fun b w => Sm f w.f ∧ b = B a := fun a => tri_places own ht hb hc late hh
  unfold callWrite
  refine tri_bind (tri_each (I := fun w => Sm f w.f) (Z := fun p : Loc × Nat => ∀ a ∈ B { loc := p.1 }, mineB c a.loc = true ∨ (a.loc, p.2) ∈ c.said.inner) fun p _ _ => ?_) fun _ => ?_
  · refine tri_bind (at_ _) fun b => ?_
    refine tri_bind (tri_each (I := fun w => Sm f w.f ∧ b = B { loc := p.1 }) (Z := fun a => mineB c a.loc = true ∨ (a.loc, p.2) ∈ c.said.inner) fun a _ _ => ?_) fun _ =>
      tri_pure fun w h => ⟨h.1.1, h.1.2 ▸ h.2, _, rfl⟩
    refine by_mineB (tri_ite (fun _ => ?_) fun h => tri_pure fun w hw => ⟨hw, .inl (by simpa using h), _, rfl⟩)
    refine tri_bind (Q := fun _ w => (Sm f w.f ∧ b = B { loc := p.1 }) ∧ (a.loc, p.2) ∈ c.said.inner) ?_ fun _ => tri_pure fun w h => ⟨h.1, .inr h.2, _, rfl⟩
    exact tri_tell (fun s => ⟨fun _ h => h, fun _ h => mem_un.mpr (.inl h), fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩) fun w h hu => ⟨h, hu.inner _ (mem_un.mpr (.inr (List.mem_singleton.mpr rfl)))⟩
  · refine (tri_each (I := fun w => Sm f w.f ∧ Passed c s B) (Z := fun p : Loc × List S × List Nat => ∀ a ∈ B { loc := p.1, way := p.2.1, w := true }, Ku.Cover.Told c a (.of p.2.2)) fun p _ _ => ?_).post fun _ w h => ⟨h.1.1, h.1.2, fun p hp => h.2 p hp⟩
    dsimp only
    have rest : ∀ by1 : List Nat, Tri c (fun w => Sm f w.f ∧ Passed c s B) (callAs as_ via true fn { loc := p.1, way := p.2.1, w := true } >>= fun l => do
        forIn l PUnit.unit fun a _ => do act a (.of p.2.2) (a.by_ ++ by1) busy; pure (ForInStep.yield PUnit.unit)
        pure (ForInStep.yield PUnit.unit)) fun s_ w => (Sm f w.f ∧ Passed c s B) ∧ (∀ a ∈ B { loc := p.1, way := p.2.1, w := true }, Ku.Cover.Told c a (.of p.2.2)) ∧ ∃ b', s_ = .yield b' := by
      intro by1
      refine tri_bind (Tri.frame (at_ _)) fun b => ?_
      refine tri_bind (tri_each (I := fun w => (Sm f w.f ∧ b = B { loc := p.1, way := p.2.1, w := true }) ∧ Passed c s B) (Z := fun a => Ku.Cover.Told c a (.of p.2.2)) fun a _ _ => ?_) fun _ =>
        tri_pure fun w h => ⟨⟨h.1.1.1, h.1.2⟩, h.1.1.2 ▸ h.2, _, rfl⟩
      exact tri_bind (Tri.frame (Tri.frame (tri_act_told (F := fun f' => Sm f f') fun _ _ h => h.trans sm_actOn))) fun _ => tri_pure fun w h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, h.1.1.2, _, rfl⟩
    split <;> first | exact rest _ | (split <;> exact rest _)

theorem on_still (hb : Tab c g ρ st) (h : InT c k l) : Still l.loc := by
  cases k <;> first | exact h.elim | skip
  · exact hb.only _ l h
  · exact hb.onlyN l h
theorem tbl_still (hb : Tab c g ρ st) (h : Tbl c g o l) : Still l.loc := h.elim (fun h => on_still hb h.2) fun h => on_still hb h.2
theorem led_still (hb : Tab c g ρ st) : ∀ {n l}, Led c g st P None' n l → Still l.loc
  | 0, _, h => h.elim
  | _ + 1, _, h => h.elim (fun ⟨_, _, h⟩ => tbl_still hb h) fun ⟨_, _, h⟩ => on_still hb h
theorem nearAt_still (hb : Tab c g ρ st) {first : Nat → Ref → Prop} (h : nearAt c g st first x d l) : Still l.loc := by
  match d with
  | 0 => exact h.elim
  | 1 => exact h.elim
  | 2 => exact led_still hb h
  | 3 =>
    induction h with
    | here h => exact led_still hb h
    | tab _ h => exact tbl_still hb h
    | on _ h _ => exact on_still hb h
  | _ + 4 => exact h.elim

/-- **What the judge asks for is what the callee needs** (`ApartEntry.noin`). `plain`: none of these places is in `Sum.inner` of the caller itself:
to be looked up in what the judge says of a program. -/
theorem firm_noin {s : Judge.Sum} {first : Nat → Ref → Prop} {B : Loan → List Loan} (hb : Tab c g ρ st) (stands : ∀ p ∈ s.inner, Stands c g ρ st first { loc := p.1 } (B { loc := p.1 })) (passed : Passed c s B)
    (plain : ∀ l m, (l, m) ∈ c.said.inner → ¬ Still l) (inner : g.inner = c.said.inner) (noin : ∀ x d l m, g.firm x d l → (.out x d, m) ∉ g.inner) :
    ∀ x d l m, firmAt c g st first x d l → (.out x d, m) ∉ s.inner := by
  rintro x d _ m ⟨l, h, rfl⟩ hm
  obtain ⟨b', e0, _, h1⟩ := stands _ hm
  have h2 := passed _ hm
  rw [e0] at h2
  obtain ⟨a, ha, h3⟩ := h1 l h
  have key := h2 _ (List.mem_map_of_mem ha)
  rcases h3 with ⟨h3, _⟩ | ⟨y, e, h3, _, h4⟩
  · have hs := nearAt_still hb h
    rw [show ∀ (p : Loan) w, ({ p with w := w } : Loan).loc = p.loc from fun _ _ => rfl, show (a.then_ { loc := .out x d }).loc = a.loc from rfl, h3] at key
    rcases key with key | key
    · cases e : l.loc <;> rw [e] at hs key <;> first | exact hs.elim | cases key
    · exact plain _ _ key hs
  · rw [show ∀ (p : Loan) w, ({ p with w := w } : Loan).loc = p.loc from fun _ _ => rfl, show (a.then_ { loc := .out x d }).loc = a.loc from rfl, h3] at key
    rcases key with key | key
    · cases key
    · exact noin y e l.loc m ⟨_, h4, rfl⟩ (inner ▸ key)
#print axioms firm_noin
end Ku.G
