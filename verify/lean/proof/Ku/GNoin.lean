import Ku.GCallUse
/-! # G 6: where somebody else may have led, nobody has a reference into an enum or a list

This is `ApartEntry.noin` of one who is called, from the same of the one who calls: the judge asks (R4) for each place where the callee has such a
reference (`Sum.inner`) whether it is a global variable, a node or a text here, and if it is behind a parameter of the caller, then it is in the
caller's own `Sum.inner`. -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
variable {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact}

/-- The first thing that `callWrite` does: what the callee has such references to, this one has too. -/
def callInner (s : Judge.Sum) (as_ : Loan → J (List Loan)) : J Unit := do
  for (l, e) in s.inner do for a in ← as_ { loc := l } do if !(← mine a.loc) then tell fun s => { s with inner := un s.inner [(a.loc, e)] }
/-- What it says then. -/
def Passed (c : Cx) (g : Call) (ρ : Env) (st : St) (s : Judge.Sum) (first : Nat → Ref → Prop) : Prop :=
  ∀ p ∈ s.inner, ∃ b, Stands c g ρ st first { loc := p.1 } b ∧ ∀ a ∈ b, mineB c a.loc = true ∨ (a.loc, p.2) ∈ c.said.inner
theorem tri_callInner {s : Judge.Sum} {fn : FunI} (own : Own c g ρ) (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (late : Renewed c g ρ st f) {as_ : List (Nat × Judge.Got)} {via : List Loan}
    {ρ' : Env} {first : Nat → Ref → Prop} (hh : Handed g ρ st as_ via ρ' first) :
    Tri c (fun w => w.f = f) (callInner s (callAs as_ via true fn)) fun _ w => w.f = f ∧ Passed c g ρ st s first := by
  unfold callInner
  refine (tri_each (I := fun w => w.f = f) (Z := fun p : Loc × Nat => ∃ b, Stands c g ρ st first { loc := p.1 } b ∧ ∀ a ∈ b, mineB c a.loc = true ∨ (a.loc, p.2) ∈ c.said.inner) fun p _ _ => ?_)
  refine tri_bind (tri_stands own ht hb hc late hh) fun b => ?_
  refine tri_bind (tri_each (I := fun w => w.f = f ∧ Stands c g ρ st first { loc := p.1 } b) (Z := fun a => mineB c a.loc = true ∨ (a.loc, p.2) ∈ c.said.inner) fun a _ _ => ?_) fun _ =>
    tri_pure fun w h => ⟨h.1.1, ⟨b, h.1.2, h.2⟩, _, rfl⟩
  refine by_mineB (tri_ite (fun _ => ?_) fun h => tri_pure fun w hw => ⟨hw, .inl (by simpa using h), _, rfl⟩)
  refine tri_bind (Q := fun _ w => (w.f = f ∧ Stands c g ρ st first { loc := p.1 } b) ∧ (a.loc, p.2) ∈ c.said.inner) ?_ fun _ => tri_pure fun w h => ⟨h.1, .inr h.2, _, rfl⟩
  exact tri_tell (fun s => ⟨fun _ h => h, fun _ h => mem_un.mpr (.inl h), fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩) fun w h hu => ⟨h, hu.inner _ (mem_un.mpr (.inr (List.mem_singleton.mpr rfl)))⟩

theorem on_still (hb : Tab c g ρ st) (h : On c k l) : Still l := by
  cases k <;> first | exact h.elim | skip
  · obtain ⟨a, ha, rfl⟩ := h; exact hb.only _ a ha
  · obtain ⟨a, ha, rfl⟩ := h; exact hb.onlyN a ha
theorem tbl_still (hb : Tab c g ρ st) (h : Tbl c g o l) : Still l := h.elim (fun h => on_still hb h.2) fun h => on_still hb h.2
theorem led_still (hb : Tab c g ρ st) : ∀ {n l}, Led c g st P None' n l → Still l
  | 0, _, h => h.elim
  | _ + 1, _, h => h.elim (fun ⟨_, _, h⟩ => tbl_still hb h) fun ⟨_, _, h⟩ => on_still hb h
theorem firmAt_still (hb : Tab c g ρ st) {first : Nat → Ref → Prop} (h : firmAt c g st first x d l) : Still l := by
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
theorem firm_noin {s : Judge.Sum} {first : Nat → Ref → Prop} (hb : Tab c g ρ st) (passed : Passed c g ρ st s first)
    (plain : ∀ l m, (l, m) ∈ c.said.inner → ¬ Still l) (inner : g.inner = c.said.inner) (noin : ∀ x d l m, g.firm x d l → (.out x d, m) ∉ g.inner) :
    ∀ x d l m, firmAt c g st first x d l → (.out x d, m) ∉ s.inner := by
  intro x d l m h hm
  obtain ⟨b, ⟨b', rfl, _, h1⟩, h2⟩ := passed _ hm
  obtain ⟨a, ha, h3⟩ := h1 l h
  have key := h2 _ (List.mem_map_of_mem ha)
  rcases h3 with h3 | ⟨y, e, h3, h4⟩
  · have hs := firmAt_still hb h
    rw [show ∀ (p : Loan) w, ({ p with w := w } : Loan).loc = p.loc from fun _ _ => rfl, show (a.then_ { loc := .out x d }).loc = a.loc from rfl, h3] at key
    rcases key with key | key
    · cases l <;> first | exact hs.elim | cases key
    · exact plain _ _ key hs
  · rw [show ∀ (p : Loan) w, ({ p with w := w } : Loan).loc = p.loc from fun _ _ => rfl, show (a.then_ { loc := .out x d }).loc = a.loc from rfl, h3] at key
    rcases key with key | key
    · cases key
    · exact noin y e l m h4 (inner ▸ key)
#print axioms firm_noin
end Ku.G
