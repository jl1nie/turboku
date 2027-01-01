import Ku.GGrow
import Ku.GClear
/-! # G 15: no node of an arena that began again (`EntryPast`)

Whoever lets an arena begin again, and then uses what it got, says so (`Sum.past`). Where it is called, none of these places is a node (R5), and
if one is behind a parameter of the caller, then it is in the caller's own `Sum.past`. So this goes on from the caller to the callee (`Enters.past`). -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit true

/-- `EntryPast`, also for what somebody else may have put there. -/
structure Past (c : Cx) (g : Call) : Prop where
  entry : EntryPast c g
  firm : ∀ x d, .out x d ∈ c.said.past → ¬ g.firm x d .node
section
variable {c c' : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact}
/-- What the judge has looked up of these places. -/
def PastTold (c : Cx) (g : Call) (ρ : Env) (st : St) (s : Judge.Sum) (first : Nat → Ref → Prop) : Prop :=
  ∀ l ∈ s.past, ∃ b, Covers c g ρ st first { loc := l } b ∧ ∀ a ∈ b, a.loc ≠ .node ∧ (mineB c a.loc = true ∨ a.loc ∈ c.said.past)
theorem tri_callPast {s : Judge.Sum} {fn : FunI} {args : List (Nat × Got)} {known : Bool} {lost : Loc → Bool} (lose : ∀ l, lost l = false)
    (own : Own c g ρ) (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) {as_ : List (Nat × Judge.Got)} {via : List Loan}
    {ρ' : Env} {first : Nat → Ref → Prop} (hh : Handed g ρ st as_ via ρ' first) :
    Tri c (fun w => Wide f w.f) (callPast c s fn args known lost (callAs as_ via true fn)) fun _ w => Wide f w.f ∧ PastTold c g ρ st s first := by
  unfold callPast
  refine (tri_each (I := fun w => Wide f w.f) (Z := fun l => ∃ b, Covers c g ρ st first { loc := l } b ∧ ∀ a ∈ b, a.loc ≠ .node ∧ (mineB c a.loc = true ∨ a.loc ∈ c.said.past)) fun l _ _ => ?_)
  rw [lose]
  simp only [Bool.not_false, ite_true]
  refine tri_bind (tri_seenAs_wide own ht hb hc hh) fun b => ?_
  refine tri_bind (tri_each (I := fun w => Wide f w.f ∧ Covers c g ρ st first { loc := l } b) (Z := fun a => a.loc ≠ .node ∧ (mineB c a.loc = true ∨ a.loc ∈ c.said.past)) fun a _ _ => ?_) fun _ =>
    tri_pure fun w h => ⟨h.1.1, ⟨b, h.1.2, h.2⟩, _, rfl⟩
  refine tri_ite (fun _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun _ h => h.elim) fun hn => ?_
  have hn : a.loc ≠ .node := by simpa using hn
  refine by_mineB (tri_ite (fun _ => ?_) fun h => tri_pure fun w hw => ⟨hw, ⟨hn, .inl (by simpa using h)⟩, _, rfl⟩)
  refine tri_bind (Q := fun _ w => (Wide f w.f ∧ Covers c g ρ st first { loc := l } b) ∧ a.loc ∈ c.said.past) ?_ fun _ => tri_pure fun w h => ⟨h.1, ⟨hn, .inr h.2⟩, _, rfl⟩
  exact tri_tell (fun s => ⟨fun _ h => (by first | exact h | exact mem_un.mpr (.inl h)), fun _ h => (by first | exact h | exact mem_un.mpr (.inl h)), fun _ h => (by first | exact h | exact mem_un.mpr (.inl h)), fun _ h => (by first | exact h | exact mem_un.mpr (.inl h)), fun _ h => (by first | exact h | exact mem_un.mpr (.inl h)), fun _ h => (by first | exact h | exact mem_un.mpr (.inl h))⟩) fun w h hu => ⟨h, hu.past _ (mem_un.mpr (.inr (List.mem_singleton.mpr rfl)))⟩

variable {k k' : Nat} {d : List Nat} {l : List Nat} {vs : List Val} {used : List (Loc × List Loan)} {B : Loan → List Loan}
local notation "g'" => entryCall c c' g st l vs
/-- **Who is called uses no node of an arena that began again.** -/
theorem Enters.past (h : Enters c c' g k ρ st f d k' l vs used B) (past : Past c g) (told : PastTold c g ρ st c'.said (firstOf l vs)) : Past c' g' := by
  constructor
  · intro x e r hp ho
    rw [h.ty_old (h.outs_old ho)]
    obtain ⟨b, ⟨m, rfl, h1, _⟩, h2⟩ := told _ hp
    obtain ⟨a, ha, h3⟩ := h1 r ho
    have h4 : a.loc ≠ .node ∧ (mineB c a.loc = true ∨ a.loc ∈ c.said.past) := (h2 _ (List.mem_map_of_mem (f := fun a : Loan => ({ a.then_ { loc := Loc.out x e } with w := a.w && ({ loc := Loc.out x e } : Loan).w } : Loan)) ha) : _)
    obtain ⟨⟨k0, _, _, g1, g2, _⟩, _⟩ := h3
    rw [← g2]
    cases e : a.loc <;> rw [e] at g1 h4
    · exact (h.own.locals _ _ g1.1).2
    · rw [show k0.o = _ from g1.1]; exact (h.own.kinds _ g1.2.1).1
    · rename_i y i
      have hy : .out y i ∈ c.said.past := h4.2.resolve_left (by simp [mineB])
      rcases g1 with g1 | ⟨l1, i1, _, i2, _⟩
      · exact past.entry y i k0 hy g1
      · cases l1 <;> first | exact i2.elim | skip
        · rw [show k0.o = _ from i2.1]; exact (h.own.kinds _ i2.2).1
        · exact absurd i1.firm (past.firm y i hy)
        · exact h.own.text _ i2
    · exact absurd rfl h4.1
    · exact h.own.text _ g1.1
    · exact g1.elim
  · intro x e hp hf
    obtain ⟨b, ⟨m, rfl, _, h1⟩, h2⟩ := told _ hp
    obtain ⟨n, hf, hn⟩ := hf
    obtain ⟨a, ha, h3⟩ := h1 _ hf
    have h4 : a.loc ≠ .node ∧ (mineB c a.loc = true ∨ a.loc ∈ c.said.past) := (h2 _ (List.mem_map_of_mem (f := fun a : Loan => ({ a.then_ { loc := Loc.out x e } with w := a.w && ({ loc := Loc.out x e } : Loan).w } : Loan)) ha) : _)
    rcases h3 with ⟨h3, _⟩ | ⟨y, i, h3, _, h5⟩
    · exact h4.1 (h3.trans hn)
    · rw [h3] at h4; exact past.firm y i (h4.2.resolve_left (by simp [mineB])) ⟨n, h5, hn⟩
#print axioms Enters.past
#print axioms tri_callPast
end
end Ku.G
