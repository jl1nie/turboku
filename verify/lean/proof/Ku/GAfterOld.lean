import Ku.GAfter
/-! # G 25: what was there before the call, when it is over -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit true

section
variable {c c' : Cx} {g : Call} {k k' : Nat} {ρ ρ1 : Env} {st s : St} {f F : Fact} {d : List Nat} {l : List Nat} {vs : List Val} {used : List (Loc × List Loan)} {B : Loan → List Loan} {P : Nat → Nat → List Loan} {U : Objs} {t : Ty} {v : Val}
set_option quotPrecheck false in
local notation "gU" => ({ g with T := U } : Call)
set_option quotPrecheck false in
local notation "gK" => ({ entryCall c c' g st l vs with T := U } : Call)

/-- This object is written by the callee, and by this loan we know it. -/
def WroteObj (c' : Cx) (g : Call) (ρ : Env) (st : St) (B : Loan → List Loan) (o : Nat) (z : Loan) : Prop :=
  ∃ p ∈ c'.said.writes, z ∈ B { loc := p.1, way := p.2.1, w := true } ∧ ∃ a k0, z.loc = a.loc ∧ Tells g ρ a k0 ∧ k0.o = o ∧ (g.hot a.loc ∨ Firm g k0 → Leads st k0)
/-- This reference was put there by the callee, and so it is told. -/
def PutHere (c' : Cx) (g : Call) (ρ : Env) (U : Objs) (B : Loan → List Loan) (o : Nat) (p : List (Nat × Nat)) (r : Ref) : Prop :=
  ∃ q ∈ c'.said.writes, ∃ z ∈ B { loc := q.1, way := q.2.1, w := true }, ∃ w, Reaches g ρ z o w ∧ Ku.Cover.Covers w p ∧ ∃ m, (q.1, m) ∈ c'.said.stores ∧ ∃ m' ∈ B m, Tells { g with T := U } ρ m' r

variable (A : After c c' g k ρ st f d k' l vs used B P U t v s)
include A
theorem After.up : Objs.le g.T U := A.enters.up A.le
theorem After.oldT {o : Nat} (lt : o < st.objs.length) : U o = g.T o := A.enters.old_ty A.le lt
theorem After.hardU {o : Nat} (lt : o < st.objs.length) : Hard gU o ↔ Hard g o := back_hard A.up (A.enters.live.fine.mem.size ▸ lt)
theorem After.vars : ∀ x o, ρ.lookup x = some o → ¬ Hard g o := not_hard A.enters.typ A.enters.live A.solo
theorem After.globs_lt {n : Nat} (h : n < g.globs) : n < st.objs.length := by
  have := A.enters.live.globals_le; have := A.enters.live.base_le; have := A.enters.live.fine.mem.size; omega
theorem After.obj {o : Nat} {b : Obj} (hb : st.objs[o]? = some b) : ∃ b' : Obj, s.objs[o]? = some b' ∧ b'.live = b.live ∧ (b.val ≠ .none → b'.val ≠ .none) ∧
    ((∀ z, ¬ WroteObj c' g ρ st B o z) → ¬ Hard g o → b'.val = b.val) ∧
    ∀ p r, RefAt b'.val p r → RefAt b.val p r ∨ Leads s r ∧ (o < g.globs ∨ (¬ Hard g o ∧ PutHere c' g ρ U B o p r)) := by
  have lt := (List.getElem?_eq_some_iff.mp hb).1
  have hm := A.enters.live.fine.mem
  obtain ⟨b', h1, h2, h3, h4, h5⟩ := A.gave.old o b hb trivial (bare_arena hm A.bare hb)
  refine ⟨b', h1, h2, h3, fun no hh => h4 fun w hw => ?_, fun p r hr => ?_⟩
  · rcases hw with hw | ⟨p, hp, x, e, k0, e1, e2, e3⟩
    · exact hh ((A.enters.hard lt).mp hw)
    · have stands := (A.enters.uses.apart p hp).1
      obtain ⟨a, t1, t2, t3⟩ := stands_tells stands (x := x) (d := e) e1 e2
      exact no _ ⟨p, hp, t3, a, k0, rfl, t1, e3, fun h => t2 h _ .here⟩
  · refine (h5 p r hr).imp id fun ⟨h6, h7⟩ => ⟨h6, ?_⟩
    rcases h7 with ⟨h7, _⟩ | ⟨l0, m, i1, i2, i3⟩
    · exact .inl h7
    by_cases hh : Hard g o
    · rcases hh with hh | hh | hh
      · exact .inl hh
      · -- There is no reference in a text.
        exfalso
        have tx : (U o).text = true := by rw [A.oldT lt]; exact hh
        obtain ⟨⟨n, e⟩, _⟩ := A.gave.mem.text o b' h1 tx
        have fit := A.gave.mem.fits o b' h1
        rw [e] at fit
        have hr := hr.refs
        have : ∀ {v : Val}, Fits g.S true U v .u8 → refs v = [] := fun h => by cases h <;> first | rfl | (rename_i h; simp [Ty.int] at h; done) | (rename_i h _ _ _; rcases h with h | h <;> cases h)
        have fit : Fits g.S true U b'.val (.arr n .u8) := fit
        revert hr fit
        generalize b'.val = w
        intro hr fit
        cases fit with
        | none => simp [refs] at hr
        | int h => simp [refs] at hr
        | junk h => simp [refs] at hr
        | arr _ h => 
          simp only [refs] at hr
          obtain ⟨u, h1, h2⟩ := refsL_mem.mp hr
          rw [this (h u h1)] at h2; cases h2
        | code h => simp [refs] at hr
      · exfalso
        have := hm.bare A.bare o (hm.size ▸ lt)
        rw [hh] at this; cases this
    right
    refine ⟨hh, ?_⟩
    cases l0 with
    | out x e =>
      obtain ⟨_, w, ⟨q, hq, e1, q0, ρ0, e2, e3, way⟩, cov⟩ := i2
      have hg : ¬ Hard (entryCall c c' g st l vs) o := fun h => hh ((A.enters.hard lt).mp h)
      obtain ⟨_, z, hz, hr'⟩ := A.enters.writes A.flat q hq q0 ρ0 o w e2 e3 ⟨x, e, e2.trans e1⟩ hg way
      obtain ⟨m', hm', ht⟩ := A.enters.names_back A.le A.form A.pas (fun _ h => h) (A.told _ _ i1) (A.noS _ _ i1).2 i3
      exact ⟨q, hq, z, hz, w, hr', cov, m, e1 ▸ i1, m', hm', ht⟩
    | _ => exact i2.elim
/-- **What the judge says is good still, leads somewhere still.** -/
theorem After.leads {y : Loan} {r : Ref} (ht : Tells g ρ y r) (hot : g.hot y.loc ∨ Firm g r) (free : FreeOf c c' B [y]) (hl : Leads st r) (hr : RefT g.S g.T r) : Leads s r := by
  obtain ⟨b, h1, h2, h3, _⟩ := leads_iff.mp hl
  have lt := (List.getElem?_eq_some_iff.mp h1).1
  by_cases hh : Hard g r.o
  · have pl : Plain g.S.D (g.T r.o).ty r := hot.elim (fun h => (A.clear.plain A.enters.typ A.vars ht h hh).2) (·.2)
    obtain ⟨b', i1, i2, i3, _⟩ := A.obj h1
    have some : b.val ≠ .none := by
      obtain ⟨y, h4, h5⟩ := h3
      intro e; rw [e] at h4
      cases hw : r.way with
      | nil => rw [hw] at h4; cases h4; exact h5 rfl
      | cons s w => rw [hw] at h4; cases s <;> simp [Val.get, Val.sel, Got.bind] at h4
    refine leads_still (U := U) A.enters.live.fine.mem hl hr pl i1 (i2.trans h2) ?_
    have := (A.gave.typ.typed.fits r.o b' i1).resolve_left (i3 some)
    rw [show ({ entryCall c c' g st l vs with T := U } : Call).T r.o = g.T r.o from A.oldT lt] at this
    exact this
  · have hot := hot.resolve_right fun h => hh h.1
    exact A.gave.safe r ⟨lt, hh, hr, hl, A.enters.spared A.clear A.solo A.clo A.flat A.wro A.noW ht hot hh free⟩
theorem After.there {r : Ref} (h : Leads s r) : There s r := bare_there A.gave.mem A.bare h
theorem After.node {r : Ref} : ¬ OfNode s r := bare_node A.gave.mem A.bare
theorem After.was_node {r : Ref} : ¬ OfNode st r := bare_node A.enters.live.fine.mem A.bare
theorem After.firm_back {r : Ref} (lt : r.o < st.objs.length) : Firm gU r ↔ Firm g r := by
  unfold Firm; rw [show ({ g with T := U } : Call).T r.o = g.T r.o from A.oldT lt]
end
#print axioms After.obj
#print axioms After.leads
end Ku.G
