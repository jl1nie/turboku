import Ku.GClear
import Ku.GRely
/-! # G 18: what a call left behind, in the words of the caller

`U` is the world when the function is over: what was there before is as it was, and there is more. A place that the callee names leads where a
loan of ours leads (`Enters.names_back`), also for what was made since. `Gave` is what a function says when it is over. -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit true

section
variable {g : Call} {ρ ρ1 : Env} {U : Objs} {r : Ref} {m : Loan}
/-- Who names no variable speaks of the same whoever asks. -/
theorem from_env {l : Loc} (nv : ∀ x, l ≠ .var x) (h : From g ρ l k0) : From g ρ1 l k0 := by
  cases l <;> first | exact h | exact absurd rfl (nv _)
theorem tells_env (nv : ∀ x, m.loc ≠ .var x) (h : Tells g ρ m r) : Tells g ρ1 m r := by
  obtain ⟨⟨k, t, r0, h1, h2⟩, h3⟩ := h; exact ⟨⟨k, t, r0, from_env nv h1, h2⟩, h3⟩
/-- And what led there when there was less. -/
theorem back_tells (le : Objs.le g.T U) (bound : r.o < g.T.n) (h : Tells { g with T := U } ρ m r) : Tells g ρ m r := by
  obtain ⟨⟨k, t, r0, hf, ho, hw, hs, ht, ha⟩, h2, h3⟩ := h
  have key : g.T k.o = U k.o := (le.2 _ (by rwa [ho])).symm
  have key' : g.T r.o = U r.o := (le.2 _ bound).symm
  have hfrom : From g ρ m.loc k := by
    have up : ∀ {x d l}, ByOther { g with T := U } x d l k → ByOther g x d l k := fun h =>
      have := grown_byOther (g := { g with T := U }) (U := g.T) key h; this
    have sp : ∀ {l}, Spot { g with T := U } l k → Spot g l k := fun h => grown_spot (g := { g with T := U }) (U := g.T) key h
    cases hloc : m.loc <;> simp only [From, hloc, Firm, ← key] at hf ⊢ <;>
      first | exact hf | exact hf.imp id fun ⟨l, a, b, s, d⟩ => ⟨l, up a, b, sp s, d⟩
  exact ⟨⟨k, t, r0, hfrom, ho, hw, hs, by rw [key']; exact ht, ha⟩, h2, h3⟩
end

section
variable {c c' : Cx} {g : Call} {k k' : Nat} {ρ ρ1 : Env} {st : St} {f : Fact} {d : List Nat} {l : List Nat} {vs : List Val} {used : List (Loc × List Loan)} {B : Loan → List Loan} {P : Nat → Nat → List Loan} {U : Objs}
local notation "g'" => entryCall c c' g st l vs
set_option quotPrecheck false in
local notation "gU" => ({ g with T := U } : Call)
set_option quotPrecheck false in
local notation "gK" => ({ entryCall c c' g st l vs with T := U } : Call)

theorem Enters.up (h : Enters c c' g k ρ st f d k' l vs used B) (le : Objs.le (g').T U) : Objs.le g.T U := Objs.le_trans entryT_le le
theorem Enters.old_ty (h : Enters c c' g k ρ st f d k' l vs used B) (le : Objs.le (g').T U) {o : Nat} (ho : o < st.objs.length) : U o = g.T o := (h.up le).2 o (h.live.fine.mem.size ▸ ho)
/-- What kinds of things the objects are, is the same for us and for the callee. -/
theorem from_back {l0 : Loc} {k0 : Ref} (nv : ∀ x, l0 ≠ .var x) (no : ∀ x d, l0 ≠ .out x d) (hf : From gK ρ1 l0 k0) : From gU ρ l0 k0 := by
  cases l0 <;> first | exact hf | exact absurd rfl (nv _) | exact absurd rfl (no _ _)
/-- **Where a place of the callee begins is told by one of ours**, also when it is over. -/
theorem Enters.begins_back (h : Enters c c' g k ρ st f d k' l vs used B) (le : Objs.le (g').T U) {q : Loan} {b : List Loan} {k0 : Ref} {u : Ty} (e : q.loc = .out x e') (cov : Covers c g ρ st (firstOf l vs) q b)
    (hf : From gK ρ1 (.out x e') k0) (hs : Sees g.S.D (U k0.o).ty k0 u) : ∃ a, Tells gU ρ a k0 ∧ ({ a.then_ q with w := a.w && q.w } : Loan) ∈ b := by
  unfold Covers at cov; rw [e] at cov
  obtain ⟨m, rfl, h1, h2⟩ := cov
  rcases hf with hf | ⟨l0, ⟨n, hn, rfl, near⟩, hd, spot, firm⟩
  · obtain ⟨a, ha, ht⟩ := h1 k0 hf
    exact ⟨a, grown_tells (h.up le) (h.live.fine.mem.size ▸ h.outs_old hf) ht, List.mem_map_of_mem ha⟩
  · have near : Ku.Cover.Near gU n k0 := near
    obtain ⟨a, ha, h3⟩ := h2 n hn
    refine ⟨a, ?_, List.mem_map_of_mem ha⟩
    rcases h3 with ⟨h3, h4⟩ | ⟨y, i, h3, h4, h5⟩
    · exact tells_same (tells_of_near near) h3 h4
    · refine tells_out (u := u) ?_ hs h4 (by rw [h3]; exact fun h => h)
      rw [h3]; exact .inr ⟨n.loc, ⟨n, h5, rfl, near⟩, h.own.deep _ _ _ ⟨n, h5, rfl⟩, spot, firm⟩
/-- **What the callee tells of a reference, a loan of ours tells.** -/
theorem Enters.names_back (h : Enters c c' g k ρ st f d k' l vs used B) (le : Objs.le (g').T U) (form : Form B P) (pas : Passed c c'.said B) {m : Loan} {b : List Loan} (sub : ∀ a ∈ B m, a ∈ b) (cov : Covers c g ρ st (firstOf l vs) m b)
    (nv : ∀ x, m.loc ≠ .var x) (ht : Tells gK ρ1 m r) : ∃ m' ∈ b, Tells gU ρ m' r := by
  obtain ⟨⟨k0, u, r0, h1, h2, h3, h4, h5, h6⟩, i1, i2⟩ := id ht
  by_cases out : ∃ x e', m.loc = .out x e'
  · obtain ⟨x, e', e⟩ := out
    rw [e] at h1
    have sees : Sees g.S.D (U k0.o).ty k0 u := by rw [h2]; exact h5
    have key : ∃ a, Tells gU ρ a k0 ∧ ({ a.then_ m with w := a.w && m.w } : Loan) ∈ b ∧ ∀ n ∈ insides m.way, ¬ Still a.loc ∧ (mineOf g a.loc = false → (a.loc, n) ∈ g.inner) := by
      cases hi : insides m.way with
      | nil => obtain ⟨a, ha, hm⟩ := h.begins_back le e cov h1 sees; exact ⟨a, ha, hm, fun _ h => by cases h⟩
      | cons n0 ns =>
        have inn : ∀ n ∈ insides m.way, (Loc.out x e', n) ∈ c'.said.inner := fun n hn => by have := i2 (by rw [e]; rfl) n hn; rw [e] at this; exact this
        have hn0 := inn n0 (by rw [hi]; exact List.mem_cons_self ..)
        obtain ⟨a, ha, hm⟩ := h.begins_back le (q := { loc := .out x e' }) rfl (h.uses.inner _ hn0).1.covers h1 sees
        rw [form { loc := .out x e' } x e' rfl] at hm
        obtain ⟨a', ha', eq⟩ := List.mem_map.mp hm
        obtain ⟨el, ew⟩ : a'.loc = a.loc ∧ S.join a'.way [] = S.join a.way [] := by injection eq with e1 e2; exact ⟨e1, e2⟩
        rw [join_nil, join_nil] at ew
        refine ⟨a', tells_same ha el ew, sub _ (by rw [form m x e' e]; exact List.mem_map_of_mem ha'), fun n hn => ?_⟩
        have hz : ({ a'.then_ { loc := .out x e' } with w := a'.w && false } : Loan) ∈ B { loc := .out x e' } := by rw [form { loc := .out x e' } x e' rfl]; exact List.mem_map_of_mem ha'
        have h7 := (h.uses.inner _ (inn n (hi ▸ hn))).2 _ hz
        have h8 := pas _ (inn n (hi ▸ hn)) _ hz
        have h7 : (∀ n, a'.loc ≠ .glob n) ∧ a'.loc ≠ .node ∧ a'.loc ≠ .text := h7
        have h8 : mineB c a'.loc = true ∨ (a'.loc, n) ∈ c.said.inner := h8
        refine ⟨fun hs => ?_, fun mine => ?_⟩
        · cases e : a'.loc <;> rw [e] at hs h7 <;> simp [Still] at hs h7
        · rcases h8 with h8 | h8
          · cases e : a'.loc <;> rw [e] at mine h8 <;> simp only [mineB, mineOf] at mine h8 <;> try cases h8
            rw [h.typ.mine] at mine; rw [mine] at h8; cases h8
          · rw [h.typ.inner]; exact h8
    obtain ⟨a, ha, hm, hin⟩ := key
    have h5 : Sees g.S.D (U r.o).ty k0 u := h5
    rw [← h2] at h5
    have w := way_then (g := gU) ha.1 h5 h6 h4
    rw [← h3, h2] at w
    refine ⟨_, hm, w, fun hs => ?_, fun mine n hn => ?_⟩
    · refine List.eq_nil_iff_forall_not_mem.mpr fun n hn => ?_
      rcases insides_join hn with hn | hn
      · rw [ha.2.1 hs] at hn; cases hn
      · exact (hin n hn).1 hs
    · rcases insides_join hn with hn | hn
      · exact ha.2.2 mine n hn
      · exact (hin n hn).2 mine
  · have h7 := from_back (ρ := ρ) nv (fun x d e => out ⟨x, d, e⟩) h1
    have bl : b = [m] := by
      unfold Covers at cov
      cases e : m.loc with
      | var x => exact absurd e (nv x)
      | out x d => exact absurd ⟨x, d, e⟩ out
      | _ => rw [e] at cov; exact cov
    refine ⟨m, by rw [bl]; exact List.mem_singleton.mpr rfl, ⟨k0, u, r0, h7, h2, h3, h4, h5, h6⟩, i1, fun _ n hn => ?_⟩
    have hs : Still m.loc := by cases e : m.loc <;> rw [e] at h1 <;> first | trivial | exact absurd e (nv _) | exact absurd ⟨_, _, e⟩ out | exact h1.elim
    rw [i1 hs] at hn; cases hn
end
end Ku.G
