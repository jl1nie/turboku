import Ku.After
import Ku.EventPastContract
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true

/-- Replacement for Typ's pointwise type-and-frame information. The
out contract concerns the incoming objects only; the current value in
their contents is not restricted by the original type's toNode bit.
This structure is being migrated into the E/F event interfaces. -/
structure TypCore (c : Cx) (g : Call) (ρ : Env) (st : St) : Prop where
  mine : ∀ x, g.mine x = c.f.mine.getD x true
  inner : g.inner = c.said.inner
  hot : ∀ l, Seen c l → g.hot l
  D : g.S.D = c.D
  typed : Typed g.S g.T st
  vars : ∀ x o, ρ.lookup x = some o → (g.T o).ty = c.f.types.getD x .void ∧ (g.T o).node = false
  full : ∀ n, n < g.globs → ∃ b, st.objs[n]? = some b ∧ b.live = true ∧ b.val ≠ .none
  first : ∃ b, st.objs[0]? = some b ∧ b.live = true
  globTy : ∀ n, n < g.globs → (g.T n).ty = (c.D.globals.getD (n - 1) default).ty
  text : ∀ o, (g.T o).text = true → (g.T o).node = false
  globs : ∀ n, n < g.globs → (g.T n).node = false
  entry : EntryPast c g

/-- Transitional projection only; the legacy outs field is never
accessed. New code constructs TypCore directly instead. -/
theorem Typ.core {c : Cx} {g : Call} {ρ : Env} {st : St}
    (ht : Typ c g ρ st) (entry : EntryPast c g) : TypCore c g ρ st :=
  ⟨ht.mine,ht.inner,ht.hot,ht.D,ht.typed,ht.vars,ht.full,ht.first,ht.globTy,ht.text,ht.globs,entry⟩

theorem TypCore.same {c : Cx} {g : Call} {ρ : Env} {st s : St}
    (h : TypCore c g ρ st) (hs : Same st s) : TypCore c g ρ s := by
  refine {h with typed := hs.typed h.typed, full := ?_, first := ?_}
  · rw [hs.objs]; exact h.full
  · rw [hs.objs]; exact h.first

/-- Changing one non-root field preserves the existence of the root
value, even if the field is empty. -/
theorem nested_root_present {v v' x : Val} {w : List Sel}
    (hw : w ≠ []) (hs : v.set w x = .ok v') : v' ≠ .none := by
  rintro rfl
  cases w with
  | nil => exact hw rfl
  | cons s w =>
    cases v <;> cases s <;> simp only [Val.set] at hs <;> try simp at hs
    all_goals first
      | (obtain ⟨_, _, hs⟩ := Got.bind_ok hs; obtain ⟨_, _, hs⟩ := Got.bind_ok hs; simp at hs)
      | (split at hs
         · obtain ⟨_, _, hs⟩ := Got.bind_ok hs; obtain ⟨_, _, hs⟩ := Got.bind_ok hs; simp at hs
         · split at hs <;> simp at hs)

/-- Nested writes preserve the type core with no WriteOutSafe premise.
In particular the new value is free to contain node references. -/
theorem nested_write_typ_core {c : Cx} {g : Call} {ρ : Env} {st s : St}
    {a : Base.At} {v : Val} {q : Loan} {t : Ty}
    (wr : Wr c g ρ st a v s q t) (h : TypCore c g ρ st)
    (typed : Typed g.S g.T s) (nested : a.way ≠ []) : TypCore c g ρ s := by
  refine {h with typed := typed, full := ?_, first := ?_}
  · intro n hn
    obtain ⟨b,hb,hl,hv⟩ := h.full n hn
    obtain ⟨b',hb',_,he⟩ := (write_objs wr.ok).2 n b hb
    have live := wr.lasts n b b' hb hb'
    rcases he with ⟨_,eq⟩ | ⟨_,_,hs⟩
    · exact ⟨b',hb',live.trans hl,eq ▸ hv⟩
    · exact ⟨b',hb',live.trans hl,nested_root_present nested hs⟩
  · obtain ⟨b,hb,hl⟩ := h.first
    obtain ⟨b',hb',_,_⟩ := (write_objs wr.ok).2 0 b hb
    exact ⟨b',hb',(wr.lasts 0 b b' hb hb').trans hl⟩

#print axioms Typ.core
#print axioms TypCore.same
#print axioms nested_root_present
#print axioms nested_write_typ_core
end Ku.Cover
