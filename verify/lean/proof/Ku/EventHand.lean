import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-! F: shared variable transfer for put/fill/swap/call/ret.
The machine cannot fail to read or replace a full variable. Invalidation
uses E's gone_cov, subject to the arena/alias and numeric interfaces. -/

theorem hand_source {g : Call} {ρ : Env} {st : St} {f : Fact} {x : Nat}
    (hc : Cov g ρ st f) (hf : (f.vs.getD x {}).has = .full) :
    ∃ o b, ρ.lookup x = some o ∧ st.objs[o]? = some b ∧ b.live = true ∧
      st.var ρ x = .ok b.val ∧ b.val ≠ .none ∧ Val' g ρ st b.val (f.vs.getD x {}) := by
  obtain ⟨o,b,ho,hb,hl⟩ := hc.there x hf
  have hv := hc.vars x o b ho hb hl
  refine ⟨o,b,ho,hb,hl,?_,hv.full hf,hv⟩
  simp [St.var, Env.obj, St.read, St.obj, ho, hb, hl, bind, Got.bind, Val.get]

theorem hand_copy {ρ : Env} {st : St} {x : Nat} {v : Val}
    (hr : st.var ρ x = .ok v) (hv : v ≠ .none)
    (hown : v.owned.isEmpty = true) :
    st.hand ρ x false = .ok (v,st) := by
  have hv' : v.isNone = false := by cases v <;> simp_all [Val.isNone]
  simp [St.hand, hr, hv', hown, bind, Got.bind]

theorem hand_write {ρ : Env} {st : St} {x o : Nat} {b : Obj}
    (ho : ρ.lookup x = some o) (hb : st.objs[o]? = some b)
    (hl : b.live = true) (hv : b.val ≠ .none)
    {own : Bool} (hmove : b.val.owned.isEmpty = false ∨ own = true) :
    ∃ s, st.write { o := o } .none = .ok s ∧ st.hand ρ x own = .ok (b.val,s) := by
  have hr : st.var ρ x = .ok b.val := by
    simp [St.var, Env.obj, St.read, St.obj, ho, hb, hl, bind, Got.bind, Val.get]
  have hv' : b.val.isNone = false := by cases h : b.val <;> simp_all [Val.isNone]
  have hwrite : ∃ s, st.write { o := o } .none = .ok s := by
    simp [St.write, St.obj, hb, hl, bind, Got.bind, Val.set]
  obtain ⟨s,hs⟩ := hwrite
  refine ⟨s,hs,?_⟩
  rcases hmove with hm | hm <;>
    simp [St.hand, hr, hv', hm, Env.obj, ho, hs, bind, Got.bind]

/-- H: no object belongs to an arena whose handle is the variable being
moved. Without this condition St.write can invalidate other objects. -/
def NoArenaAt (st : St) (o : Nat) : Prop :=
  ∀ (i : Nat) (b : Obj), st.objs[i]? = some b → b.arena.any (· / 256 == o) = false

theorem hand_write_lasts {st st' : St} {o : Nat}
    (hw : st.write { o := o } .none = .ok st') (hn : NoArenaAt st o) :
    Lasts st st' := by
  unfold St.write at hw
  simp only [bind] at hw
  obtain ⟨b,hb,hw⟩ := Got.bind_ok hw
  obtain ⟨v,hv,hw⟩ := Got.bind_ok hw
  cases hw
  have hobj : st.objs[o]? = some b := by
    unfold St.obj at hb
    split at hb
    · split at hb
      · rename_i e _; cases hb; exact e
      · simp at hb
    · simp at hb
  intro i b0 b1 hi hi'
  have hn0 := hn i b0 hi
  have hlt := (List.getElem?_eq_some_iff.mp hobj).1
  dsimp only at hi'
  simp only [List.isEmpty_nil, ite_true, List.getElem?_map] at hi'
  by_cases h : i = o
  · subst i
    rw [hobj] at hi; cases hi
    rw [List.getElem?_set_self hlt] at hi'
    simp only [Option.map_some, hn0, Bool.false_eq_true, ite_false, Option.some.injEq] at hi'
    cases hi'
    rfl
  · rw [List.getElem?_set_ne (Ne.symm h), hi] at hi'
    simp only [Option.map_some, hn0, Bool.false_eq_true, ite_false, Option.some.injEq] at hi'
    cases hi'
    rfl

/-- The exact moveOut action in Judge.take; if the variable is not of
this call, the judge rejects it before invalidation. -/
theorem tri_moveOut {c : Cx} {f : Fact} {H : List VF} {x : Nat} {over : Bool} :
    Tri c (fun w => w.f = f ∧ w.held = H) (moveOut x over) fun _ w =>
      Went x f w.f ∧ w.held = H ∧ ∀ A ∈ H, Off x A.loans := by
  unfold moveOut
  refine by_read ?_
  refine tri_ite (fun _ => ?_) fun _ => ?_
  · exact by_seq tri_err fun _ => tri_leaves
  · exact tri_leaves

end Ku.Event
