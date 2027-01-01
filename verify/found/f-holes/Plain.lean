import Ku.EventPastControl
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Nothing in memory leads anywhere, is a function, or has to be cleaned up. -/
def PlainSt (st : St) : Prop :=
  ∀ (o : Nat) (b : Obj), st.objs[o]? = some b → refs b.val = [] ∧ codesOf b.val = [] ∧ b.val.owned = []

theorem val_get_plain {v u : Val} {w : List Sel} (h : refs v = []) (hg : v.get w = .ok u) : refs u = [] := by
  cases e : refs u with
  | nil => rfl
  | cons r l =>
    have := get_refs hg (r := r) (by rw [e]; simp)
    rw [h] at this; cases this

theorem PlainSt.lies {st : St} (hp : PlainSt st) {g : Call} {ρ : Env} {l : Loc} {v : Val}
    (h : Lies g ρ st l v) : refs v = [] := by
  cases l with
  | out x d =>
    obtain ⟨k,b,_,hb,_,hg⟩ := h
    exact val_get_plain (hp _ b hb).1 hg
  | _ =>
    obtain ⟨o,b,_,hb,_,rfl⟩ := h
    exact (hp o b hb).1

/-- The named slots of plain memory agree with what the judge knows of them. -/
structure PlainVars (ρ : Env) (st : St) (f : Fact) : Prop where
  size : ∀ x o, ρ.lookup x = some o → x < f.vs.size
  there : ∀ x, (f.vs.getD x {}).has = .full → ∃ o b, ρ.lookup x = some o ∧ st.objs[o]? = some b ∧ b.live = true
  empty : ∀ x o b, ρ.lookup x = some o → st.objs[o]? = some b → b.live = true → (f.vs.getD x {}).has = .none → b.val = .none
  full : ∀ x o b, ρ.lookup x = some o → st.objs[o]? = some b → b.live = true → (f.vs.getD x {}).has = .full → b.val ≠ .none

theorem plain_cov {g : Call} {ρ : Env} {st : St} {f : Fact}
    (hp : PlainSt st) (hv : PlainVars ρ st f)
    (made : ∃ m ∈ f.marks, m.var = START) (flags : f.flags = []) (last : f.last = []) (asked : f.asked = none)
    (own : ∀ x d k b v, g.outs x d k → st.objs[k.o]? = some b → b.val.get k.way = .ok v → v.owned = [])
    (nums : ∃ ν, numOf ρ st ν ∧ Num.Holds f.nums ν) : Cov g ρ st f := by
  have hl : ∀ {l v}, Lies g ρ st l v → refs v = [] := fun h => hp.lies h
  refine ⟨hv.size,hv.there,?_,?_,?_,?_,?_,?_,?_,nums,.inl last,?_⟩
  · intro x o b ho hb hli
    obtain ⟨h1,h2,_⟩ := hp o b hb
    refine ⟨hv.empty x o b ho hb hli,hv.full x o b ho hb hli,?_,?_,?_⟩
    · intro _ r hr; rw [h1] at hr; cases hr
    · intro k hk; rw [h2] at hk; cases hk
    · intro _ r hr; rw [h1] at hr; cases hr
  · intro x d v _ h r hr; rw [hl h] at hr; cases hr
  · intro l n v k a s hm h ho
    have e : v.owned = [] := by
      cases l with
      | out x d => obtain ⟨k,b,h1,hb,_,hg⟩ := h; exact own x d k b v h1 hb hg
      | _ => obtain ⟨o,b,_,hb,_,rfl⟩ := h; exact (hp o b hb).2.2
    rw [e] at ho; cases ho
  · obtain ⟨m,hm,e⟩ := made
    exact ⟨m,hm,e,fun l v _ _ h r hr => by (rw [hl h] at hr; cases hr),fun l x v _ h _ r hr => by (rw [hl h] at hr; cases hr)⟩
  · intro l v a _ _ h r hr; rw [hl h] at hr; cases hr
  · intro x l h; rw [flags] at h; cases h
  · intro l v n _ h _ _ r hr; rw [hl h] at hr; cases hr
  · rw [asked]; trivial

theorem plain_tab {c : Cx} {g : Call} {ρ : Env} {st : St} (hp : PlainSt st)
    (only : ∀ n l, l ∈ (c.t.globs.getD n {}).loans → Still l.loc)
    (onlyN : ∀ l, l ∈ c.t.nodes.loans → Still l.loc) : Ku.Cover.Tab c g ρ st :=
  ⟨fun _ _ h r hr => by (rw [hp.lies h] at hr; cases hr),fun _ h r hr => by (rw [hp.lies h] at hr; cases hr),only,onlyN⟩
#print axioms plain_cov
#print axioms plain_tab
end Ku.Event.Revised
