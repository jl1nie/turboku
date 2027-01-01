import Ku.EventWrite
import Ku.EventFillStep
import Ku.EventHandGeneral

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem whole_write_lasts {st st' : St} {o : Nat} {x : Val}
    (hw : st.write { o := o } x = .ok st') (hn : NoArenaAt st o) :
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


theorem variable_way {g : Call} {ρ : Env} {x o : Nat}
    (hl : ρ.lookup x = some o) : Way g ρ {loc := .var x} false o [] := by
  refine ⟨⟨o,[],false,none,0,false⟩,(g.T o).ty,[],⟨hl,rfl,rfl⟩,rfl,rfl,
    by simp,⟨_,rfl,rfl⟩,?_⟩
  show [] = endOf g.S.D false (g.T o).ty
  cases (g.T o).ty <;> simp [endOf]

/-- I: an already allocated, live destination. It can contain none.
The H condition ensures replacing it does not destroy other nodes. -/
structure SetDestination (c : Cx) (g : Call) (ρ : Env) (st : St) (x : Nat) : Prop where
  place : ∃ o b, ρ.lookup x = some o ∧ st.objs[o]? = some b ∧ b.live = true
  mem : Mem g.S g.T st
  typ : Typ c g ρ st
  tab : Tab c g ρ st
  arena : ∀ o, ρ.lookup x = some o → NoArenaAt st o
  apart : Apart c g ρ {loc := .var x} (turns g.S.D (handTy c x))

theorem write_root_read {st s : St} {o : Nat} {v : Val}
    (hw : st.write {o := o} v = .ok s) (lasts : Lasts st s)
    (hb : ∃ b, st.objs[o]? = some b ∧ b.live = true) :
    s.read {o := o} = .ok v := by
  obtain ⟨b,hb,hl⟩ := hb
  obtain ⟨b',hb',_,h⟩ := (write_objs hw).2 o b hb
  have h' := lasts o b b' hb hb'
  rcases h with ⟨h,_⟩ | ⟨_,_,hset⟩
  · exact (h rfl).elim
  · simp only [Val.set,Base.Got.ok.injEq] at hset
    simp [St.read,St.obj,hb',h'.trans hl,hset,bind,Got.bind,Val.get]

/-- Actual Base.set (including its loses bookkeeping) and Judge.gets.
No successful write is assumed: read/write existence and the semantic
Wr are constructed, then E gets_cov supplies the resulting Cov. -/
theorem set_existing_cov {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Ku.Judge.Got}
    (hc : Cov g ρ st w.f) (dest : SetDestination c g ρ st x)
    (hf : Fits g.S false g.T v (handTy c x))
    (hval : Said g ρ st v (handTy c x) G.v) (hfull : G.v.has = .full)
    (ok : Ok c (gets x G c w).2)
    (aside : ∀ s, Base.set st ρ x v = .ok (s,ρ) →
      Aside g ρ s (gets x G c w).2.f) :
    Safe (Base.set st ρ x v) fun (s,r) =>
      r = ρ ∧ s.var ρ x = .ok v ∧ Cov g ρ s (gets x G c w).2.f := by
  obtain ⟨o,b,hl,hb,hbl⟩ := dest.place
  have hr : st.var ρ x = .ok b.val := by
    simp [St.var,Env.obj,hl,St.read,St.obj,hb,hbl,bind,Got.bind,Val.get]
  have hr0 : st.read {o := o} = .ok b.val := by
    simp [St.read,St.obj,hb,hbl,bind,Got.bind,Val.get]
  let s0 := st.loses b.val
  have same : Same st s0 := same_loses
  have hr' : s0.read {o := o} = .ok b.val := by rw [same.read]; exact hr0
  obtain ⟨s,hs⟩ := read_write_exists hr' v
  have hn : NoArenaAt s0 o := by
    intro i b' hb'
    rw [same.objs] at hb'
    exact dest.arena o hl i b' hb'
  have wr : Wr c g ρ s0 {o := o} v s {loc := .var x} (handTy c x) :=
    ⟨same.mem dest.mem,hs,whole_write_lasts hs hn,
     by simpa [tyAt,handTy] using (dest.typ.vars x o hl).1,
     hf,variable_way hl,same.tab dest.tab,dest.apart,
     by intro hn; rw [(dest.typ.vars x o hl).2] at hn; cases hn⟩
  have hset : Base.set st ρ x v = .ok (s,ρ) := by
    simp [Base.set,hl,hr,bind,Got.bind,show (st.loses b.val).write {o := o} v = .ok s from hs]
  rw [hset]
  have hwread := write_root_read hs wr.lasts ⟨b,by rw [same.objs]; exact hb,hbl⟩
  have hvar : s.var ρ x = .ok v := by simp [St.var,Env.obj,hl,bind,Got.bind,hwread]
  exact ⟨rfl,hvar,def_store_cov (same.cov hc) dest.typ.D hl hf
    (same_said same hval) hfull wr ok (aside s hset)⟩

#print axioms write_root_read
#print axioms whole_write_lasts
#print axioms variable_way
#print axioms set_existing_cov
end Ku.Event
