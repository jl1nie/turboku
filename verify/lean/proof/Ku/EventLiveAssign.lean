import Ku.EventDefSetLive
import Ku.EventLiveWrite
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Typed variable slots are never arena nodes. A whole-arena overwrite or
back may kill nodes but cannot kill such a slot. -/
theorem var_no_arena {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {d : List Nat}
    (h : At c g ρ st f) (live : Live S g k ρ st d) (ho : ρ.lookup x = some o)
    (hb : st.objs[o]? = some b) : b.arena = none := by
  have hn : (g.T o).node = false := (h.typ.vars x o ho).2
  have hm := live.fine.mem.node o b hb
  cases ha : b.arena with
  | none => rfl
  | some a => simp [hn,ha] at hm

theorem write_plain_live {st s : St} {a : Base.At} {v : Val} {i : Nat} {b : Obj}
    (hw : st.write a v = .ok s) (hb : st.objs[i]? = some b)
    (plain : b.arena = none) (live : b.live = true) :
    ∃ b', s.objs[i]? = some b' ∧ b'.live = true := by
  obtain ⟨_,keep⟩ := write_objs hw
  obtain ⟨b',hb',ha',_⟩ := keep i b hb
  refine ⟨b',hb',?_⟩
  simp only [St.write,bind] at hw
  obtain ⟨u,hu,hw⟩ := Got.bind_ok hw
  obtain ⟨v',hv,hw⟩ := Got.bind_ok hw
  cases hw
  have hu' : st.objs[a.o]? = some u := by
    unfold St.obj at hu
    split at hu
    · split at hu
      · rename_i h _; cases hu; exact h
      · simp at hu
    · simp at hu
  dsimp only at hb'
  have bound := (List.getElem?_eq_some_iff.mp hu').1
  by_cases eq : i = a.o
  · subst i
    rw [hu'] at hb; cases hb
    split at hb'
    · simp only [List.getElem?_map,List.getElem?_set_self bound,Option.map_some,plain, Option.any_none,Bool.false_eq_true,ite_false,Option.some.injEq] at hb'
      cases hb'; exact live
    · simp [List.getElem?_set_self bound] at hb'; cases hb'; exact live
  · split at hb'
    · simp only [List.getElem?_map,List.getElem?_set_ne (Ne.symm eq),hb,Option.map_some,plain,Option.any_none,Bool.false_eq_true,ite_false,Option.some.injEq] at hb'
      cases hb'; exact live
    · simp [List.getElem?_set_ne (Ne.symm eq),hb] at hb'; cases hb'; exact live

theorem Live.write {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st s : St} {d : List Nat}
    (h : Live S g k ρ st d) (at_ : At c g ρ st f)
    (fine : Fine g.S g.T k ρ s) (ok : st.write a v = .ok s)
    (ready : ∀ x, ρ.lookup x = some a.o → a.way = [] → ScalarReady (g.T a.o).ty v) : Live S g k ρ s d := by
  refine ⟨h.toLiveBase.grown_same_env (Grown.refl _) fine (write_asked ok) (write_small ok) (Settled.write h.settled ok ready) (h.arenas.write ok),h.injective,?_⟩
  intro x o mine hd ho
  obtain ⟨b,hb,hl⟩ := h.alive x o mine hd ho
  exact write_plain_live ok hb (var_no_arena at_ h ho hb) hl

theorem Live.arena_back {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {d : List Nat}
    (h : Live S g k ρ st d) (at_ : At c g ρ st f) : Live S g k ρ (st.back a since) d := by
  have fine : Fine g.S g.T k ρ (st.back a since) :=
    ⟨back_mem h.fine.mem,h.fine.env,h.fine.glob,h.fine.ask⟩
  refine ⟨h.toLiveBase.grown_same_env (Grown.refl _) fine rfl rfl (Settled.back h.settled) (h.arenas.kill _),h.injective,?_⟩
  intro x o mx hd ho
  obtain ⟨b,hb,hl⟩ := h.alive x o mx hd ho
  refine ⟨b,?_,hl⟩
  simp [St.back,St.kill,List.getElem?_mapIdx,hb,var_no_arena at_ h ho hb]

/-- The existing set case needs no live-object premise. The actual machine
write is used to transport Live even when it resets an arena. -/
theorem existing_set_at_dead {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Judge.Got} {d : List Nat}
    (h : At c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v) (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (dest : ExistingSlot c g ρ st x d) (mine : g.mine x = true)
    (ok : Ok c (gets x G c w).2)
    (aside : ∀ s, Base.set st ρ x v = .ok (s,ρ) → Aside g ρ s (gets x G c w).2.f) :
    Safe (Base.set st ρ x v) fun (s,r) =>
      r = ρ ∧ s.var r x = .ok v ∧ Live S g k r s d ∧ At c g r s (gets x G c w).2.f := by
  have old := existing_set_at_live h live.toLiveBase fit ready world said full (dest.base live mine) mine ok aside
  cases eq : Base.set st ρ x v with
  | stop => trivial
  | bad why => rw [eq] at old; exact old.elim
  | ok sr =>
    obtain ⟨s,r⟩ := sr
    rw [eq] at old
    obtain ⟨hr,hv,hl,ha⟩ := old
    subst r
    obtain ⟨o,ho⟩ := dest.bound
    have he := eq
    simp only [Base.set,ho,bind] at he
    obtain ⟨was,_,he⟩ := Got.bind_ok he
    obtain ⟨s',hs,he⟩ := Got.bind_ok he
    cases he
    have hs0 : Same st (st.loses was) := same_loses
    exact ⟨rfl,hv,(live.same hs0).write (h.same hs0) hl.fine hs (fun y hy _ => by rw [(live.fine.env x o ho).2.1]; exact ready),ha⟩

/-- A newly allocated def destination is live, and does not change the
static set (I allows removal at begin only). -/
theorem fresh_set_at_dead {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Judge.Got} {d : List Nat}
    (h : At c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v) (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (fresh : ρ.lookup x = none) (mine : g.mine x = true) (hx : x < w.f.vs.size)
    (ok : Ok c (gets x G c w).2)
    (asideOld : Aside (newVarG g k x) ρ st w.f)
    (asideSet : Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) (gets x G c w).2.f) :
    Grown g (newVarG g k x) ∧ Live S (newVarG g k x) k (newEnv ρ st x) (newSt st v) d ∧
      At c (newVarG g k x) (newEnv ρ st x) (newSt st v) (gets x G c w).2.f := by
  obtain ⟨gr,hl,ha⟩ := fresh_set_at_live h live.toLiveBase fit ready world said full fresh mine hx ok asideOld asideSet
  exact ⟨gr,(live.new_env gr hl.fine mine ready).weaken (fun _ hm => (List.mem_filter.mp hm).1),ha⟩

structure AssignDeadRule (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St)
    (w : W) (x : Nat) (v : Val) (G : Judge.Got) (d : List Nat) : Prop where
  mine : g.mine x = true
  dest : ExistingSlot c g ρ st x d ∨ ρ.lookup x = none ∧ x < w.f.vs.size
  oldAside : ρ.lookup x = none → Aside (newVarG g k x) ρ st w.f
  newAside : ρ.lookup x = none → Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) (gets x G c w).2.f
  existingAside : ∀ s, Base.set st ρ x v = .ok (s,ρ) → Aside g ρ s (gets x G c w).2.f

theorem assign_dead {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Judge.Got} {d : List Nat}
    (h : At c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v) (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (rule : AssignDeadRule c g k ρ st w x v G d) (ok : Ok c (gets x G c w).2) :
    Safe (Base.set st ρ x v) fun (s,r) =>
      ∃ g', Grown g g' ∧ s.var r x = .ok v ∧ At c g' r s (gets x G c w).2.f ∧ Live S g' k r s d := by
  rcases rule.dest with dest | ⟨fresh,hx⟩
  · exact (existing_set_at_dead h live fit ready world said full dest rule.mine ok rule.existingAside).map
      (fun (s,r) ⟨_,hv,hl,ha⟩ => ⟨g,Grown.refl _,hv,ha,hl⟩)
  · obtain ⟨grow,hl,ha⟩ := fresh_set_at_dead h live fit ready world said full fresh rule.mine hx ok
      (rule.oldAside fresh) (rule.newAside fresh)
    simp only [Base.set,fresh]
    have hv : (newSt st v).var (newEnv ρ st x) x = .ok v := by
      simp [St.var,Env.obj,St.read,St.obj,bind,Got.bind,Val.get]
    exact ⟨newVarG g k x,grow,hv,ha,hl⟩

#print axioms fresh_set_at_dead
#print axioms assign_dead

#print axioms var_no_arena
#print axioms write_plain_live
#print axioms Live.write
#print axioms Live.arena_back
#print axioms existing_set_at_dead
end Ku.Event.Revised
