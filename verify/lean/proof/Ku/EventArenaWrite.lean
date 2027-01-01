import Ku.EventPutRootSuffix
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- No *live* object is in this arena. Existing dead nodes need not be
removed from the object table. -/
def NoLiveArenaAt (st : St) (o : Nat) : Prop :=
  ∀ (i : Nat) (b : Obj), st.objs[i]? = some b → b.arena.any (· / 256 == o) = true → b.live = false

def resetArena (st : St) (o : Nat) : St := st.kill fun _ b => b.arena.any (· / 256 == o)

theorem resetArena_noLive (st : St) (o : Nat) : NoLiveArenaAt (Ku.Event.Revised.resetArena st o) o := by
  intro i b hb h
  simp only [Ku.Event.Revised.resetArena,St.kill,List.getElem?_mapIdx,Option.map_eq_some_iff] at hb
  obtain ⟨b0,hb0,rfl⟩ := hb
  by_cases e : b0.arena.any (· / 256 == o) = true
  · simp [e]
  · simp [e] at h

theorem Live.resetArena {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {d : List Nat} {f : Fact} (h : Live S g k ρ st d) (at_ : At c g ρ st f) (o : Nat) :
    Live S g k ρ (Ku.Event.Revised.resetArena st o) d := by
  have fine : Fine g.S g.T k ρ (Ku.Event.Revised.resetArena st o) :=
    ⟨kill_mem h.fine.mem,h.fine.env,h.fine.glob,h.fine.ask⟩
  refine ⟨h.toLiveBase.grown_same_env (Grown.refl _) fine rfl rfl (Settled.kill h.settled _) (h.arenas.kill _),h.injective,?_⟩
  intro x j mx hd ho
  obtain ⟨b,hb,hl⟩ := h.alive x j mx hd ho
  refine ⟨b,?_,hl⟩
  simp [Ku.Event.Revised.resetArena,St.kill,List.getElem?_mapIdx,hb,var_no_arena at_ h ho hb]

/-- The actual write keeps every live bit after the arena is already
reset, even though dead arena objects remain in the table. -/
theorem whole_write_lasts_dead {st s : St} {o : Nat} {v : Val}
    (hw : st.write {o := o} v = .ok s) (hn : NoLiveArenaAt st o) : Lasts st s := by
  unfold St.write at hw
  simp only [bind] at hw
  obtain ⟨b,hb,hw⟩ := Got.bind_ok hw
  obtain ⟨x,hx,hw⟩ := Got.bind_ok hw
  cases hw
  have hobj : st.objs[o]? = some b := by
    unfold St.obj at hb
    split at hb
    · split at hb
      · rename_i e _; cases hb; exact e
      · simp at hb
    · simp at hb
  intro i b0 b1 hi hi'
  have hlt := (List.getElem?_eq_some_iff.mp hobj).1
  dsimp only at hi'
  simp only [List.isEmpty_nil,ite_true,List.getElem?_map] at hi'
  by_cases h : i = o
  · subst i
    rw [hobj] at hi; cases hi
    rw [List.getElem?_set_self hlt] at hi'
    simp only [Option.map_some] at hi'
    by_cases e : b.arena.any (· / 256 == o) = true
    · simp only [e,ite_true,Option.some.injEq] at hi'
      cases hi'
      exact (hn o b hobj e).symm
    · simp only [e,ite_false,Option.some.injEq] at hi'
      cases hi'; rfl
  · rw [List.getElem?_set_ne (Ne.symm h),hi] at hi'
    simp only [Option.map_some] at hi'
    by_cases e : b0.arena.any (· / 256 == o) = true
    · simp only [e,ite_true,Option.some.injEq] at hi'
      cases hi'; exact (hn i b0 hi e).symm
    · simp only [e,ite_false,Option.some.injEq] at hi'
      cases hi'; rfl

#print axioms resetArena_noLive
#print axioms Live.resetArena
#print axioms whole_write_lasts_dead
end Ku.Event.Revised
