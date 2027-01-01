import Ku.EventPastArena
import Ku.EventPastPutLast
import Ku.EventPutRelations
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2500000

/-- The actual Judge preparation for a non-own arena is exactly anew. -/
theorem put_prep_arena {c : Cx} {r : Found} {w : W}
    (arena : arenaTy c.D r.ty = true) (notOwn : c.D.own r.ty = false) :
    putPrepW c r w = (anew c w).2 := by
  unfold putPrepW putPrepJ
  simp only [arena, ite_true]
  change ((if c.D.own r.ty then (do err "R2 what was there is lost"; anew) else anew) c w).2 = _
  rw [notOwn]
  rfl

/-- The read at the actual target is unchanged by the virtual reset
when the target object's arena is not the arena being reset. -/
theorem resetArena_read_target {st : St} {a : Base.At} {u : Val}
    (read : st.read a = .ok u)
    (plain : ∀ b, st.objs[a.o]? = some b → b.arena.any (· / 256 == a.o) = false) :
    (resetArena st a.o).read a = .ok u := by
  obtain ⟨b,hb,hl,hget⟩ := read_get read
  have hb' : (resetArena st a.o).objs[a.o]? = some b := by
    simp [resetArena,St.kill,List.getElem?_mapIdx,hb,plain b hb]
  simp [St.read,St.obj,hb',hl,bind,Got.bind,hget]

/-- The reset is a virtual decomposition of the same actual root write.
No final-state safety is assumed: H contracts only the intermediate reset,
and the existing core root-write lemma supplies the result. -/
theorem put_arena_root_suffix_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {a : Base.At} {d : List Nat} {t : Ty} {v u : Val}
    {q : Loan} {r : Found} {A : VF} {w : W} {f1 f2 : Fact}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (read : st.read a = .ok u) (root : a.way = []) (oldNonempty : u ≠ .none)
    (plain : ∀ b, st.objs[a.o]? = some b → b.arena.any (· / 256 == a.o) = false)
    (zero : (g.T 0).node = false)
    (ready : ∀ x, ρ.lookup x = some a.o → ScalarReady (g.T a.o).ty v)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some t)
    (fit : Fits g.S false g.T v t) (way : Way g ρ q false a.o a.way)
    (apart : Apart c g ρ q (turns g.S.D t))
    (node : (g.T a.o).node = true → ∀ r ∈ refs v, There (resetArena st a.o) r ∧ Firm g r)
    (rely : Rely c g ρ) (hq : q ∈ r.at_) (said : Said g ρ st v t A)
    (full : A.has = .full)
    (rule : ArenaCoreResetRule c g ρ st w a.o v t A) (ok : Ok c (anew c w).2)
    (act : Acts c r.at_ (turns g.S.D t) (anew c w).2.f f1)
    (free : Free c q (turns g.S.D t) A.loans)
    (store : Sto c r.at_ A (putStrong r) f1 f2) (kept : Kept c q A)
    (aside : ∀ s, st.write a v = .ok s → Aside g ρ s f2)
    (more : f2.more = none) :
    ∃ s, st.write a v = .ok s ∧ AtCore c g ρ s f2 ∧ Live S g k ρ s d := by
  obtain ⟨b,hb,hl,_⟩ := read_get read
  have same : st.write a v = (resetArena st a.o).write a v := by
    cases a with
    | mk o path sl since =>
      change path = [] at root
      subst path
      exact resetArena_write hb hl (plain b hb)
  obtain ⟨hAt,hLive,hSaid⟩ := arena_reset_core at_ live said zero rule ok
  obtain ⟨s,hw,hs,hlive⟩ := put_root_suffix_dead_core hAt hLive
    (resetArena_read_target read plain) root oldNonempty (resetArena_noLive st a.o)
    ready ty fit way apart node rely hq hSaid full act free store kept
    (fun s hs => aside s (same.trans hs)) more
  exact ⟨s,same.trans hw,hs,hlive⟩

#print axioms put_prep_arena
#print axioms resetArena_read_target
#print axioms put_arena_root_suffix_core
end Ku.Event.Revised
