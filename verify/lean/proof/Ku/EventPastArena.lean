import Ku.EventPastWrites
import Ku.EventArenaCommute
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2500000

theorem Live.resetArena_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {d : List Nat} {f : Fact} (h : Live S g k ρ st d) (at_ : AtCore c g ρ st f) (o : Nat) :
    Live S g k ρ (Ku.Event.Revised.resetArena st o) d := by
  have fine : Fine g.S g.T k ρ (Ku.Event.Revised.resetArena st o) :=
    ⟨kill_mem h.fine.mem,h.fine.env,h.fine.glob,h.fine.ask⟩
  refine ⟨h.toLiveBase.grown_same_env (Grown.refl _) fine rfl rfl (Settled.kill h.settled _),h.inj,?_⟩
  intro x j mx hd ho
  obtain ⟨b,hb,hl⟩ := h.alive x j mx hd ho
  refine ⟨b,?_,hl⟩
  simp [Ku.Event.Revised.resetArena,St.kill,List.getElem?_mapIdx,hb,var_no_arena_core at_ h ho hb]

/-- Killing an arena changes live bits only. An object that is still
live after the reset is exactly the old object (including its value). -/
theorem resetArena_live_back {st : St} {o i : Nat} {b : Obj}
    (hb : (resetArena st o).objs[i]? = some b) (hl : b.live = true) : st.objs[i]? = some b := by
  simp only [resetArena,St.kill,List.getElem?_mapIdx,Option.map_eq_some_iff] at hb
  obtain ⟨b0,hb0,rfl⟩ := hb
  by_cases e : b0.arena.any (· / 256 == o) = true
  · simp [e] at hl
  · simpa [e] using hb0

theorem resetArena_plain {st : St} {o i : Nat} {b : Obj}
    (hb : st.objs[i]? = some b) (plain : b.arena = none) : (resetArena st o).objs[i]? = some b := by
  simp [resetArena,St.kill,List.getElem?_mapIdx,hb,plain]

theorem resetArena_typ_core {c : Cx} {g : Call} {ρ : Env} {st : St} {o : Nat}
    (h : TypCore c g ρ st) (mem : Mem g.S g.T st) (zero : (g.T 0).node = false) : TypCore c g ρ (resetArena st o) := by
  have hm : Mem g.S g.T (resetArena st o) := kill_mem mem
  have plain : ∀ i b, st.objs[i]? = some b → (g.T i).node = false → b.arena = none := by
    intro i b hb hn
    have e := mem.node i b hb
    cases ha : b.arena with
    | none => rfl
    | some a => simp [hn,ha] at e
  refine {h with typed := ?_,full := ?_,first := ?_}
  · refine ⟨?_,hm.node,fun i b hb ht => (hm.text i b hb ht).1⟩
    intro i b hb
    simp only [resetArena,St.kill,List.getElem?_mapIdx,Option.map_eq_some_iff] at hb
    obtain ⟨b0,hb0,rfl⟩ := hb
    by_cases e : b0.arena.any (· / 256 == o) = true <;> simpa [e] using h.typed.fits i b0 hb0
  · intro i hi
    obtain ⟨b,hb,hl,hv⟩ := h.full i hi
    exact ⟨b,resetArena_plain hb (plain i b hb (h.globs i hi)),hl,hv⟩
  · obtain ⟨b,hb,hl⟩ := h.first
    have plain0 : b.arena = none := plain 0 b hb zero
    exact ⟨b,resetArena_plain hb plain0,hl⟩

theorem resetArena_tab_core {c : Cx} {g : Call} {ρ : Env} {st : St} {o : Nat}
    (h : Tab c g ρ st) : Tab c g ρ (resetArena st o) := by
  refine {h with globs := ?_,nodes := ?_}
  · intro n v hv r hr
    obtain ⟨i,b,hi,hb,hl,rfl⟩ := hv
    exact h.globs n b.val ⟨i,b,hi,resetArena_live_back hb hl,hl,rfl⟩ r hr
  · intro v hv r hr
    obtain ⟨i,b,hi,hb,hl,rfl⟩ := hv
    obtain ⟨b',hb',hn⟩ := hi
    rw [hb] at hb'; cases hb'
    have old := resetArena_live_back hb hl
    exact h.nodes b.val ⟨i,b,⟨b,old,hn⟩,old,hl,rfl⟩ r hr

/-- H's obligation only concerns the abstract fact and transported
value after the actual reset; typing, table and Live are proved here. -/
def ArenaCoreResetRule (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W)
    (o : Nat) (v : Val) (t : Ty) (A : VF) : Prop :=
  Cov g ρ st w.f → More g ρ st w.f → Said g ρ st v t A → Ok c (anew c w).2 →
    Cov g ρ (resetArena st o) (anew c w).2.f ∧
    More g ρ (resetArena st o) (anew c w).2.f ∧ Said g ρ (resetArena st o) v t A

theorem arena_reset_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {d : List Nat} {w : W} {o : Nat} {v : Val} {t : Ty} {A : VF}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (said : Said g ρ st v t A)
    (zero : (g.T 0).node = false) (rule : ArenaCoreResetRule c g ρ st w o v t A) (ok : Ok c (anew c w).2) :
    AtCore c g ρ (resetArena st o) (anew c w).2.f ∧
      Live S g k ρ (resetArena st o) d ∧ Said g ρ (resetArena st o) v t A := by
  obtain ⟨cov,more,said'⟩ := rule h.cov h.more said ok
  exact ⟨⟨cov,resetArena_typ_core h.typ live.fine.mem zero,resetArena_tab_core h.tab,more⟩,
    live.resetArena_core h o,said'⟩

theorem put_root_suffix_dead_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {a : Base.At} {d : List Nat} {t : Ty} {v u : Val} {q : Loan} {r : Found}
    {A : VF} {f f1 f2 : Fact}
    (at_ : AtCore c g ρ st f) (live : Live S g k ρ st d)
    (read : st.read a = .ok u) (root : a.way = []) (oldNonempty : u ≠ .none) (noArena : NoLiveArenaAt st a.o)
    (ready : ∀ x, ρ.lookup x = some a.o → ScalarReady (g.T a.o).ty v)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some t)
    (fit : Fits g.S false g.T v t) (way : Way g ρ q false a.o a.way)
    (apart : Apart c g ρ q (turns g.S.D t))
    (node : (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r)
    (rely : Rely c g ρ) (hq : q ∈ r.at_) (said : Said g ρ st v t A)
    (full : A.has = .full) (act : Acts c r.at_ (turns g.S.D t) f f1)
    (free : Free c q (turns g.S.D t) A.loans)
    (store : Sto c r.at_ A (putStrong r) f1 f2) (kept : Kept c q A)
    (aside : ∀ s, st.write a v = .ok s → Aside g ρ s f2)
    (more : f2.more = none) :
    ∃ s, st.write a v = .ok s ∧ AtCore c g ρ s f2 ∧ Live S g k ρ s d := by
  obtain ⟨s,hw⟩ := read_write_exists read v
  have hw0 : st.write {o := a.o} v = .ok s := by
    cases a with
    | mk o path sl since =>
      change path = [] at root
      subst path
      exact hw
  have wr : Wr c g ρ st a v s q t := by
    refine ⟨live.fine.mem,hw,?_,ty,fit,way,at_.tab,apart,node⟩
    exact whole_write_lasts_dead hw0 noArena
  have cov := put_cov_nested at_.cov wr rely hq (put_strong_spec hq) said full act free store kept (.inr ⟨u,read,oldNonempty⟩) (aside s hw)
  have typ := root_write_typ_core wr at_.typ root
  have tab := nested_write_tab wr at_.tab rely said full kept
  have live' := live.write_core at_ (live.fine.write ty (fits_relax fit) hw) hw (fun x hx _ => ready x hx)
  exact ⟨s,hw,⟨cov,typ,tab,More.none more⟩,live'⟩


#print axioms Live.resetArena_core
#print axioms resetArena_live_back
#print axioms resetArena_typ_core
#print axioms resetArena_tab_core
#print axioms arena_reset_core
#print axioms put_root_suffix_dead_core
end Ku.Event.Revised
