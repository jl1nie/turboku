import Ku.EventPastControl
import Ku.EventPutRootSuffix
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Live's variable objects are non-node by the new type core, so
ordinary and arena writes preserve Live without any out-content rule. -/
theorem var_no_arena_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {d : List Nat}
    (h : AtCore c g ρ st f) (live : Live S g k ρ st d) (ho : ρ.lookup x = some o)
    (hb : st.objs[o]? = some b) : b.arena = none := by
  have hn : (g.T o).node = false := (h.typ.vars x o ho).2
  have hm := live.fine.mem.node o b hb
  cases ha : b.arena with
  | none => rfl
  | some a => simp [hn,ha] at hm

theorem Live.write_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st s : St} {d : List Nat}
    (h : Live S g k ρ st d) (at_ : AtCore c g ρ st f)
    (fine : Fine g.S g.T k ρ s) (ok : st.write a v = .ok s)
    (ready : ∀ x, ρ.lookup x = some a.o → a.way = [] → ScalarReady (g.T a.o).ty v) : Live S g k ρ s d := by
  refine ⟨h.toLiveBase.grown_same_env (Grown.refl _) fine (write_asked ok) (write_small ok) (Settled.write h.settled ok ready) (h.arenas.write ok),h.injective,?_⟩
  intro x o mine hd ho
  obtain ⟨b,hb,hl⟩ := h.alive x o mine hd ho
  exact write_plain_live ok hb (var_no_arena_core at_ h ho hb) hl

theorem Live.arena_back_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {d : List Nat}
    (h : Live S g k ρ st d) (at_ : AtCore c g ρ st f) : Live S g k ρ (st.back a since) d := by
  have fine : Fine g.S g.T k ρ (st.back a since) :=
    ⟨back_mem h.fine.mem,h.fine.env,h.fine.glob,h.fine.ask⟩
  refine ⟨h.toLiveBase.grown_same_env (Grown.refl _) fine rfl rfl (Settled.back h.settled) (h.arenas.kill _),h.injective,?_⟩
  intro x o mx hd ho
  obtain ⟨b,hb,hl⟩ := h.alive x o mx hd ho
  refine ⟨b,?_,hl⟩
  simp [St.back,St.kill,List.getElem?_mapIdx,hb,var_no_arena_core at_ h ho hb]

theorem put_nested_suffix_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {a : Base.At} {d : List Nat} {t : Ty} {v u : Val} {q : Loan} {r : Found}
    {A : VF} {f f1 f2 : Fact}
    (at_ : AtCore c g ρ st f) (live : Live S g k ρ st d)
    (read : st.read a = .ok u) (nested : a.way ≠ [])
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
  obtain ⟨s,hw,wr⟩ := Ku.Event.nested_write_wr read nested live.fine.mem ty fit way at_.tab apart node
  have cov := put_cov_nested at_.cov wr rely hq (put_strong_spec hq) said full act free store kept (.inl nested) (aside s hw)
  have typed := nested_write_typed at_.typ.typed live.fine.mem nested ty fit hw
  have typ := nested_write_typ_core wr at_.typ typed nested
  have tab := nested_write_tab wr at_.tab rely said full kept
  have live' := live.write_core at_ (live.fine.write ty (fits_relax fit) hw) hw (fun _ _ he => (nested he).elim)
  exact ⟨s,hw,⟨cov,typ,tab,More.none more⟩,live'⟩

theorem put_root_suffix_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {a : Base.At} {d : List Nat} {t : Ty} {v u : Val} {q : Loan} {r : Found}
    {A : VF} {f f1 f2 : Fact}
    (at_ : AtCore c g ρ st f) (live : Live S g k ρ st d)
    (read : st.read a = .ok u) (root : a.way = []) (oldNonempty : u ≠ .none) (noArena : NoArenaAt st a.o)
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
    exact whole_write_lasts hw0 noArena
  have cov := put_cov_nested at_.cov wr rely hq (put_strong_spec hq) said full act free store kept (.inr ⟨u,read,oldNonempty⟩) (aside s hw)
  have typ := root_write_typ_core wr at_.typ root
  have tab := nested_write_tab wr at_.tab rely said full kept
  have live' := live.write_core at_ (live.fine.write ty (fits_relax fit) hw) hw (fun x hx _ => ready x hx)
  exact ⟨s,hw,⟨cov,typ,tab,More.none more⟩,live'⟩


#print axioms var_no_arena_core
#print axioms Live.write_core
#print axioms Live.arena_back_core
#print axioms put_nested_suffix_core
#print axioms put_root_suffix_core
end Ku.Event.Revised
