import Ku.EventBegin

/-! F: transporting facts across allocation of a fresh variable. The
environment grows at its front and the memory list grows at its end. -/
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

abbrev newSt (st : St) (v : Val) : St := { st with objs := st.objs ++ [{val := v}] }
abbrev newEnv (ρ : Env) (st : St) (x : Nat) : Env := (x,st.objs.length) :: ρ

theorem new_lookup_self (ρ : Env) (st : St) (x : Nat) :
    (newEnv ρ st x).lookup x = some st.objs.length := by simp [newEnv]

theorem new_lookup_other {ρ : Env} {st : St} {x y : Nat} (h : y ≠ x) :
    (newEnv ρ st x).lookup y = ρ.lookup y := by simp [List.lookup, show (y == x) = false by simpa using h]

theorem new_lookup_forward {ρ : Env} {st : St} {x y o : Nat}
    (fresh : ρ.lookup x = none) (h : ρ.lookup y = some o) :
    (newEnv ρ st x).lookup y = some o := by
  have hn : y ≠ x := by rintro rfl; rw [fresh] at h; cases h
  rw [new_lookup_other hn, h]

theorem new_obj_old {st : St} {v : Val} {o : Nat} (h : o < st.objs.length) :
    (newSt st v).objs[o]? = st.objs[o]? := by
  simp [List.getElem?_append, h]

theorem new_obj_self (st : St) (v : Val) :
    (newSt st v).objs[st.objs.length]? = some {val := v} := by
  simp

theorem new_obj_forward {st : St} {v : Val} {o : Nat} {b : Obj}
    (h : st.objs[o]? = some b) : (newSt st v).objs[o]? = some b := by
  rw [new_obj_old (List.getElem?_eq_some_iff.mp h).1, h]

theorem new_node_back {st : St} {v : Val} {o : Nat} {b : Obj}
    (h : (newSt st v).objs[o]? = some b) (hn : b.arena.isSome = true) :
    st.objs[o]? = some b := by
  by_cases hl : o < st.objs.length
  · rwa [new_obj_old hl] at h
  · have ho := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_append, List.length_cons, List.length_nil] at ho
    have e : o = st.objs.length := by omega
    subst o
    rw [new_obj_self] at h
    cases h
    cases hn

theorem new_read {st : St} {v u : Val} {a : Base.At}
    (h : st.read a = .ok u) : (newSt st v).read a = .ok u := by
  unfold St.read at h ⊢
  simp only [bind] at h ⊢
  obtain ⟨b,hb,hu⟩ := Got.bind_ok h
  have hs : st.objs[a.o]? = some b ∧ b.live = true := by
    unfold St.obj at hb
    split at hb
    · split at hb
      · rename_i e hl; cases hb; exact ⟨e,hl⟩
      · simp at hb
    · simp at hb
  simp [St.obj, new_obj_forward hs.1, hs.2, Base.Got.bind, hu]

theorem new_is {g : Call} {ρ : Env} {st : St} {v : Val}
    {x : Nat} {l : Loc} {o : Nat} (fresh : ρ.lookup x = none)
    (h : Is g ρ st l o) : Is g (newEnv ρ st x) (newSt st v) l o := by
  cases l <;> try exact h
  · exact new_lookup_forward fresh h
  · obtain ⟨b,hb,hn⟩ := h
    exact ⟨b,new_obj_forward hb,hn⟩

theorem new_from {g : Call} {ρ : Env} {st : St} {x : Nat}
    {l : Loc} {k : Ref} (fresh : ρ.lookup x = none) (h : From g ρ l k) :
    From g (newEnv ρ st x) l k := by
  cases l <;> try exact h
  exact ⟨new_lookup_forward fresh h.1,h.2⟩

theorem new_way {g : Call} {ρ : Env} {st : St} {x : Nat}
    {l : Loan} {b : Bool} {o : Nat} {w : List Sel}
    (fresh : ρ.lookup x = none) (h : Way g ρ l b o w) :
    Way g (newEnv ρ st x) l b o w := by
  obtain ⟨k,t,r,hf,ho,hw,hs,ht,ha⟩ := h
  exact ⟨k,t,r,new_from fresh hf,ho,hw,hs,ht,ha⟩

theorem new_tells {g : Call} {ρ : Env} {st : St} {x : Nat} {l : Loan} {r : Ref}
    (fresh : ρ.lookup x = none) (h : Tells g ρ l r) :
    Tells g (newEnv ρ st x) l r :=
  ⟨new_way fresh h.1,h.2⟩

theorem new_reach_back {st : St} {v : Val} {r k : Ref}
    (h : Reach (newSt st v) r k) : Reach st r k := by
  induction h with
  | here => exact .here
  | on _ hb hn hr ih => exact .on ih (new_node_back hb hn) hn hr

theorem new_there {st : St} {v : Val} {r : Ref} (h : There st r) :
    There (newSt st v) r := by
  intro k hk
  obtain ⟨u,hu,hn,hs⟩ := h k (new_reach_back hk)
  exact ⟨u,new_read hu,hn,hs⟩

theorem new_val {g : Call} {ρ : Env} {st : St} {v u : Val} {x : Nat} {A : VF}
    (fresh : ρ.lookup x = none) (h : Val' g ρ st u A) :
    Val' g (newEnv ρ st x) (newSt st v) u A := by
  refine ⟨h.empty,h.full,?_,?_,?_⟩
  · intro r hr
    obtain ⟨l,hl,ht⟩ := h.loans r hr
    exact ⟨l,hl,new_tells fresh ht⟩
  · intro k hk
    obtain ⟨h1,h2⟩ := h.codes k hk
    exact ⟨h1,fun p hp => by
      obtain ⟨l,hl,hi⟩ := h2 p hp
      exact ⟨l,hl,new_is fresh hi⟩⟩
  · intro ha r hr
    obtain ⟨l,hl,ht,hg⟩ := h.good ha r hr
    exact ⟨l,hl,new_tells fresh ht,fun h0 => new_there (hg h0)⟩

/-- G/I: all old environment/table addresses are in old memory. Allocation
does not manufacture a new value behind a previously named address. -/
structure NewBoundary (g : Call) (ρ : Env) (st : St) : Prop where
  vars : ∀ x o, ρ.lookup x = some o → o < st.objs.length
  outs : ∀ x d k, g.outs x d k → k.o < st.objs.length
  globs : g.globs ≤ st.objs.length

theorem new_var_eq {g : Call} {ρ : Env} {st : St} {v : Val} {x y : Nat}
    (bound : NewBoundary g ρ st) (hy : y ≠ x) :
    (newSt st v).var (newEnv ρ st x) y = st.var ρ y := by
  simp only [St.var, Env.obj, new_lookup_other hy]
  cases hl : ρ.lookup y with
  | none => rfl
  | some o =>
    simp only [bind, Base.Got.bind, St.read, St.obj, new_obj_old (bound.vars y o hl)]

theorem new_out_back {g : Call} {ρ : Env} {st : St} {v u : Val}
    {x y d : Nat} (bound : NewBoundary g ρ st)
    (h : Lies g (newEnv ρ st x) (newSt st v) (.out y d) u) :
    Lies g ρ st (.out y d) u := by
  obtain ⟨k,b,hk,ho,hl,hv⟩ := h
  exact ⟨k,b,hk,by rwa [new_obj_old (bound.outs y d k hk)] at ho,hl,hv⟩

theorem new_glob_back {g : Call} {ρ : Env} {st : St} {v u : Val}
    {x n : Nat} (bound : NewBoundary g ρ st)
    (h : Lies g (newEnv ρ st x) (newSt st v) (.glob n) u) :
    Lies g ρ st (.glob n) u := by
  obtain ⟨o,b,hi,ho,hl,hv⟩ := h
  have hh : o < st.objs.length := by obtain ⟨rfl,h⟩ := hi; exact Nat.lt_of_lt_of_le h bound.globs
  exact ⟨o,b,hi,by rwa [new_obj_old hh] at ho,hl,hv⟩

theorem new_ofNode {st : St} {v : Val} {r : Ref} (h : OfNode (newSt st v) r) :
    OfNode st r := by
  obtain ⟨b,hb,hn⟩ := h
  exact ⟨b,new_node_back hb hn,hn⟩

theorem initial_val {g : Call} {ρ : Env} {st : St} {v : Val}
    (hr : refs v = []) (hc : codesOf v = []) :
    Val' g ρ st v (initialVF v) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · cases v <;> simp [initialVF]
  · cases v <;> simp [initialVF]
  · simp [hr]
  · simp [hc]
  · simp [hr]

/-- Fresh variable allocation, including the actual judge invalidation
followed by its initialization. H/I mark and number facts are Aside,
as in the E lemmas, not an assumed post-Cov. Existing names are preserved
by the allocation; the re-binding case needs a separate theorem. -/
theorem new_begin_cov {g : Call} {ρ : Env} {st : St} {x : Nat} {v : Val}
    {f f' : Fact} (hc : Cov g ρ st f) (fresh : ρ.lookup x = none)
    (hx : x < f.vs.size) (bound : NewBoundary g ρ st)
    (hr : refs v = []) (hcode : codesOf v = []) (begun : Begun x v f f')
    (aside : Aside g (newEnv ρ st x) (newSt st v) f') :
    Cov g (newEnv ρ st x) (newSt st v) f' := by
  obtain ⟨mid,hw,rfl⟩ := begun
  obtain ⟨r1,r2,r3,r4⟩ := hw.rest
  have hx' : x < mid.vs.size := by rwa [hw.size]
  have other : ∀ y, y ≠ x → ((mid.vs.setIfInBounds x (initialVF v)).getD y {}) = mid.vs.getD y {} :=
    fun y hy => by rw [getD_set, ite_eq_right (fun h => hy h.1.symm)]
  refine ⟨?_,?_,?_,?_,aside.1.marks,aside.1.made,aside.1.classes,?_,?_,aside.2,aside.1.last,?_⟩
  · intro y o hy
    simp only [Array.size_setIfInBounds, hw.size]
    by_cases h : y = x
    · simpa [h] using hx
    · rw [new_lookup_other h] at hy
      exact hc.size y o hy
  · intro y hy
    by_cases h : y = x
    · subst y
      exact ⟨st.objs.length,{val := v},new_lookup_self ρ st x,new_obj_self st v,rfl⟩
    · rw [other y h] at hy
      obtain ⟨o,b,ho,hb,hl⟩ := hc.there y (by rw [← has_of_less (hw.vs y h).1 (.inl hy)]; exact hy)
      exact ⟨o,b,new_lookup_forward fresh ho,new_obj_forward hb,hl⟩
  · intro y o b hy hb hl
    by_cases h : y = x
    · subst y
      rw [new_lookup_self] at hy; cases hy
      rw [new_obj_self] at hb; cases hb
      rw [getD_none, ite_eq_left hx']
      exact initial_val hr hcode
    · rw [new_lookup_other h] at hy
      rw [new_obj_old (bound.vars y o hy)] at hb
      rw [other y h]
      exact new_val fresh ((hw.vs y h).1.val (hc.vars y o b hy hb hl))
  · intro y d u hot hlu r hur
    obtain ⟨l,hlo,ht,hg⟩ := hc.outs y d u hot (new_out_back bound hlu) r hur
    refine ⟨l,?_,new_tells fresh ht,?_⟩
    · rcases hlo with h | ⟨A,hA,hL⟩
      · exact .inl h
      · obtain ⟨B,hB,hLess,_⟩ := hw.outs _ _ hA
        exact .inr ⟨B,hB,by rw [hLess.1]; exact hL⟩
    · intro stale old safe hg'
      apply new_there
      refine hg (by rw [← r1]; exact stale) ?_ ?_ hg'
      · intro hOld hNode
        rw [← r3]
        exact old (by rw [r2]; exact hOld) (by obtain ⟨b,hb,hn⟩ := hNode; exact ⟨b,new_obj_forward hb,hn⟩)
      · intro A w hA hn
        obtain ⟨B,hB,hLess,_⟩ := hw.outs _ _ hA
        rcases hLess.2.2 with h | ⟨w',h⟩
        · exact safe B w hB (h.trans hn)
        · exact safe B w' hB h
  · intro y l h
    obtain ⟨hy,l',hl',he⟩ := hw.flags y l h
    have hf := hc.flags y l' hl'
    rcases he with ⟨rfl,rfl⟩ | ⟨k,k',rfl,rfl,hk⟩
    · simp only [Flag, new_var_eq bound hy]
      exact hf
    · intro n hn hn0 z hz
      rw [new_var_eq bound hy] at hn
      obtain ⟨hz',hzx⟩ := hk z hz
      rw [new_var_eq bound hzx]
      exact hf n hn hn0 z hz'
  · intro l u n h hlu hot stale r hur renew
    apply new_there
    refine hc.stale l u n h (new_glob_back bound hlu) hot (by rw [← r1]; exact stale) r hur ?_
    intro old node
    have hN : OfNode (newSt st v) r := by obtain ⟨b,hb,hn⟩ := node; exact ⟨b,new_obj_forward hb,hn⟩
    rw [← r3, ← r4]
    exact renew (by rw [r2]; exact old) hN
  · rcases hw.asked with e | ⟨e,_⟩
    · rw [e]; trivial
    · rw [e]
      have h := hc.asked
      cases hq : f.asked with
      | none => trivial
      | some item =>
        obtain ⟨p,t,L⟩ := item
        rw [hq] at h
        obtain ⟨a,ha,⟨l,hl,hot,way⟩,htags⟩ := h
        exact ⟨a,ha,⟨l,hl,hot,new_way fresh way⟩,fun ht => by
          obtain ⟨u,ls,hu,hm⟩ := htags ht
          exact ⟨u,ls,new_read hu,hm⟩⟩

/-- The actual begin event for a fresh name, with an initial value that
carries no references or captured code. H/I construct the mark and number
part, and G/I justify fresh-address bounds. -/
theorem event_begin_fresh {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {v : Val} {ρ : Env} {st : St}
    {c : Cx} {g : Call} {w : W} {Q : Val × St → Prop}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .begin_ x v)
    (hc : Cov g ρ st w.f) (fresh : ρ.lookup x = none)
    (hx : x < w.f.vs.size) (bound : NewBoundary g ρ st)
    (hr : refs v = []) (hcode : codesOf v = [])
    (ok : Ok c ((beginJ x v c) w).2)
    (aside : Aside g (newEnv ρ st x) (newSt st v) ((beginJ x v c) w).2.f)
    (okClean : Ok c ((cleanJ e.gone c) ((beginJ x v c) w).2).2)
    (clean : CleanRule c rest g (newEnv ρ st x) (newSt st v) ((beginJ x v c) w).2 e.gone)
    (guard : ∀ s, GuardRule (newEnv ρ st x) s e)
    (edge : ∀ g', EdgeRule rest k e g' (newEnv ρ st x) ((cleanJ e.gone c) ((beginJ x v c) w).2).2.f Q) :
    Safe (step pr rest fuel (.ev k i ρ) st) Q := by
  rw [begin_machine hf he hw]
  have begun := (tri_begin (c := c) (f := w.f) (H := w.held) (x := x) (v := v)).spec w ⟨rfl,rfl⟩ ok
  exact done_cov (new_begin_cov hc fresh hx bound hr hcode begun.1 aside)
    okClean clean guard edge (by intro p hp; rw [hw] at hp; cases hp)

/-- Rebinding an existing name is fundamentally different: the old
address can no longer be explained by that variable's loan. This is a
property of the current Cov representation, not a counterexample to
memory safety (a bad reference need not be usable). -/
theorem rebound_tells_not {g : Call} {ρ : Env} {st : St} {x : Nat}
    {l : Loan} {r : Ref} (hl : l.loc = .var x) (old : r.o < st.objs.length) :
    ¬ Tells g (newEnv ρ st x) l r := by
  intro h
  obtain ⟨k,t,rest,hfrom,ho,_,_,_,_⟩ := h.1
  rw [hl] at hfrom
  have hlookup : (newEnv ρ st x).lookup x = some k.o := hfrom.1
  rw [new_lookup_self] at hlookup
  have hEq : st.objs.length = k.o := Option.some.inj hlookup
  omega

/-- The old object still stores a reference with the sole loan .var x.
If that object's fact retains the loan, Cov requires Tells even when
the fact has been marked bad. Thus general re-binding cannot follow
from the present Went and Cov alone. -/
theorem rebound_val_not {g : Call} {ρ : Env} {st : St} {v u : Val}
    {x : Nat} {l : Loan} {r : Ref} {A : VF}
    (hl : l.loc = .var x) (old : r.o < st.objs.length)
    (hr : r ∈ refs u) (hloans : A.loans = [l]) :
    ¬ Val' g (newEnv ρ st x) (newSt st v) u A := by
  intro h
  obtain ⟨q,hq,ht⟩ := h.loans r hr
  rw [hloans] at hq
  have he := List.mem_singleton.mp hq
  subst q
  exact rebound_tells_not hl old ht

#print axioms rebound_tells_not
#print axioms rebound_val_not

#print axioms event_begin_fresh

#print axioms new_var_eq
#print axioms new_out_back
#print axioms new_glob_back
#print axioms new_ofNode
#print axioms initial_val
#print axioms new_begin_cov

#print axioms new_lookup_self
#print axioms new_lookup_other
#print axioms new_lookup_forward
#print axioms new_obj_old
#print axioms new_obj_self
#print axioms new_obj_forward
#print axioms new_node_back
#print axioms new_read
#print axioms new_is
#print axioms new_from
#print axioms new_way
#print axioms new_tells
#print axioms new_reach_back
#print axioms new_there
#print axioms new_val
end Ku.Event
