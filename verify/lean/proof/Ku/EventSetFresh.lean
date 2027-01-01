import Ku.EventNew
import Ku.EventSet

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The parts of E's Acted that matter when an absent name is about to
be allocated. No old address is overwritten. -/
structure FreshMid (f f' : Fact) : Prop where
  size : f'.vs.size = f.vs.size
  vs : ∀ y, LessV (f.vs.getD y {}) (f'.vs.getD y {})
  outs : ∀ l u, (l,u) ∈ f.outs → ∃ u', (l,u') ∈ f'.outs ∧ LessV u u'
  flags : ∀ p ∈ f'.flags, p ∈ f.flags
  rest : f'.stale = f.stale ∧ f'.old = f.old ∧ f'.renew = f.renew ∧ f'.fresh = f.fresh
  asked : f'.asked = none ∨ f'.asked = f.asked

theorem fresh_mid {c : Cx} {q : Loan} {es : List Nat} {f f' : Fact}
    (h : f' = f ∨ Acted c q es f f') : FreshMid f f' := by
  rcases h with rfl | h
  · exact ⟨rfl,fun _ => LessV.refl,fun l u hu => ⟨u,hu,LessV.refl⟩,
      fun _ hp => hp,⟨rfl,rfl,rfl,rfl⟩,.inr rfl⟩
  · exact ⟨h.size,fun y => (h.vs y).1,fun l u hu => by
      obtain ⟨u',hu',hl,_⟩ := h.outs l u hu; exact ⟨u',hu',hl⟩,
      fun p hp => (h.flags p hp).1,⟨h.rest.1,h.rest.2.1,h.rest.2.2.1,h.rest.2.2.2.1⟩,
      h.asked.imp id fun h => h.1⟩

theorem new_var_forward {ρ : Env} {st : St} {u v : Val} {x y : Nat}
    (fresh : ρ.lookup x = none) (h : st.var ρ y = .ok u) :
    (newSt st v).var (newEnv ρ st x) y = .ok u := by
  obtain ⟨o,b,ho,hb,hl,hv⟩ := var_ok ρ st h
  simp [St.var,Env.obj,new_lookup_forward fresh ho,St.read,St.obj,new_obj_forward hb,hl,
    bind,Got.bind,Val.get,hv]

/-- Actual E Got2 after gets, now with a fresh destination rather than
a Wr into an existing object. It may carry arbitrary Said references
and captured code; they are transported by new_val. H/I Aside supplies
just marks/numbers/last, as throughout E. -/
theorem fresh_gets_cov {c : Cx} {g : Call} {ρ : Env} {st : St}
    {x : Nat} {v : Val} {f f' : Fact}
    (hc : Cov g ρ st f) (fresh : ρ.lookup x = none) (hx : x < f.vs.size)
    (bound : NewBoundary g ρ st)
    (got : Got2 c g ρ st x v (handTy c x) f f')
    (aside : Aside g (newEnv ρ st x) (newSt st v) f') :
    Cov g (newEnv ρ st x) (newSt st v) f' := by
  obtain ⟨mid,A,got1,ha,hsaid,hmid⟩ := got.mid
  have weak : FreshMid f mid := fresh_mid (c := c) (q := {loc := .var x})
    (es := turns c.D (handTy c x)) (hmid.imp (fun h => h.2) (fun h => h.1))
  obtain ⟨r1,r2,r3,r4⟩ := weak.rest
  obtain ⟨s1,s2,s3,s4⟩ := got1.rest
  have hx' : x < mid.vs.size := by rwa [weak.size]
  have other : ∀ y, y ≠ x → f'.vs.getD y {} = mid.vs.getD y {} := by
    intro y hy
    rw [got1.vs,getD_set,ite_eq_right (fun h => hy h.1.symm)]
  refine ⟨?_,?_,?_,?_,aside.1.marks,aside.1.made,aside.1.classes,?_,?_,aside.2,aside.1.last,?_⟩
  · intro y o hy
    rw [got1.vs,Array.size_setIfInBounds,weak.size]
    by_cases h : y = x
    · simpa [h] using hx
    · rw [new_lookup_other h] at hy
      exact hc.size y o hy
  · intro y hy
    by_cases h : y = x
    · subst y
      exact ⟨st.objs.length,{val := v},new_lookup_self ρ st x,new_obj_self st v,rfl⟩
    · rw [other y h] at hy
      obtain ⟨o,b,ho,hb,hl⟩ := hc.there y (by rw [← has_of_less (weak.vs y) (.inl hy)]; exact hy)
      exact ⟨o,b,new_lookup_forward fresh ho,new_obj_forward hb,hl⟩
  · intro y o b hy hb hl
    by_cases h : y = x
    · subst y
      rw [new_lookup_self] at hy; cases hy
      rw [new_obj_self] at hb; cases hb
      rw [got1.vs,getD_none,ite_eq_left hx']
      exact new_val fresh hsaid.val
    · rw [new_lookup_other h] at hy
      rw [new_obj_old (bound.vars y o hy)] at hb
      rw [other y h]
      exact new_val fresh ((weak.vs y).val (hc.vars y o b hy hb hl))
  · intro y d u hot hlu r hur
    obtain ⟨l,hlo,ht,hg⟩ := hc.outs y d u hot (new_out_back bound hlu) r hur
    refine ⟨l,?_,new_tells fresh ht,?_⟩
    · rcases hlo with h | ⟨B,hB,hL⟩
      · exact .inl h
      · obtain ⟨B',hB',hLess⟩ := weak.outs _ _ hB
        exact .inr ⟨B',by rw [got1.outs]; exact hB',by rw [hLess.1]; exact hL⟩
    · intro stale old safe hg'
      apply new_there
      refine hg (by rw [← r1,← s1]; exact stale) ?_ ?_ hg'
      · intro hOld hNode
        rw [← r3,← s3]
        exact old (by rw [s2,r2]; exact hOld) (by obtain ⟨b,hb,hn⟩ := hNode; exact ⟨b,new_obj_forward hb,hn⟩)
      · intro B z hB hn
        obtain ⟨B',hB',hLess⟩ := weak.outs _ _ hB
        have hB'' : (.out y d,B') ∈ f'.outs := by rw [got1.outs]; exact hB'
        rcases hLess.2.2 with h | ⟨z',h⟩
        · exact safe B' z hB'' (h.trans hn)
        · exact safe B' z' hB'' h
  · intro y l hp
    obtain ⟨hp',hy⟩ := got1.flags (y,l) hp
    have hflag := hc.flags y l (weak.flags _ hp')
    cases l with
    | none =>
      simp only [Flag,new_var_eq bound hy]
      exact hflag
    | some k =>
      intro n hn hn0 z hz
      rw [new_var_eq bound hy] at hn
      obtain ⟨u,hu,hne⟩ := hflag n hn hn0 z hz
      exact ⟨u,new_var_forward fresh hu,hne⟩
  · intro l u n h hlu hot stale r hur renew
    apply new_there
    refine hc.stale l u n h (new_glob_back bound hlu) hot (by rw [← r1,← s1]; exact stale) r hur ?_
    intro old node
    have hN : OfNode (newSt st v) r := by obtain ⟨b,hb,hn⟩ := node; exact ⟨b,new_obj_forward hb,hn⟩
    rw [← r3,← r4,← s3,← s4]
    exact renew (by rw [s2,r2]; exact old) hN
  · rcases got1.asked with e | ⟨e,_⟩
    · rw [e]; trivial
    · rw [e]
      rcases weak.asked with e' | e'
      · rw [e']; trivial
      · rw [e']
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

/-- Fresh Base.set matches actual Judge.gets, even for reference values
that are already Said in old memory. Pending-node initialization remains
separate, since Said cannot describe it. -/
theorem set_fresh_cov {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Ku.Judge.Got}
    (hc : Cov g ρ st w.f) (hD : g.S.D = c.D)
    (fresh : ρ.lookup x = none) (hx : x < w.f.vs.size)
    (bound : NewBoundary g ρ st)
    (hf : Fits g.S false g.T v (handTy c x))
    (hval : Said g ρ st v (handTy c x) G.v)
    (hfull : G.v.has = .full)
    (ok : Ok c (gets x G c w).2)
    (aside : Aside g (newEnv ρ st x) (newSt st v) (gets x G c w).2.f) :
    Safe (Base.set st ρ x v) fun (s,r) =>
      Cov g r s (gets x G c w).2.f := by
  have hgot := (tri_gets_f hD hf hval hfull (f := w.f) (y := x)).spec w rfl ok
  simp only [Base.set,fresh]
  exact fresh_gets_cov hc fresh hx bound hgot aside

/-- G/H/I conditions for a general assignment destination, including
an unallocated fresh name. Aside refers only to the mark/number fields. -/
structure SetRule (c : Cx) (g : Call) (ρ : Env) (st : St)
    (w : W) (x : Nat) (v : Val) (G : Ku.Judge.Got) : Prop where
  dest : SetDestination c g ρ st x ∨
    (ρ.lookup x = none ∧ x < w.f.vs.size ∧ NewBoundary g ρ st ∧ g.S.D = c.D)
  aside : ∀ s r, Base.set st ρ x v = .ok (s,r) → Aside g r s (gets x G c w).2.f

theorem set_cov {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Ku.Judge.Got}
    (hc : Cov g ρ st w.f) (rule : SetRule c g ρ st w x v G)
    (hf : Fits g.S false g.T v (handTy c x))
    (hval : Said g ρ st v (handTy c x) G.v) (hfull : G.v.has = .full)
    (ok : Ok c (gets x G c w).2) :
    Safe (Base.set st ρ x v) fun (s,r) => Cov g r s (gets x G c w).2.f := by
  rcases rule.dest with existing | ⟨fresh,hx,bound,hD⟩
  · exact (set_existing_cov hc existing hf hval hfull ok (fun s h => rule.aside s ρ h)).map
      fun (_,r) ⟨hr,_,hc'⟩ => by rw [hr]; exact hc'
  · exact set_fresh_cov hc hD fresh hx bound hf hval hfull ok
      (rule.aside (newSt st v) (newEnv ρ st x) (by simp [Base.set,fresh,new]))

#print axioms set_cov
#print axioms fresh_mid
#print axioms new_var_forward
#print axioms fresh_gets_cov
#print axioms set_fresh_cov
end Ku.Event
