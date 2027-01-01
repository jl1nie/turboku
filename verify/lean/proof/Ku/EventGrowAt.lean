import Ku.EventCLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem grown_tells {g : Call} {ρ : Env} {U : Objs} {r : Ref} {l : Loan}
    (le : Objs.le g.T U) (bound : r.o < g.T.n) (h : Tells g ρ l r) :
    Tells {g with T := U} ρ l r := by
  obtain ⟨⟨k,t,rest,hf,ho,hw,hs,ht,ha⟩,h2,h3⟩ := h
  have key : U k.o = g.T k.o := le.2 _ (by rwa [ho])
  have key' := le.2 _ bound
  have hfrom : From {g with T := U} ρ l.loc k := by
    cases hloc : l.loc <;> simp only [From,hloc,Firm,key] at hf ⊢ <;> exact hf
  exact ⟨⟨k,t,rest,hfrom,ho,hw,hs,by simpa only [key'] using ht,ha⟩,h2,h3⟩

theorem grown_firm {g : Call} {U : Objs} {r : Ref}
    (le : Objs.le g.T U) (bound : r.o < g.T.n) :
    Firm {g with T := U} r ↔ Firm g r := by simp only [Firm,le.2 _ bound]

theorem grown_is {g : Call} {U : Objs} {ρ : Env} {st : St} {o : Nat} {l : Loc}
    (le : Objs.le g.T U) (bound : o < g.T.n) (h : Is g ρ st l o) :
    Is {g with T := U} ρ st l o := by
  cases l <;> try exact h
  simpa only [Is, le.2 _ bound] using h

theorem fits_codes_bounds {S : World} {H : Bool} {T : Objs} {v : Val} {t : Ty}
    {k : Nat × List (Nat × Nat)} {p : Nat × Nat}
    (h : Fits S H T v t) (hr : k ∈ codesOf v) (hp : p ∈ k.2) : p.2 < T.n := by
  induction h with
  | tup h1 _ ih =>
    obtain ⟨n,v,t,g1,g2,_,g4⟩ := codesL_at h1 (by simpa only [codesOf] using hr)
    exact ih n v t g1 g2 g4
  | own _ h1 _ ih =>
    obtain ⟨n,v,t,g1,g2,_,g4⟩ := codesL_at h1 (by simpa only [codesOf] using hr)
    exact ih n v t g1 g2 g4
  | alt _ h1 _ ih =>
    obtain ⟨n,v,t,g1,g2,_,g4⟩ := codesL_at h1 (by simpa only [codesOf] using hr)
    exact ih n v t g1 g2 g4
  | arr _ _ ih =>
    obtain ⟨v,hv,hr⟩ := codesL_mem.mp (by simpa only [codesOf] using hr)
    exact ih v hv hr
  | list _ _ _ ih =>
    obtain ⟨v,hv,hr⟩ := codesL_mem.mp (by simpa only [codesOf] using hr)
    obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp hv
    exact ih n v (.inl (by rintro rfl; cases hr)) hn hr
  | code _ _ _ hc _ =>
    simp only [codesOf,List.mem_singleton] at hr
    subst k
    exact (hc p.1 p.2 hp).1
  | _ => simp [codesOf] at hr

theorem grown_val {g : Call} {U : Objs} {ρ : Env} {st : St} {v : Val} {A : VF} {t : Ty}
    (le : Objs.le g.T U) (fit : Fits g.S true g.T v t) (h : Val' g ρ st v A) :
    Val' {g with T := U} ρ st v A := by
  refine ⟨h.empty,h.full,?_,?_,?_⟩
  · intro nb r hr
    obtain ⟨l,hl,ht⟩ := h.loans nb r hr
    exact ⟨l,hl,grown_tells le (fits_refs_bounds fit hr) ht⟩
  · intro k hk
    obtain ⟨hc,hi⟩ := h.codes k hk
    refine ⟨hc,fun nb p hp => ?_⟩
    obtain ⟨l,hl,hi⟩ := hi nb p hp
    exact ⟨l,hl,grown_is le (fits_codes_bounds fit hk hp) hi⟩
  · intro ha r hr
    obtain ⟨l,hl,ht,hg⟩ := h.good ha r hr
    exact ⟨l,hl,grown_tells le (fits_refs_bounds fit hr) ht,fun h => hg (h.imp id (grown_firm le (fits_refs_bounds fit hr)).mp)⟩

theorem grown_way {g : Call} {ρ : Env} {U : Objs} {l : Loan} {b : Bool} {o : Nat} {w : List Sel}
    (le : Objs.le g.T U) (bound : o < g.T.n) (h : Way g ρ l b o w) :
    Way {g with T := U} ρ l b o w := by
  obtain ⟨k,t,rest,hf,ho,hw,hs,ht,ha⟩ := h
  have key : U k.o = g.T k.o := le.2 _ (by rwa [ho])
  have key' := le.2 _ bound
  have hfrom : From {g with T := U} ρ l.loc k := by
    cases hloc : l.loc <;> simp only [From,hloc,Firm,key] at hf ⊢ <;> exact hf
  exact ⟨k,t,rest,hfrom,ho,hw,hs,by simpa only [key'] using ht,ha⟩

theorem grown_cov {g : Call} {U : Objs} {ρ : Env} {st : St} {f : Fact}
    (le : Objs.le g.T U) (mem : Mem g.S g.T st) (h : Cov g ρ st f)
    (asked : ∀ p a, st.asked = some (p,a) → a.o < g.T.n)
    (aside : Aside {g with T := U} ρ st f) : Cov {g with T := U} ρ st f := by
  refine ⟨h.size,h.there,?_,?_,aside.1.marks,aside.1.made,aside.1.classes,h.flags,h.stale,aside.2,aside.1.last,?_⟩
  · intro x o b hx hb hl
    exact grown_val le (mem.fits o b hb) (h.vars x o b hx hb hl)
  · intro x d v hx hv r hr
    obtain ⟨k,b,hk,hb,hl,hv'⟩ := hv
    have bound := fits_refs_bounds (mem.fits k.o b hb) (refs_of hv' _ hr)
    have ⟨a,ha,ht,hg⟩ := h.outs x d v hx ⟨k,b,hk,hb,hl,hv'⟩ r hr
    exact ⟨a,ha,grown_tells le bound ht,fun stale old safe hot => hg stale old safe (hot.imp id (grown_firm le bound).mp)⟩
  · have hh := h.asked
    cases hf : f.asked with
    | none => trivial
    | some z =>
      obtain ⟨p,ts,L⟩ := z
      rw [hf] at hh
      obtain ⟨a,ha,⟨l,hl,hhot,hw⟩,ht⟩ := hh
      exact ⟨a,ha,⟨l,hl,hhot,grown_way le (asked p a ha) hw⟩,ht⟩

theorem grown_typ {c : Cx} {g : Call} {U : Objs} {ρ : Env} {st : St}
    (le : Objs.le g.T U) (mem : Mem g.S g.T st) (h : Typ c g ρ st)
    (bound : NewBoundary g ρ st)
    (kinds : ∀ o, (U o).text = true → (U o).node = false) :
    Typ c {g with T := U} ρ st := by
  refine ⟨h.mine,h.inner,h.hot,h.D,?_,?_,h.full,h.first,?_,kinds,?_,h.outs⟩
  · refine ⟨?_,?_,?_⟩
    · intro o b hb
      rcases h.typed.fits o b hb with hv | hv
      · exact .inl hv
      · have ho := (List.getElem?_eq_some_iff.mp hb).1
        rw [mem.size] at ho
        exact .inr (by rw [show U o = g.T o from le.2 o ho]; exact fits_le le hv)
    · intro o b hb
      have ho := (List.getElem?_eq_some_iff.mp hb).1
      rw [mem.size] at ho
      change (U o).node = true ↔ b.arena.isSome = true
      rw [le.2 o ho]; exact h.typed.node o b hb
    · intro o b hb ht
      have ho := (List.getElem?_eq_some_iff.mp hb).1
      rw [mem.size] at ho
      change (U o).text = true at ht
      rw [le.2 o ho] at ht
      obtain ⟨n,hn⟩ := h.typed.text o b hb ht
      exact ⟨n,by change (U o).ty = _; rw [le.2 o ho,hn]⟩
  · intro x o ho
    have hb := bound.vars x o ho
    rw [mem.size] at hb
    change (U o).ty = _ ∧ (U o).node = false
    rw [le.2 o hb]; exact h.vars x o ho
  · intro n h0 hn
    have hb : n < g.T.n := by rw [← mem.size]; exact Nat.lt_of_lt_of_le hn bound.globs
    change (U n).ty = _
    rw [le.2 n hb]; exact h.globTy n h0 hn
  · intro n hn
    have hb : n < g.T.n := by rw [← mem.size]; exact Nat.lt_of_lt_of_le hn bound.globs
    change (U n).node = false
    rw [le.2 n hb]; exact h.globs n hn

theorem grown_tab {c : Cx} {g : Call} {U : Objs} {ρ : Env} {st : St}
    (le : Objs.le g.T U) (mem : Mem g.S g.T st) (h : Tab c g ρ st) :
    Tab c {g with T := U} ρ st := by
  refine ⟨?_,?_,h.only,h.onlyN⟩
  · intro n v hv r hr
    obtain ⟨o,b,hi,hb,hl,rfl⟩ := hv
    obtain ⟨l,hl',ht⟩ := h.globs n b.val ⟨o,b,hi,hb,hl,rfl⟩ r hr
    exact ⟨l,hl',grown_tells le (fits_refs_bounds (mem.fits o b hb) hr) ht⟩
  · intro v hv r hr
    obtain ⟨o,b,hi,hb,hl,rfl⟩ := hv
    obtain ⟨l,hl',ht⟩ := h.nodes b.val ⟨o,b,hi,hb,hl,rfl⟩ r hr
    exact ⟨l,hl',grown_tells le (fits_refs_bounds (mem.fits o b hb) hr) ht⟩

theorem grown_at {c : Cx} {g : Call} {U : Objs} {ρ : Env} {st : St} {f : Fact}
    (le : Objs.le g.T U) (mem : Mem g.S g.T st) (h : At c g ρ st f)
    (bound : NewBoundary g ρ st)
    (asked : ∀ p a, st.asked = some (p,a) → a.o < g.T.n)
    (kinds : ∀ o, (U o).text = true → (U o).node = false)
    (aside : Aside {g with T := U} ρ st f) : At c {g with T := U} ρ st f :=
  ⟨grown_cov le mem h.cov asked aside,grown_typ le mem h.typ bound kinds,grown_tab le mem h.tab⟩

theorem push_kinds {c : Cx} {g : Call} {ρ : Env} {st : St}
    (h : Typ c g ρ st) (slot : Is_) (kind : slot.text = true → slot.node = false) :
    ∀ o, (g.T.push slot o).text = true → (g.T.push slot o).node = false := by
  intro o ht
  simp only [Objs.push] at ht ⊢
  by_cases e : o = g.T.n
  · simp only [e,ite_true] at ht ⊢
    exact kind ht
  · simp only [e,ite_false] at ht ⊢
    exact h.text o ht

/-- Allocation C and E now use one and the same pushed table. The only
additional assumptions are the old address / asked bounds and H/I Aside. -/
theorem new_part_grown_at {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {w : W} {t : Ty}
    (h : At c g ρ st w.f) (fine : Fine g.S g.T k ρ st)
    (bound : NewBoundary g ρ st)
    (asked : ∀ p a, st.asked = some (p,a) → a.o < g.T.n)
    (asideOld : Aside {g with T := g.T.push ⟨t,true,false⟩} ρ st w.f)
    (asideNew : Aside {g with T := g.T.push ⟨t,true,false⟩} ρ (pendingSt st) (part .new false c w).2.f) :
    let g' := {g with T := g.T.push ⟨t,true,false⟩}
    Grown g g' ∧ At c g' ρ (pendingSt st) (part .new false c w).2.f ∧
      Fine g'.S g'.T k ρ (pendingSt st) ∧ Fits g'.S false g'.T (pendingVal st) (.ref t) := by
  let U := g.T.push ⟨t,true,false⟩
  have le : Objs.le g.T U := Objs.le_push
  have kind : U st.objs.length = ⟨t,true,false⟩ := by
    rw [fine.mem.size]; simp [U,Objs.push]
  have pos : st.objs.length < U.n := by
    rw [fine.mem.size]; simp [U,Objs.push]
  have old := grown_at le fine.mem h bound asked (push_kinds h.typ _ (by simp)) asideOld
  have atNew := new_part_at old ⟨bound.vars,bound.outs,bound.globs⟩ (by rw [kind]) (oldRefBounds_of_mem fine.mem) asideNew
  have memNew : Mem g.S U (pendingSt st) := mem_push fine.mem (.none rfl) (by simp) (by simp) rfl
  have fineNew : Fine g.S U k ρ (pendingSt st) :=
    ⟨memNew,fine.env.le le,fine.glob.le le,fine.ask.le le⟩
  exact ⟨⟨U,rfl,le⟩,atNew,fineNew,.shared pos (by rw [kind]) (by rw [kind])⟩

#print axioms grown_val
#print axioms grown_at
#print axioms new_part_grown_at
end Ku.Event.Revised
