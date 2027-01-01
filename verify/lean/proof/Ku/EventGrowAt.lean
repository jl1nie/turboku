import Ku.EventAllocatePending
import Ku.EventCore
import Ku.EventNew
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem grown_spot {g : Call} {U : Objs} {l : Loc} {k : Ref} (key : U k.o = g.T k.o) (h : Spot g l k) : Spot {g with T := U} l k := by
  cases l <;> simpa only [Spot,key] using h

theorem grown_near {g : Call} {U : Objs} {a : Loan} {k : Ref} (key : U k.o = g.T k.o) (h : Near g a k) : Near {g with T := U} a k := by
  obtain ⟨⟨r, t, w, h1, h2, h3, h4, h5, h6⟩, h7⟩ := h
  refine ⟨⟨r, t, w, ?_, h2, h3, h4, by simpa only [key] using h5, h6⟩, h7⟩
  have key' : U r.o = g.T r.o := by rw [h2, key]
  cases e : a.loc <;> simpa only [Start, e, key'] using h1

theorem grown_byOther {g : Call} {U : Objs} {x d : Nat} {l : Loc} {k : Ref} (key : U k.o = g.T k.o) (h : ByOther g x d l k) :
    ByOther {g with T := U} x d l k := have ⟨a, h1, h2, h3⟩ := h; ⟨a, h1, h2, grown_near key h3⟩

theorem grown_tells {g : Call} {ρ : Env} {U : Objs} {r : Ref} {l : Loan}
    (le : Objs.le g.T U) (bound : r.o < g.T.n) (h : Tells g ρ l r) :
    Tells {g with T := U} ρ l r := by
  obtain ⟨⟨k,t,rest,hf,ho,hw,hs,ht,ha⟩,h2,h3⟩ := h
  have key : U k.o = g.T k.o := le.2 _ (by rwa [ho])
  have key' := le.2 _ bound
  have hfrom : From {g with T := U} ρ l.loc k := by
    cases hloc : l.loc <;> simp only [From,hloc,Firm,key] at hf ⊢ <;>
      first | exact hf | exact hf.imp id fun ⟨l,a,b,s,d⟩ => ⟨l,grown_byOther key a,b,grown_spot key s,d⟩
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
    cases hloc : l.loc <;> simp only [From,hloc,Firm,key] at hf ⊢ <;>
      first | exact hf | exact hf.imp id fun ⟨l,a,b,s,d⟩ => ⟨l,grown_byOther key a,b,grown_spot key s,d⟩
  exact ⟨k,t,rest,hfrom,ho,hw,hs,by simpa only [key'] using ht,ha⟩

theorem grown_since {g : Call} {U : Objs} {ρ : Env} {st : St} {O : List (Loc × VF)}
    (le : Objs.le g.T U) (mem : Mem g.S g.T st) (h : Since g ρ st O) : Since {g with T := U} ρ st O := by
  refine ⟨fun o b0 h0 h1 h2 => ?_,fun r hr => ?_,h.size⟩
  · obtain ⟨b,h3,h4,h5,h6,h7,h8⟩ := h.old o b0 h0 h1 h2
    refine ⟨b,h3,h4,h5,h6,h7,fun p r hr => ?_⟩
    have bound := fits_refs_bounds (mem.fits o b h3) (have ⟨u,e1,_,e2⟩ := hr; refs_down e1 e2)
    have fast : Fast g st r → Fast {g with T := U} st r := .imp (fun e => by show (U r.o).node = true; rw [le.2 _ bound]; exact e) (.imp (grown_firm le bound).mpr id)
    exact (h8 p r hr).imp id (.imp (.imp id fast)
      fun ⟨l,m,k1,k2,k3,k4,k5⟩ => ⟨l,m,k1,by cases l <;> exact k2,grown_tells le bound k3,k4,k5.imp fast (.imp id fun h e e' => h e (e'.imp id (grown_firm le bound).mp))⟩)
  · obtain ⟨h1,h2,h3,h4⟩ := h.safe r hr
    obtain ⟨b,h5,_⟩ := leads_iff.mp h4
    have bound : r.o < g.T.n := by rw [← mem.size]; exact (List.getElem?_eq_some_iff.mp h5).1
    exact ⟨h1,h2,by show (U r.o).node = false; rw [le.2 _ bound]; exact h3,h4⟩

theorem grown_cov {g : Call} {U : Objs} {ρ : Env} {st : St} {f : Fact}
    (le : Objs.le g.T U) (mem : Mem g.S g.T st) (h : Cov g ρ st f)
    (asked : ∀ p a, st.asked = some (p,a) → a.o < g.T.n)
    (aside : Aside {g with T := U} ρ st f) : Cov {g with T := U} ρ st f := by
  refine ⟨h.size,h.there,?_,?_,aside.1.marks,aside.1.made,aside.1.classes,h.flags,h.stale,aside.2,aside.1.last,?_,grown_since le mem h.since⟩
  · intro x o b hx hb hl
    exact grown_val le (mem.fits o b hb) (h.vars x o b hx hb hl)
  · intro x d v hx hv r hr
    obtain ⟨k,b,hk,hb,hl,hv'⟩ := hv
    have bound := fits_refs_bounds (mem.fits k.o b hb) (refs_of hv' _ hr)
    have ⟨a,ha,ht,hg⟩ := h.outs x d v hx ⟨k,b,hk,hb,hl,hv'⟩ r hr
    exact ⟨a,ha,grown_tells le bound ht,fun stale old hot => hg stale old (hot.imp id (grown_firm le bound).mp)⟩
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
  refine ⟨h.mine,h.inner,h.hot,h.asks,h.D,?_,?_,h.full,h.first,?_,h.rooms,kinds,?_,h.outs⟩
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
  refine ⟨?_,?_,h.only,h.onlyN, h.far⟩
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

end Ku.Event.Revised
