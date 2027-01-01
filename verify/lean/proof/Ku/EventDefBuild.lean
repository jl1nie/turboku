import Ku.EventDefParts
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def mergedGot (gs : List Judge.Got) (all : List Nat) : Judge.Got :=
  match gs with
  | [] => {sure := all}
  | a :: r => r.foldl Got.and a

theorem fold_got_loans {a : Judge.Got} {gs : List Judge.Got} {l : Loan}
    (h : l ∈ a.v.loans ∨ ∃ b ∈ gs, l ∈ b.v.loans) :
    l ∈ (gs.foldl Got.and a).v.loans := by
  induction gs generalizing a with
  | nil => simpa using h
  | cons b gs ih =>
    apply ih
    rcases h with h | ⟨d,hd,hl⟩
    · exact .inl (mem_un.mpr (.inl h))
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact .inl (mem_un.mpr (.inr hl))
      · exact .inr ⟨d,hd,hl⟩

theorem fold_got_codes {a : Judge.Got} {gs : List Judge.Got} {j : Nat}
    (h : j ∈ a.v.codes ∨ ∃ b ∈ gs, j ∈ b.v.codes) :
    j ∈ (gs.foldl Got.and a).v.codes := by
  induction gs generalizing a with
  | nil => simpa using h
  | cons b gs ih =>
    apply ih
    rcases h with h | ⟨d,hd,hl⟩
    · exact .inl (mem_un.mpr (.inl h))
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact .inl (mem_un.mpr (.inr hl))
      · exact .inr ⟨d,hd,hl⟩

theorem merged_loans {gs : List Judge.Got} {b : Judge.Got} {l : Loan}
    (hb : b ∈ gs) (hl : l ∈ b.v.loans) : l ∈ (mergedGot gs all).v.loans := by
  cases gs with
  | nil => cases hb
  | cons a gs =>
    apply fold_got_loans
    rcases List.mem_cons.mp hb with rfl | h
    · exact .inl hl
    · exact .inr ⟨b,h,hl⟩

theorem merged_codes {gs : List Judge.Got} {b : Judge.Got} {j : Nat}
    (hb : b ∈ gs) (hl : j ∈ b.v.codes) : j ∈ (mergedGot gs all).v.codes := by
  cases gs with
  | nil => cases hb
  | cons a gs =>
    apply fold_got_codes
    rcases List.mem_cons.mp hb with rfl | h
    · exact .inl hl
    · exact .inr ⟨b,h,hl⟩

theorem linked_member {vs : List Val} {ts : List Ty} {gs : List Judge.Got}
    (lenT : vs.length = ts.length) (lenG : vs.length = gs.length)
    (hv : v ∈ vs) :
    ∃ t ∈ ts, ∃ G ∈ gs, (v,t,G.v) ∈ linked vs ts gs := by
  induction vs generalizing ts gs with
  | nil => cases hv
  | cons a vs ih =>
    cases ts with
    | nil => simp at lenT
    | cons t ts =>
      cases gs with
      | nil => simp at lenG
      | cons G gs =>
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨t,by simp,G,by simp,by simp [linked_cons]⟩
        · obtain ⟨u,hu,H,hH,hm⟩ := ih (by simpa using lenT) (by simpa using lenG) hv
          exact ⟨u,by simp [hu],H,by simp [hH],by simp [linked_cons,hm]⟩

theorem fold_got_full {a : Judge.Got} {gs : List Judge.Got}
    (h : a.v.has = .full) : (gs.foldl Got.and a).v.has = .full := by
  induction gs generalizing a with
  | nil => exact h
  | cons b gs ih => exact ih rfl

theorem merged_full {gs : List Judge.Got} (h : ∀ G ∈ gs, G.v.has = .full) :
    (mergedGot gs all).v.has = .full := by
  cases gs with
  | nil => rfl
  | cons a gs => exact fold_got_full (h a (by simp))

/-- For aggregate values, each actual reference and code comes from a
carried value. The union of the actual Got metadata tells them all. -/
theorem aggregate_val {g : Call} {ρ : Env} {st : St}
    {vs : List Val} {ts : List Ty} {gs : List Judge.Got} {v : Val}
    (lenT : vs.length = ts.length) (lenG : vs.length = gs.length)
    (carry : Carried g ρ st (linked vs ts gs))
    (nonempty : v ≠ .none)
    (rv : ∀ r ∈ refs v, r ∈ refsL vs)
    (cv : ∀ k ∈ codesOf v, k ∈ codesL vs)
    (full : (mergedGot gs all).v.has = .full) :
    Val' g ρ st v (mergedGot gs all).v := by
  have getRef : ∀ r ∈ refs v, ∃ b ∈ gs, ∃ u, ∃ t, Said g ρ st u t b.v ∧ b.v.has = .full ∧ r ∈ refs u := by
    intro r hr
    obtain ⟨u,hu,hr'⟩ := refsL_mem.mp (rv r hr)
    obtain ⟨t,ht,b,hb,hm⟩ := linked_member lenT lenG hu
    obtain ⟨_,hs,hfull⟩ := carry u t b.v hm
    exact ⟨b,hb,u,t,hs,hfull,hr'⟩
  refine ⟨?_,fun _ => nonempty,?_,?_,?_⟩
  · intro e; rw [full] at e; cases e
  · intro _ r hr
    obtain ⟨b,hb,u,t,hsaid,hfull,hr'⟩ := getRef r hr
    obtain ⟨l,hl,ht⟩ := hsaid.val.loans (by intro z e; rw [hfull] at e; cases e) r hr'
    exact ⟨l,merged_loans hb hl,ht⟩
  · intro k hk
    obtain ⟨u,hu,hk'⟩ := codesL_mem.mp (cv k hk)
    obtain ⟨t,ht,b,hb,hm⟩ := linked_member lenT lenG hu
    obtain ⟨_,hsaid,hfull⟩ := carry u t b.v hm
    obtain ⟨hc,hi⟩ := hsaid.val.codes k hk'
    refine ⟨merged_codes hb hc,fun _ p hp => ?_⟩
    obtain ⟨l,hl,ht⟩ := hi (by intro z e; rw [hfull] at e; cases e) p hp
    exact ⟨l,merged_loans hb hl,ht⟩
  · intro _ r hr
    obtain ⟨b,hb,u,t,hsaid,hfull,hr'⟩ := getRef r hr
    obtain ⟨l,hl,ht,hg⟩ := hsaid.val.good (.inl hfull) r hr'
    exact ⟨l,merged_loans hb hl,ht,hg⟩

theorem linked_at {vs : List Val} {ts : List Ty} {gs : List Judge.Got} {n : Nat}
    (lenT : vs.length = ts.length) (lenG : vs.length = gs.length)
    (hv : vs[n]? = some v) (ht : ts[n]? = some t) :
    ∃ G ∈ gs, (v,t,G.v) ∈ linked vs ts gs := by
  induction n generalizing vs ts gs with
  | zero =>
    cases vs with
    | nil => simp at hv
    | cons v0 vs =>
      cases ts with
      | nil => simp at ht
      | cons t0 ts =>
        cases gs with
        | nil => simp at lenG
        | cons G gs =>
          simp at hv ht
          subst v t
          exact ⟨G,by simp,by simp [linked_cons]⟩
  | succ n ih =>
    cases vs with
    | nil => simp at hv
    | cons v0 vs =>
      cases ts with
      | nil => simp at ht
      | cons t0 ts =>
        cases gs with
        | nil => simp at lenG
        | cons G gs =>
          obtain ⟨G',hG,hm⟩ := ih (vs := vs) (ts := ts) (gs := gs)
            (by simpa using lenT) (by simpa using lenG) (by simpa using hv) (by simpa using ht)
          exact ⟨G',by simp [hG],by simp [linked_cons,hm]⟩

theorem linked_got {vs : List Val} {ts : List Ty} {gs : List Judge.Got}
    (lenT : vs.length = ts.length) (lenG : vs.length = gs.length)
    (hG : G ∈ gs) : ∃ v t, (v,t,G.v) ∈ linked vs ts gs := by
  induction gs generalizing vs ts with
  | nil => cases hG
  | cons a gs ih =>
    cases vs with
    | nil => simp at lenG
    | cons v vs =>
      cases ts with
      | nil => simp at lenT
      | cons t ts =>
        rcases List.mem_cons.mp hG with rfl | hG
        · exact ⟨v,t,by simp [linked_cons]⟩
        · obtain ⟨u,s,hm⟩ := ih (by simpa using lenT) (by simpa using lenG) hG
          exact ⟨u,s,by simp [linked_cons,hm]⟩

theorem carried_merged_full {g : Call} {ρ : Env} {st : St}
    {vs : List Val} {ts : List Ty} {gs : List Judge.Got}
    (lenT : vs.length = ts.length) (lenG : vs.length = gs.length)
    (carry : Carried g ρ st (linked vs ts gs)) :
    (mergedGot gs all).v.has = .full := by
  apply merged_full
  intro G hG
  obtain ⟨v,t,hm⟩ := linked_got lenT lenG hG
  exact (carry v t G.v hm).2.2

theorem aggregate_said {g : Call} {ρ : Env} {st : St}
    {vs : List Val} {ts : List Ty} {gs : List Judge.Got} {v : Val} {t : Ty}
    (lenT : vs.length = ts.length) (lenG : vs.length = gs.length)
    (carry : Carried g ρ st (linked vs ts gs))
    (nonempty : v ≠ .none) (rv : ∀ r ∈ refs v, r ∈ refsL vs)
    (cv : ∀ k ∈ codesOf v, k ∈ codesL vs)
    (types : ∀ u ∈ ts, views g.S.D t = false → views g.S.D u = false) :
    Said g ρ st v t (mergedGot gs all).v := by
  refine ⟨aggregate_val lenT lenG carry nonempty rv cv (carried_merged_full lenT lenG carry),?_⟩
  intro _ hv hn
  have ⟨r,hr⟩ : ∃ r, r ∈ refs v := by
    cases e : refs v with
    | nil => exact (hn e).elim
    | cons r l => exact ⟨r,by simp⟩
  obtain ⟨u,hu,hr'⟩ := refsL_mem.mp (rv r hr)
  obtain ⟨t',ht',b,hb,hm⟩ := linked_member lenT lenG hu
  obtain ⟨fit,said,_⟩ := carry u t' b.v hm
  have views := types t' ht' hv
  have shares : shares g.S.D t' = true := by
    cases h : shares g.S.D t'
    · rw [plain_no_refs fit views h] at hr'; cases hr'
    · rfl
  obtain ⟨l,hl,hn⟩ := said.node shares views (by intro e; rw [e] at hr'; cases hr')
  exact ⟨l,merged_loans hb hl,hn⟩

theorem struct_built {g : Call} {ρ : Env} {st : St}
    {vs : List Val} {gs : List Judge.Got} {i : Nat} {args : List Ty}
    (lenT : vs.length = (g.S.D.fields i args).length) (lenG : vs.length = gs.length)
    (carry : Carried g ρ st (linked vs (g.S.D.fields i args) gs)) :
    Fits g.S false g.T (.tup vs) (.struct i args) ∧
    Said g ρ st (.tup vs) (.struct i args) (mergedGot gs all).v ∧
    (mergedGot gs all).v.has = .full := by
  refine ⟨.tup lenT ?_,aggregate_said (t := .struct i args) lenT lenG carry (by simp) (by simp [refs]) (by simp [codesOf]) ?_,
    carried_merged_full lenT lenG carry⟩
  · intro n v t hv ht
    obtain ⟨G,hG,hm⟩ := linked_at lenT lenG hv ht
    exact (carry v t G.v hm).1
  · intro u hu hv
    exact some_more_event (d := Defs.deep - 1) ((some_false hv).2 u (by simpa [Defs.inside] using hu))

theorem array_built {g : Call} {ρ : Env} {st : St}
    {vs : List Val} {gs : List Judge.Got} {n : Nat} {t : Ty}
    (lenT : vs.length = n) (lenG : vs.length = gs.length)
    (carry : Carried g ρ st (linked vs (List.replicate n t) gs)) :
    Fits g.S false g.T (.tup vs) (.arr n t) ∧
    Said g ρ st (.tup vs) (.arr n t) (mergedGot gs all).v ∧
    (mergedGot gs all).v.has = .full := by
  have len : vs.length = (List.replicate n t).length := by simpa using lenT
  refine ⟨.arr lenT ?_,aggregate_said (t := .arr n t) len lenG carry (by simp) (by simp [refs]) (by simp [codesOf]) ?_,
    carried_merged_full len lenG carry⟩
  · intro v hv
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hv
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    have ht : (List.replicate n t)[i]? = some t := by simp [show i < n by omega]
    obtain ⟨G,hG,hm⟩ := linked_at len lenG hi ht
    exact (carry v t G.v hm).1
  · intro u hu hv
    have eq := (List.mem_replicate.mp hu).2
    subst u
    exact some_more_event (d := Defs.deep - 1) ((some_false hv).2 t (by simp [Defs.inside]))

theorem alt_built {g : Call} {ρ : Env} {st : St}
    {vs : List Val} {gs : List Judge.Got} {i tag : Nat} {args ts : List Ty}
    (variant : (g.S.D.variants i args)[tag]? = some ts)
    (lenT : vs.length = ts.length) (lenG : vs.length = gs.length)
    (carry : Carried g ρ st (linked vs ts gs)) :
    Fits g.S false g.T (.alt tag vs) (.enum i args) ∧
    Said g ρ st (.alt tag vs) (.enum i args) (mergedGot gs all).v ∧
    (mergedGot gs all).v.has = .full := by
  refine ⟨.alt variant lenT ?_,aggregate_said (t := .enum i args) lenT lenG carry (by simp) (by simp [refs]) (by simp [codesOf]) ?_,
    carried_merged_full lenT lenG carry⟩
  · intro n v t hv ht
    obtain ⟨G,hG,hm⟩ := linked_at lenT lenG hv ht
    exact (carry v t G.v hm).1
  · intro u hu hv
    exact some_more_event (d := Defs.deep - 1) ((some_false hv).2 u (in_variant variant hu))

theorem own_built {g : Call} {ρ : Env} {st : St}
    {vs : List Val} {gs : List Judge.Got} {i k : Nat} {args : List Ty}
    (drop : g.S.params k = [.struct i args] ∧ g.S.D.isOwn (.struct i args) = true)
    (lenT : vs.length = (g.S.D.fields i args).length) (lenG : vs.length = gs.length)
    (carry : Carried g ρ st (linked vs (g.S.D.fields i args) gs)) :
    Fits g.S false g.T (.own k vs) (.struct i args) ∧
    Said g ρ st (.own k vs) (.struct i args) (mergedGot gs all).v ∧
    (mergedGot gs all).v.has = .full := by
  refine ⟨.own drop lenT ?_,aggregate_said (t := .struct i args) lenT lenG carry (by simp) (by simp [refs]) (by simp [codesOf]) ?_,
    carried_merged_full lenT lenG carry⟩
  · intro n v t hv ht
    obtain ⟨G,hG,hm⟩ := linked_at lenT lenG hv ht
    exact (carry v t G.v hm).1
  · intro u hu hv
    exact some_more_event (d := Defs.deep - 1) ((some_false hv).2 u (by simpa [Defs.inside] using hu))

#print axioms aggregate_val
#print axioms aggregate_said
#print axioms struct_built
#print axioms array_built
#print axioms alt_built
#print axioms own_built
end Ku.Event.Revised
