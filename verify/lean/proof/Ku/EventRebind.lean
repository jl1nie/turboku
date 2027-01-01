import Ku.EventNew
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem new_from_other {g : Call} {ρ : Env} {st : St} {x : Nat} {l : Loc} {r : Ref}
    (off : l ≠ .var x) (h : From g ρ l r) : From g (newEnv ρ st x) l r := by
  cases l <;> try exact h
  refine ⟨?_,h.2⟩
  rw [new_lookup_other (fun e => off (congrArg Loc.var e))]
  exact h.1

theorem new_way_other {g : Call} {ρ : Env} {st : St} {x : Nat} {l : Loan} {b : Bool} {o : Nat} {w : List Sel}
    (off : l.loc ≠ .var x) (h : Way g ρ l b o w) : Way g (newEnv ρ st x) l b o w := by
  obtain ⟨k,t,r,hf,ho,hw,hs,ht,ha⟩ := h
  exact ⟨k,t,r,new_from_other off hf,ho,hw,hs,ht,ha⟩

theorem new_tells_other {g : Call} {ρ : Env} {st : St} {x : Nat} {l : Loan} {r : Ref}
    (off : l.loc ≠ .var x) (h : Tells g ρ l r) : Tells g (newEnv ρ st x) l r :=
  ⟨new_way_other off h.1,h.2⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- I: the next allocation has its declared type in the grown table.
The slot is neither a text object nor an arena node. -/
structure NewSlot (c : Cx) (g : Call) (st : St) (x : Nat) (v : Val) : Prop where
  ty : (g.T st.objs.length).ty = c.f.types.getD x .void
  node : (g.T st.objs.length).node = false
  text : (g.T st.objs.length).text = false
  fit : v ≠ .none → Fits g.S false g.T v (g.T st.objs.length).ty

theorem new_obj_cases {st : St} {v : Val} {o : Nat} {b : Obj}
    (h : (newSt st v).objs[o]? = some b) :
    (o < st.objs.length ∧ st.objs[o]? = some b) ∨
      (o = st.objs.length ∧ b = {val := v}) := by
  by_cases ho : o < st.objs.length
  · exact .inl ⟨ho,by rwa [new_obj_old ho] at h⟩
  · have hh := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    have e : o = st.objs.length := by omega
    subst o
    rw [new_obj_self] at h
    cases h
    exact .inr ⟨rfl,rfl⟩

theorem new_typ {c : Cx} {g : Call} {ρ : Env} {st : St} {x : Nat} {v : Val}
    (ht : Typ c g ρ st) (bound : NewBoundary g ρ st) (slot : NewSlot c g st x v) :
    Typ c g (newEnv ρ st x) (newSt st v) := by
  refine ⟨ht.mine,ht.inner,ht.hot,ht.asks,ht.D,?_,?_,?_,?_,ht.globTy,ht.rooms,ht.text,ht.globs,?_⟩
  · refine ⟨?_,?_,?_⟩
    · intro o b hb
      rcases new_obj_cases hb with ⟨_,hb0⟩ | ⟨rfl,rfl⟩
      · exact ht.typed.fits o b hb0
      · by_cases h : v = .none
        · exact .inl h
        · exact .inr (slot.fit h)
    · intro o b hb
      rcases new_obj_cases hb with ⟨_,hb0⟩ | ⟨rfl,rfl⟩
      · exact ht.typed.node o b hb0
      · simp [slot.node]
    · intro o b hb hen
      rcases new_obj_cases hb with ⟨_,hb0⟩ | ⟨rfl,rfl⟩
      · exact ht.typed.text o b hb0 hen
      · rw [slot.text] at hen; cases hen
  · intro y o hy
    by_cases eq : y = x
    · subst y
      rw [new_lookup_self] at hy
      cases hy
      exact ⟨slot.ty,slot.node⟩
    · rw [new_lookup_other eq] at hy
      exact ht.vars y o hy
  · intro n hn
    obtain ⟨b,hb,hl,hv⟩ := ht.full n hn
    exact ⟨b,new_obj_forward hb,hl,hv⟩
  · obtain ⟨b,hb,hl⟩ := ht.first
    exact ⟨b,new_obj_forward hb,hl⟩
  · intro y d u hu hn r hr node
    rcases hu with h | ⟨y',d',n,he,hf,h⟩
    · exact ht.outs y d u (.inl (new_out_back bound h)) hn r hr (new_ofNode node)
    · exact ht.outs y d u (.inr ⟨y',d',n,he,hf,new_glob_back bound h⟩) hn r hr (new_ofNode node)

theorem new_tab {c : Cx} {g : Call} {ρ : Env} {st : St} {x : Nat} {v : Val}
    (ht : Tab c g ρ st) (bound : NewBoundary g ρ st) :
    Tab c g (newEnv ρ st x) (newSt st v) := by
  refine ⟨?_,?_,ht.only,ht.onlyN, ht.far⟩
  · intro n u hu r hr
    obtain ⟨l,hl,hh⟩ := ht.globs n u (new_glob_back bound hu) r hr
    have off : l.loc ≠ .var x := by
      intro he
      have ht := ht.only n l hl
      rw [he] at ht; exact ht
    exact ⟨l,hl,new_tells_other off hh⟩
  · intro u hu r hr
    obtain ⟨o,b,⟨b',hb',ha⟩,hb,hl,rfl⟩ := hu
    rw [hb'] at hb; cases hb
    have old := new_node_back hb' ha
    obtain ⟨l,hl',hh⟩ := ht.nodes b.val ⟨o,b,⟨b,old,ha⟩,old,hl,rfl⟩ r hr
    have off : l.loc ≠ .var x := by
      intro he
      have ht := ht.onlyN l hl'
      rw [he] at ht; exact ht
    exact ⟨l,hl',new_tells_other off hh⟩

end Ku.Event.Revised
