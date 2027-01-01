import Ku.EventNew
import Ku.EventCarry
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem new_is_other {g : Call} {ρ : Env} {st : St} {v : Val} {x : Nat} {l : Loc} {o : Nat}
    (off : l ≠ .var x) (h : Is g ρ st l o) : Is g (newEnv ρ st x) (newSt st v) l o := by
  cases l <;> try exact h
  · change (newEnv ρ st x).lookup _ = some o
    rw [new_lookup_other (fun e => off (congrArg Loc.var e))]
    exact h
  · obtain ⟨b,hb,hn⟩ := h
    exact ⟨b,new_obj_forward hb,hn⟩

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

theorem live_or_bad {g : Call} {ρ : Env} {st : St} {v : Val} {A : VF}
    (h : Val' g ρ st v A) (hn : v ≠ .none) (nb : ∀ w, A.has ≠ .bad w) :
    A.has = .full ∨ A.has = .maybe := by
  cases he : A.has
  · exact (hn (h.empty he)).elim
  · exact .inl rfl
  · exact .inr rfl
  · exact (nb _ he).elim

/-- The weakened Val' is crucial: a bad value needs neither a Tells
witness nor a captured-variable witness. For live/maybe values Went
gives Off. A none value has no reference and no code. -/
theorem new_val_off {g : Call} {ρ : Env} {st : St} {v u : Val} {x : Nat} {A : VF}
    (h : Val' g ρ st u A)
    (off : A.has = .full ∨ A.has = .maybe → Off x A.loans) :
    Val' g (newEnv ρ st x) (newSt st v) u A := by
  refine ⟨h.empty,h.full,?_,?_,?_⟩
  · intro nb r hr
    have hn : u ≠ .none := by intro e; simp [e,refs] at hr
    obtain ⟨l,hl,ht⟩ := h.loans nb r hr
    exact ⟨l,hl,new_tells_other (off (live_or_bad h hn nb) l hl) ht⟩
  · intro k hk
    obtain ⟨h1,h2⟩ := h.codes k hk
    refine ⟨h1,fun nb p hp => ?_⟩
    have hn : u ≠ .none := by intro e; simp [e,codesOf] at hk
    obtain ⟨l,hl,hi⟩ := h2 nb p hp
    exact ⟨l,hl,new_is_other (off (live_or_bad h hn nb) l hl) hi⟩
  · intro e r hr
    obtain ⟨l,hl,ht,hg⟩ := h.good e r hr
    exact ⟨l,hl,new_tells_other (off e l hl) ht,fun h0 => new_there (hg h0)⟩

/-- G: no caller-owned outgoing fact uses the callee's rebinding name.
Unlike variable Val', Cov.outs still requires structural Tells for bad
out facts, so this lifetime boundary is stated explicitly. -/
def OutOff (x : Nat) (f : Fact) : Prop := ∀ l u, (l,u) ∈ f.outs → Off x u.loans

theorem new_begin_rebind {g : Call} {ρ : Env} {st : St} {x : Nat} {v : Val}
    {f f' : Fact} (hc : Cov g ρ st f) (hx : x < f.vs.size) (bound : NewBoundary g ρ st)
    (hr : refs v = []) (hcode : codesOf v = []) (begun : Begun x v f f')
    (outOff : OutOff x f)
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
      exact ⟨o,b,by rwa [new_lookup_other h],new_obj_forward hb,hl⟩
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
      refine new_val_off ((hw.vs y h).1.val (hc.vars y o b hy hb hl)) ?_
      intro hv l hl'
      exact (hw.vs y h).2 hv l (by rwa [← (hw.vs y h).1.1])
  · intro y d u hot hlu r hur
    obtain ⟨l,hlo,ht,hg⟩ := hc.outs y d u hot (new_out_back bound hlu) r hur
    have off : l.loc ≠ .var x := by
      rcases hlo with rfl | ⟨A,hA,hL⟩
      · simp [loan]
      · exact outOff _ A hA l hL
    refine ⟨l,?_,new_tells_other off ht,?_⟩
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
  · rcases hw.asked with e | ⟨e,off⟩
    · rw [e]; trivial
    · rw [e]
      have h := hc.asked
      cases hq : f.asked with
      | none => trivial
      | some item =>
        obtain ⟨p,t,L⟩ := item
        rw [hq] at h
        obtain ⟨a,ha,⟨l,hl,hot,way⟩,htags⟩ := h
        have hl' : l.loc ≠ .var x := by intro eq; rw [eq] at hl; exact off p t L hq hl
        exact ⟨a,ha,⟨l,hl,hot,new_way_other hl' way⟩,fun ht => by
          obtain ⟨u,ls,hu,hm⟩ := htags ht
          exact ⟨u,ls,new_read hu,hm⟩⟩

#print axioms new_val_off
#print axioms new_begin_rebind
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
  refine ⟨ht.mine,ht.inner,ht.hot,ht.D,?_,?_,?_,?_,ht.globTy,ht.text,ht.globs,?_⟩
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
  refine ⟨?_,?_,ht.only,ht.onlyN⟩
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

theorem begin_after {c : Cx} {i : Nat} {w : W} {e : Ev} {x : Nat} {v : Val}
    (hj : (c.f.evs.getD i default).what = .begin_ x v)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = (cleanJ e.gone c ((beginJ x v c) (reset w i)).2).2 := by
  unfold judgeAfter reset
  rw [gone,begin_judge hj]
  rfl

/-- I gives the pre-state At in the table extended with the new slot.
No fresh-name assumption remains, and no post-state At is assumed. -/
theorem event_begin {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {v : Val} {ρ : Env} {st : St}
    {M : Form} {g g0 : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .begin_ x v) (hj : ((M.cx k).f.evs.getD i default).what = .begin_ x v)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (grown : Grown g g0) (h : At (M.cx k) g0 ρ st w.f)
    (hx : x < w.f.vs.size) (bound : NewBoundary g0 ρ st)
    (slot : NewSlot (M.cx k) g0 st x v)
    (hr : refs v = []) (hcode : codesOf v = []) (outOff : OutOff x w.f)
    (ok : Ok (M.cx k) ((beginJ x v (M.cx k)) (reset w i)).2)
    (aside : Aside g0 (newEnv ρ st x) (newSt st v) ((beginJ x v (M.cx k)) (reset w i)).2.f)
    (okClean : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) ((beginJ x v (M.cx k)) (reset w i)).2).2)
    (clean : LocalCleanRule (M.cx k) rest g0 (newEnv ρ st x) (newSt st v) ((beginJ x v (M.cx k)) (reset w i)).2 e.gone)
    (guard : GuardRule (M.cx k) (newEnv ρ st x) e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedAtRule (M.cx k) i w (newEnv ρ st x) e)
    (edge : LocalEdgeRule M rest k i w g (newEnv ρ st x)) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [begin_machine hf he hw]
  have begun := (tri_begin (c := M.cx k) (f := w.f) (H := w.held) (x := x) (v := v)).spec (reset w i) ⟨rfl,rfl⟩ ok
  exact done_cov_from grown ⟨new_begin_rebind h.cov hx bound hr hcode begun.1 outOff aside,
    new_typ h.typ bound slot,new_tab h.tab bound⟩ okClean clean
    (congrArg W.f (begin_after hj gone).symm) guard selected edge
    (by intro p hp; rw [hw] at hp; cases hp)

#print axioms new_typ
#print axioms new_tab
#print axioms event_begin
end Ku.Event.Revised
