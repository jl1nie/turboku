import Ku.EventAssignGrow
import Ku.EventDeep
import Ku.EventFInduction
import Ku.EventJoin
import Ku.EventPastDef
import Ku.EventPastDefLiteral
import Ku.EventShapeMakeExtended

/-! # `def_`: a variable gets its first value, or another one -/

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The allocation of a shared node is a two-stage machine operation.
Part.new returns an address while the object is still empty. -/
def pendingSt (st : St) : St :=
    {st with objs := st.objs ++ [{val := .none, arena := some st.last}]}

def pendingVal (st : St) : Val :=
    .ref st.objs.length [] true none st.now true

end Ku.Event
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem mask_val_bad {g : Call} {ρ : Env} {st : St} {v : Val} {A : VF}
    (bad : A.has = .bad w) (hc : codesOf v = []) : Val' g ρ st v A := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e; rw [bad] at e; cases e
  · intro e; rw [bad] at e; cases e
  · intro nb; exact (nb w bad).elim
  · intro k hk; rw [hc] at hk; cases hk
  · intro e; rcases e with e | e <;> (rw [bad] at e; cases e)

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem pending_obj_old {st : St} {o : Nat} (h : o < st.objs.length) :
    (pendingSt st).objs[o]? = st.objs[o]? := by simp [pendingSt,List.getElem?_append,h]

theorem pending_obj_new (st : St) :
    (pendingSt st).objs[st.objs.length]? = some {val := .none, arena := some st.last} := by simp [pendingSt]

theorem pending_obj_forward {st : St} {o : Nat} {b : Obj} (h : st.objs[o]? = some b) :
    (pendingSt st).objs[o]? = some b := by rwa [pending_obj_old (List.getElem?_eq_some_iff.mp h).1]

theorem pending_obj_cases {st : St} {o : Nat} {b : Obj}
    (h : (pendingSt st).objs[o]? = some b) :
    st.objs[o]? = some b ∨ o = st.objs.length ∧ b = {val := .none, arena := some st.last} := by
  by_cases hlt : o < st.objs.length
  · exact .inl (by rwa [pending_obj_old hlt] at h)
  · have hh := (List.getElem?_eq_some_iff.mp h).1
    simp [pendingSt] at hh
    have e : o = st.objs.length := by omega
    subst o
    rw [pending_obj_new] at h; cases h
    exact .inr ⟨rfl,rfl⟩

theorem pending_read_old {st : St} {a : Base.At} {v : Val} (h : st.read a = .ok v) :
    (pendingSt st).read a = .ok v := by
  obtain ⟨b,hb,hl,hv⟩ := read_get h
  simp [St.read,St.obj,pending_obj_forward hb,hl,bind,Got.bind,hv]

theorem pending_reach_back {st : St} {r k : Ref} (h : Reach (pendingSt st) r k) :
    Reach st r k := by
  induction h with
  | here => exact .here
  | on prev hb hn hr ih =>
    rcases pending_obj_cases hb with old | ⟨_,rfl⟩
    · exact .on ih old hn hr
    · cases hr

theorem pending_there_old {st : St} {r : Ref} (h : There st r) :
    There (pendingSt st) r := by
  intro k hk
  obtain ⟨v,hv,hn,hs⟩ := h k (pending_reach_back hk)
  exact ⟨v,pending_read_old hv,hn,hs⟩

theorem pending_is_old {g : Call} {ρ : Env} {st : St} {l : Loc} {o : Nat}
    (h : Is g ρ st l o) : Is g ρ (pendingSt st) l o := by
  cases l <;> try exact h
  obtain ⟨b,hb,hn⟩ := h
  exact ⟨b,pending_obj_forward hb,hn⟩

theorem pending_val_old {g : Call} {ρ : Env} {st : St} {v : Val} {A : VF}
    (h : Val' g ρ st v A) : Val' g ρ (pendingSt st) v A := by
  refine ⟨h.empty,h.full,h.loans,?_,?_⟩
  · intro k hk
    obtain ⟨hc,hi⟩ := h.codes k hk
    exact ⟨hc,fun nb p hp => by obtain ⟨l,hl,h⟩ := hi nb p hp; exact ⟨l,hl,pending_is_old h⟩⟩
  · intro ha r hr
    obtain ⟨l,hl,ht,hg⟩ := h.good ha r hr
    exact ⟨l,hl,ht,fun h => pending_there_old (hg h)⟩

theorem pending_var_eq {g : Call} {ρ : Env} {st : St}
    (bound : NewBoundary g ρ st) (x : Nat) :
    (pendingSt st).var ρ x = st.var ρ x := by
  simp only [St.var,Env.obj]
  cases h : ρ.lookup x with
  | none => rfl
  | some o => simp [bind,Got.bind,St.read,St.obj,pending_obj_old (bound.vars x o h)]

theorem pending_out_back {g : Call} {ρ : Env} {st : St} {x d : Nat} {v : Val}
    (bound : NewBoundary g ρ st)
    (h : Lies g ρ (pendingSt st) (.out x d) v) : Lies g ρ st (.out x d) v := by
  obtain ⟨k,b,hk,hb,hl,hv⟩ := h
  exact ⟨k,b,hk,by rwa [pending_obj_old (bound.outs x d k hk)] at hb,hl,hv⟩

theorem pending_glob_back {g : Call} {ρ : Env} {st : St} {n : Nat} {v : Val}
    (bound : NewBoundary g ρ st)
    (h : Lies g ρ (pendingSt st) (.glob n) v) : Lies g ρ st (.glob n) v := by
  obtain ⟨o,b,hi,hb,hl,hv⟩ := h
  have ho : o < st.objs.length := by obtain ⟨rfl,hn⟩ := hi; exact Nat.lt_of_lt_of_le hn bound.globs
  exact ⟨o,b,hi,by rwa [pending_obj_old ho] at hb,hl,hv⟩

theorem pending_ofNode_old {st : St} {r : Ref} (h : OfNode st r) :
    OfNode (pendingSt st) r := by
  obtain ⟨b,hb,hn⟩ := h
  exact ⟨b,pending_obj_forward hb,hn⟩

theorem pending_alloc_cov_marks {g : Call} {ρ : Env} {st : St} {f : Fact}
    (h : Cov g ρ st f) (bound : NewBoundary g ρ st)
    (aside : Aside g ρ (pendingSt st) {f with marks := m}) : Cov g ρ (pendingSt st) {f with marks := m} := by
  refine ⟨h.size,?_,?_,?_,aside.1.marks,aside.1.made,aside.1.classes,?_,?_,aside.2,aside.1.last,?_,
    h.since.keep (fun o b _ _ h1 h2 => ⟨b,pending_obj_forward h2,h1,rfl,rfl⟩) (fun _ u hu => ⟨u,hu,fun _ h => h,fun w hw => ⟨w,hw⟩⟩) fun _ _ _ ⟨u,hu,hn,hs⟩ => ⟨u,pending_read_old hu,hn,hs⟩⟩
  · intro x hx
    obtain ⟨o,b,ho,hb,hl⟩ := h.there x hx
    exact ⟨o,b,ho,pending_obj_forward hb,hl⟩
  · intro x o b ho hb hl
    rw [pending_obj_old (bound.vars x o ho)] at hb
    exact pending_val_old (h.vars x o b ho hb hl)
  · intro x d v hx hv r hr
    obtain ⟨l,hl,ht,hg⟩ := h.outs x d v hx (pending_out_back bound hv) r hr
    exact ⟨l,hl,ht,fun stale old hot => pending_there_old (hg stale (fun h hn => old h (pending_ofNode_old hn)) hot)⟩
  · intro x l hx
    have hh := h.flags x l hx
    simpa only [Flag,pending_var_eq bound] using hh
  · intro l v n hl hv hot stale r hr renew
    exact pending_there_old (h.stale l v n hl (pending_glob_back bound hv) hot stale r hr (fun old node => renew old (pending_ofNode_old node)))
  · have hh := h.asked
    cases e : f.asked with
    | none => trivial
    | some item =>
      obtain ⟨p,t,L⟩ := item
      rw [e] at hh
      obtain ⟨a,ha,hw,hv⟩ := hh
      exact ⟨a,ha,hw,fun ht => by obtain ⟨u,l,hr,hm⟩ := hv ht; exact ⟨u,l,pending_read_old hr,hm⟩⟩

theorem pending_alloc_tab {c : Cx} {g : Call} {ρ : Env} {st : St}
    (h : Tab c g ρ st) (bound : NewBoundary g ρ st) :
    Tab c g ρ (pendingSt st) := by
  refine {h with globs := ?_,nodes := ?_}
  · intro n v hv r hr
    exact h.globs n v (pending_glob_back bound hv) r hr
  · intro v hv r hr
    obtain ⟨o,b,hi,hb,hl,rfl⟩ := hv
    obtain ⟨b',hb',hn⟩ := hi
    rw [hb] at hb'; cases hb'
    rcases pending_obj_cases hb with old | ⟨_,rfl⟩
    · exact h.nodes b.val ⟨o,b,⟨b,old,hn⟩,old,hl,rfl⟩ r hr
    · cases hr

theorem pending_alloc_typed {g : Call} {st : St}
    (h : Typed g.S g.T st) (kind : (g.T st.objs.length).node = true)
    (text : (g.T st.objs.length).text = false) :
    Typed g.S g.T (pendingSt st) := by
  refine ⟨?_,?_,?_⟩
  · intro o b hb
    rcases pending_obj_cases hb with old | ⟨rfl,rfl⟩
    · exact h.fits o b old
    · exact .inl rfl
  · intro o b hb
    rcases pending_obj_cases hb with old | ⟨rfl,rfl⟩
    · exact h.node o b old
    · simp [kind]
  · intro o b hb ht
    rcases pending_obj_cases hb with old | ⟨rfl,rfl⟩
    · exact h.text o b old ht
    · rw [text] at ht; cases ht

/-- The pure fact transition of gets, independent of the value's There.
This is the structural portion of E's tri_gets_f. -/
structure GetShape (c : Cx) (x : Nat) (G : Ku.Judge.Got) (f f' : Fact) : Prop where
  mid : ∃ f1, Got1 x { (fitG c.D (handTy c x) G).v with has := .full, free := false } f1 f' ∧
    ((f.vs.getD x {}).has = .none ∧ f1 = f ∨ Acted c {loc := .var x} (turns c.D (handTy c x)) f f1 ∧
      Free c {loc := .var x} (turns c.D (handTy c x)) (fitG c.D (handTy c x) G).v.loans)

theorem tri_get_shape {c : Cx} {x : Nat} {G : Ku.Judge.Got} {f : Fact} :
    Tri c (fun w => w.f = f) (gets x G) fun _ w => GetShape c x G f w.f := by
  unfold gets
  apply by_ty
  unfold Judge.fit
  simp only [bind_assoc,pure_bind]
  apply by_read
  let G' := fitG c.D (handTy c x) G
  let P : W → Prop := fun w => (f.vs.getD x {}).has = .none ∧ w.f = f ∨ Acted c { loc := .var x } (turns c.D (handTy c x)) f w.f ∧ Free c { loc := .var x } (turns c.D (handTy c x)) G'.v.loans
  have m1 : ∀ f' m, GetShape c x G f f' → GetShape c x G f { f' with marks := m } := fun _ _ ⟨f1,h1,h2⟩ => ⟨f1,h1.marks _,h2⟩
  have m2 : ∀ f' m, GetShape c x G f f' → GetShape c x G f { f' with nums := m } := fun _ _ ⟨f1,h1,h2⟩ => ⟨f1,h1.nums _,h2⟩
  refine tri_bind (Q := fun _ w => P w) ?_ fun _ => ?_
  · unfold clears
    refine by_vf fun was => ?_
    refine tri_ite (fun hw => ?_) fun hw => tri_pure fun w hp => .inl ⟨?_,hp.2⟩
    · have wr : Tri c (fun w => w.f = f) (over x (handTy c x) G') fun _ w => P w := by
        unfold over
        refine by_look' (turns c.D (handTy c x)) (fun _ => rfl) ?_
        refine tri_bringing (Q := P) (fun _ _ h => h) (fun _ _ h => h) fun H => ?_
        exact (tri_pull (P := fun w => w.f = f ∧ w.held = H ++ [G'.v]) (Q0 := fun _ _ => True) (tri_write.post fun _ _ _ => trivial) fun hs => (tri_write (H := H ++ [G'.v])).post fun _ w h => .inr ⟨h.1,h.2.2.2 _ (by simp)⟩).pre fun w h => ⟨⟨h.1,h.2⟩,trivial⟩
      refine tri_bind (Q := fun _ w => w.f = f) ?_ fun _ => wr
      unfold lostIn
      refine by_look ⟨_, fun _ => rfl⟩ fun own => by_vf fun v1 => tri_ite (fun _ => tri_err) fun _ => tri_pure fun w hp => hp.2.2
    · have he := hp.1; rw [hp.2] at he; rw [← he]; simpa using hw
  · refine tri_bind (Q := fun _ w => GetShape c x G f w.f) (tri_upd fun w hp => ?_) fun _ => ?_
    · refine ⟨w.f,⟨rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,fun p hp => ?_,?_⟩,hp⟩
      · have h := List.mem_filter.mp hp; exact ⟨h.1,by simpa using h.2⟩
      · dsimp only
        cases e : w.f.asked with
        | none => exact .inl rfl
        | some z =>
          obtain ⟨p,l,v'⟩ := z
          dsimp only
          by_cases hc : v'.contains (.var x) = true
          · left; rw [ite_eq_left hc]
          · right; rw [ite_eq_right hc]; exact ⟨rfl,fun _ _ _ e' => by cases e'; simpa using hc⟩
    · refine tri_bind (tri_loses m2) fun _ => tri_bind (Q := fun _ w => GetShape c x G f w.f) ?_ fun _ => ?_
      · refine (tri_forM (Z := fun _ => True) fun m _ => ?_).post fun _ _ h => h.1
        refine tri_bind (Q := fun _ w => GetShape c x G f w.f) ?_ fun _ => (tri_renames m1).post fun _ _ h => ⟨h,trivial⟩
        unfold marked
        exact by_get fun w0 => tri_ite (fun _ => tri_err) fun _ => tri_pure fun _ h => h.2
      · refine by_look ⟨_, fun _ => rfl⟩ fun k => tri_ite (fun _ => tri_aged m1) fun _ => tri_pure fun _ h => h

theorem mask_got1 {x : Nat} {A : VF} {f f' : Fact}
    (h : Got1 x A f f') : Got1 x {A with has := .bad "not filled yet"} f (mask x f') := by
  refine {h with vs := ?_}
  unfold mask
  rw [h.vs]
  apply Array.ext
  · simp
  · intro i hi hj
    simp only [Array.getElem_modify]
    by_cases e : i = x
    · subst i
      simp_all
    · by_cases hx : x < f.vs.size <;> simp [Ne.symm e,Array.setIfInBounds,hx,Array.getElem_set]

theorem fresh_gets_cov_mask {c : Cx} {g : Call} {ρ : Env} {st : St}
    {x : Nat} {v : Val} {f f' : Fact}
    (hc : Cov g ρ st f) (fresh : ρ.lookup x = none) (hx : x < f.vs.size)
    (bound : NewBoundary g ρ st)
    {mid : Fact} {A : VF}
    (got1 : Got1 x A mid f')
    (hsaid : Val' g ρ st v A)
    (hmid : mid = f ∨ Acted c {loc := .var x} (turns c.D (handTy c x)) f mid)
    (aside : Aside g (newEnv ρ st x) (newSt st v) f') :
    Cov g (newEnv ρ st x) (newSt st v) f' := by
  have weak : FreshMid f mid := fresh_mid (c := c) (q := {loc := .var x})
    (es := turns c.D (handTy c x)) hmid
  obtain ⟨r1,r2,r3,r4⟩ := weak.rest
  obtain ⟨s1,s2,s3,s4⟩ := got1.rest
  have hx' : x < mid.vs.size := by rwa [weak.size]
  have other : ∀ y, y ≠ x → f'.vs.getD y {} = mid.vs.getD y {} := by
    intro y hy
    rw [got1.vs,getD_set,ite_eq_right (fun h => hy h.1.symm)]
  refine ⟨?_,?_,?_,?_,aside.1.marks,aside.1.made,aside.1.classes,?_,?_,aside.2,aside.1.last,?_,
    (new_since hc.since fun l u hu => by rw [got1.outs]; exact weak.outs l u hu).env fun _ _ _ _ => new_tells fresh⟩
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
      exact new_val fresh hsaid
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
    · intro stale old hg'
      apply new_there
      refine hg (by rw [← r1,← s1]; exact stale) ?_ (hg'.imp (fun ⟨safe,hq⟩ => ⟨?_,hq⟩) id)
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
    refine hc.stale l u n (by rw [← r4,← s4]; exact h) (new_glob_back bound hlu) hot (by rw [← r1,← s1]; exact stale) r hur ?_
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

theorem existing_gets_cov_mask {c : Cx} {g : Call} {ρ : Env} {st st' : St} {f : Fact} {y o : Nat} {v : Val} {W1 : Ty} (hD : g.S.D = c.D) (hc : Cov g ρ st f) (hy : ρ.lookup y = some o) (hW : W1 = c.f.types.getD y .void) (W : Wr c g ρ st { o := o } v st' { loc := .var y } W1)
    {f' f1 : Fact} {A : VF} (h1 : Got1 y A f1 f')
    (h3 : Val' g ρ st v A)
    (h4 : (f.vs.getD y {}).has = .none ∧ f1 = f ∨ Acted c { loc := .var y } (turns c.D W1) f f1 ∧ Free c {loc := .var y} (turns c.D W1) A.loans) (ha : Aside g ρ st' f') : Cov g ρ st' f' := by
  have hyf : From g ρ (.var y) ⟨o, [], false, none, 0, false⟩ := ⟨hy, rfl, rfl⟩
  obtain ⟨b, hb, hbl⟩ : ∃ b, st.objs[o]? = some b ∧ b.live = true := by
    have := W.ok; simp only [St.write, bind] at this; obtain ⟨b, h5, _⟩ := Got.bind_ok this
    unfold St.obj at h5; split at h5
    · split at h5
      · rename_i e e2; cases h5; exact ⟨_, e, e2⟩
      · simp at h5
    · simp at h5
  -- Another variable is another object.
  have only : ∀ z, ρ.lookup z = some o → z = y := fun z hz => by
    have := W.apart.vars z ⟨o, [], false, none, 0, false⟩ ⟨hz, rfl, rfl⟩ _ hyf rfl; cases this; rfl
  have alone : ∀ l k, g.hot l ∨ Still l → From g ρ l k → k.o = o → l = .var y := fun l k => W.apart.alone y _ rfl hyf l k
  have F : (∀ z, LessV (f.vs.getD z {}) (f1.vs.getD z {}) ∧ ((f1.vs.getD z {}).has = .full ∨ (f1.vs.getD z {}).has = .maybe → Fre c st { o := o } { loc := .var y } (turns g.S.D W1) (f1.vs.getD z {}).loans)) ∧
      f1.vs.size = f.vs.size ∧ (∀ l u, (l, u) ∈ f.outs → ∃ u', (l, u') ∈ f1.outs ∧ (∀ a ∈ u.loans, a ∈ u'.loans) ∧ ((∀ w, u'.has ≠ .bad w) → (∀ w, u.has ≠ .bad w) ∧ Fre c st { o := o } { loc := .var y } (turns g.S.D W1) u.loans)) ∧
      (f1.stale = f.stale ∧ f1.old = f.old ∧ f1.renew = f.renew ∧ f1.fresh = f.fresh) ∧ (∀ p ∈ f1.flags, p ∈ f.flags) ∧ (f1.asked = none ∨ f1.asked = f.asked) ∧
      Fre c st { o := o } { loc := .var y } (turns g.S.D W1) A.loans := by
    rw [hD]
    rcases h4 with ⟨h4, rfl⟩ | ⟨h4, h5⟩
    · have hn : ∀ b, st.objs[o]? = some b → b.val = .none := fun b' hb' => by rw [hb] at hb'; cases hb'; exact (hc.vars y o b hy hb hbl).empty h4
      exact ⟨fun z => ⟨LessV.refl, fun _ => .inl hn⟩, rfl, fun l u hu => ⟨u, hu, fun _ h => h, fun h => ⟨h, .inl hn⟩⟩, ⟨rfl, rfl, rfl, rfl⟩, fun _ h => h, .inr rfl, .inl hn⟩
    · refine ⟨fun z => ⟨(h4.vs z).1, fun e => .inr ((h4.vs z).2 e)⟩, h4.size, fun l u hu => ?_, ⟨h4.rest.1, h4.rest.2.1, h4.rest.2.2.1, h4.rest.2.2.2.1⟩, fun p hp => (h4.flags p hp).1, h4.asked.imp id fun h => h.1, .inr h5⟩
      obtain ⟨u', h6, h7, h8⟩ := h4.outs l u hu
      refine ⟨u', h6, by rw [h7.1]; exact fun _ h => h, fun e => ⟨fun w hw => ?_, .inr (by rw [← h7.1]; exact h8 e)⟩⟩
      rcases h7.2.2 with e1 | ⟨w', e1⟩
      · exact e w (e1.trans hw)
      · exact e w' e1
  obtain ⟨F1, F2, F3, ⟨r1, r2, r3, r4⟩, F5, F6, F7⟩ := F
  have hlt : y < f1.vs.size := by rw [F2]; exact hc.size y o hy
  have getz : ∀ z, f'.vs.getD z {} = if y = z then A else f1.vs.getD z {} := fun z => by rw [h1.vs, getD_set]; simp [hlt]
  refine W.cov hc ⟨fun z o' hz => ?_, fun z hz => ?_, fun z o' hz ho => ?_, fun z b' hz hb' => ?_, fun z d => .inr ⟨fun u hu => ?_, ?_, ?_⟩, fun z d _ => ⟨?_, ?_⟩, fun n => .inr ⟨?_, ?_, ?_⟩, fun z d k hot hk ho => ?_, fun hg => ?_, ?_, fun p hp => ?_, ?_, ha.2, ha.1,
    W.since hc.since (fun l u hu => .inl (by rw [h1.outs]; exact F3 l u hu)) fun lt hk _ => absurd rfl ((W.apart.hits { o := o } W.way lt hk).2 y)⟩
  · rw [h1.vs, Array.size_setIfInBounds, F2]; exact hc.size z o' hz
  · rw [getz] at hz; split at hz
    · rename_i e; subst e; exact ⟨o, b, hy, hb, hbl⟩
    · refine hc.there z ?_
      rcases (F1 z).1.2.2 with e | ⟨w, e⟩
      · rw [← e]; exact hz
      · rw [hz] at e; simp at e
  · have : y ≠ z := by rintro rfl; rw [hy] at hz; cases hz; exact ho rfl
    rw [getz, ite_eq_right this]; exact ⟨fun v h => (F1 z).1.val h, (F1 z).2⟩
  · have := only z hz; subst this
    rw [getz, ite_eq_left rfl]
    obtain ⟨b0, _, _, _, g3⟩ := W.back hb'
    rcases g3 with ⟨g3, _⟩ | ⟨_, _, g3⟩
    · exact absurd rfl g3
    · cases g3; exact W.val_else h3 (fun r hr => reft_of (refs_sees W.new hr)) fun _ => F7
  · rw [h1.outs]; exact F3 _ u hu
  · rw [h1.rest.1, r1]; exact id
  · rw [h1.rest.2.2.1, r3]; exact id
  · rw [h1.rest.1, r1]; exact id
  · rw [h1.rest.2.2.1, r3]; exact id
  · rw [h1.rest.1, r1]; exact id
  · rw [h1.rest.2.2.1, r3]; exact id
  · rw [h1.rest.2.2.2, r4]; exact id
  · have := alone _ k (.inl hot) (.inl hk) ho; cases this
  · have := alone (.glob o) ⟨o, [], false, none, 0, false⟩ (.inr trivial) ⟨rfl, hg, rfl, rfl⟩ rfl; cases this
  · exact h1.rest.2.1.trans r2
  · obtain ⟨h5, h6⟩ := h1.flags p hp
    exact ⟨F5 p h5, fun o' ho' e => h6 (only _ (by rw [ho', e]))⟩
  · rcases h1.asked with e | ⟨e, h5⟩
    · exact .inl e
    rcases F6 with e' | e'
    · exact .inl (e.trans e')
    · refine .inr ⟨e.trans e', fun hn p b1 hb1 eo => ?_⟩
      have := hc.asked
      cases hz : f.asked with
      | none => exact hn hz
      | some z =>
        obtain ⟨p', l, V⟩ := z
        rw [hz] at this
        obtain ⟨b2, g1, ⟨l1, g2, g3, k, _, _, g4, g5, _⟩, _⟩ := this
        rw [hb1] at g1; cases g1
        have := alone l1.loc k (.inl g3) g4 (g5.trans eo)
        exact h5 _ l V (e'.trans hz) (this ▸ g2)

theorem gets_shape_full {c : Cx} {x : Nat} {G : Judge.Got} {f f' : Fact}
    (h : GetShape c x G f f') (hx : x < f.vs.size) :
    (f'.vs.getD x {}).has = .full := by
  obtain ⟨mid,got,hmid⟩ := h.mid
  have weak := fresh_mid (c := c) (q := {loc := .var x}) (es := turns c.D (handTy c x)) (hmid.imp (·.2) (·.1))
  have hlt : x < mid.vs.size := by rwa [weak.size]
  rw [got.vs,getD_none,ite_eq_left hlt]

theorem set_fresh_pending_cov {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Judge.Got}
    (hc : Cov g ρ st w.f) (fresh : ρ.lookup x = none)
    (hx : x < w.f.vs.size) (bound : NewBoundary g ρ st)
    (codes : codesOf v = []) (ok : Ok c (gets x G c w).2)
    (aside : Aside g (newEnv ρ st x) (newSt st v) (mask x (gets x G c w).2.f)) :
    Cov g (newEnv ρ st x) (newSt st v) (mask x (gets x G c w).2.f) := by
  obtain ⟨mid,got,hmid⟩ := (tri_get_shape (c := c) (x := x) (G := G) (f := w.f)).spec w rfl ok |>.mid
  exact fresh_gets_cov_mask hc fresh hx bound (mask_got1 got)
    (mask_val_bad rfl codes) (hmid.imp (·.2) (·.1)) aside

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem judge_new_fact {c : Cx} {w : W} :
    let w' := (part .new false c w).2
    w'.f = {w.f with marks := w'.f.marks} ∧
    (part .new false c w).1.v = {has := .full,loans := [loan .node true]} := by
  constructor <;> rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def newDefTail (c : Cx) (x : Nat) (w : W) : W :=
  ((do
      if x < c.f.names.size then says x none else upd fun f => {f with lit := none} : J Unit) c w).2

def newDefGets (c : Cx) (x : Nat) (w : W) : W :=
  (gets x (part .new false c w).1 c (part .new false c w).2).2

theorem new_def_after {c : Cx} {i : Nat} {w : W} {e : Ev} {x : Nat}
    (hj : (c.f.evs.getD i default).what = .def_ x .same [.new])
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = (cleanJ e.gone c (newDefTail c x (newDefGets c x (reset w i)))).2 := by
  unfold judgeAfter newDefTail newDefGets reset
  rw [gone]
  unfold Ku.Judge.does
  rw [hj]
  simp [List.mapM_cons,allMarks,Ku.Judge.ty,bind,ReaderT.bind,StateT.bind,read,readThe,get,getThe,
    modify,modifyGet,MonadStateOf.get,MonadReaderOf.read,liftM,monadLift,MonadLift.monadLift,pure,cleanJ]
  dsimp [ReaderT.run,StateT.run,ReaderT.bind,StateT.bind,ReaderT.pure,StateT.pure,pure,bind,StateT.get]
  have read_eq : ∀ z, (ReaderT.read : J Cx) c z = (c,z) := fun _ => rfl
  simp only [read_eq]
  generalize hg : part .new false c {w with gone := [],ends := false,now := i} = res
  obtain ⟨a,z⟩ := res
  simp only [List.foldl_nil]
  generalize hg' : gets x a c z = res'
  obtain ⟨b,z'⟩ := res'
  by_cases hx : x < c.f.names.size
  all_goals simp only [hx,ite_true,ite_false,ReaderT.bind,StateT.bind,ReaderT.pure,StateT.pure,pure,bind]
  all_goals try rfl
  all_goals split <;> rfl

theorem new_def_machine {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x .same [.new]) :
    step pr rest fuel (.ev k i ρ) st =
      (Base.set (pendingSt st) ρ x (pendingVal st)).bind
        (fun (s,r) => doneE rest k e s r) := by
  rw [step_ev hf he]
  simp only [evE,hw,makes,Part.make,built,bind,Got.bind,pendingSt,pendingVal]

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem new_tail_fact {c : Cx} {x : Nat} {w : W} :
    (newDefTail c x w).f = (if x < c.f.names.size then {w.f with flags := w.f.flags.filter (·.1 != x)}
      else {w.f with lit := none}) := by
  unfold newDefTail
  by_cases hx : x < c.f.names.size <;> simp only [hx,ite_true,ite_false] <;> rfl

theorem Pending.same {ρ : Env} {st s : St} {x : Nat} (h : Pending ρ st x) (hs : Same st s) :
    Pending ρ s x := by
  obtain ⟨o,b,born,he,hb,hl,hv,ha⟩ := h.node
  exact ⟨⟨o,b,born,by rw [hs.var]; exact he,by rw [hs.objs]; exact hb,hl,hv,ha⟩⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Grown extends the object type table; existing variable types stay fixed. -/
theorem Settled.grown_same_vars {g g' : Call} {ρ : Env} {st s : St}
    (h : Settled g ρ st) (grow : Grown g g')
    (bound : ∀ x o, ρ.lookup x = some o → o < g.T.n)
    (vars : ∀ x, s.var ρ x = st.var ρ x) : Settled g' ρ s := by
  obtain ⟨U,rfl,le⟩ := grow
  intro x o ho ht
  rw [vars]
  exact h x o ho (by simpa only [le.2 _ (bound x o ho)] using ht)

theorem PendingFresh.same {g : Call} {ρ : Env} {st s : St} {x : Nat}
    (h : PendingFresh g ρ st x) (hs : Same st s) : PendingFresh g ρ s x := by
  obtain ⟨o,born,hv,ho⟩ := h
  exact ⟨o,born,by rw [hs.var]; exact hv,ho⟩

abbrev newG (g : Call) (t : Ty) : Call := {g with T := g.T.push ⟨t,true,false⟩}

abbrev newPartW (c : Cx) (i : Nat) (w : W) : W := (part .new false c (reset w i)).2

abbrev newPartGot (c : Cx) (i : Nat) (w : W) : Judge.Got := (part .new false c (reset w i)).1

abbrev newTailW (c : Cx) (_k i x : Nat) (w : W) : W :=
  newDefTail c x (newDefGets c x (reset w i))

/-- The exact per-part operation of Judge.does for non-closure def. -/
def defPartJ (extra ptr : Bool) (p : Part) : J Judge.Got := match p with
  | .lend q wr as => if extra then lend q wr false .other else lend q wr false as ptr
  | _ => part p

def defPartsJ (extra ptr : Bool) (l : List Part) : J (List Judge.Got) :=
  l.mapM (defPartJ extra ptr)

theorem defPartsJ_cons (extra ptr : Bool) (p : Part) (l : List Part) (c : Cx) (w : W) :
    defPartsJ extra ptr (p :: l) c w =
      ((defPartJ extra ptr p c w).1 :: (defPartsJ extra ptr l c (defPartJ extra ptr p c w).2).1,
       (defPartsJ extra ptr l c (defPartJ extra ptr p c w).2).2) := by
  unfold defPartsJ
  simp only [List.mapM_cons,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
  cases defPartJ extra ptr p c w
  rfl

/-- A held value is not a variable. The part induction carries both
its strict type and its Said witness, which must still be true after
the later parts have run. -/
def Carried (g : Call) (ρ : Env) (st : St) (l : List (Val × Ty × VF)) : Prop :=
  ∀ v t A, (v,t,A) ∈ l → Fits g.S false g.T v t ∧ Said g ρ st v t A ∧ A.has = .full

/-- The result list keeps exact machine values and actual Judge Got
entries in order, not a guessed common summary. -/
def linked (vs : List Val) (ts : List Ty) (Gs : List Judge.Got) : List (Val × Ty × VF) :=
  (vs.zip ts).zip Gs |>.map fun ((v,t),G) => (v,t,G.v)

theorem linked_cons (v : Val) (t : Ty) (G : Judge.Got) (vs : List Val) (ts : List Ty) (Gs : List Judge.Got) :
    linked (v :: vs) (t :: ts) (G :: Gs) = (v,t,G.v) :: linked vs ts Gs := rfl

/-- Only actual successive prefix states are checked, never arbitrary W.
I must link final acceptance to these checks using error monotonicity. -/
def PartsOk (c : Cx) (extra ptr : Bool) : List Part → W → Prop
  | [], _ => True
  | p :: ps, w => Ok c (defPartJ extra ptr p c w).2 ∧ PartsOk c extra ptr ps (defPartJ extra ptr p c w).2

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

/-- No known address is passed by makes. The special cut/at_ case is
therefore exactly the same calculation as the number evaluator. -/
theorem part_num_machine (st : St) (ρ : Env) (e : NumE) :
    Part.make st ρ none (.num e) =
      (e.eval st ρ).bind fun (n,s) => .ok (.int n,s) := by
  cases e with
  | cut lo hi e =>
    cases e <;> simp [Part.make,NumE.eval,St.find,bind,Got.bind]
    all_goals try rfl
    all_goals split <;> try rfl
    all_goals split <;> try rfl
    all_goals split <;> rfl
  | _ => rfl

/-- Values vary with the execution. Their metadata is exactly the sequence
of VFs returned by the actual earlier defPartJ operations. -/
def carriedVF (l : List (Val × Ty × VF)) : List VF := l.map (·.2.2)

def defPtr (c : Cx) (x : Nat) : Bool :=
  match c.f.types.getD x .void with | .ptr _ => true | _ => false

def defMetadata (x : Nat) (ps : List Part) (gs : List Judge.Got) (all : List Nat) : J Judge.Got := do
  let G := mergedGot gs all
  let addr := (deref (← ty x)).isSome && ps.any fun | .num _ => true | _ => false
  let int ← ps.anyM fun | .take p _ => do return (deref (← ty x)).isSome && (← find p).ty.int | _ => return false
  return if addr || int then {G with v := {G.v with loans := [loan .raw true]}} else G

def defPrepare (c : Cx) (x : Nat) (extra : Bool) (ps : List Part) : J Judge.Got := do
  let gs ← defPartsJ extra (defPtr c x) ps
  let all ← allMarks
  defMetadata x ps gs all

def defTail (c : Cx) (x : Nat) (how : Make) (ps : List Part) (known : Num.State) : J Unit := do
  let n := match how, ps with | .same, [.num (.lit n)] => some n | _, _ => none
  if x < c.f.names.size then says x n else upd fun f => { f with lit := n.map (x, ·) }
  match how, ps with
  | .same, [.num n] => counts known x n
  | .same, [.take ⟨.var y, []⟩ _] => countsAs known x y
  | .same, [.lend ⟨.var y, [.to]⟩ _ .all] => countsAs known x y
  | .same, [.text n] => counts known x (.lit n)
  | _, _ => pure ()

def defOrdinary : Make → Prop
  | .mark .. | .clo .. => False
  | _ => True

def defOrdinaryRun (extra : Bool) (x : Nat) (how : Make) (ps : List Part) (gone : List (Nat × Bool)) : J Unit := do
  let c ← read
  let ptr := match c.f.types.getD x .void with | .ptr _ => true | _ => false
  let known := (← get).f.nums
  let gs ← ps.mapM fun p => match p with | .lend q w as => if extra then lend q w false .other else lend q w false as ptr | _ => part p
  let all ← allMarks
  let g := match gs with | [] => { sure := all } | a :: r => r.foldl Got.and a
  let addr := (deref (← ty x)).isSome && ps.any fun | .num _ => true | _ => false
  let int ← ps.anyM fun | .take p _ => do return (deref (← ty x)).isSome && (← find p).ty.int | _ => return false
  let n := match how, ps with | .same, [.num (.lit n)] => some n | _, _ => none
  gets x (if addr || int then { g with v := { g.v with loans := [loan .raw true] } } else g)
  if x < c.f.names.size then says x n else upd fun f => { f with lit := n.map (x, ·) }
  match how, ps with
  | .same, [.num n] => counts known x n
  | .same, [.take ⟨.var y, []⟩ _] => countsAs known x y
  | .same, [.lend ⟨.var y, [.to]⟩ _ .all] => countsAs known x y
  | .same, [.text n] => counts known x (.lit n)
  | _, _ => pure ()
  cleanJ gone

theorem def_ordinary_does {e : Mean.Node} {gone : List (Nat × Bool)} {x : Nat}
    {how : Make} {ps : List Part} (hj : e.what = .def_ x how ps)
    (ordinary : defOrdinary how) :
    Judge.does e (some gone) = defOrdinaryRun e.extra x how ps gone := by
  unfold Judge.does defOrdinaryRun
  rw [hj]
  cases how <;> try cases ordinary
  all_goals funext c w; rfl

def defOrdinaryRunParts (extra : Bool) (x : Nat) (how : Make) (ps : List Part) (gone : List (Nat × Bool)) : J Unit := do
  let c ← read
  let known := (← get).f.nums
  let gs ← defPartsJ extra (defPtr c x) ps
  let all ← allMarks
  let g := mergedGot gs all
  let addr := (deref (← ty x)).isSome && ps.any fun | .num _ => true | _ => false
  let int ← ps.anyM fun | .take p _ => do return (deref (← ty x)).isSome && (← find p).ty.int | _ => return false
  let n := match how, ps with | .same, [.num (.lit n)] => some n | _, _ => none
  gets x (if addr || int then { g with v := { g.v with loans := [loan .raw true] } } else g)
  if x < c.f.names.size then says x n else upd fun f => { f with lit := n.map (x, ·) }
  match how, ps with
  | .same, [.num n] => counts known x n
  | .same, [.take ⟨.var y, []⟩ _] => countsAs known x y
  | .same, [.lend ⟨.var y, [.to]⟩ _ .all] => countsAs known x y
  | .same, [.text n] => counts known x (.lit n)
  | _, _ => pure ()
  cleanJ gone

theorem def_ordinary_parts (extra : Bool) (x : Nat) (how : Make) (ps : List Part) (gone : List (Nat × Bool)) :
    defOrdinaryRun extra x how ps gone = defOrdinaryRunParts extra x how ps gone := by
  rfl

theorem def_ordinary_split (extra : Bool) (x : Nat) (how : Make) (ps : List Part) (gone : List (Nat × Bool)) :
    defOrdinaryRunParts extra x how ps gone = (do
      let c ← read
      let known := (← get).f.nums
      let G ← defPrepare c x extra ps
      gets x G
      defTail c x how ps known
      cleanJ gone : J Unit) := by
  funext c w
  simp only [defOrdinaryRunParts,defPrepare,defMetadata,defTail,
    bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,
    read,readThe,MonadReaderOf.read,ReaderT.read,get,getThe,MonadStateOf.get,StateT.get,
    modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,liftM,monadLift,MonadLift.monadLift]
  generalize hpart : defPartsJ extra (defPtr c x) ps c w = pp
  obtain ⟨gs,u0⟩ := pp
  dsimp only
  generalize hm : allMarks c u0 = mm
  obtain ⟨marks,u1⟩ := mm
  dsimp only
  generalize ht : ty x c u1 = tt
  obtain ⟨t,u2⟩ := tt
  dsimp only
  generalize hi : (ps.anyM fun | .take p _ => do return (deref (← ty x)).isSome && (← find p).ty.int | _ => return false : J Bool) c u2 = ii
  obtain ⟨b,u3⟩ := ii
  dsimp only
  by_cases hx : x < c.f.names.size
  all_goals simp only [hx,ite_true,ite_false,ReaderT.bind,StateT.bind,ReaderT.pure,StateT.pure,bind,pure]
  all_goals try rfl
  all_goals split <;> try rfl
  all_goals repeat' first | rfl | split
  all_goals rfl

theorem same_built {g : Call} {ρ : Env} {st : St} {v : Val} {t : Ty} {G : Judge.Got} {all : List Nat}
    (carry : Carried g ρ st (linked [v] [t] [G])) :
    Fits g.S false g.T v t ∧ Said g ρ st v t (mergedGot [G] all).v ∧ (mergedGot [G] all).v.has = .full := by
  exact carry v t G.v (by simp [linked])

/-- Empty numeric storage has precisely the element type's shape. -/
def EmptyRoomRule (S : World) (u : Ty) (slot : Shp) (vs : List Val) : Prop :=
  (vs = [] → S.D.numbers Defs.deep u = true ∧ slot = Mean.shape S.D u) ∧
  (vs ≠ [] → S.D.numbers Defs.deep u = false)

theorem empty_list_strict {g : Call} {u : Ty} {slot : Shp} {vs : List Val} {n : Nat}
    (h : EmptyRoomRule g.S u slot vs) :
    Fits g.S false g.T (.list (List.replicate n (if vs.isEmpty then slot.junk else .none)) 0) (.list n u) := by
  refine .list (by simp) (by simp) ?_
  intro i v hv hi
  have hm := List.mem_of_getElem? hi
  have eq := (List.mem_replicate.mp hm).2
  by_cases he : vs = []
  · subst vs
    simp at eq
    subst v
    obtain ⟨hn, hz⟩ := h.1 rfl
    rw [hz]
    exact numerical_shape_fits Defs.deep _ hn
  · have hf : vs.isEmpty = false := by cases vs <;> simp_all
    simp [hf] at eq
    subst v
    rw [h.2 he] at hv
    simp at hv

theorem shp_junk_refs_codes (z : Shp) : refs z.junk = [] ∧ codesOf z.junk = [] := by
  induction z with
  | num => exact ⟨rfl,rfl⟩
  | nil => exact ⟨rfl,rfl⟩
  | cons a r ha hr =>
    simp only [Shp.junk]
    split
    · rename_i l h
      rw [h] at hr
      simpa [refs,refsL,codesOf,codesL,ha.1,ha.2] using hr
    · simp [refs,refsL,codesOf,codesL,ha.1,ha.2]

theorem refsL_replicate_empty {v : Val} (h : refs v = []) (n : Nat) : refsL (List.replicate n v) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,refsL,h,ih]

theorem codesL_replicate_empty {v : Val} (h : codesOf v = []) (n : Nat) : codesL (List.replicate n v) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,codesL,h,ih]

theorem empty_built {g : Call} {ρ : Env} {st : St} {u : Ty} {vs : List Val}
    {ts : List Ty} {gs : List Judge.Got} {n : Nat} {slot : Shp} {all : List Nat}
    (lenT : vs.length = ts.length) (lenG : vs.length = gs.length)
    (carry : Carried g ρ st (linked vs ts gs)) (h : EmptyRoomRule g.S u slot vs) :
    let v := Val.list (List.replicate n (if vs.isEmpty then slot.junk else .none)) 0
    built st ρ (.empty n slot) vs = .ok v ∧ Fits g.S false g.T v (.list n u) ∧
      Said g ρ st v (.list n u) (mergedGot gs all).v ∧ (mergedGot gs all).v.has = .full := by
  dsimp only
  have full := carried_merged_full lenT lenG carry (all := all)
  refine ⟨rfl,empty_list_strict h,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,full⟩
  · rw [full]; intro e; cases e
  · simp
  all_goals cases vs <;> simp [refs,codesOf,refsL_replicate_empty (shp_junk_refs_codes slot).1 n,refsL_replicate_empty (v := .none) rfl n,codesL_replicate_empty (shp_junk_refs_codes slot).2 n,codesL_replicate_empty (v := .none) rfl n]

/-- `wrap` selects the empty variant for integer zero, otherwise the
single-value variant. Both concrete machine results are covered. -/
theorem wrap_built {g : Call} {ρ : Env} {st : St} {v : Val} {u : Ty} {G : Judge.Got}
    {i tag : Nat} {args : List Ty} {all : List Nat}
    (active : (g.S.D.variants i args)[tag]? = some [u])
    (other : (g.S.D.variants i args)[1-tag]? = some [])
    (carry : Carried g ρ st (linked [v] [u] [G])) :
    Safe (built st ρ (.wrap tag) [v]) fun out =>
      Fits g.S false g.T out (.enum i args) ∧
      Said g ρ st out (.enum i args) (mergedGot [G] all).v ∧ (mergedGot [G] all).v.has = .full := by
  have yes : Fits g.S false g.T (.alt tag [v]) (.enum i args) ∧
      Said g ρ st (.alt tag [v]) (.enum i args) (mergedGot [G] all).v ∧ (mergedGot [G] all).v.has = .full :=
    alt_built active rfl rfl carry
  have full := yes.2.2
  have no : Fits g.S false g.T (.alt (1-tag) []) (.enum i args) ∧
      Said g ρ st (.alt (1-tag) []) (.enum i args) (mergedGot [G] all).v ∧ (mergedGot [G] all).v.has = .full := by
    refine ⟨.alt other rfl (by simp),⟨⟨?_,by simp,by simp [refs,refsL],by simp [codesOf,codesL],by simp [refs,refsL]⟩,by simp [refs,refsL]⟩,full⟩
    rw [full]; intro h; cases h
  cases v with
  | int n =>
    by_cases hn : n = 0
    · subst n; exact no
    · cases n with
      | ofNat m => cases m with | zero => exact (hn rfl).elim | succ m => exact yes
      | negSucc m => exact yes
  | _ => exact yes

def defIntCheck (x : Nat) (p : Part) : J Bool :=
  match p with | .take p _ => do return (deref (← ty x)).isSome && (← find p).ty.int | _ => return false

theorem defPrepare_run (c : Cx) (x : Nat) (extra : Bool) (ps : List Part) (w : W) :
    let mid := defPartsJ extra (defPtr c x) ps c w
    defPrepare c x extra ps c w = defMetadata x ps mid.1 (mid.2.f.marks.map (·.var)) c mid.2 := by
  unfold defPrepare
  simp only [bind,ReaderT.bind,StateT.bind,allMarks,get,getThe,MonadStateOf.get,StateT.get,
    pure,ReaderT.pure,StateT.pure,liftM,monadLift,MonadLift.monadLift]
  generalize defPartsJ extra (defPtr c x) ps c w = z
  cases z; rfl

theorem def_ordinary_after {c : Cx} {i : Nat} {w : W} {e : Ev} {x : Nat} {how : Make} {ps : List Part}
    (hj : (c.f.evs.getD i default).what = .def_ x how ps)
    (ordinary : defOrdinary how) (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    let extra := (c.f.evs.getD i default).extra
    let p := defPrepare c x extra ps c (reset w i)
    judgeAfter c i w = (cleanJ e.gone c (defTail c x how ps w.f.nums c (gets x p.1 c p.2).2).2).2 := by
  unfold judgeAfter reset
  rw [gone,def_ordinary_does hj ordinary,def_ordinary_parts,def_ordinary_split]
  simp only [ReaderT.run,StateT.run,bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,
    get,getThe,MonadStateOf.get,StateT.get,liftM,monadLift,MonadLift.monadLift,pure,ReaderT.pure,StateT.pure]
  generalize defPrepare c x (c.f.evs.getD i default).extra ps c { w with gone := [], ends := false, now := i } = a
  cases a
  rfl

/-- I's shape information for the actual aggregate, without a claim about
its execution. Each constructor is discharged by the Make lemmas. -/
inductive MakeReady (g : Call) : Make → Ty → List Ty → List Val → Prop
  | same : MakeReady g .same t [t] [v]
  | struct {args : List Ty} : MakeReady g .tup (.struct i args) (g.S.D.fields i args) vs
  | array : MakeReady g .tup (.arr n u) (List.replicate n u) vs
  | alt {args : List Ty} : (g.S.D.variants i args)[tag]? = some ts → MakeReady g (.alt tag) (.enum i args) ts vs
  | own {args : List Ty} : g.S.params j = [.struct i args] ∧ g.S.D.isOwn (.struct i args) = true →
      MakeReady g (.own j) (.struct i args) (g.S.D.fields i args) vs
  | empty {ts : List Ty} : EmptyRoomRule g.S u slot vs → MakeReady g (.empty n slot) (.list n u) ts vs
  | wrap {args : List Ty} : (g.S.D.variants i args)[tag]? = some [u] → (g.S.D.variants i args)[1-tag]? = some [] →
      MakeReady g (.wrap tag) (.enum i args) [u] [v]

theorem make_ready {g : Call} {ρ : Env} {st : St} {how : Make} {t : Ty} {vs : List Val} {ts : List Ty}
    {gs : List Judge.Got} {all : List Nat} (ready : MakeReady g how t ts vs)
    (lenT : vs.length = ts.length) (lenG : vs.length = gs.length) (carry : Carried g ρ st (linked vs ts gs)) :
    Safe (built st ρ how vs) fun v => Fits g.S false g.T v t ∧
      Said g ρ st v t (mergedGot gs all).v ∧ (mergedGot gs all).v.has = .full := by
  cases ready with
  | same =>
    cases gs with
    | nil => simp at lenG
    | cons G gs =>
      cases gs with
      | nil => exact same_built carry
      | cons => simp at lenG
  | struct => exact struct_built lenT lenG carry
  | array => exact array_built (by simpa using lenT) lenG carry
  | alt h => exact alt_built h lenT lenG carry
  | own h => exact own_built h lenT lenG carry
  | empty h => exact (empty_built lenT lenG carry h).2
  | wrap h₁ h₂ =>
    cases gs with
    | nil => simp at lenG
    | cons G gs =>
      cases gs with
      | nil => exact wrap_built h₁ h₂ carry
      | cons => simp at lenG

theorem make_ready_scalar {g : Call} {how : Make} {t : Ty} {ts : List Ty} {vs : List Val} {v : Val}
    (h : MakeReady g how t ts vs) (ns : how ≠ .same) : ScalarReady t v := by
  cases h <;> simp [ScalarReady,Ty.int] at *

def defLit (how : Make) (ps : List Part) : Option Int :=
  match how,ps with
  | .same,[.num (.lit n)] => some n
  | _,_ => none

def defFlagsJ (c : Cx) (x : Nat) (how : Make) (ps : List Part) : J Unit := do
  let n := defLit how ps
  if x < c.f.names.size then says x n
  else upd fun f => {f with lit := n.map (x, ·)}

def defNumsJ (x : Nat) (how : Make) (ps : List Part) (known : Num.State) : J Unit := do
  match how,ps with
  | .same,[.num n] => counts known x n
  | .same,[.take ⟨.var y,[]⟩ _] => countsAs known x y
  | .same,[.lend ⟨.var y,[.to]⟩ _ .all] => countsAs known x y
  | .same,[.text n] => counts known x (.lit n)
  | _,_ => pure ()

theorem defTail_split (c : Cx) (x : Nat) (how : Make) (ps : List Part) (known : Num.State) :
    defTail c x how ps known = (do defFlagsJ c x how ps; defNumsJ x how ps known) := by
  unfold defTail defFlagsJ defNumsJ defLit
  simp only [bind_assoc,judge_bind_ite,pure_bind]
    <;> rfl

theorem defNums_only {c : Cx} {x : Nat} {how : Make} {ps : List Part} {known : Num.State} {w : W} :
    NumOnly w.f (defNumsJ x how ps known c w).2.f := by
  unfold defNumsJ
  split <;> first | exact counts_only | exact countsAs_only | rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

def DeadCorePartRule (S : World) (c : Cx) (k : Nat) (extra ptr : Bool) (ρ : Env) (p : Part) (t : Ty)
    (d : List Nat) (w : W) (prior : List Judge.Got) : Prop :=
  ∀ (g : Call) (st : St) (l : List (Val × Ty × VF)), carriedVF l = prior.map (·.v) →
    AtCore c g ρ st w.f → Live S g k ρ st d → Carried g ρ st l →
    Ok c (defPartJ extra ptr p c w).2 →
    Safe (p.make st ρ .none) fun (v,s) =>
      ∃ g', Grown g g' ∧ AtCore c g' ρ s (defPartJ extra ptr p c w).2.f ∧
        Live S g' k ρ s d ∧ Carried g' ρ s (l ++ [(v,t,(defPartJ extra ptr p c w).1.v)])

inductive DeadCorePartsRules (S : World) (c : Cx) (k : Nat) (extra ptr : Bool) (ρ : Env) (d : List Nat) :
    List Part → List Ty → W → List Judge.Got → Prop
  | nil : DeadCorePartsRules S c k extra ptr ρ d [] [] w prior
  | cons : DeadCorePartRule S c k extra ptr ρ p t d w prior →
      DeadCorePartsRules S c k extra ptr ρ d ps ts (defPartJ extra ptr p c w).2
        (prior ++ [(defPartJ extra ptr p c w).1]) →
      DeadCorePartsRules S c k extra ptr ρ d (p :: ps) (t :: ts) w prior

theorem def_parts_core {S : World} {c : Cx} {k : Nat} {extra ptr : Bool} {ρ : Env}
    {ps : List Part} {ts : List Ty} {d : List Nat} {w : W} {prior : List Judge.Got}
    (rules : DeadCorePartsRules S c k extra ptr ρ d ps ts w prior)
    {g : Call} {st : St} {l : List (Val × Ty × VF)}
    (plan : carriedVF l = prior.map (·.v))
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (okParts : PartsOk c extra ptr ps w) :
    Safe (makes st ρ ps) fun (vs,s) =>
      ∃ g', Grown g g' ∧ AtCore c g' ρ s (defPartsJ extra ptr ps c w).2.f ∧ Live S g' k ρ s d ∧
        vs.length = ts.length ∧ vs.length = (defPartsJ extra ptr ps c w).1.length ∧
        Carried g' ρ s (l ++ linked vs ts (defPartsJ extra ptr ps c w).1) := by
  induction rules generalizing g st l with
  | nil =>
    exact ⟨g,Grown.refl _,h,live,rfl,rfl,by simpa [linked,defPartsJ] using carry⟩
  | cons r rs ih =>
    rename_i p t w prior ps ts
    change Safe ((p.make st ρ .none).bind (fun (v,s) => (makes s ρ ps).bind fun (vs,s') => .ok (v :: vs,s'))) _
    refine Safe.bind (r g st l plan h live carry okParts.1) fun (v,s) _ ⟨g1,gr1,ha,hl,hc⟩ => ?_
    have plan' : carriedVF (l ++ [(v,t,(defPartJ extra ptr p c w).1.v)]) = (prior ++ [(defPartJ extra ptr p c w).1]).map (·.v) := by simp [carriedVF,List.map_append,← plan]
    refine Safe.bind (ih plan' ha hl hc okParts.2) fun (vs,s') _ ⟨g2,gr2,ha',hl',len1,len2,carry'⟩ => ?_
    rw [defPartsJ_cons]
    exact ⟨g2,gr1.trans gr2,ha',hl',by simp [len1],by simp [len2],by simpa [linked_cons,List.append_assoc] using carry'⟩

theorem defFlags_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {x : Nat} {how : Make} {ps : List Part}
    (h : AtCore c g ρ st w.f)
    (lit : ∀ z, defLit how ps = some z → st.var ρ x = .ok (.int z)) :
    AtCore c g ρ st (defFlagsJ c x how ps c w).2.f := by
  unfold defFlagsJ
  split
  · rw [says_fact]
    exact def_says_core h lit
  · exact ⟨{h.cov with},h.typ,h.tab,h.more⟩

/-- The ordinary def tail modifies only flags/lit and numeric facts.
I supplies the actual valuation for those numbers, not a post-Cov.
In particular More is unaffected for all four number-producing forms. -/
theorem defTail_core {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {x : Nat} {how : Make} {ps : List Part} {known : Num.State}
    (h : AtCore c g ρ st w.f)
    (lit : ∀ z, defLit how ps = some z → st.var ρ x = .ok (.int z))
    (nums : ∃ ν, numOf ρ st ν ∧ Num.Holds (defTail c x how ps known c w).2.f.nums ν) :
    AtCore c g ρ st (defTail c x how ps known c w).2.f := by
  rw [defTail_split] at nums ⊢
  let wf := (defFlagsJ c x how ps c w).2
  have hf := defFlags_core (w := w) h lit
  have hn : (defNumsJ x how ps known c wf).2.f =
      {wf.f with nums := (defNumsJ x how ps known c wf).2.f.nums} := defNums_only
  change AtCore c g ρ st (defNumsJ x how ps known c wf).2.f
  rw [hn]
  exact at_nums_core hf nums

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

theorem shape_parts_repeat {S : World} {k : Nat} {u : Ty} {ps : List Part}
    (h : ps.all (Shape.part S k u) = true) : Shape.parts S k (List.replicate ps.length u) ps = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    simp only [List.length_cons,List.replicate_succ,Shape.parts,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

/-- The type list is a concrete function of the checked Make, not a
universal quantification over lists that Shape.parts happens to accept. -/
def makeTypes (S : World) (t : Ty) (how : Make) (ps : List Part) : List Ty :=
  match how with
  | .same => [t]
  | .tup => match t with | .struct i a => S.D.fields i a | .arr n u => List.replicate n u | _ => []
  | .alt tag | .wrap tag => (Shape.variant S tag t).getD []
  | .own _ => (Shape.fields S t).getD []
  | .empty .. => List.replicate ps.length .u8
  | _ => []

theorem shape_make_extended_ready {g : Call} {k : Nat} {how : Make} {t : Ty} {ps : List Part}
    (ordinary : defOrdinary how) (shape : makeShapeExtended g.S k t how ps = true) :
    partsShapeExtended g.S k (makeTypes g.S t how ps) ps = true ∧ ∀ vs, vs.length = ps.length → MakeReady g how t (makeTypes g.S t how ps) vs := by
  cases how with
  | same =>
    cases ps with
    | nil => simp [makeShapeExtended] at shape
    | cons p ps =>
      cases ps with
      | nil =>
        simp only [makeTypes]
        refine ⟨by simpa [makeShapeExtended,partsShapeExtended] using shape,?_⟩
        intro vs len
        have l : vs.length = 1 := by simpa using len
        cases vs with
        | nil => simp at l
        | cons v vs =>
          cases vs with
          | nil => exact .same
          | cons => simp at l
      | cons => simp [makeShapeExtended] at shape
  | tup =>
    cases t <;> simp only [makeShapeExtended,Shape.fields,Shape.element] at shape <;> try contradiction
    case struct i a => exact ⟨shape,fun _ _ => .struct⟩
    case arr n u =>
      simp only [Bool.and_eq_true,beq_iff_eq] at shape
      exact ⟨by rw [← shape.1];exact parts_extended_repeat shape.2,fun _ _ => .array⟩
  | alt tag =>
    cases t <;> simp only [makeShapeExtended,Shape.variant] at shape <;> try contradiction
    case enum i a =>
      cases eq : (g.S.D.variants i a)[tag]? with
      | none => simp [eq] at shape
      | some ts => rw [eq] at shape; simp only [makeTypes,Shape.variant,eq,Option.getD_some]; exact ⟨shape,fun _ _ => .alt eq⟩
  | own j =>
    cases t <;> simp only [makeShapeExtended,Shape.fields,Bool.and_eq_true] at shape <;> try exact (Bool.noConfusion shape.2)
    case struct i a =>
      exact ⟨shape.2,fun _ _ => .own ⟨sameL_eq _ _ shape.1.1,shape.1.2⟩⟩
  | empty room slot =>
    cases t <;> simp only [makeShapeExtended,Shape.listed] at shape <;> try contradiction
    case list n u =>
      simp only [Bool.and_eq_true,beq_iff_eq] at shape
      obtain ⟨⟨rfl,all⟩,h⟩ := shape
      refine ⟨parts_extended_repeat all,?_⟩
      intro vs len
      refine .empty ?_
      constructor
      · intro empty
        cases ps with
        | nil => simpa [List.isEmpty,Bool.and_eq_true,beq_iff_eq] using h
        | cons p ps => simp [empty] at len
      · intro nonempty
        cases ps with
        | nil => have z : vs = [] := List.length_eq_zero_iff.mp (by simpa using len); exact (nonempty z).elim
        | cons p ps => simpa [List.isEmpty] using h
  | wrap tag =>
    cases t <;> simp only [makeShapeExtended,Shape.variant] at shape <;> try contradiction
    case enum i a =>
      cases h1 : (g.S.D.variants i a)[tag]? with
      | none => simp [h1] at shape
      | some us =>
        cases us with
        | nil => simp [h1] at shape
        | cons u us =>
          cases us with
          | cons => simp [h1] at shape
          | nil =>
            cases h2 : (g.S.D.variants i a)[1-tag]? with
            | none => simp [h1,h2] at shape
            | some ts =>
              cases ts with
              | cons => simp [h1,h2] at shape
              | nil =>
                cases ps with
                | nil => simp [h1,h2] at shape
                | cons p ps =>
                  cases ps with
                  | cons => simp [h1,h2] at shape
                  | nil =>
                    simp only [makeTypes,Shape.variant,h1,Option.getD_some]
                    refine ⟨by simpa [h1,h2,partsShapeExtended] using shape,?_⟩
                    intro vs len
                    have l : vs.length = 1 := by simpa using len
                    cases vs with
                    | nil => simp at l
                    | cons v vs =>
                      cases vs with
                      | nil => exact .wrap h1 h2
                      | cons => simp at l
  | clo => cases ordinary
  | mark => cases ordinary
  | bare => simp [makeShapeExtended] at shape

theorem shape_make_types_ready {g : Call} {k : Nat} {how : Make} {t : Ty} {ps : List Part}
    (ordinary : defOrdinary how) (shape : Shape.make g.S k t how ps = true) :
    Shape.parts g.S k (makeTypes g.S t how ps) ps = true ∧ ∀ vs, vs.length = ps.length → MakeReady g how t (makeTypes g.S t how ps) vs := by
  cases how with
  | same =>
    cases ps with
    | nil => simp [Shape.make] at shape
    | cons p ps =>
      cases ps with
      | nil =>
        simp only [makeTypes]
        refine ⟨by simpa [Shape.make,Shape.parts] using shape,?_⟩
        intro vs len
        have l : vs.length = 1 := by simpa using len
        cases vs with
        | nil => simp at l
        | cons v vs =>
          cases vs with
          | nil => exact .same
          | cons => simp at l
      | cons => simp [Shape.make] at shape
  | tup =>
    cases t <;> simp only [Shape.make,Shape.fields,Shape.element] at shape <;> try contradiction
    case struct i a => exact ⟨shape,fun _ _ => .struct⟩
    case arr n u =>
      simp only [Bool.and_eq_true,beq_iff_eq] at shape
      exact ⟨by rw [← shape.1];exact shape_parts_repeat shape.2,fun _ _ => .array⟩
  | alt tag =>
    cases t <;> simp only [Shape.make,Shape.variant] at shape <;> try contradiction
    case enum i a =>
      cases eq : (g.S.D.variants i a)[tag]? with
      | none => simp [eq] at shape
      | some ts => rw [eq] at shape; simp only [makeTypes,Shape.variant,eq,Option.getD_some]; exact ⟨shape,fun _ _ => .alt eq⟩
  | own j =>
    cases t <;> simp only [Shape.make,Shape.fields,Bool.and_eq_true] at shape <;> try exact (Bool.noConfusion shape.2)
    case struct i a =>
      exact ⟨shape.2,fun _ _ => .own ⟨sameL_eq _ _ shape.1.1,shape.1.2⟩⟩
  | empty room slot =>
    cases t <;> simp only [Shape.make,Shape.listed] at shape <;> try contradiction
    case list n u =>
      simp only [Bool.and_eq_true,beq_iff_eq] at shape
      obtain ⟨⟨rfl,all⟩,h⟩ := shape
      refine ⟨shape_parts_repeat all,?_⟩
      intro vs len
      refine .empty ?_
      constructor
      · intro empty
        cases ps with
        | nil => simpa [List.isEmpty,Bool.and_eq_true,beq_iff_eq] using h
        | cons p ps => simp [empty] at len
      · intro nonempty
        cases ps with
        | nil => have z : vs = [] := List.length_eq_zero_iff.mp (by simpa using len); exact (nonempty z).elim
        | cons p ps => simpa [List.isEmpty] using h
  | wrap tag =>
    cases t <;> simp only [Shape.make,Shape.variant] at shape <;> try contradiction
    case enum i a =>
      cases h1 : (g.S.D.variants i a)[tag]? with
      | none => simp [h1] at shape
      | some us =>
        cases us with
        | nil => simp [h1] at shape
        | cons u us =>
          cases us with
          | cons => simp [h1] at shape
          | nil =>
            cases h2 : (g.S.D.variants i a)[1-tag]? with
            | none => simp [h1,h2] at shape
            | some ts =>
              cases ts with
              | cons => simp [h1,h2] at shape
              | nil =>
                cases ps with
                | nil => simp [h1,h2] at shape
                | cons p ps =>
                  cases ps with
                  | cons => simp [h1,h2] at shape
                  | nil =>
                    simp only [makeTypes,Shape.variant,h1,Option.getD_some]
                    refine ⟨by simpa [h1,h2,Shape.parts] using shape,?_⟩
                    intro vs len
                    have l : vs.length = 1 := by simpa using len
                    cases vs with
                    | nil => simp at l
                    | cons v vs =>
                      cases vs with
                      | nil => exact .wrap h1 h2
                      | cons => simp at l
  | clo => cases ordinary
  | mark => cases ordinary
  | bare => simp [Shape.make] at shape

/-- A successful machine part-list evaluation preserves the number of
parts. This is independent of which values were chosen. -/
theorem makes_length {st s : St} {ρ : Env} {ps : List Part} {vs : List Val}
    (h : makes st ρ ps = .ok (vs,s)) : vs.length = ps.length := by
  induction ps generalizing st s vs with
  | nil => simp [makes] at h; obtain ⟨rfl,_⟩ := h; rfl
  | cons p ps ih =>
    simp only [makes,bind] at h
    obtain ⟨⟨v,s₁⟩,_,h⟩ := Got.bind_ok h
    obtain ⟨⟨l,s₂⟩,h₁,h⟩ := Got.bind_ok h
    cases h
    simp [ih h₁]

theorem makeReady_grown {g g' : Call} {how : Make} {t : Ty} {ts : List Ty} {vs : List Val}
    (grow : Grown g g') (h : MakeReady g how t ts vs) : MakeReady g' how t ts vs := by
  obtain ⟨U,rfl,_⟩ := grow
  cases h <;> constructor <;> assumption

/-- The actual address-as-integer check at the fixed post-parts state.
It is an executable condition, not an assumption over arbitrary states. -/
def metadataRaw (c : Cx) (x : Nat) (ps : List Part) (w : W) : Bool :=
  ((deref (c.f.types.getD x .void)).isSome && ps.any (fun | .num _ => true | _ => false)) ||
    (ps.anyM (defIntCheck x) c w).1

theorem defIntCheck_frame {c : Cx} {x : Nat} {f : Fact} {p : Part} :
    Tri c (fun w => w.f = f) (defIntCheck x p) fun _ w => w.f = f := by
  cases p <;> try exact tri_pure (fun _ h => h)
  unfold defIntCheck ty
  refine by_read ?_
  exact tri_bind (find_f (c := c) (f := f)) fun _ => tri_pure fun _ h => h

theorem defIntList_frame {c : Cx} {x : Nat} {f : Fact} {ps : List Part} :
    Tri c (fun w => w.f = f) (ps.anyM (defIntCheck x)) fun _ w => w.f = f := by
  induction ps with
  | nil => exact tri_pure fun _ h => h
  | cons p ps ih =>
    simp only [List.anyM_cons]
    refine tri_bind defIntCheck_frame fun b => ?_
    cases b
    · exact ih
    · exact tri_pure fun _ h => h

/-- The raw test may inspect places, but leaves the Fact unchanged. -/
theorem defMetadata_exact (c : Cx) (x : Nat) (ps : List Part) (gs : List Judge.Got) (all : List Nat) (w : W) :
    defMetadata x ps gs all c w =
      (if metadataRaw c x ps w then { mergedGot gs all with v := { (mergedGot gs all).v with loans := [loan .raw true] } } else mergedGot gs all,
       (ps.anyM (defIntCheck x) c w).2) := by
  change ((do
    let addr := (deref (← ty x)).isSome && ps.any (fun | .num _ => true | _ => false)
    let int ← ps.anyM (defIntCheck x)
    return if addr || int then { mergedGot gs all with v := { (mergedGot gs all).v with loans := [loan .raw true] } } else mergedGot gs all : J Judge.Got) c w) = _
  unfold metadataRaw ty
  simp only [bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure]
  generalize he : (ps.anyM (defIntCheck x) c w) = ans
  cases ans
  rfl

theorem defMetadata_merge_checked {c : Cx} {x : Nat} {ps : List Part} {gs : List Judge.Got} {all : List Nat} {w : W}
    (ready : metadataRaw c x ps w = false) (ok : Ok c (defMetadata x ps gs all c w).2) :
    (defMetadata x ps gs all c w).2.f = w.f ∧ (defMetadata x ps gs all c w).1 = mergedGot gs all := by
  rw [defMetadata_exact] at ok ⊢
  simp only [ready,Bool.false_eq_true,ite_false]
  exact ⟨(defIntList_frame (c := c) (x := x) (f := w.f)).spec w rfl ok,trivial⟩

theorem defPrepare_merge_checked {c : Cx} {x : Nat} {extra : Bool} {ps : List Part} {w : W}
    (ready : metadataRaw c x ps (defPartsJ extra (defPtr c x) ps c w).2 = false)
    (ok : Ok c (defPrepare c x extra ps c w).2) :
    let mid := defPartsJ extra (defPtr c x) ps c w
    (defPrepare c x extra ps c w).2.f = mid.2.f ∧
      (defPrepare c x extra ps c w).1 = mergedGot mid.1 (mid.2.f.marks.map (·.var)) := by
  simp only [defPrepare_run] at ok ⊢
  exact defMetadata_merge_checked ready ok

/-- Successful evaluation of a numeric part returns an integer, never junk. -/
theorem num_part_not_junk {st s : St} {ρ : Env} {e : NumE} {v : Val}
    (h : Part.make st ρ none (.num e) = .ok (v,s)) : v ≠ .junk := by
  rw [part_num_machine] at h
  obtain ⟨⟨n,s'⟩,_,h⟩ := Got.bind_ok h
  cases h
  intro e
  cases e

/-- A successful whole-variable copy reads a settled scalar before
changing only its bookkeeping. No invariant over global values is used. -/
theorem take_scalar_not_junk {g : Call} {ρ : Env} {st s : St} {x : Nat} {v : Val}
    (settled : Settled g ρ st)
    (source : ∀ o, ρ.lookup x = some o → ((g.T o).ty.int = true ∨ (g.T o).ty = .bool))
    (h : Part.make st ρ none (.take ⟨.var x,[]⟩ false) = .ok (v,s)) : v ≠ .junk := by
  cases e : ρ.lookup x with
  | none => simp [Part.make,St.find,St.place,Env.obj,e,bind,Got.bind] at h
  | some o =>
    have notJunk : st.read {o := o} ≠ .ok .junk := by
      intro hr
      apply settled x o e (source o e)
      simpa [St.var,Env.obj,e,bind,Got.bind] using hr
    simp only [Part.make,St.find,St.place,Env.obj,e,St.at_,bind,Got.bind] at h
    cases hr : st.read {o := o} with
    | bad => simp [hr] at h
    | stop => simp [hr] at h
    | ok u =>
      intro hv; subst v
      simp only [hr,Got.bind] at h
      cases u <;> try (simp at h; done)
      case junk => exact (notJunk hr).elim
      all_goals simp only [Bool.false_eq_true,ite_false] at h
      all_goals split at h <;> cases h

/-- This is the I condition on the actual source form, before any part
runs, together with its source scalar type in the input environment. -/
def ScalarDefSource (g : Call) (ρ : Env) (t : Ty) (how : Make) (ps : List Part) : Prop :=
  (t.int = true ∨ t = .bool) → how = .same →
    (∃ e, ps = [.num e]) ∨
    (∃ x, ps = [.take ⟨.var x,[]⟩ false] ∧ ∀ o, ρ.lookup x = some o → ((g.T o).ty.int = true ∨ (g.T o).ty = .bool))

theorem scalar_ready_from_def_source {g : Call} {ρ : Env} {st s : St} {t : Ty} {how : Make} {ps : List Part} {ts : List Ty} {vs : List Val} {v : Val}
    (settled : Settled g ρ st) (source : ScalarDefSource g ρ t how ps)
    (ready : MakeReady g how t ts vs)
    (made : makes st ρ ps = .ok (vs,s)) (build : built s ρ how vs = .ok v) : ScalarReady t v := by
  by_cases same : how = .same
  · subst how
    intro scalar
    rcases source scalar rfl with ⟨e,rfl⟩ | ⟨x,rfl,ty⟩
    · simp only [makes,bind] at made
      obtain ⟨⟨u,s'⟩,he,made⟩ := Got.bind_ok made
      cases made
      cases build
      exact num_part_not_junk he
    · simp only [makes,bind] at made
      obtain ⟨⟨u,s'⟩,he,made⟩ := Got.bind_ok made
      cases made
      cases build
      exact take_scalar_not_junk settled ty he
  · exact make_ready_scalar ready same

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Judge's defLit is the exact integer produced by the actual machine
part and Make.same, without a separate post-value condition. -/
theorem def_lit_actual {st s : St} {ρ : Env} {how : Make} {ps : List Part} {vs : List Val} {v : Val} {z : Int}
    (made : makes st ρ ps = .ok (vs,s)) (build : built s ρ how vs = .ok v)
    (lit : defLit how ps = some z) : v = .int z := by
  cases how <;> try (simp [defLit] at lit; done)
  case same =>
    cases ps with
    | nil => simp [defLit] at lit
    | cons p ps =>
      cases ps with
      | cons => simp [defLit] at lit
      | nil =>
        cases p <;> simp [defLit] at lit
        case num e =>
          cases e <;> simp [defLit] at lit
          rename_i n
          subst z
          simp [makes,Part.make,NumE.eval,bind,Got.bind] at made
          obtain ⟨rfl,rfl⟩ := made
          simpa [built] using build.symm

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

theorem event_def_ordinary_checked_core {M : Form} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {how : Make} {ps : List Part}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x how ps) (hj : ((M.cx k).f.evs.getD i default).what = .def_ x how ps)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (ordinary : defOrdinary how)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x)
    (metaReady : metadataRaw (M.cx k) x ps
      (defPartsJ ((M.cx k).f.evs.getD i default).extra (defPtr (M.cx k) x) ps (M.cx k) (reset w i)).2 = false)
    (shape : makeShapeExtended M.S k (M.S.ty k x) how ps = true)
    (rules : DeadCorePartsRules M.S (M.cx k) k ((M.cx k).f.evs.getD i default).extra
      (defPtr (M.cx k) x) ρ (M.dead k i) ps (makeTypes M.S (M.S.ty k x) how ps) (reset w i) [])
    (okParts : PartsOk (M.cx k) ((M.cx k).f.evs.getD i default).extra (defPtr (M.cx k) x) ps (reset w i))
    (prepare : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      Ok (M.cx k) p.2)
    (scalarSource : ScalarDefSource g ρ (g.S.ty k x) how ps)
    (assign : ∀ g' vs v s, Grown g g' → makes st ρ ps = .ok (vs,s) → built s ρ how vs = .ok v →
      let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      AtCore (M.cx k) g' ρ s p.2.f → Live M.S g' k ρ s (M.dead k i) →
      AssignAfterContracts (M.cx k) g' k ρ s p.2 x v p.1)
    (check : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      assignSiteCheck (M.cx k).f fn e (M.dead k i) p.2.f = true ∧ arenaNamesCheck p.2.f = true)
    (okGets : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      Ok (M.cx k) (gets x p.1 (M.cx k) p.2).2)
    (numbers : ∀ vs s v s' ρ', makes st ρ ps = .ok (vs,s) → built s ρ how vs = .ok v →
      Base.set s ρ x v = .ok (s',ρ') →
      let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      ∃ ν, numOf ρ' s' ν ∧ Num.Holds (defTail (M.cx k) x how ps w.f.nums (M.cx k) (gets x p.1 (M.cx k) p.2).2).2.f.nums ν)
    (okClean : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      let tail := (defTail (M.cx k) x how ps w.f.nums (M.cx k) (gets x p.1 (M.cx k) p.2).2).2
      Ok (M.cx k) (cleanJ e.gone (M.cx k) tail).2)
    (clean : ∀ g' s ρ', Grown g g' → EnvStep (binds e.what) ρ ρ' → let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      let tail := (defTail (M.cx k) x how ps w.f.nums (M.cx k) (gets x p.1 (M.cx k) p.2).2).2
      CoreCleanRule M.S (M.cx k) k rest g' ρ' s tail e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  have shape' : makeShapeExtended g.S k (g.S.ty k x) how ps = true := by rw [live.world]; exact shape
  obtain ⟨_,shapeReady⟩ := shape_make_extended_ready ordinary shape'
  have eqTypes : makeTypes g.S (g.S.ty k x) how ps = makeTypes M.S (M.S.ty k x) how ps := by rw [live.world]
  let ts := makeTypes M.S (M.S.ty k x) how ps
  let c := M.cx k
  let extra := (c.f.evs.getD i default).extra
  let mid := defPartsJ extra (defPtr c x) ps c (reset w i)
  let p := defPrepare c x extra ps c (reset w i)
  have prep : p.2.f = mid.2.f ∧ p.1 = mergedGot mid.1 (mid.2.f.marks.map (·.var)) :=
    defPrepare_merge_checked metaReady prepare
  rw [step_ev hf he]
  simp only [evE,hw]
  refine Safe.bind (def_parts_core rules (l := []) rfl h live (by simp [Carried]) okParts) fun (vs,s) actual ⟨g',gr,ha,hl,lt,lg,hc⟩ => ?_
  have hc' : Carried g' ρ s (linked vs ts mid.1) := by
    change Carried g' ρ s ([] ++ linked vs ts mid.1) at hc
    simpa only [List.nil_append] using hc
  have ha' : AtCore c g' ρ s p.2.f := by rw [prep.1]; exact ha
  have world' : g'.S.ty k x = handTy c x := by obtain ⟨U,rfl,_⟩ := gr; exact world
  have initialReady := shapeReady vs (makes_length actual)
  have ready' : MakeReady g' how (g'.S.ty k x) (makeTypes M.S (M.S.ty k x) how ps) vs := by
    have sameWorld : g'.S = g.S := by obtain ⟨_,rfl,_⟩ := gr; rfl
    rw [sameWorld,← eqTypes]
    exact makeReady_grown gr initialReady
  have build := make_ready (all := mid.2.f.marks.map (·.var)) ready' lt lg hc' 
  refine Safe.bind build fun v builtOk ⟨fit,said,full⟩ => ?_
  rw [← prep.2] at said full
  have scalar : ScalarReady (g'.S.ty k x) v := by
    have sameWorld : g'.S = g.S := by obtain ⟨_,rfl,_⟩ := gr; rfl
    rw [sameWorld]
    exact scalar_ready_from_def_source live.settled scalarSource initialReady actual builtOk
  refine Safe.bind (assign_checked_grow_core ha' hl fit scalar world' (world' ▸ said) full
    (List.mem_of_getElem? he) (by simp [writesSlot,hw]) check (assign g' vs v s gr actual builtOk ha' hl) okGets) fun (s',ρ') hs ⟨g'',gr',value,ha'',hl'⟩ => ?_
  have tail := defTail_core (how := how) (ps := ps) (known := w.f.nums) ha''
    (fun z hz => by rw [← def_lit_actual actual builtOk hz]; exact value)
    (numbers vs s v s' ρ' actual builtOk hs)
  exact done_core_live_dead (w := w) (i := i) (mid := (defTail c x how ps w.f.nums c (gets x p.1 c p.2).2).2) (gr.trans gr') tail hl' okClean (clean g'' s' ρ' (gr.trans gr') (hw ▸ EnvStep.set hs))
    (congrArg W.f (def_ordinary_after hj ordinary gone).symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro p hp; rw [hw] at hp; cases hp)

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

theorem PendingCore.same {c : Cx} {g : Call} {ρ : Env} {st s : St} {f : Fact} {x : Nat}
    (h : PendingCore c g ρ st f x) (hs : Same st s) : PendingCore c g ρ s f x :=
  ⟨h.at_.same hs,h.pending.same hs,h.full⟩

def PendingCoreCleanRule (S : World) (c : Cx) (k : Nat) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (w : W) (l : List (Nat × Bool)) (x : Nat) (dead : List Nat) : Prop :=
  PendingCore c g ρ st w.f x → Live S g k ρ st dead → PendingFresh g ρ st x →
  Ok c ((cleanJ l c) w).2 →
  Safe (rest (.vars l ρ) st) fun (_,s') =>
    ∃ g', Grown g g' ∧ PendingCore c g' ρ s' ((cleanJ l c) w).2.f x ∧
      Live S g' k ρ s' dead ∧ PendingFresh g' ρ s' x

theorem pending_done_core_any_dead {M : MaskForm} {rest : Rest} {k i x : Nat} {e : Ev}
    {g g' : Call} {ρ : Env} {st : St} {w mid : W} {d : List Nat}
    (grown : Grown g g') (h : PendingCore (M.cx k) g' ρ st mid.f x)
    (live : Live M.S g' k ρ st d) (fresh : PendingFresh g' ρ st x)
    (eq : judgeAfter (M.cx k) i w = (cleanJ e.gone (M.cx k) mid).2)
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k) mid).2))
    (clean : PendingCoreCleanRule M.S (M.cx k) k rest g' ρ st mid e.gone x d)
    (dead : DeadEdges M.toForm k e d)
    (hb : e.by_ = .any) (hj : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ t ∈ e.to, M.pending k t = some x)
    (edge : MaskCoreEdgeRule M rest k i w g ρ)
    (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (doneE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  unfold doneE
  refine Safe.bind (clean h live fresh ok) fun (_,s) _ ⟨g'',gr,hp,hl,hf⟩ => ?_
  rw [on_pick notTag]
  simp only [pick,hb]
  refine Safe.bind (pickAny_safe e s) fun (j,s') _ hs => ?_
  unfold goE
  split
  · rename_i t hm
    have mem : (t,(judgeAfter (M.cx k) i w).f) ∈ (goes (M.cx k) i w).2 := by
      rw [goes_any hj ends,ht]
      exact List.mem_map.mpr ⟨t,List.mem_of_getElem? hm,rfl⟩
    refine edge g'' s' t _ (grown.trans gr) mem ?_
    rw [plan t (List.mem_of_getElem? hm),eq]
    exact ⟨hp.same hs,(hl.same hs).weaken (dead t (List.mem_of_getElem? hm)),fun _ eq => by cases eq; exact hf.same hs⟩
  · trivial

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2500000

/-- The actual bounded search of function codes during closure capture
updates the function table summary, not the running Fact. -/
theorem tri_lies_fact {c : Cx} {f : Fact} {l : Loc} :
    Tri c (fun w => w.f = f) (lies l) fun _ w => w.f = f := by
  cases l <;> unfold lies
  · exact by_vf fun _ => tri_pure fun _ h => h.2
  · exact by_read (tri_pure fun _ h => h)
  · exact by_get fun _ => tri_pure fun _ h => h.2
  · exact by_read (tri_pure fun _ h => h)
  all_goals exact tri_pure fun _ h => h

theorem tri_behindAt_fact {c : Cx} {f : Fact} {l : Loc} :
    Tri c (fun w => w.f = f) (behindAt l) fun _ w => w.f = f := by
  cases l <;> unfold behindAt <;> try exact tri_pure fun _ h => h
  unfold behind
  exact by_read (tri_pure fun _ h => h)

theorem tri_funsAt_fact {c : Cx} {f : Fact} {l : List Loan} :
    Tri c (fun w => w.f = f) (funsAt l) fun _ w => w.f = f := by
  unfold funsAt
  refine by_seq (show Tri c (fun w => w.f = f) places (fun _ w => w.f = f) from ⟨fun _ h => h,fun _ h _ => h⟩) fun n => ?_
  refine by_seq (Ku.Event.tri_onward_f (fun a => by_seq tri_lies_fact fun vs => tri_pure fun _ h => h) n _) fun r => ?_
  refine by_seq ((tri_mapM (Z := fun _ _ => True) (P := fun w => w.f = f) (l := r)
    (fun a _ => by_seq tri_behindAt_fact fun own => by_seq tri_lies_fact fun vs => tri_pure fun _ h => ⟨h,trivial⟩)).post fun _ _ h => h.1) fun _ => ?_
  exact tri_pure fun _ h => h

theorem tri_getsFuns_fact {c : Cx} {f : Fact} {j x : Nat} {v : VF} :
    Tri c (fun w => w.f = f) (getsFuns j x v) fun _ w => w.f = f := by
  unfold getsFuns
  have tail : Tri c (fun w => w.f = f)
      (do let l ← funsAt v.loans; if !l.isEmpty then modify fun w => { w with gets := w.gets ++ [(j,FUNS x,l)] })
      fun _ w => w.f = f := by
    refine by_seq tri_funsAt_fact fun l => ?_
    split
    · exact tri_modify (fun _ h => h) fun _ h => h
    · exact tri_pure fun _ h => h
  split
  · exact by_seq (tri_modify (fun _ h => h) fun _ h => h) fun _ => tail
  · exact tail

def closureCaptureJ (j x : Nat) : J Unit := do
  usable x; touch (.var x); getsFuns j x (← vf x)

theorem tri_closure_capture {c : Cx} {f : Fact} {j x : Nat} :
    Tri c (fun w => w.f = f) (closureCaptureJ j x) fun _ w => w.f = f ∧ (f.vs.getD x {}).has = .full := by
  unfold closureCaptureJ
  refine tri_bind (Q := fun _ w => w.f = f ∧ (f.vs.getD x {}).has = .full)
    ((tri_usable (c := c) (x := x) (P := fun w => w.f = f)).post fun _ w h => ⟨h.1,h.1 ▸ h.2⟩) fun _ => ?_
  let P := fun f' : Fact => f' = f ∧ (f.vs.getD x {}).has = .full
  refine by_seq (tri_touch' (l := .var x) P) fun _ => by_vf fun v => ?_
  exact (tri_pull' (P := fun w => w.f = f) (p := (f.vs.getD x {}).has = .full)
    (tri_getsFuns_fact (c := c) (j := j) (x := x) (v := v) (f := f)).no
    (fun full => tri_getsFuns_fact.post fun _ _ h => ⟨h,full⟩)).pre fun _ h => h.2

-- The fact component of the captured code is the one actually passed to gets.

def closureVF (c : Cx) (j : Nat) (xs : List Nat) : VF :=
  { has := .full, loans := xs.map fun v => loan (.var v) ((c.t.sums.getD j {}).writes.any (·.1 == .var v)), codes := [j] }

def closurePrepare (j : Nat) (xs : List Nat) : J Judge.Got := do
  let c ← read
  xs.forM (closureCaptureJ j)
  return { v := closureVF c j xs, young := ← ages (xs.map .var) }

theorem tri_closure_prepare {c : Cx} {f : Fact} {j : Nat} {xs : List Nat} :
    Tri c (fun w => w.f = f) (closurePrepare j xs) fun G w =>
      w.f = f ∧ G.v = closureVF c j xs ∧ ∀ x ∈ xs, (f.vs.getD x {}).has = .full := by
  unfold closurePrepare
  refine by_read ?_
  refine tri_bind (tri_forM (l := xs) (fun x _ => tri_closure_capture (c := c) (f := f) (j := j) (x := x))) fun _ => ?_
  unfold ages
  refine by_seq (by_read (by_get fun _ => tri_pure fun _ h => h.2)) fun _ => ?_
  exact tri_pure fun _ h => ⟨h.1,rfl,h.2⟩

def closureVal (ρ : Env) (j : Nat) (xs : List Nat) : Val :=
  .code j (xs.filterMap fun x => (ρ.lookup x).map (x, ·))

theorem closure_capture_mem {ρ : Env} {xs : List Nat} {x o : Nat}
    (h : (x,o) ∈ xs.filterMap (fun x => (ρ.lookup x).map (x, ·))) : x ∈ xs ∧ ρ.lookup x = some o := by
  obtain ⟨z,hz,he⟩ := List.mem_filterMap.mp h
  cases e : ρ.lookup z with
  | none => simp [e] at he
  | some v => simp [e] at he; obtain ⟨rfl,rfl⟩ := he; exact ⟨hz,e⟩

theorem closure_val_core {S : World} {c : Cx} {g : Call} {k j : Nat} {ρ : Env} {st : St}
    {d : List Nat} {xs : List Nat} {p : List Ty} {r : Ty}
    (live : Live S g k ρ st d) (nb : g.S.bare = false) (params : S.params j = p) (ret : S.ret j = r)
    (types : ∀ x ∈ xs, S.ty k x = S.ty j x) :
    Fits g.S false g.T (closureVal ρ j xs) (.clo p r) ∧
      Said g ρ st (closureVal ρ j xs) (.clo p r) (closureVF c j xs) := by
  refine ⟨.code (.inr rfl) (live.world ▸ params) (live.world ▸ ret) ?_ ?_ nb, ?_⟩
  · intro x o hm
    obtain ⟨hx,ho⟩ := closure_capture_mem hm
    obtain ⟨bd,ty,txt⟩ := live.fine.env x o ho
    exact ⟨bd,ty.trans (by rw [live.world]; exact types x hx),txt⟩
  · intro p r he; cases he
  · refine ⟨⟨by simp [closureVF],by simp [closureVal],by simp [closureVal,refs],?_,by simp [closureVal,refs]⟩,by simp [closureVal,refs]⟩
    intro q hq
    simp [closureVal,codesOf] at hq
    subst q
    refine ⟨by simp [closureVF],fun _ x hx => ?_⟩
    obtain ⟨hm,ho⟩ := closure_capture_mem hx
    exact ⟨loan (.var x.1) ((c.t.sums.getD j {}).writes.any (·.1 == .var x.1)),List.mem_map.mpr ⟨x.1,hm,rfl⟩,ho⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

def closureMid (c : Cx) (x j : Nat) (xs : List Nat) (w : W) : W :=
  let v := closurePrepare j xs c w
  (gets x v.1 c v.2).2

theorem closure_does {node : Ku.Mean.Node} {x j : Nat} {xs : List Nat} {gone : List (Nat × Bool)}
    (hj : node.what = .def_ x (.clo j xs) []) :
    Judge.does node (some gone) = (do let G ← closurePrepare j xs; gets x G; cleanJ gone) := by
  unfold closurePrepare
  rw [← forIn_unit_event]
  unfold Judge.does closureCaptureJ closureVF cleanJ
  rw [hj]
  funext c w
  rfl

theorem closure_after {c : Cx} {i x j : Nat} {xs : List Nat} {w : W} {e : Ev}
    (hj : (c.f.evs.getD i default).what = .def_ x (.clo j xs) [])
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = (cleanJ e.gone c (closureMid c x j xs (reset w i))).2 := by
  unfold judgeAfter
  rw [gone,closure_does hj]
  rfl

/-- A closure does not evaluate any parts in the compiler's Mean row.
The actual captured variable list is checked by Judge.usable and the
same closure value is installed by Base.set. G must establish the
function-code and calling contracts separately. -/
theorem event_def_closure_core {M : Form} {pr : Prog} {rest : Rest} {fuel k i x j : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {xs : List Nat} {p : List Ty} {r : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x (.clo j xs) [])
    (hj : ((M.cx k).f.evs.getD i default).what = .def_ x (.clo j xs) [])
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x) (nb : g.S.bare = false) (dest : g.S.ty k x = .clo p r)
    (params : M.S.params j = p) (ret : M.S.ret j = r)
    (types : ∀ y ∈ xs, M.S.ty k y = M.S.ty j y)
    (okPrep : Ok (M.cx k) (closurePrepare j xs (M.cx k) (reset w i)).2)
    (assign : let z := closurePrepare j xs (M.cx k) (reset w i)
      AssignDeadRule (M.cx k) g k ρ st z.2 x (closureVal ρ j xs) z.1 (M.dead k i))
    (okGets : Ok (M.cx k) (closureMid (M.cx k) x j xs (reset w i)))
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (closureMid (M.cx k) x j xs (reset w i))).2)
    (clean : ∀ g' s ρ', Grown g g' → EnvStep (binds e.what) ρ ρ' → CoreCleanRule M.S (M.cx k) k rest g' ρ' s
      (closureMid (M.cx k) x j xs (reset w i)) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  let c := M.cx k
  let prep := closurePrepare j xs c (reset w i)
  obtain ⟨fact,hmeta,full⟩ := (tri_closure_prepare (c := c) (f := w.f) (j := j) (xs := xs)).spec (reset w i) rfl okPrep
  have hp : AtCore c g ρ st prep.2.f := fact.symm ▸ h
  have ⟨fit,said⟩ := closure_val_core (c := c) live nb params ret types
  have hg : prep.1.v.has = .full := by rw [hmeta]; rfl
  have fit' : Fits g.S false g.T (closureVal ρ j xs) (g.S.ty k x) := dest.symm ▸ fit
  have said' : Said g ρ st (closureVal ρ j xs) (handTy c x) prep.1.v := by rw [hmeta,← world,dest]; exact said
  have ready : ScalarReady (g.S.ty k x) (closureVal ρ j xs) := by intro _ h; cases h
  rw [step_ev hf he]
  simp only [evE,hw]
  change Safe ((Base.set st ρ x (closureVal ρ j xs)).bind fun (s,r) => doneE rest k e s r) _
  refine Safe.bind (assign_core hp live fit' ready world said' hg assign okGets) fun (s,ρ') hset ⟨g',gr,_,ha,hl⟩ => ?_
  exact done_core_live_dead (w := w) (i := i) gr ha hl okClean (clean g' s ρ' gr (hw ▸ EnvStep.set hset))
    (congrArg W.f (closure_after hj gone).symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro q hq; rw [hw] at hq; cases hq)

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2500000

theorem got2_marks {c : Cx} {g : Call} {ρ : Env} {st : St} {x : Nat} {v : Val} {t : Ty} {f f' : Fact}
    (h : Got2 c g ρ st x v t f f') (m : List MF) : Got2 c g ρ st x v t f {f' with marks := m} := by
  obtain ⟨f1,A,h1,h2⟩ := h.mid
  exact ⟨f1,A,h1.marks m,h2⟩

/-- H supplies the *final* mark table; no intermediate Cov is asserted
between a physical mark installation and the Judge's mark update. -/
theorem existing_set_marks_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {w : W} {y : Nat} {v : Val} {G : Judge.Got} {d : List Nat} {m : List MF}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k y)) (ready : ScalarReady (g.S.ty k y) v)
    (world : g.S.ty k y = handTy c y)
    (said : Said g ρ st v (handTy c y) G.v) (full : G.v.has = .full)
    (dest : BaseExistingSlot c g ρ st y)
    (ok : Ok c (gets y G c w).2)
    (aside : ∀ s, Base.set st ρ y v = .ok (s,ρ) → Aside g ρ s { (gets y G c w).2.f with marks := m }) :
    Safe (Base.set st ρ y v) fun (s,r) =>
      r = ρ ∧ s.var r y = .ok v ∧ AtCore c g r s { (gets y G c w).2.f with marks := m } ∧ Live S g k r s d := by
  obtain ⟨o,b,ho,hb,hl⟩ := dest.place
  have read : st.read {o := o} = .ok b.val := by simp [St.read,St.obj,hb,hl,bind,Got.bind,Val.get]
  have hr : st.var ρ y = .ok b.val := by simpa [St.var,Env.obj,ho,bind,Got.bind] using read
  let s0 := st.loses b.val
  have same : Same st s0 := same_loses
  have read' : s0.read {o := o} = .ok b.val := same.read.trans read
  obtain ⟨s,write⟩ := read_write_exists read' v
  have noArena : NoArenaAt s0 o := by
    intro i b hb
    rw [same.objs] at hb
    exact dest.arena o ho i b hb
  have tyeq : (g.T o).ty = handTy c y := (h.typ.vars y o ho).1
  have fit' : Fits g.S false g.T v (handTy c y) := world ▸ fit
  have wr : Wr c g ρ s0 {o := o} v s {loc := .var y} (handTy c y) :=
    ⟨same.mem live.fine.mem,write,whole_write_lasts write noArena,by simpa [tyAt] using tyeq,
      fit',variable_way ho,same.tab h.tab,dest.apart,by intro hnode; rw [(h.typ.vars y o ho).2] at hnode; cases hnode⟩
  have he : Base.set st ρ y v = .ok (s,ρ) := by
    simp [Base.set,ho,hr,bind,Got.bind,show (st.loses b.val).write {o := o} v = .ok s from write]
  have hb' : s0.objs[o]? = some b := by rw [same.objs]; exact hb
  have hv : s.var ρ y = .ok v := by
    simp [St.var,Env.obj,ho,bind,Got.bind,write_root_read write wr.lasts ⟨b,hb',hl⟩]
  have hgot := (tri_gets_f h.typ.D fit' (same_said same said) full (f := w.f) (y := y)).spec w rfl ok
  have cov := gets_cov h.typ.D (same.cov h.cov) ho rfl wr (got2_marks hgot m) (aside s he)
  have typ := root_write_typ_core wr (h.typ.same same) rfl
  have tab := var_root_tab wr (same.tab h.tab) (live.toLiveBase.local_bound ho) (h.typ.vars y o ho).2
  have hlive := (live.same same).write_core (h.same same) ((live.same same).fine.write wr.ty (fits_relax fit') write) write
    (fun z hz _ => by rw [tyeq,← world]; exact ready)
  have moreEq := gets_more_fact ok
  have more : More g ρ s { (gets y G c w).2.f with marks := m } := by
    change More g ρ s (gets y G c w).2.f
    by_cases old : (w.f.vs.getD y {}).has = .none
    · have hnone : b.val = .none := (h.cov.vars y o b ho hb hl).empty old
      have empty : s0.read {o := o} = .ok .none := read'.trans (congrArg Got.ok hnone)
      have keep : (gets y G c w).2.f.more = w.f.more := by rw [moreEq,getsMore,ite_eq_left old]
      exact More.write_empty_root (h.more.same same) ((live.same same).fine.mem.size.symm) empty write wr.lasts (.inl keep)
    · exact More.none (by rw [moreEq,getsMore,ite_eq_right old])
  rw [he]
  exact ⟨rfl,hv,⟨cov,typ,tab,more⟩,hlive⟩

theorem fresh_set_marks_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {d : List Nat} {x : Nat} {v : Val} {G : Judge.Got} {m : List MF}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v)
    (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (fresh : ρ.lookup x = none) (mine : g.mine x = true) (hx : x < w.f.vs.size)
    (ok : Ok c (gets x G c w).2)
    (asideOld : Aside (newVarG g k x) ρ st w.f)
    (asideSet : Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) { (gets x G c w).2.f with marks := m }) :
    Grown g (newVarG g k x) ∧ Live S (newVarG g k x) k (newEnv ρ st x) (newSt st v) (d.filter (· != x)) ∧
      AtCore c (newVarG g k x) (newEnv ρ st x) (newSt st v) { (gets x G c w).2.f with marks := m } := by
  let U := g.T.push ⟨g.S.ty k x,false,false⟩
  have le : Objs.le g.T U := Objs.le_push
  have oldCov := grown_cov le live.fine.mem h.cov (fun p a h => live.asked_bound h) asideOld
  have oldTyp := h.typ.grow (U := U) le live.fine.mem (fun x o h => (live.fine.env x o h).1)
    (fun x d r h => Nat.lt_of_lt_of_le (live.outs_before x d r h) live.base_le)
    (Nat.le_trans live.globals_le live.base_le) (push_kinds_core h.typ _ (by simp))
  have oldTab := grown_tab le live.fine.mem h.tab
  have bound' : NewBoundary (newVarG g k x) ρ st :=
    ⟨live.toLiveBase.boundary.vars,live.toLiveBase.boundary.outs,live.toLiveBase.boundary.globs⟩
  have fit' : Fits g.S false U v (handTy c x) := world ▸ fits_le le fit
  have said' := grown_said le (world ▸ fit) said
  have hg := (tri_gets_f oldTyp.D fit' said' full (f := w.f) (y := x)).spec w rfl ok
  have cov := fresh_gets_cov oldCov fresh hx bound' (got2_marks hg m) asideSet
  have kind : U st.objs.length = ⟨g.S.ty k x,false,false⟩ := by
    rw [live.fine.mem.size]; simp [U,Objs.push]
  have slot : NewSlot c (newVarG g k x) st x v := by
    refine ⟨?_,?_,?_,?_⟩
    · change (U st.objs.length).ty = handTy c x; rw [kind,world]
    · change (U st.objs.length).node = false; rw [kind]
    · change (U st.objs.length).text = false; rw [kind]
    · intro _
      change Fits g.S false U v (U st.objs.length).ty
      rw [kind]; exact fits_le le fit
  have typ := new_typ_core oldTyp slot
  have tab := new_tab (x := x) (v := v) oldTab bound'
  have grow : Grown g (newVarG g k x) := ⟨U,rfl,le⟩
  have moreEq := gets_more_fact ok
  have keep : (gets x G c w).2.f.more = w.f.more ∨ (gets x G c w).2.f.more = none := by
    rw [moreEq]
    by_cases old : (w.f.vs.getD x {}).has = .none
    · left; exact if_pos old
    · right; exact if_neg old
  have root : ∀ p, w.f.more = some p → p.root ≠ .var x := by
    intro p hm eq
    obtain ⟨_,hh⟩ := h.more p hm
    obtain ⟨a,l,n,room,t,v,hp,_⟩ := hh st rfl
    simp [St.place,eq,Env.obj,fresh,bind,Got.bind] at hp
  have more := h.more.new_env grow live.fine.mem.size.symm keep root (v := v)
  exact ⟨grow,live.new_env grow (fresh_set_fine_push live.fine fit fresh) mine ready,⟨cov,typ,tab,more⟩⟩

structure AssignMarksRule (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St)
    (w : W) (x : Nat) (v : Val) (G : Judge.Got) (d : List Nat) (m : List MF) : Prop where
  mine : g.mine x = true
  dest : ExistingSlot c g ρ st x d ∨ ρ.lookup x = none ∧ x < w.f.vs.size
  oldAside : ρ.lookup x = none → Aside (newVarG g k x) ρ st w.f
  newAside : ρ.lookup x = none → Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) { (gets x G c w).2.f with marks := m }
  existingAside : ∀ s, Base.set st ρ x v = .ok (s,ρ) → Aside g ρ s { (gets x G c w).2.f with marks := m }

theorem assign_marks_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Judge.Got} {d : List Nat} {m : List MF}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v)
    (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (rule : AssignMarksRule c g k ρ st w x v G d m) (ok : Ok c (gets x G c w).2) :
    Safe (Base.set st ρ x v) fun (s,r) =>
      ∃ g', Grown g g' ∧ s.var r x = .ok v ∧ AtCore c g' r s { (gets x G c w).2.f with marks := m } ∧ Live S g' k r s d := by
  rcases rule.dest with dest | ⟨fresh,hx⟩
  · exact (existing_set_marks_core h live fit ready world said full (dest.base live rule.mine) ok rule.existingAside).map
      (fun (s,r) ⟨_,hv,ha,hl⟩ => ⟨g,Grown.refl _,hv,ha,hl⟩)
  · obtain ⟨grow,hl,ha⟩ := fresh_set_marks_core h live fit ready world said full fresh rule.mine hx ok
      (rule.oldAside fresh) (rule.newAside fresh)
    simp only [Base.set,fresh]
    have hv : (newSt st v).var (newEnv ρ st x) x = .ok v := by
      simp [St.var,Env.obj,St.read,St.obj,bind,Got.bind,Val.get]
    exact ⟨newVarG g k x,grow,hv,ha,hl.weaken (fun _ hm => (List.mem_filter.mp hm).1)⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

def markArenas (c : Cx) (t : Nat) (gs : List Judge.Got) (ms : List MF) : List (Loc × Nat) :=
  match gs with
  | a :: _ => if onlyArena c.D t then [(Loc.glob 0,t)] else if a.marks.isEmpty then a.v.loans.map fun l => (l.loc,t)
      else match (ms.filter fun m => a.marks.contains m.var).map (·.arenas) with | [] => [] | x :: l => l.foldl oneOf x
  | [] => []

def markDefGot (gs : List Judge.Got) (w : W) : Judge.Got :=
  { mergedGot gs (w.f.marks.map (·.var)) with v := {has := .full} }

def markDefList (c : Cx) (x t : Nat) (gs : List Judge.Got) (before after : W) : List MF :=
  ⟨x,markArenas c t gs before.f.marks,[],[],[]⟩ :: after.f.marks.filter (·.var != x)

def markDefMid (c : Cx) (x t : Nat) (extra : Bool) (ps : List Part) (w : W) : W :=
  let mid := defPartsJ extra (defPtr c x) ps c w
  let after := (gets x (markDefGot mid.1 mid.2) c mid.2).2
  {after with f := {after.f with marks := markDefList c x t mid.1 mid.2 after}}

def markDefRun (x t : Nat) (extra : Bool) (ps : List Part) (gone : List (Nat × Bool)) : J Unit := do
  let c ← read
  let gs ← defPartsJ extra (defPtr c x) ps
  let all ← allMarks
  let G := mergedGot gs all
  let ms := (← get).f.marks
  gets x {G with v := {has := .full}}
  upd fun f => {f with marks := ⟨x,markArenas c t gs ms,[],[],[]⟩ :: f.marks.filter (·.var != x)}
  cleanJ gone

theorem mark_def_does {node : Ku.Mean.Node} {x j t : Nat} {ps : List Part} {gone : List (Nat × Bool)}
    (hj : node.what = .def_ x (.mark j t) ps) :
    Judge.does node (some gone) = markDefRun x t node.extra ps gone := by
  unfold Judge.does markDefRun defPartsJ defPartJ defPtr mergedGot markArenas cleanJ
  rw [hj]
  funext c w
  rfl

theorem mark_def_after {c : Cx} {i x j t : Nat} {ps : List Part} {w : W} {e : Ev}
    (hj : (c.f.evs.getD i default).what = .def_ x (.mark j t) ps)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = (cleanJ e.gone c (markDefMid c x t (c.f.evs.getD i default).extra ps (reset w i))).2 := by
  unfold judgeAfter
  rw [gone,mark_def_does hj]
  rfl

/-- The actual mark constructor returns a mark value for every list
of carried arguments, without following or writing through a reference. -/
theorem mark_build_core {g : Call} {ρ : Env} {st : St} {j t i : Nat} {args : List Ty} {vs : List Val}
    (nb : g.S.bare = false) (ty : (Mean.isMark g.S.D (.struct i args)).isSome = true) :
    Safe (built st ρ (.mark j t) vs) fun v => Fits g.S false g.T v (.struct i args) ∧
      Said g ρ st v (.struct i args) {has := .full} ∧ ScalarReady (.struct i args) v := by
  have mark : ∀ a since, Fits g.S false g.T (.mark j a since) (.struct i args) ∧
      Said g ρ st (.mark j a since) (.struct i args) {has := .full} ∧ ScalarReady (.struct i args) (.mark j a since) := by
    intro a since
    refine ⟨.mark ty nb,⟨⟨by simp,by simp,by simp [refs],by simp [codesOf],by simp [refs]⟩,by simp [refs]⟩,?_⟩
    intro _ h; cases h
  cases vs with
  | nil => exact mark _ _
  | cons v vs => cases v <;> exact mark _ _

/-- The real .mark branch uses the *post* mark-table metadata when
joining gets with the physical set. H remains responsible for MarksOk
at that final state, not for an untrue transient mark invariant. -/
theorem event_def_mark_core {M : Form} {pr : Prog} {rest : Rest} {fuel k i x j t si : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {ps : List Part} {ts args : List Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x (.mark j t) ps) (hj : ((M.cx k).f.evs.getD i default).what = .def_ x (.mark j t) ps)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x) (nb : g.S.bare = false) (dest : g.S.ty k x = .struct si args)
    (markTy : (Mean.isMark g.S.D (.struct si args)).isSome = true)
    (rules : DeadCorePartsRules M.S (M.cx k) k ((M.cx k).f.evs.getD i default).extra
      (defPtr (M.cx k) x) ρ (M.dead k i) ps ts (reset w i) [])
    (okParts : PartsOk (M.cx k) ((M.cx k).f.evs.getD i default).extra (defPtr (M.cx k) x) ps (reset w i))
    (assign : ∀ g' vs s v, Grown g g' → makes st ρ ps = .ok (vs,s) → built s ρ (.mark j t) vs = .ok v →
      let mid := defPartsJ ((M.cx k).f.evs.getD i default).extra (defPtr (M.cx k) x) ps (M.cx k) (reset w i)
      let G := markDefGot mid.1 mid.2
      let after := (gets x G (M.cx k) mid.2).2
      AtCore (M.cx k) g' ρ s mid.2.f → Live M.S g' k ρ s (M.dead k i) →
      AssignMarksRule (M.cx k) g' k ρ s mid.2 x v G (M.dead k i) (markDefList (M.cx k) x t mid.1 mid.2 after))
    (okGets : let mid := defPartsJ ((M.cx k).f.evs.getD i default).extra (defPtr (M.cx k) x) ps (M.cx k) (reset w i)
      Ok (M.cx k) (gets x (markDefGot mid.1 mid.2) (M.cx k) mid.2).2)
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (markDefMid (M.cx k) x t ((M.cx k).f.evs.getD i default).extra ps (reset w i))).2)
    (clean : ∀ g' s ρ', Grown g g' → EnvStep (binds e.what) ρ ρ' → CoreCleanRule M.S (M.cx k) k rest g' ρ' s
      (markDefMid (M.cx k) x t ((M.cx k).f.evs.getD i default).extra ps (reset w i)) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  let c := M.cx k
  let mid := defPartsJ ((M.cx k).f.evs.getD i default).extra (defPtr c x) ps c (reset w i)
  rw [step_ev hf he]
  simp only [evE,hw]
  refine Safe.bind (def_parts_core rules (l := []) rfl h live (by simp [Carried]) okParts) fun (vs,s) actual ⟨g',gr,ha,hl,_,_,_⟩ => ?_
  have same : g'.S = g.S := by obtain ⟨U,rfl,_⟩ := gr; rfl
  have world' : g'.S.ty k x = handTy c x := by rw [same]; exact world
  have dest' : g'.S.ty k x = .struct si args := by rw [same]; exact dest
  have typ' : (Mean.isMark g'.S.D (.struct si args)).isSome = true := by rw [same]; exact markTy
  refine Safe.bind (mark_build_core (same ▸ nb) typ') fun v builtOk ⟨fit,said,ready⟩ => ?_
  have said' : Said g' ρ s v (handTy c x) (markDefGot mid.1 mid.2).v := by rw [← world',dest']; exact said
  refine Safe.bind (assign_marks_core ha hl (dest'.symm ▸ fit) (dest'.symm ▸ ready) world' said' rfl (assign g' vs s v gr actual builtOk ha hl) okGets)
    fun (s',ρ') hset ⟨g'',gr',_,ha',hl'⟩ => ?_
  exact done_core_live_dead (w := w) (i := i) (gr.trans gr') ha' hl' okClean (clean g'' s' ρ' (gr.trans gr') (hw ▸ EnvStep.set hset))
    (congrArg W.f (mark_def_after hj gone).symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro q hq; rw [hw] at hq; cases hq)

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

theorem pending_alloc_typ_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    (h : TypCore c g ρ st)
    (kind : (g.T st.objs.length).node = true) : TypCore c g ρ (pendingSt st) := by
  have text : (g.T st.objs.length).text = false := by
    cases e : (g.T st.objs.length).text
    · rfl
    · rw [h.text _ e] at kind; cases kind
  refine {h with typed := pending_alloc_typed h.typed kind text,full := ?_,first := ?_}
  · intro n hn
    obtain ⟨b,hb,hl,hv⟩ := h.full n hn
    exact ⟨b,pending_obj_forward hb,hl,hv⟩
  · obtain ⟨b,hb,hl⟩ := h.first
    exact ⟨b,pending_obj_forward hb,hl⟩

theorem grown_core_at {S : World} {c : Cx} {g : Call} {U : Objs} {k : Nat}
    {ρ : Env} {st : St} {f : Fact} {d : List Nat}
    (h : AtCore c g ρ st f) (live : Live S g k ρ st d)
    (le : Objs.le g.T U) (kinds : ∀ o, (U o).text = true → (U o).node = false)
    (aside : Aside {g with T := U} ρ st f) : AtCore c {g with T := U} ρ st f := by
  refine ⟨grown_cov le live.fine.mem h.cov (fun p a h => live.asked_bound h) aside,
    h.typ.grow le live.fine.mem (fun x o h => (live.fine.env x o h).1)
      (fun x d r h => Nat.lt_of_lt_of_le (live.outs_before x d r h) live.base_le)
      (Nat.le_trans live.globals_le live.base_le) kinds,
    grown_tab le live.fine.mem h.tab,?_⟩
  exact h.more.transport ⟨U,rfl,le⟩ live.fine.mem.size.symm (.inl rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)

theorem new_part_grown_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {w : W} {t : Ty} {d : List Nat}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (nb : g.S.bare = false)
    (asideOld : Aside (newG g t) ρ st w.f)
    (asideNew : Aside (newG g t) ρ (pendingSt st) (part .new false c w).2.f) :
    Grown g (newG g t) ∧ AtCore c (newG g t) ρ (pendingSt st) (part .new false c w).2.f ∧
      Fine (newG g t).S (newG g t).T k ρ (pendingSt st) ∧
      Fits (newG g t).S false (newG g t).T (pendingVal st) (.ref t) := by
  let U := g.T.push ⟨t,true,false⟩
  have le : Objs.le g.T U := Objs.le_push
  have grow : Grown g (newG g t) := ⟨U,rfl,le⟩
  have kind : U st.objs.length = ⟨t,true,false⟩ := by rw [live.fine.mem.size]; simp [U,Objs.push]
  have pos : st.objs.length < U.n := by rw [live.fine.mem.size]; simp [U,Objs.push]
  have old : AtCore c (newG g t) ρ st w.f := grown_core_at h live le (push_kinds_core h.typ _ (by simp)) asideOld
  have eq := (judge_new_fact (c := c) (w := w)).1
  have cov : Cov (newG g t) ρ (pendingSt st) (part .new false c w).2.f := by
    rw [eq] at asideNew ⊢
    exact pending_alloc_cov_marks old.cov ⟨live.boundary.vars,live.boundary.outs,live.boundary.globs⟩ asideNew
  have typ := pending_alloc_typ_core old.typ (by change (U st.objs.length).node = true; rw [kind])
  have tab := pending_alloc_tab old.tab (show NewBoundary (newG g t) ρ st from ⟨live.boundary.vars,live.boundary.outs,live.boundary.globs⟩)
  have more : More (newG g t) ρ (pendingSt st) (part .new false c w).2.f :=
    h.more.transport grow live.fine.mem.size.symm (.inl (by rw [eq])) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ _ h => pending_read_old h) (fun _ _ _ _ _ _ h => pending_read_old h)
  have memNew : Mem g.S U (pendingSt st) := mem_push live.fine.mem (.none rfl) (by simp) (by simp) rfl (fun e => by rw [nb] at e; cases e)
  have fineNew : Fine g.S U k ρ (pendingSt st) := ⟨memNew,live.fine.env.le le,live.fine.glob.le le,live.fine.ask.le le⟩
  exact ⟨grow,⟨cov,typ,tab,more⟩,fineNew,.shared pos (by rw [kind]) (by rw [kind]) nb⟩

theorem fresh_set_pending_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x o born : Nat} {G : Judge.Got}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T (.ref o [] true none born true) (g.S.ty k x))
    (world : g.S.ty k x = handTy c x)
    (fresh : ρ.lookup x = none) (hx : x < w.f.vs.size)
    (pending : ∃ b, st.objs[o]? = some b ∧ b.live = true ∧ b.val = .none ∧ b.arena.isSome = true)
    (ok : Ok c (gets x G c w).2)
    (asideOld : Aside {g with T := g.T.push ⟨g.S.ty k x,false,false⟩} ρ st w.f)
    (asideSet : Aside {g with T := g.T.push ⟨g.S.ty k x,false,false⟩}
      (newEnv ρ st x) (newSt st (.ref o [] true none born true)) (mask x (gets x G c w).2.f)) :
    let g' := {g with T := g.T.push ⟨g.S.ty k x,false,false⟩}
    Grown g g' ∧ Fine g'.S g'.T k (newEnv ρ st x) (newSt st (.ref o [] true none born true)) ∧
      PendingCore c g' (newEnv ρ st x) (newSt st (.ref o [] true none born true)) (gets x G c w).2.f x := by
  let U := g.T.push ⟨g.S.ty k x,false,false⟩
  have le : Objs.le g.T U := Objs.le_push
  let fine := live.fine
  let bound := live.boundary
  have old := grown_core_at h live le (push_kinds_core h.typ _ (by simp)) asideOld
  have bound' : NewBoundary {g with T := U} ρ st := ⟨bound.vars,bound.outs,bound.globs⟩
  have cov := set_fresh_pending_cov old.cov fresh hx bound' rfl ok asideSet
  have kind : U st.objs.length = ⟨g.S.ty k x,false,false⟩ := by rw [fine.mem.size]; simp [U,Objs.push]
  have slot : NewSlot c {g with T := U} st x (.ref o [] true none born true) := by
    refine ⟨?_,?_,?_,?_⟩
    · change (U st.objs.length).ty = handTy c x; rw [kind,world]
    · change (U st.objs.length).node = false; rw [kind]
    · change (U st.objs.length).text = false; rw [kind]
    · intro _
      change Fits g.S false U _ (U st.objs.length).ty
      rw [kind]; exact fits_le le fit
  have typ := new_typ_core old.typ slot
  have tab := new_tab (x := x) (v := .ref o [] true none born true) old.tab bound'
  have handle : (newSt st (.ref o [] true none born true)).var (newEnv ρ st x) x =
      .ok (.ref o [] true none born true) := by
    simp [St.var,Env.obj,St.read,St.obj,bind,Got.bind,Val.get]
  obtain ⟨b,hb,hl,hv,ha⟩ := pending
  have hp : Pending (newEnv ρ st x) (newSt st (.ref o [] true none born true)) x :=
    ⟨⟨o,b,born,handle,new_obj_forward hb,hl,hv,ha⟩⟩
  have full := gets_shape_full ((tri_get_shape (c := c) (x := x) (G := G) (f := w.f)).spec w rfl ok) hx
  have grow : Grown g {g with T := U} := ⟨U,rfl,le⟩
  have keep : (mask x (gets x G c w).2.f).more = w.f.more ∨ (mask x (gets x G c w).2.f).more = none := by
    change (gets x G c w).2.f.more = _ ∨ (gets x G c w).2.f.more = _
    rw [gets_more_fact ok]
    by_cases hi : (w.f.vs.getD x {}).has = .none
    · exact .inl (if_pos hi)
    · exact .inr (if_neg hi)
  have root : ∀ p, w.f.more = some p → p.root ≠ .var x := by
    intro p hm eq
    obtain ⟨_,hh⟩ := h.more p hm
    obtain ⟨a,l,n,room,t,v,hp,_⟩ := hh st rfl
    simp [St.place,eq,Env.obj,fresh,bind,Got.bind] at hp
  have more := h.more.new_env (v := .ref o [] true none born true) grow fine.mem.size.symm keep root
  exact ⟨grow,fresh_set_fine_push fine fit fresh,⟨⟨cov,typ,tab,more⟩,hp,full⟩⟩

theorem new_tail_pending_core {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W} {x : Nat}
    (h : PendingCore c g ρ st w.f x) :
    PendingCore c g ρ st (newDefTail c x w).f x := by
  rw [new_tail_fact]
  split
  · exact ⟨⟨{h.at_.cov with flags := fun y l hl => h.at_.cov.flags y l (List.mem_filter.mp hl).1},h.at_.typ,h.at_.tab,h.at_.more⟩,h.pending,h.full⟩
  · exact ⟨⟨{h.at_.cov with size := h.at_.cov.size},h.at_.typ,h.at_.tab,h.at_.more⟩,h.pending,h.full⟩

theorem event_new_fresh_core {M : MaskForm} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x .same [.new])
    (hj : ((M.cx k).f.evs.getD i default).what = .def_ x .same [.new])
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (ty : g.S.ty k x = .ref t) (world : g.S.ty k x = handTy (M.cx k) x) (nb : g.S.bare = false)
    (fresh : ρ.lookup x = none) (mine : g.mine x = true) (hx : x < w.f.vs.size)
    (aside0 : Aside (newG g t) ρ st w.f)
    (aside1 : Aside (newG g t) ρ (pendingSt st) (newPartW (M.cx k) i w).f)
    (aside2 : Aside (newVarG (newG g t) k x) ρ (pendingSt st) (newPartW (M.cx k) i w).f)
    (aside3 : Aside (newVarG (newG g t) k x)
      (newEnv ρ (pendingSt st) x) (newSt (pendingSt st) (pendingVal st))
      (mask x (newDefGets (M.cx k) x (reset w i)).f))
    (okGets : Ok (M.cx k) (newDefGets (M.cx k) x (reset w i)))
    (okClean : Ok (M.cx k) ((cleanJ e.gone (M.cx k) (newTailW (M.cx k) k i x w)).2))
    (clean : PendingCoreCleanRule M.S (M.cx k) k rest (newVarG (newG g t) k x)
      (newEnv ρ (pendingSt st) x) (newSt (pendingSt st) (pendingVal st))
      (newTailW (M.cx k) k i x w) e.gone x (M.dead k i))
    (dead : DeadEdges M.toForm k e (M.dead k i))
    (hb : e.by_ = .any) (hjb : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ u ∈ e.to, M.pending k u = some x)
    (edge : MaskCoreEdgeRule M rest k i w g (newEnv ρ (pendingSt st) x)) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  obtain ⟨grow1,at1,fine1,fit1⟩ := new_part_grown_core (w := reset w i) h live nb aside0 aside1
  have hx1 : x < (newPartW (M.cx k) i w).f.vs.size := by
    rw [(judge_new_fact (c := M.cx k) (w := reset w i)).1]; exact hx
  have hp : ∃ b, (pendingSt st).objs[st.objs.length]? = some b ∧ b.live = true ∧ b.val = .none ∧ b.arena.isSome = true :=
    ⟨_,pending_obj_new st,rfl,rfl,rfl⟩
  have lasts : Lasts st (pendingSt st) := by
    intro o b b' hb hb'
    rw [pending_obj_forward hb] at hb'; cases hb'; rfl
  have live1 := live.grown_same_env grow1 fine1 rfl rfl (Settled.grown_same_vars live.settled grow1 (fun y o ho => (live.fine.env y o ho).1) (fun x => pending_var_eq live.boundary x)) lasts (live.arenas.push Objs.le_push _ (.inr rfl))
  obtain ⟨grow2,fine2,at2⟩ := fresh_set_pending_core (G := newPartGot (M.cx k) i w) at1 live1
    (ty.symm ▸ fit1) world fresh hx1 hp okGets aside2 aside3
  have live2 := (live1.new_env grow2 fine2 mine (scalar_ready_ref _)).weaken (fun _ hx => (List.mem_filter.mp hx).1)
  have base : g.start ≤ st.objs.length := by rw [live.fine.mem.size]; exact live.base_le
  have pendingFresh : PendingFresh (newVarG (newG g t) k x) (newEnv ρ (pendingSt st) x)
      (newSt (pendingSt st) (pendingVal st)) x :=
    ⟨st.objs.length,st.now,by simp [St.var,Env.obj,St.read,St.obj,bind,Got.bind,Val.get,pendingVal],base⟩
  have after := new_def_after (w := w) hj gone
  rw [new_def_machine hf he hw]
  simp only [Base.set,fresh,new,Got.bind]
  exact pending_done_core_any_dead (grow1.trans grow2) (new_tail_pending_core at2) live2 pendingFresh after okClean clean dead hb hjb ht ends plan edge
    (by intro p hp; rw [hw] at hp; cases hp)

theorem existing_set_pending_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x o born : Nat} {G : Judge.Got}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st dead)
    (fit : Fits g.S false g.T (.ref o [] true none born true) (g.S.ty k x))
    (world : g.S.ty k x = handTy c x)
    (dest : BaseExistingSlot c g ρ st x)
    (pending : ∃ b, st.objs[o]? = some b ∧ b.live = true ∧ b.val = .none ∧ b.arena.isSome = true)
    (ok : Ok c (gets x G c w).2)
    (aside : ∀ s, Base.set st ρ x (.ref o [] true none born true) = .ok (s,ρ) →
      Aside g ρ s (mask x (gets x G c w).2.f)) :
    Safe (Base.set st ρ x (.ref o [] true none born true)) fun (s,r) =>
      r = ρ ∧ s.var r x = .ok (.ref o [] true none born true) ∧ Fine g.S g.T k r s ∧ PendingCore c g r s (gets x G c w).2.f x := by
  let fine := live.fine
  obtain ⟨d,b,hl,hb,hbl⟩ := dest.place
  let v := Val.ref o [] true none born true
  have hr : st.var ρ x = .ok b.val := by
    simp [St.var,Env.obj,hl,St.read,St.obj,hb,hbl,bind,Got.bind,Val.get]
  have hr0 : st.read {o := d} = .ok b.val := by
    simp [St.read,St.obj,hb,hbl,bind,Got.bind,Val.get]
  let s0 := st.loses b.val
  have same : Same st s0 := same_loses
  have hr' : s0.read {o := d} = .ok b.val := by rw [same.read]; exact hr0
  obtain ⟨s,hs⟩ := read_write_exists hr' v
  have hn : NoArenaAt s0 d := by
    intro i b' hb'
    rw [same.objs] at hb'
    exact dest.arena d hl i b' hb'
  have wr : Wr c g ρ s0 {o := d} v s {loc := .var x} (handTy c x) :=
    ⟨same.mem fine.mem,hs,whole_write_lasts hs hn,
     by simpa [tyAt,handTy] using (h.typ.vars x d hl).1,
     world ▸ fit,variable_way hl,same.tab h.tab,dest.apart,
     by intro hn; rw [(h.typ.vars x d hl).2] at hn; cases hn⟩
  have hset : Base.set st ρ x v = .ok (s,ρ) := by
    simp [Base.set,hl,hr,bind,Got.bind,show (st.loses b.val).write {o := d} v = .ok s from hs]
  change Safe (Base.set st ρ x v) _
  rw [hset]
  have hwread := write_root_read hs wr.lasts ⟨b,by rw [same.objs]; exact hb,hbl⟩
  have hvar : s.var ρ x = .ok v := by simp [St.var,Env.obj,hl,bind,Got.bind,hwread]
  obtain ⟨mid,got,hmid⟩ := (tri_get_shape (c := c) (x := x) (G := G) (f := w.f)).spec w rfl ok |>.mid
  have cov := existing_gets_cov_mask h.typ.D (same.cov h.cov) hl rfl wr
    (mask_got1 got) (mask_val_bad rfl (show codesOf v = [] from rfl)) hmid (aside s hset)
  have typ := root_write_typ_core wr (h.typ.same same) rfl
  have tab := var_root_tab wr (same.tab h.tab) (live.local_bound hl) (h.typ.vars x d hl).2
  obtain ⟨b0,hb0,hl0,hv0,ha0⟩ := pending
  have hb0' : s0.objs[o]? = some b0 := by rwa [same.objs]
  have ne : o ≠ d := by
    intro e
    have node := (fine.mem.node o b0 hb0).mpr ha0
    rw [e,(h.typ.vars x d hl).2] at node; cases node
  obtain ⟨b1,hb1,har,hv1⟩ := (write_objs wr.ok).2 o b0 hb0'
  have alive := wr.lasts o b0 b1 hb0' hb1
  have eq : b1.val = b0.val := hv1.resolve_right (fun h => ne h.1) |>.2
  have hp : Pending ρ s x := ⟨⟨o,b1,born,hvar,hb1,alive.trans hl0,eq.trans hv0,by rwa [har]⟩⟩
  have full := gets_shape_full ((tri_get_shape (c := c) (x := x) (G := G) (f := w.f)).spec w rfl ok) (h.cov.size x d hl)
  obtain ⟨U,le,keep⟩ := set_keeps fine (fits_relax fit) hset
  have size : U.n = g.T.n := by
    rw [← keep.mem.size, (write_objs wr.ok).1,same.objs,fine.mem.size]
  have ul : Objs.le U g.T := ⟨Nat.le_of_eq size,fun o ho => (le.2 o (by rwa [← size])).symm⟩
  have moreEq := gets_more_fact ok
  have more : More g ρ s (mask x (gets x G c w).2.f) := by
    by_cases old : (w.f.vs.getD x {}).has = .none
    · have hnone : b.val = .none := (h.cov.vars x d b hl hb hbl).empty old
      have empty : s0.read {o := d} = .ok .none := hr'.trans (congrArg Got.ok hnone)
      have keep : (mask x (gets x G c w).2.f).more = w.f.more := by
        change (gets x G c w).2.f.more = _
        rw [moreEq,getsMore,ite_eq_left old]
      exact More.write_empty_root (h.more.same same) ((live.same same).fine.mem.size.symm) empty hs wr.lasts (.inl keep)
    · apply More.none
      change (gets x G c w).2.f.more = _
      rw [moreEq,getsMore,ite_eq_right old]
  exact ⟨rfl,hvar,fine_le_same_size keep ul size,⟨⟨cov,typ,tab,more⟩,hp,full⟩⟩

theorem event_new_existing_core {M : MaskForm} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x .same [.new])
    (hj : ((M.cx k).f.evs.getD i default).what = .def_ x .same [.new])
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (ty : g.S.ty k x = .ref t) (world : g.S.ty k x = handTy (M.cx k) x) (nb : g.S.bare = false)
    (aside0 : Aside (newG g t) ρ st w.f)
    (aside1 : Aside (newG g t) ρ (pendingSt st) (newPartW (M.cx k) i w).f)
    (dest : ExistingSlot (M.cx k) (newG g t) ρ (pendingSt st) x (M.dead k i))
    (mine : g.mine x = true)
    (asideSet : ∀ s, Base.set (pendingSt st) ρ x (pendingVal st) = .ok (s,ρ) →
      Aside (newG g t) ρ s (mask x (newDefGets (M.cx k) x (reset w i)).f))
    (okGets : Ok (M.cx k) (newDefGets (M.cx k) x (reset w i)))
    (okClean : Ok (M.cx k) ((cleanJ e.gone (M.cx k) (newTailW (M.cx k) k i x w)).2))
    (clean : ∀ s, PendingCoreCleanRule M.S (M.cx k) k rest (newG g t) ρ s
      (newTailW (M.cx k) k i x w) e.gone x (M.dead k i))
    (dead : DeadEdges M.toForm k e (M.dead k i))
    (hb : e.by_ = .any) (hjb : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ u ∈ e.to, M.pending k u = some x)
    (edge : MaskCoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  obtain ⟨grow1,at1,fine1,fit1⟩ := new_part_grown_core (w := reset w i) h live nb aside0 aside1
  have hp : ∃ b, (pendingSt st).objs[st.objs.length]? = some b ∧ b.live = true ∧ b.val = .none ∧ b.arena.isSome = true :=
    ⟨_,pending_obj_new st,rfl,rfl,rfl⟩
  have lasts : Lasts st (pendingSt st) := by
    intro o b b' hb hb'
    rw [pending_obj_forward hb] at hb'; cases hb'; rfl
  have live1 := live.grown_same_env grow1 fine1 rfl rfl (Settled.grown_same_vars live.settled grow1 (fun y o ho => (live.fine.env y o ho).1) (fun x => pending_var_eq live.boundary x)) lasts (live.arenas.push Objs.le_push _ (.inr rfl))
  have mine' : (newG g t).mine x = true := mine
  have slot := dest.base live1 mine'

  have assign := existing_set_pending_core (G := newPartGot (M.cx k) i w) at1 live1
    (ty.symm ▸ fit1) world slot hp okGets asideSet
  have after := new_def_after (w := w) hj gone
  rw [new_def_machine hf he hw]
  refine Safe.bind assign fun (s,r) hset ⟨hr,hvar,fine2,hp⟩ => ?_
  subst r
  obtain ⟨o,b,ho,hb0,hl0⟩ := slot.place
  have hs := hset
  simp only [Base.set,ho,bind] at hs
  obtain ⟨u,_,hs⟩ := Got.bind_ok hs
  obtain ⟨s',hw',hs⟩ := Got.bind_ok hs
  cases hs
  have same : Same (pendingSt st) ((pendingSt st).loses u) := same_loses
  have live2 := (live1.same same).write_core (at1.same same) fine2 hw' (fun _ _ _ => scalar_ready_ref _)

  have base : g.start ≤ st.objs.length := by rw [live.fine.mem.size]; exact live.base_le
  have fresh : PendingFresh (newG g t) ρ s x := ⟨st.objs.length,st.now,hvar,base⟩
  exact pending_done_core_any_dead grow1 (new_tail_pending_core hp) live2 fresh after okClean (clean s) dead hb hjb ht ends plan edge
    (by intro p hp; rw [hw] at hp; cases hp)

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

structure OrdinaryDefSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) extends SiteBind B pr k i w where
  x : Nat
  how : Make
  ps : List Part
  hw : e.what = .def_ x how ps
  hj : ((B.M.cx k).f.evs.getD i default).what = .def_ x how ps
  ordinary : defOrdinary how
  world : g.S.ty k x = handTy (B.M.cx k) x
  metaReady : metadataRaw (B.M.cx k) x ps
        (defPartsJ ((B.M.cx k).f.evs.getD i default).extra (defPtr (B.M.cx k) x) ps (B.M.cx k) (reset w i)).2 = false
  shape : makeShapeExtended B.M.S k (B.M.S.ty k x) how ps = true
  rules : DeadCorePartsRules B.M.S (B.M.cx k) k ((B.M.cx k).f.evs.getD i default).extra
        (defPtr (B.M.cx k) x) ρ (B.M.dead k i) ps (makeTypes B.M.S (B.M.S.ty k x) how ps) (reset w i) []
  okParts : PartsOk (B.M.cx k) ((B.M.cx k).f.evs.getD i default).extra (defPtr (B.M.cx k) x) ps (reset w i)
  prepare : let p := defPrepare (B.M.cx k) x ((B.M.cx k).f.evs.getD i default).extra ps (B.M.cx k) (reset w i)
        Ok (B.M.cx k) p.2
  scalarSource : ScalarDefSource g ρ (g.S.ty k x) how ps
  assign : ∀ g' vs v s, Grown g g' → makes st ρ ps = .ok (vs,s) → built s ρ how vs = .ok v →
        let p := defPrepare (B.M.cx k) x ((B.M.cx k).f.evs.getD i default).extra ps (B.M.cx k) (reset w i)
        AtCore (B.M.cx k) g' ρ s p.2.f → Live B.M.S g' k ρ s (B.M.dead k i) →
        AssignAfterContracts (B.M.cx k) g' k ρ s p.2 x v p.1
  check : let p := defPrepare (B.M.cx k) x ((B.M.cx k).f.evs.getD i default).extra ps (B.M.cx k) (reset w i)
        assignSiteCheck (B.M.cx k).f fn e (B.M.dead k i) p.2.f = true ∧ arenaNamesCheck p.2.f = true
  okGets : let p := defPrepare (B.M.cx k) x ((B.M.cx k).f.evs.getD i default).extra ps (B.M.cx k) (reset w i)
        Ok (B.M.cx k) (gets x p.1 (B.M.cx k) p.2).2
  numbers : ∀ vs s v s' ρ', makes st ρ ps = .ok (vs,s) → built s ρ how vs = .ok v →
        Base.set s ρ x v = .ok (s',ρ') →
        let p := defPrepare (B.M.cx k) x ((B.M.cx k).f.evs.getD i default).extra ps (B.M.cx k) (reset w i)
        ∃ ν, numOf ρ' s' ν ∧ Num.Holds (defTail (B.M.cx k) x how ps w.f.nums (B.M.cx k) (gets x p.1 (B.M.cx k) p.2).2).2.f.nums ν
  okClean : let p := defPrepare (B.M.cx k) x ((B.M.cx k).f.evs.getD i default).extra ps (B.M.cx k) (reset w i)
        let tail := (defTail (B.M.cx k) x how ps w.f.nums (B.M.cx k) (gets x p.1 (B.M.cx k) p.2).2).2
        Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) tail).2
  clean : ∀ g' s ρ', Grown g g' → EnvStep (binds e.what) ρ ρ' → let p := defPrepare (B.M.cx k) x ((B.M.cx k).f.evs.getD i default).extra ps (B.M.cx k) (reset w i)
        let tail := (defTail (B.M.cx k) x how ps w.f.nums (B.M.cx k) (gets x p.1 (B.M.cx k) p.2).2).2
        CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ' s tail e.gone (B.M.dead k i)

theorem ordinaryDef_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : OrdinaryDefSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha := site.at_ h
  have edge := fun ρ' => site.edge (ρ := ρ') ih ent scope (g := g)
  exact event_def_ordinary_checked_core site.hf site.he site.hw site.hj site.gone site.ordinary ha h.2.1 site.world site.metaReady site.shape site.rules site.okParts site.prepare site.scalarSource site.assign site.check site.okGets site.numbers site.okClean site.clean site.dead site.guard site.selected edge

structure ClosureDefSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) extends SiteBind B pr k i w where
  x : Nat
  j : Nat
  xs : List Nat
  p : List Ty
  r : Ty
  hw : e.what = .def_ x (.clo j xs) []
  hj : ((B.M.cx k).f.evs.getD i default).what = .def_ x (.clo j xs) []
  world : g.S.ty k x = handTy (B.M.cx k) x
  nb : g.S.bare = false
  dest : g.S.ty k x = .clo p r
  params : B.M.S.params j = p
  ret : B.M.S.ret j = r
  types : ∀ y ∈ xs, B.M.S.ty k y = B.M.S.ty j y
  okPrep : Ok (B.M.cx k) (closurePrepare j xs (B.M.cx k) (reset w i)).2
  assign : let z := closurePrepare j xs (B.M.cx k) (reset w i)
        AssignDeadRule (B.M.cx k) g k ρ st z.2 x (closureVal ρ j xs) z.1 (B.M.dead k i)
  okGets : Ok (B.M.cx k) (closureMid (B.M.cx k) x j xs (reset w i))
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (closureMid (B.M.cx k) x j xs (reset w i))).2
  clean : ∀ g' s ρ', Grown g g' → EnvStep (binds e.what) ρ ρ' → CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ' s
        (closureMid (B.M.cx k) x j xs (reset w i)) e.gone (B.M.dead k i)

theorem closureDef_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : ClosureDefSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha := site.at_ h
  have edge := fun ρ' => site.edge (ρ := ρ') ih ent scope (g := g)
  exact event_def_closure_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.world site.nb site.dest site.params site.ret site.types site.okPrep site.assign site.okGets site.okClean site.clean site.dead site.guard site.selected edge

structure MarkDefSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) extends SiteBind B pr k i w where
  x : Nat
  j : Nat
  t : Nat
  si : Nat
  ps : List Part
  ts : List Ty
  args : List Ty
  hw : e.what = .def_ x (.mark j t) ps
  hj : ((B.M.cx k).f.evs.getD i default).what = .def_ x (.mark j t) ps
  world : g.S.ty k x = handTy (B.M.cx k) x
  nb : g.S.bare = false
  dest : g.S.ty k x = .struct si args
  markTy : (Mean.isMark g.S.D (.struct si args)).isSome = true
  rules : DeadCorePartsRules B.M.S (B.M.cx k) k ((B.M.cx k).f.evs.getD i default).extra
        (defPtr (B.M.cx k) x) ρ (B.M.dead k i) ps ts (reset w i) []
  okParts : PartsOk (B.M.cx k) ((B.M.cx k).f.evs.getD i default).extra (defPtr (B.M.cx k) x) ps (reset w i)
  assign : ∀ g' vs s v, Grown g g' → makes st ρ ps = .ok (vs,s) → built s ρ (.mark j t) vs = .ok v →
        let mid := defPartsJ ((B.M.cx k).f.evs.getD i default).extra (defPtr (B.M.cx k) x) ps (B.M.cx k) (reset w i)
        let G := markDefGot mid.1 mid.2
        let after := (gets x G (B.M.cx k) mid.2).2
        AtCore (B.M.cx k) g' ρ s mid.2.f → Live B.M.S g' k ρ s (B.M.dead k i) →
        AssignMarksRule (B.M.cx k) g' k ρ s mid.2 x v G (B.M.dead k i) (markDefList (B.M.cx k) x t mid.1 mid.2 after)
  okGets : let mid := defPartsJ ((B.M.cx k).f.evs.getD i default).extra (defPtr (B.M.cx k) x) ps (B.M.cx k) (reset w i)
        Ok (B.M.cx k) (gets x (markDefGot mid.1 mid.2) (B.M.cx k) mid.2).2
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (markDefMid (B.M.cx k) x t ((B.M.cx k).f.evs.getD i default).extra ps (reset w i))).2
  clean : ∀ g' s ρ', Grown g g' → EnvStep (binds e.what) ρ ρ' → CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ' s
        (markDefMid (B.M.cx k) x t ((B.M.cx k).f.evs.getD i default).extra ps (reset w i)) e.gone (B.M.dead k i)

theorem markDef_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : MarkDefSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha := site.at_ h
  have edge := fun ρ' => site.edge (ρ := ρ') ih ent scope (g := g)
  exact event_def_mark_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.world site.nb site.dest site.markTy site.rules site.okParts site.assign site.okGets site.okClean site.clean site.dead site.guard site.selected edge

structure FreshNodeDefSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) extends SiteBase B pr k i w where
  x : Nat
  t : Ty
  pending : B.M.pending k i = none
  hw : e.what = .def_ x .same [.new]
  hj : ((B.M.cx k).f.evs.getD i default).what = .def_ x .same [.new]
  ty : g.S.ty k x = .ref t
  world : g.S.ty k x = handTy (B.M.cx k) x
  nb : g.S.bare = false
  fresh : ρ.lookup x = none
  mine : g.mine x = true
  hx : x < w.f.vs.size
  aside0 : Aside (newG g t) ρ st w.f
  aside1 : Aside (newG g t) ρ (pendingSt st) (newPartW (B.M.cx k) i w).f
  aside2 : Aside (newVarG (newG g t) k x) ρ (pendingSt st) (newPartW (B.M.cx k) i w).f
  aside3 : Aside (newVarG (newG g t) k x)
        (newEnv ρ (pendingSt st) x) (newSt (pendingSt st) (pendingVal st))
        (mask x (newDefGets (B.M.cx k) x (reset w i)).f)
  okGets : Ok (B.M.cx k) (newDefGets (B.M.cx k) x (reset w i))
  okClean : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k) (newTailW (B.M.cx k) k i x w)).2)
  clean : PendingCoreCleanRule B.M.S (B.M.cx k) k rest (newVarG (newG g t) k x)
        (newEnv ρ (pendingSt st) x) (newSt (pendingSt st) (pendingVal st))
        (newTailW (B.M.cx k) k i x w) e.gone x (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  hb : e.by_ = .any
  hjb : ((B.M.cx k).f.evs.getD i default).by_ = .any
  ht : ((B.M.cx k).f.evs.getD i default).to = e.to
  ends : (judgeAfter (B.M.cx k) i w).ends = false
  plan : ∀ u ∈ e.to, B.M.pending k u = some x
  facts : MaskEdgeFacts B.M k i w

theorem freshNodeDef_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : FreshNodeDefSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha := site.at_of site.pending h
  have edge := scoped_mask_edge ih ent scope site.facts (g := g) (ρ := newEnv ρ (pendingSt st) site.x)
  exact event_new_fresh_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.ty site.world site.nb site.fresh site.mine site.hx site.aside0 site.aside1 site.aside2 site.aside3 site.okGets site.okClean site.clean site.dead site.hb site.hjb site.ht site.ends site.plan edge

structure ExistingNodeDefSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) extends SiteBase B pr k i w where
  x : Nat
  t : Ty
  pending : B.M.pending k i = none
  hw : e.what = .def_ x .same [.new]
  hj : ((B.M.cx k).f.evs.getD i default).what = .def_ x .same [.new]
  ty : g.S.ty k x = .ref t
  world : g.S.ty k x = handTy (B.M.cx k) x
  nb : g.S.bare = false
  aside0 : Aside (newG g t) ρ st w.f
  aside1 : Aside (newG g t) ρ (pendingSt st) (newPartW (B.M.cx k) i w).f
  dest : ExistingSlot (B.M.cx k) (newG g t) ρ (pendingSt st) x (B.M.dead k i)
  mine : g.mine x = true
  asideSet : ∀ s, Base.set (pendingSt st) ρ x (pendingVal st) = .ok (s,ρ) →
        Aside (newG g t) ρ s (mask x (newDefGets (B.M.cx k) x (reset w i)).f)
  okGets : Ok (B.M.cx k) (newDefGets (B.M.cx k) x (reset w i))
  okClean : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k) (newTailW (B.M.cx k) k i x w)).2)
  clean : ∀ s, PendingCoreCleanRule B.M.S (B.M.cx k) k rest (newG g t) ρ s
        (newTailW (B.M.cx k) k i x w) e.gone x (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  hb : e.by_ = .any
  hjb : ((B.M.cx k).f.evs.getD i default).by_ = .any
  ht : ((B.M.cx k).f.evs.getD i default).to = e.to
  ends : (judgeAfter (B.M.cx k) i w).ends = false
  plan : ∀ u ∈ e.to, B.M.pending k u = some x
  facts : MaskEdgeFacts B.M k i w

theorem existingNodeDef_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : ExistingNodeDefSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha := site.at_of site.pending h
  have edge := scoped_mask_edge ih ent scope site.facts (g := g) (ρ := ρ)
  exact event_new_existing_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.ty site.world site.nb site.aside0 site.aside1 site.dest site.mine site.asideSet site.okGets site.okClean site.clean site.dead site.hb site.hjb site.ht site.ends site.plan edge

/-- The five implemented def families. Coverage is an I obligation;
the constructor only holds the local premises for the chosen family. -/
inductive DefSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) : Type
  | ordinaryDef : OrdinaryDefSite B pr rest k i ρ st g w → DefSite B pr rest k i ρ st g w
  | closureDef : ClosureDefSite B pr rest k i ρ st g w → DefSite B pr rest k i ρ st g w
  | markDef : MarkDefSite B pr rest k i ρ st g w → DefSite B pr rest k i ρ st g w
  | freshNodeDef : FreshNodeDefSite B pr rest k i ρ st g w → DefSite B pr rest k i ρ st g w
  | existingNodeDef : ExistingNodeDefSite B pr rest k i ρ st g w → DefSite B pr rest k i ρ st g w

theorem def_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .def_ (DefSite B pr)) : B.Keeps pr .def_ := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  cases site with
  | ordinaryDef site => exact ordinaryDef_induction ih ent scope h site
  | closureDef site => exact closureDef_induction ih ent scope h site
  | markDef site => exact markDef_induction ih ent scope h site
  | freshNodeDef site => exact freshNodeDef_induction ih ent scope h site
  | existingNodeDef site => exact existingNodeDef_induction ih ent scope h site

end Ku.Event.Revised
