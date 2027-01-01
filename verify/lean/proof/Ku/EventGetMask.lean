import Ku.EventAllocatePending
import Ku.EventSetFresh
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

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
  refine W.cov hc ⟨fun z o' hz => ?_, fun z hz => ?_, fun z o' hz ho => ?_, fun z b' hz hb' => ?_, fun z d => .inr ⟨fun u hu => ?_, ?_, ?_⟩, fun z d _ => ⟨?_, ?_⟩, fun n => .inr ⟨?_, ?_, ?_⟩, fun z d k hot hk ho => ?_, fun hg => ?_, ?_, fun p hp => ?_, ?_, ha.2, ha.1⟩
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

theorem set_existing_pending_cov {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Judge.Got}
    (hc : Cov g ρ st w.f) (dest : SetDestination c g ρ st x)
    (hf : Fits g.S false g.T v (handTy c x)) (codes : codesOf v = [])
    (ok : Ok c (gets x G c w).2)
    (aside : ∀ s, Base.set st ρ x v = .ok (s,ρ) →
      Aside g ρ s (mask x (gets x G c w).2.f)) :
    Safe (Base.set st ρ x v) fun (s,r) =>
      r = ρ ∧ s.var ρ x = .ok v ∧ Cov g ρ s (mask x (gets x G c w).2.f) := by
  obtain ⟨o,b,hl,hb,hbl⟩ := dest.place
  have hr : st.var ρ x = .ok b.val := by
    simp [St.var,Env.obj,hl,St.read,St.obj,hb,hbl,bind,Got.bind,Val.get]
  have hr0 : st.read {o := o} = .ok b.val := by
    simp [St.read,St.obj,hb,hbl,bind,Got.bind,Val.get]
  let s0 := st.loses b.val
  have same : Same st s0 := same_loses
  have hr' : s0.read {o := o} = .ok b.val := by rw [same.read]; exact hr0
  obtain ⟨s,hs⟩ := read_write_exists hr' v
  have hn : NoArenaAt s0 o := by
    intro i b' hb'
    rw [same.objs] at hb'
    exact dest.arena o hl i b' hb'
  have wr : Wr c g ρ s0 {o := o} v s {loc := .var x} (handTy c x) :=
    ⟨same.mem dest.mem,hs,whole_write_lasts hs hn,
     by simpa [tyAt,handTy] using (dest.typ.vars x o hl).1,
     hf,variable_way hl,same.tab dest.tab,dest.apart,
     by intro hn; rw [(dest.typ.vars x o hl).2] at hn; cases hn⟩
  have hset : Base.set st ρ x v = .ok (s,ρ) := by
    simp [Base.set,hl,hr,bind,Got.bind,show (st.loses b.val).write {o := o} v = .ok s from hs]
  rw [hset]
  have hwread := write_root_read hs wr.lasts ⟨b,by rw [same.objs]; exact hb,hbl⟩
  have hvar : s.var ρ x = .ok v := by simp [St.var,Env.obj,hl,bind,Got.bind,hwread]
  obtain ⟨mid,got,hmid⟩ := (tri_get_shape (c := c) (x := x) (G := G) (f := w.f)).spec w rfl ok |>.mid
  exact ⟨rfl,hvar,existing_gets_cov_mask dest.typ.D (same.cov hc) hl rfl wr
    (mask_got1 got) (mask_val_bad rfl codes) hmid (aside s hset)⟩

#print axioms set_fresh_pending_cov
#print axioms set_existing_pending_cov
#print axioms tri_get_shape
#print axioms mask_got1
#print axioms fresh_gets_cov_mask
#print axioms existing_gets_cov_mask
end Ku.Event.Revised
