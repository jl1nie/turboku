import Ku.EventHand
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
def bareVar (c : Cx) (x : Nat) : Found :=
  { at_ := [{loc := .var x,w := true}], ty := c.f.types.getD x .void, via := [.var x] }

theorem there_bare (c : Cx) (w : W) (x : Nat) :
    ((there ⟨.var x,[]⟩ false c) w).1 = bareVar c x := by
  unfold there find begun stepsOn
  simp [bind, ReaderT.bind, StateT.bind, read, pure, rootLoc, rootTy]
  simp [ReaderT.pure, StateT.pure, readThe, MonadReaderOf.read, ReaderT.read, bareVar, pure]
  generalize h0 : ((touch (.var x) >>= fun _ => (ReaderT.pure PUnit.unit : J PUnit)) c w) = v
  obtain ⟨_,w'⟩ := v
  simp only
  split <;> rfl

theorem hand_plain_judge (c : Cx) (w : W) (x : Nat)
    (ho : c.D.own (c.f.types.getD x .void) = false)
    (hv : views c.D (c.f.types.getD x .void) = false)
    (hs : shares c.D (c.f.types.getD x .void) = false)
    (hf : fns c.D (c.f.types.getD x .void) = false) :
    ((hand x c) w).2 = ((there ⟨.var x,[]⟩ false c) w).2 ∧
    ((hand x c) w).1.v.has = .full ∧
    ((hand x c) w).1.v.loans = [] ∧ ((hand x c) w).1.v.codes = [] := by
  unfold hand take isOwned ty ofD
  simp [bind, ReaderT.bind, StateT.bind, read, pure, ReaderT.pure, StateT.pure,
    readThe, MonadReaderOf.read, ReaderT.read]
  generalize hthere : (there ⟨.var x, []⟩ false c w) = rw
  obtain ⟨r,w'⟩ := rw
  have hr : r = bareVar c x := by rw [← there_bare c w x, hthere]
  subst r
  simp only [Array.getD_eq_getD_getElem?] at ho hv hs hf
  simp [bareVar,hv,hs,hf,ho,fit,fitG,ages,bind,ReaderT.bind,StateT.bind,read,pure,
    ReaderT.pure,StateT.pure,readThe,MonadReaderOf.read,ReaderT.read]
  simp [show (get : J W) c w' = (w',w') from rfl, un]

theorem plain_no_refs {S : World} {T : Objs} {v : Val} {t : Ty}
    (h : Fits S false T v t) (hv : views S.D t = false) (hs : shares S.D t = false) :
    refs v = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r hr
  obtain ⟨u0,hp,hh⟩ := refs_typed h hr
  rcases hh with ⟨u,m,h | h⟩ | ⟨⟨u,h⟩,_,_,_⟩
  · subst u0
    have hh := hp (fun | .slice .. | .lent .. | .ptr _ | .clo .. => true | _ => false) Defs.deep hv
    cases hh
  · subst u0
    have hh := hp (fun | .slice .. | .lent .. | .ptr _ | .clo .. => true | _ => false) Defs.deep hv
    cases hh
  · subst u0
    have hh := hp (fun | .ref _ => true | _ => false) Defs.deep hs
    cases hh

theorem plain_no_codes {S : World} {T : Objs} {v : Val} {t : Ty}
    (h : Fits S false T v t) (hf : fns S.D t = false) :
    codesOf v = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro k hk
  obtain ⟨u0,hp,a,r,hh⟩ := codes_typed h hk
  rcases hh with ⟨h,_⟩ | h <;> subst u0
  all_goals
    have hh := hp (fun | .fn .. | .clo .. => true | _ => false) Defs.deep hf
    cases hh

theorem some_more_event {D : Defs} {p : Ty → Bool} :
    ∀ {d t}, D.some_ p d t = false → D.some_ p (d+1) t = false := by
  intro d
  induction d with
  | zero => intro t h; simp [Defs.some_] at h
  | succ d ih =>
    intro t h
    rw [Defs.some_] at h ⊢
    simp only [Bool.or_eq_false_iff,List.any_eq_false] at h ⊢
    exact ⟨h.1,fun u hu => by simpa using ih (by simpa using h.2 u hu)⟩

theorem own_in_event {D : Defs} {t u : Ty} (h : D.own t = false)
    (hu : u ∈ D.inside t) : D.own u = false := by
  have h : D.some_ D.isOwn (59+1) t = false := h
  rw [Defs.some_] at h
  simp only [Bool.or_eq_false_iff,List.any_eq_false] at h
  exact some_more_event (by simpa using h.2 u hu)

theorem own_is_event {D : Defs} {t : Ty} (h : D.own t = false) : D.isOwn t = false :=
  (some_false (d := Defs.deep) h).1

theorem ownedL_nil_event {l : List Val} (h : ∀ v ∈ l, v.owned = []) :
    ownedL l = [] := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [ownedL,h v (List.mem_cons_self ..),ih fun v hv => h v (List.mem_cons_of_mem _ hv)]; rfl

theorem plain_no_owned {S : World} {T : Objs} {v : Val} {t : Ty}
    {H : Bool} (h : Fits S H T v t) (ho : S.D.own t = false) : v.owned = [] := by
  induction h with
  | none | int | junk | lent | shared | slice | zero | code => rfl
  | own h => have := own_is_event ho; rw [h.2] at this; simp at this
  | mark h =>
    have := own_is_event ho
    simp only [Mean.isMark] at h
    split at h
    · rename_i e; simp only [Defs.isOwn] at this; simp only [this] at e; simp at e
    · simp at h
  | tup hl h ih =>
    refine ownedL_nil_event fun v hv => ?_
    obtain ⟨n,hn⟩ := List.getElem?_of_mem hv
    have hlt := (List.getElem?_eq_some_iff.mp hn).1
    have h' := List.getElem?_eq_getElem (hl ▸ hlt)
    exact ih n v _ hn h' (own_in_event ho (List.mem_of_getElem? h'))
  | arr _ h ih => exact ownedL_nil_event fun v hv => ih v hv (own_in_event ho (List.mem_singleton.mpr rfl))
  | list _ hk h ih =>
    refine ownedL_nil_event fun v hv => ?_
    obtain ⟨n,hn⟩ := List.getElem?_of_mem hv
    by_cases e : v = .none
    · subst e; rfl
    · exact ih n v (.inl e) hn (own_in_event ho (List.mem_singleton.mpr rfl))
  | alt ht hl h ih =>
    refine ownedL_nil_event fun v hv => ?_
    obtain ⟨n,hn⟩ := List.getElem?_of_mem hv
    have hlt := (List.getElem?_eq_some_iff.mp hn).1
    have h' := List.getElem?_eq_getElem (hl ▸ hlt)
    exact ih n v _ hn h' (own_in_event ho (List.mem_flatten.mpr ⟨_,List.mem_of_getElem? ht,List.mem_of_getElem? h'⟩))

/-- Copying an ordinary typed (non-reference, non-code, non-owner) variable:
the actual hand produces Said for its value and Cov for the post-state. -/
theorem hand_plain_cov {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {x : Nat} (h : Before c g ρ st w)
    (full : (w.f.vs.getD x {}).has = .full)
    (ho : c.D.own (c.f.types.getD x .void) = false)
    (hv : views c.D (c.f.types.getD x .void) = false)
    (hs : shares c.D (c.f.types.getD x .void) = false)
    (hf : fns c.D (c.f.types.getD x .void) = false)
    (ok : Ok c ((hand x c) w).2) :
    Safe (st.hand ρ x false) fun (v,s) =>
      Cov g ρ s ((hand x c) w).2.f ∧
      Said g ρ s v (c.f.types.getD x .void) ((hand x c) w).1.v ∧
      ((hand x c) w).1.v.has = .full ∧ Fits g.S false g.T v (c.f.types.getD x .void) := by
  obtain ⟨o,b,hl,hb,hlive,hr,hne,_⟩ := hand_source h.cov full
  have hfit : Fits g.S false g.T b.val (c.f.types.getD x .void) := by
    rcases h.typ.typed.fits o b hb with h | h'
    · exact (hne h).elim
    · rw [(h.typ.vars x o hl).1] at h'
      exact h'
  have howned := plain_no_owned hfit (by rw [h.typ.D]; exact ho)
  have hrefs := plain_no_refs hfit (by rw [h.typ.D]; exact hv) (by rw [h.typ.D]; exact hs)
  have hcodes := plain_no_codes hfit (by rw [h.typ.D]; exact hf)
  obtain ⟨heq,hfull,_,_⟩ := hand_plain_judge c w x ho hv hs hf
  have ok' : Ok c ((there ⟨.var x,[]⟩ false c) w).2 := by rwa [← heq]
  have htri := (tri_there (p := ⟨.var x,[]⟩) (t := c.f.types.getD x .void)
    (b := false) h.tab h.typ
    (show Rooted g ρ (.var x) from ⟨o,hl⟩) rfl
    (by intro i hi; simp at hi)).spec w h.cov ok'
  rw [hand_copy hr hne (by simp [howned])]
  refine ⟨by rw [heq]; exact htri.1,⟨⟨?_,fun _ => hne,?_,?_,?_⟩,?_⟩,hfull,hfit⟩
  · rw [hfull]; intro he; cases he
  · simp [hrefs]
  · simp [hcodes]
  · simp [hrefs]
  · simp [hrefs]

theorem hand_plain_exact {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {x : Nat} (h : Before c g ρ st w)
    (full : (w.f.vs.getD x {}).has = .full)
    (ho : c.D.own (c.f.types.getD x .void) = false)
    (hv : views c.D (c.f.types.getD x .void) = false)
    (hs : shares c.D (c.f.types.getD x .void) = false)
    (hf : fns c.D (c.f.types.getD x .void) = false)
    (ok : Ok c ((hand x c) w).2) :
    ∃ v, st.hand ρ x false = .ok (v,st) ∧
      Cov g ρ st ((hand x c) w).2.f ∧
      Said g ρ st v (c.f.types.getD x .void) ((hand x c) w).1.v ∧
      ((hand x c) w).1.v.has = .full ∧ Fits g.S false g.T v (c.f.types.getD x .void) := by
  obtain ⟨o,b,hl,hb,hlive,hr,hne,_⟩ := hand_source h.cov full
  have hfit : Fits g.S false g.T b.val (c.f.types.getD x .void) := by
    rcases h.typ.typed.fits o b hb with h | h'
    · exact (hne h).elim
    · rw [(h.typ.vars x o hl).1] at h'
      exact h'
  have howned := plain_no_owned hfit (by rw [h.typ.D]; exact ho)
  have he := hand_copy hr hne (by simp [howned])
  have hpost := hand_plain_cov h full ho hv hs hf ok
  rw [he] at hpost
  exact ⟨b.val,he,hpost⟩

#print axioms hand_plain_exact

#print axioms there_bare
#print axioms hand_plain_judge
#print axioms plain_no_refs
#print axioms plain_no_codes
#print axioms some_more_event
#print axioms own_in_event
#print axioms own_is_event
#print axioms ownedL_nil_event
#print axioms plain_no_owned
#print axioms hand_plain_cov
end Ku.Event
