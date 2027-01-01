import Ku.FirstInto

/-! # Each `put` of an accepted program that is not into a variable as a whole has its site, where its checks say yes -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

/-- The place of which this one is an element. -/
def element (q : Place) : Option (Place × Idx) := match q.way.getLast? with
  | some (.elem i) => some ({q with way := q.way.dropLast},i)
  | _ => none

theorem element_eq {q r : Place} {i : Idx} (h : element q = some (r,i)) : q = elemPlace r i := by
  unfold element at h
  split at h
  · rename_i j e
    cases h
    obtain ⟨root,way⟩ := q
    simp only [elemPlace,Place.mk.injEq,true_and]
    obtain ⟨ys,e⟩ := List.getLast?_eq_some_iff.mp e
    simp only at e
    subst e; simp
  · cases h

theorem element_none {q : Place} (h : element q = none) : ∀ i, q.way.getLast? ≠ some (.elem i) := by
  intro i e; unfold element at h; rw [e] at h; cases h

def notMemory : Ty → Bool | .arr 256 .u8 => false | _ => true
theorem not_memory {p : Loaded} {t : Ty} (h : notMemory t = true) : (S p).glob 0 ≠ t := by
  rintro rfl; cases h

section
variable (p : Loaded) (C : Cert) (k i x : Nat) (q : Place)

def rootConds : List (String × Bool) :=
  let c := cx p C k
  let t := handTy c x
  intoConds p C k i x q ++ atConds p C k i x q ++
  [("type", match tyOf c q with | some (u,false) => same u t | _ => false), ("memory", notMemory t), ("bare", !q.way.isEmpty || match q.root with | .glob _ => true | _ => false)]

def elemConds (r : Place) (j : Idx) : List (String × Bool) :=
  let c := cx p C k
  intoConds p C k i x q ++ atConds p C k i x r ++
  [("type", match tyOf c r with | some u => (match stepTy c.D u (.elem j) with | some (v,false) => same v (handTy c x) | _ => false) | _ => false), ("index", idxFit c j)]

def lastConds (r : Place) : List (String × Bool) :=
  let c := cx p C k
  intoConds p C k i x q ++ atConds p C k i x r ++
  [("type", match tyOf c r with | some (.list _ u,false) => same u (handTy c x) | _ => false), ("way", moreFit r)]
end

section
variable {p : Loaded} {C : Cert} {G : Calls} {rest : Rest} {k i x : Nat} {ρ : Env} {st : St} {g : Call} {q : Place}

/-- Where the machine finds the place, and what the judge says of it. -/
def Landed (p : Loaded) (C : Cert) (k i x : Nat) (q : Place) (ρ : Env) (g' : Call) (s' : St) : Prop := ∀ a s, s'.place ρ q true = .ok (a,s) →
  Same s' s ∧ (∃ l ∈ (intoFind p C k i x q).1.at_, Way g' ρ l false a.o a.way) ∧ tyAt g'.S.D (g'.T a.o).ty a.way = some (handTy (cx p C k) x)

/-- What every form of it has to say of the place where it is. -/
structure Lands (p : Loaded) (C : Cert) (k i x : Nat) (q : Place) (ρ : Env) (g' : Call) (s' : St) (v : Val) : Prop where
  rely : Rely (cx p C k) g' ρ
  apart : ∀ l ∈ (intoFind p C k i x q).1.at_, Apart (cx p C k) g' ρ l (turns g'.S.D (handTy (cx p C k) x))
  node : ∀ a s, s'.place ρ q true = .ok (a,s) → (g'.T a.o).node = true → ∀ r ∈ refs v, There s' r ∧ Firm g' r
  aside : ∀ a s s1, s'.place ρ q true = .ok (a,s) → (s.loses (match s.read a with | .ok u => u | _ => .none)).write a v = .ok s1 → Aside g' ρ s1 (intoEnd p C k i x q).f

theorem lands_of {g' : Call} {s' : St} {v : Val} (f : Into p C k i x q) (on : InHand p C k i x ρ g' s' v) (full : (putG p C k i x).v.has = .full) (near : NearOk (cx p C k) g' ρ)
    (landed : Landed p C k i x q ρ g' s') (root : ∀ a s, s'.place ρ q true = .ok (a,s) → a.way = [] → NoArenaAt s' a.o) : Lands p C k i x q ρ g' s' v where
  rely := near.rely
  apart := fun l hl => apart_of on.at_.typ on.live near f.clo (by rw [on.at_.typ.D]; exact f.told) hl
  node := fun a s hp hn => by
    obtain ⟨_,⟨l,hl,way⟩,_⟩ := landed a s hp
    rw [way_no_node on.at_.typ near f.lands hl way] at hn; cases hn
  aside := fun a s s1 hp hw => by
    obtain ⟨same,⟨l,hl,way⟩,_⟩ := landed a s hp
    exact into_aside f on full near same (root a s hp) hl way hw

theorem full_hand (h : Here p C G rest k i ρ st g) (q : Gives p C k i x) : (putG p C k i x).v.has = .full := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,full⟩ := hand_said_before_core h.core (hand_full_ok q.okHand) q.okHand
  exact full

theorem root_side (near : ∀ k g ρ, G.entry k g ρ → NearOk (cx p C k) g ρ) (h : Here p C G rest k i ρ st g) (f : (rootConds p C k i x q).all (·.2) = true)
    (last : ∀ i, q.way.getLast? ≠ some (.elem i)) {g' : Call} {s s' : St} {v : Val} (grown : Grown g g') (hh : st.hand ρ x ((pr p C).solo k x) = .ok (v,s)) (on : InHand p C k i x ρ g' s' v) :
    PutOrdinaryRootCoreSide (cx p C k) g' ρ s' (putC p C k i x) q (handTy (cx p C k) x) v (putG p C k i x) := by
  simp only [rootConds,List.all_append,Bool.and_eq_true] at f
  obtain ⟨⟨f1,f2⟩,f3⟩ := f
  have f1 := into_of f1
  obtain ⟨ready,rootFull,t,d,e,ty⟩ := at_of on h.bound f2
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at f3
  obtain ⟨f3,mem,_⟩ := f3
  rw [e] at f3
  cases d with
  | true => cases f3
  | false =>
    have f3 := same_eq _ _ f3
    subst f3
    have full := full_hand h f1.give
    have landed : Landed p C k i x q ρ g' s' := fun a s hp => by
      have hp' := (place_more_same_non_elem last).symm.trans hp
      obtain ⟨_,hf⟩ := (tri_find_core_ready on.at_.tab on.at_.typ on.at_.cov ty ready rootFull).spec _ rfl f1.find
      rcases hf with stop | ⟨a1,s1,hs,hplace,found⟩
      · rw [stop] at hp'; cases hp'
      · rw [hplace] at hp'; cases hp'
        rcases found with found | ⟨bad,_⟩
        · exact ⟨hs,found.loan,here_ty found.here⟩
        · cases bad
    have root : ∀ a s, s'.place ρ q true = .ok (a,s) → a.way = [] → NoArenaAt s' a.o := fun a s hp => into_root f1 on (landed a s hp).2.2 (not_memory mem)
    have l := lands_of f1 on full (near k g' ρ (G.grow grown h.ent)) landed root
    refine { ty, findReady := ready, rootFull, rely := l.rely, apart := l.apart, node := l.node, noArena := ?_, ready := ?_, aside := l.aside }
    · intro a s hp e j b hb ha
      rw [root a s hp e j b ((landed a s hp).1.objs ▸ hb)] at ha; cases ha
    · intro a s hp e z hz
      have t := (landed a s hp).2.2
      rw [e] at t
      have t : (g'.T a.o).ty = handTy (cx p C k) x := by simpa [tyAt] using t
      rw [t]; exact hand_scalar_ready_core h.core h.lives hh

theorem elem_side (near : ∀ k g ρ, G.entry k g ρ → NearOk (cx p C k) g ρ) (h : Here p C G rest k i ρ st g) {r : Place} {j : Idx} (f : (elemConds p C k i x (elemPlace r j) r j).all (·.2) = true)
    {g' : Call} {s' : St} {v : Val} (grown : Grown g g') (on : InHand p C k i x ρ g' s' v) :
    ∃ t bare, tyOf (cx p C k) r = some (t,bare) ∧ PutElemCoreSide (cx p C k) g' ρ s' (putC p C k i x) r j t (handTy (cx p C k) x) bare v (putG p C k i x) := by
  simp only [elemConds,List.all_append,Bool.and_eq_true] at f
  obtain ⟨⟨f1,f2⟩,f3⟩ := f
  have f1 := into_of f1
  obtain ⟨ready,rootFull,t,d,e,ty⟩ := at_of on h.bound f2
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at f3
  obtain ⟨f3,idx⟩ := f3
  rw [e] at f3
  have elemTy : stepTy (cx p C k).D (t,d) (.elem j) = some (handTy (cx p C k) x,false) := by
    revert f3
    simp only
    generalize stepTy (cx p C k).D (t,d) (.elem j) = z
    intro f3
    match z,f3 with
    | some (u,false),f3 => rw [same_eq _ _ f3]
  have elemTy' : stepTy g'.S.D (t,d) (.elem j) = some (handTy (cx p C k) x,false) := by rw [on.at_.typ.D]; exact elemTy
  have idx := idx_fit idx
  have full := full_hand h f1.give
  have notNear := typed_elem_not_near elemTy'
  obtain ⟨okFind,idxReady⟩ := find_elem_ok rootFull notNear f1.find
  have found := put_elem_find_core on.at_ ty elemTy' ready rootFull idx idxReady notNear okFind
  have nest : ∀ a s, s'.place ρ (elemPlace r j) true = .ok (a,s) → a.way ≠ [] := fun a s hp => by rw [hp] at found; exact found.2.1
  have landed : Landed p C k i x (elemPlace r j) ρ g' s' := fun a s hp => by
    rw [hp] at found; exact ⟨found.1,found.2.2.2.2.2,found.2.2.1⟩
  have l := lands_of f1 on full (near k g' ρ (G.grow grown h.ent)) landed fun a s hp e => absurd e (nest a s hp)
  exact ⟨t,d,e,{ ty, elemTy := elemTy', idxTy := idx, findReady := ready, rootFull, rely := l.rely, apart := l.apart, node := l.node, aside := l.aside }⟩

theorem last_side (near : ∀ k g ρ, G.entry k g ρ → NearOk (cx p C k) g ρ) (h : Here p C G rest k i ρ st g) {r : Place} (f : (lastConds p C k i x (lastPlace r) r).all (·.2) = true)
    {g' : Call} {s' : St} {v : Val} (grown : Grown g g') (on : InHand p C k i x ρ g' s' v) :
    ∃ room, tyOf (cx p C k) r = some (.list room (handTy (cx p C k) x),false) ∧ PutLastCoreSide (cx p C k) g' ρ s' (putC p C k i x) r room (handTy (cx p C k) x) v (putG p C k i x) := by
  simp only [lastConds,List.all_append,Bool.and_eq_true] at f
  obtain ⟨⟨f1,f2⟩,f3⟩ := f
  have f1 := into_of f1
  obtain ⟨ready,rootFull,t,d,e,ty⟩ := at_of on h.bound f2
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at f3
  obtain ⟨f3,shape⟩ := f3
  rw [e] at f3
  cases d with
  | true => cases t <;> cases f3
  | false =>
    cases t <;> first | (cases f3; done) | skip
    rename_i room u
    have f3 := same_eq _ _ f3
    subst f3
    have full := full_hand h f1.give
    have found := put_last_find_core on.at_ (more_fit shape) ty ready rootFull f1.find
    have got : ∀ a s, s'.place ρ (lastPlace r) true = .ok (a,s) → a.way ≠ [] ∧ Same s' s ∧ (∃ l ∈ (intoFind p C k i x (lastPlace r)).1.at_, Way g' ρ l false a.o a.way) ∧
        tyAt g'.S.D (g'.T a.o).ty a.way = some (handTy (cx p C k) x) := fun a s hp => by
      rw [hp] at found
      obtain ⟨rfl,b,l,n,_,_,_,aty,rfl,_,hq⟩ := found
      refine ⟨by simp,.rfl_,hq,?_⟩
      rw [tyAt_app',aty]; rfl
    have landed : Landed p C k i x (lastPlace r) ρ g' s' := fun a s hp => (got a s hp).2
    have l := lands_of f1 on full (near k g' ρ (G.grow grown h.ent)) landed fun a s hp e => absurd e (got a s hp).1
    exact ⟨room,e,{ ty, ready, rootFull, rely := l.rely, apart := l.apart, node := l.node, aside := l.aside }⟩


/-- What is computed for it, whatever its form. -/
def putConds (p : Loaded) (C : Cert) (k i : Nat) (q : Place) (x : Nat) : List (String × Bool) := match q.root,q.way with
  | .var y,[] => mineConds p C k i x y
  | _,_ => match element q with
    | some (r,.last) => lastConds p C k i x q r
    | some (r,j) => elemConds p C k i x q r j
    | none => rootConds p C k i x q
def putFit (p : Loaded) (C : Cert) (k i : Nat) (q : Place) (x : Nat) : Bool := (putConds p C k i q x).all (·.2)

variable (a : accepts p C = true) (carry : CarryOk p C G) (near : ∀ k g ρ, G.entry k g ρ → NearOk (cx p C k) g ρ)
include a carry near

theorem root_site (h : Here p C G rest k i ρ st g) (way : wayOk p C k i = true) (hw : (mev p C k i).what = .put q x) (last : ∀ i, q.way.getLast? ≠ some (.elem i))
    (f : (rootConds p C k i x q).all (·.2) = true) : Nonempty (PutSite (B p C G) (pr p C) rest k i ρ st g (at_ C k i)) := by
  have side := fun g' s s' v grown hh on => root_side (g' := g') (s := s) (s' := s') (v := v) near h f last grown hh on
  simp only [rootConds,List.all_append,Bool.and_eq_true] at f
  obtain ⟨⟨f1,_⟩,f3⟩ := f
  have f1 := into_of f1
  have q' := f1.give
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at f3
  have kind : PutNotBareVar q := by
    have := f3.2.2
    simp only [Bool.or_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at this
    rcases this with h | h
    · exact .inl h
    · cases e : q.root with
      | glob n => exact .inr ⟨n,e⟩
      | var y => rw [e] at h; cases h
  have solo := solo_own p C (fun_ok a h.r.fun_).1 x
  exact ⟨.rootPut { toSiteOn := h.on a way, x, p := q, hw, fresh := q'.anew, hj := hw, kind, last, agree := solo
                    move := fun e => move_rule h.core h.lives (q'.move (solo ▸ e)), okHand := q'.okHand, okClean := q'.okClean
                    clean := fun v s _ => carry rest h.ih h.also k i ρ s g _ v _ _ h.r h.ent
                    arena := q'.arena, okFind := f1.find, okPrep := f1.prep, okWrites := f1.writes, okStores := f1.stores
                    side := fun g' s s' v z grown hh hr ha live said fit => side g' s s' v grown hh ⟨ha,live,said,fit⟩ }⟩


theorem elem_site (h : Here p C G rest k i ρ st g) (way : wayOk p C k i = true) {r : Place} {j : Idx} (hw : (mev p C k i).what = .put (elemPlace r j) x)
    (f : (elemConds p C k i x (elemPlace r j) r j).all (·.2) = true) : Nonempty (PutSite (B p C G) (pr p C) rest k i ρ st g (at_ C k i)) := by
  have side := fun g' s' v grown on => elem_side (g' := g') (s' := s') (v := v) near h f grown on
  simp only [elemConds,List.all_append,Bool.and_eq_true] at f
  obtain ⟨⟨f1,_⟩,f3⟩ := f
  have f1 := into_of f1
  have q' := f1.give
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at f3
  have solo := solo_own p C (fun_ok a h.r.fun_).1 x
  cases e : tyOf (cx p C k) r with
  | none => rw [e] at f3; cases f3.1
  | some u =>
    obtain ⟨t,bare⟩ := u
    exact ⟨.elemPut { toSiteOn := h.on a way, x, p := r, idx := j, t, bare, hw, fresh := q'.anew, hj := hw, agree := solo
                      move := fun e => move_rule h.core h.lives (q'.move (solo ▸ e)), okHand := q'.okHand, okClean := q'.okClean
                      clean := fun v s _ => carry rest h.ih h.also k i ρ s g _ v _ _ h.r h.ent
                      arena := q'.arena, okFind := f1.find, okPrep := f1.prep, okWrites := f1.writes, okStores := f1.stores
                      side := fun g' s s' v z grown hh hr ha live said fit => by
                        obtain ⟨t',b',e',s⟩ := side g' s' v grown ⟨ha,live,said,fit⟩
                        rw [e] at e'; cases e'; exact s }⟩

theorem last_site (h : Here p C G rest k i ρ st g) (way : wayOk p C k i = true) {r : Place} (hw : (mev p C k i).what = .put (lastPlace r) x)
    (f : (lastConds p C k i x (lastPlace r) r).all (·.2) = true) : Nonempty (PutSite (B p C G) (pr p C) rest k i ρ st g (at_ C k i)) := by
  have side := fun g' s' v grown on => last_side (g' := g') (s' := s') (v := v) near h f grown on
  simp only [lastConds,List.all_append,Bool.and_eq_true] at f
  obtain ⟨⟨f1,_⟩,f3⟩ := f
  have f1 := into_of f1
  have q' := f1.give
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at f3
  have solo := solo_own p C (fun_ok a h.r.fun_).1 x
  have shape := more_fit f3.2
  have f3 := f3.1
  cases e : tyOf (cx p C k) r with
  | none => rw [e] at f3; cases f3
  | some u =>
    rw [e] at f3
    obtain ⟨t,bare⟩ := u
    cases bare with
    | true => cases t <;> cases f3
    | false =>
      cases t <;> first | (cases f3; done) | skip
      rename_i room u
      exact ⟨.lastPut { toSiteOn := h.on a way, room, x, p := r, hw, fresh := q'.anew, hj := hw, shape, agree := solo
                        move := fun e => move_rule h.core h.lives (q'.move (solo ▸ e)), okHand := q'.okHand, okClean := q'.okClean
                        clean := fun v s _ => carry rest h.ih h.also k i ρ s g _ v _ _ h.r h.ent
                        arena := q'.arena, okFind := f1.find, okPrep := f1.prep, okWrites := f1.writes, okStores := f1.stores
                        side := fun g' s s' v z grown hh hr ha live said fit => by
                          obtain ⟨t',e',s⟩ := side g' s' v grown ⟨ha,live,said,fit⟩
                          rw [e] at e'; cases e'; exact s }⟩

theorem put_sites (quiet : Quiet (B p C G))
    (way : ∀ k i, Reached p C k i → (∀ q, (mev p C k i).what ≠ .tag q) → wayOk p C k i = true)
    (fit : ∀ k i, Reached p C k i → ∀ q x, (mev p C k i).what = .put q x → putFit p C k i q x = true) :
    EventSites (B p C G) (pr p C) .put (PutSite (B p C G) (pr p C)) := sites_of a fun rest k i ρ st g h hn => by
  obtain ⟨q,x,hw⟩ : ∃ q x, (mev p C k i).what = .put q x := by
    revert hn; generalize (mev p C k i).what = d; intro hn; cases d <;> first | (cases hn; done) | exact ⟨_,_,rfl⟩
  have f := fit k i h.r q x hw
  have w := way k i h.r (by simp [hw])
  refine ⟨at_ C k i,?_⟩
  unfold putFit putConds at f
  split at f
  · rename_i y e1 e2
    have e : q = ⟨.var y,[]⟩ := by obtain ⟨_,_⟩ := q; simp only at e1 e2; rw [e1,e2]
    rw [e] at hw
    exact mine_site a quiet carry near h w hw f
  · split at f
    · rename_i r e
      have e := element_eq e
      subst e
      exact last_site a carry near h w hw f
    · rename_i r j _ e
      have e := element_eq e
      subst e
      exact elem_site a carry near h w hw f
    · rename_i e
      exact root_site a carry near h w hw (element_none e) f

end
end Ku.First
