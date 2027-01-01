import Ku.EventHandPlain

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

abbrev handTy (c : Cx) (x : Nat) : Ty := c.f.types.getD x .void
def handMetaNeeded (c : Cx) (x : Nat) : Bool :=
  views c.D (handTy c x) || shares c.D (handTy c x) || fns c.D (handTy c x)

/-- Exact intermediate judge state for a variable hand: first there,
then the inLoc metadata read when its type carries such facts. -/
def handRead (c : Cx) (w : W) (x : Nat) : W :=
  (there ⟨.var x,[]⟩ false c w).2

def handMeta (c : Cx) (w : W) (x : Nat) : (List Loan × List Nat) × W :=
  let w' := handRead c w x
  if handMetaNeeded c x then inLoc (.var x) c w' else (([],[]),w')

def handRawVF (c : Cx) (x : Nat) (ls : List Loan) (cs : List Nat) : VF :=
  let ls := un [] ls
  let ls := if shares c.D (handTy c x) then un ls [loan .node true] else ls
  let ls := if (c.D.solo (handTy c x) || fns c.D (handTy c x)) && !c.D.own (handTy c x)
    then ls.map fun l => {l with by_ := un l.by_ [x]} else ls
  {has := .full, loans := ls, codes := un [] cs}

def handRawGot (c : Cx) (w : W) (x : Nat) : Ku.Judge.Got :=
  let (m,s) := handMeta c w x
  {v := handRawVF c x m.1 m.2,
   young := s.f.marks.map fun m => (m.var,c.among m.young (.var x)),
   sure := s.f.marks.filterMap fun m => if m.sure.contains x then some m.var else none,
   from_ := [.var x]}

def handEval (c : Cx) (w : W) (x : Nat) : Ku.Judge.Got × W :=
  let s := (handMeta c w x).2
  let G := handRawGot c w x
  let marks := if c.D.own (handTy c x) then s.f.marks.filterMap fun m =>
    if m.var == x then some x else none else []
  let s := if c.D.own (handTy c x) then (moveOut x false c s).2 else s
  ({fitG c.D (handTy c x) G with marks},s)

/-- Actual Judge.hand is the above read/metadata/value/move/fit sequence,
including aliases and owners. No semantic assumptions are made here. -/
theorem hand_eval (c : Cx) (w : W) (x : Nat) :
    hand x c w = handEval c w x := by
  unfold hand take isOwned ty ofD handEval handRawGot handMeta handRead handMetaNeeded handTy
  simp [bind, ReaderT.bind, StateT.bind, read, pure, ReaderT.pure, StateT.pure,
    readThe, MonadReaderOf.read, ReaderT.read]
  generalize hthere : there ⟨.var x,[]⟩ false c w = rw
  obtain ⟨r,w'⟩ := rw
  have hr : r = bareVar c x := by rw [← there_bare c w x,hthere]
  subst r
  simp [bareVar, handRawVF, handTy, bind,
    pure, read, readThe, MonadReaderOf.read, ReaderT.read, fit, ages]
  by_cases hm : (views c.D (c.f.types[x]?.getD .void) = true ∨
      shares c.D (c.f.types[x]?.getD .void) = true) ∨ fns c.D (c.f.types[x]?.getD .void) = true
  · simp only [hm,ite_true]
    simp [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
    generalize hin : inLoc (.var x) c w' = z
    obtain ⟨⟨ls,cs⟩,w1⟩ := z
    simp only
    by_cases hs : shares c.D (c.f.types[x]?.getD .void) = true <;>
      by_cases ho : c.D.own (c.f.types[x]?.getD .void) = true <;>
      by_cases hc : c.D.solo (c.f.types[x]?.getD .void) = true ∨
        fns c.D (c.f.types[x]?.getD .void) = true <;>
      simp [hs,ho,hc,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,
        show (get : J W) c w1 = (w1,w1) from rfl,un] <;> try rfl
  · simp only [hm,ite_false]
    have hs : shares c.D (c.f.types[x]?.getD .void) = false := by
      cases he : shares c.D (c.f.types[x]?.getD .void) <;> simp_all
    have hf : fns c.D (c.f.types[x]?.getD .void) = false := by
      cases he : fns c.D (c.f.types[x]?.getD .void) <;> simp_all
    by_cases ho : c.D.own (c.f.types[x]?.getD .void) = true <;>
      by_cases hc : c.D.solo (c.f.types[x]?.getD .void) = true <;>
      simp [hs,hf,ho,hc,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,
        show (get : J W) c w' = (w',w') from rfl,un] <;> try rfl

/-- inLoc at a variable has the actual VF's metadata as its result, with
no fact change. touch/looks/usable may still reject. -/
theorem tri_inLoc_var {c : Cx} {f : Fact} {x : Nat} :
    Tri c (fun w => w.f = f) (inLoc (.var x)) fun r w =>
      w.f = f ∧ r = ((f.vs.getD x {}).loans,(f.vs.getD x {}).codes) ∧ (f.vs.getD x {}).has = .full := by
  unfold inLoc
  refine by_seq ((tri_touch (· = f)).post fun _ _ h => h.1) fun _ => ?_
  refine by_seq (tri_looks.post fun _ _ h => h.1) fun _ => ?_
  refine tri_bind tri_usable fun _ => ?_
  exact by_vf fun v => tri_pure fun w h => ⟨h.2.1,by rw [h.1,h.2.1],by rw [← h.2.1]; exact h.2.2⟩

/-- Any original metadata loan is retained, possibly decorated with a
by_ dependency. The location and way do not change. -/
theorem raw_loan {c : Cx} {x : Nat} {ls : List Loan} {cs : List Nat} {l : Loan}
    (h : l ∈ ls) :
    ∃ q ∈ (handRawVF c x ls cs).loans, q.loc = l.loc ∧ q.way = l.way := by
  unfold handRawVF
  let base := if shares c.D (handTy c x) then un (un [] ls) [loan .node true] else un [] ls
  have hm : l ∈ base := by
    have h' : l ∈ un [] ls := mem_un.mpr (.inr h)
    dsimp only [base]
    split
    · exact mem_un.mpr (.inl h')
    · exact h'
  change ∃ q ∈ (if (c.D.solo (handTy c x) || fns c.D (handTy c x)) &&
    !c.D.own (handTy c x) then base.map fun l => {l with by_ := un l.by_ [x]} else base),
      q.loc = l.loc ∧ q.way = l.way
  split
  · exact ⟨{l with by_ := un l.by_ [x]},List.mem_map_of_mem hm,rfl,rfl⟩
  · exact ⟨l,hm,rfl,rfl⟩

theorem raw_node {c : Cx} {x : Nat} {ls : List Loan} {cs : List Nat}
    (h : shares c.D (handTy c x) = true) :
    ∃ q ∈ (handRawVF c x ls cs).loans, q.loc = .node := by
  unfold handRawVF
  simp only [h,ite_true]
  let l := loan (.node) true
  have hm : l ∈ un (un [] ls) [l] := mem_un.mpr (.inr (by simp))
  split
  · exact ⟨{l with by_ := un l.by_ [x]},List.mem_map_of_mem hm,rfl⟩
  · exact ⟨l,hm,rfl⟩

theorem tells_loc_way {g : Call} {ρ : Env} {l q : Loan} {r : Ref}
    (h : Tells g ρ l r) (hl : q.loc = l.loc) (hw : q.way = l.way) :
    Tells g ρ q r := by
  obtain ⟨k,t,r',h1,h2,h3,h4,h5,h6⟩ := h.1
  refine ⟨⟨k,t,r',?_,h2,h3,h4,h5,?_⟩,?_,?_⟩
  · rwa [hl]
  · rwa [hw]
  · rw [hl,hw]; exact h.2.1
  · rw [hl,hw]; exact h.2.2

/-- Raw metadata of the transported value, before fit restricts the type.
The source VF supplies the existing loans. The node loan is added by
the actual hand rule. When there is no metadata to read, the type proves
that the value has no references or code. -/
theorem hand_raw_said {c : Cx} {g : Call} {ρ : Env} {st : St}
    {v : Val} {A : VF} {x : Nat}
    (hD : g.S.D = c.D) (hfit : Fits g.S false g.T v (handTy c x))
    (hval : Val' g ρ st v A) (hfull : handMetaNeeded c x = true → A.has = .full)
    (hv : v ≠ .none) :
    let m := if handMetaNeeded c x then (A.loans,A.codes) else ([],[])
    Said g ρ st v (handTy c x) (handRawVF c x m.1 m.2) := by
  by_cases h : handMetaNeeded c x = true
  · simp only [h,ite_true]
    refine ⟨⟨?_,fun _ => hv,?_,?_,?_⟩,?_⟩
    · intro he; cases he
    · intro _ r hr
      obtain ⟨l,hl,ht⟩ := hval.loans (fun w e => by rw [hfull h] at e; cases e) r hr
      obtain ⟨q,hq,hloc,hway⟩ := raw_loan (c := c) (x := x) (cs := A.codes) hl
      exact ⟨q,hq,tells_loc_way ht hloc hway⟩
    · intro k hk
      obtain ⟨h1,h2⟩ := hval.codes k hk
      refine ⟨mem_un.mpr (.inr h1),fun _ p hp => ?_⟩
      obtain ⟨l,hl,hi⟩ := h2 (fun w e => by rw [hfull h] at e; cases e) p hp
      obtain ⟨q,hq,hloc,_⟩ := raw_loan (c := c) (x := x) (cs := A.codes) hl
      exact ⟨q,hq,by rwa [hloc]⟩
    · intro _ r hr
      obtain ⟨l,hl,ht,hg⟩ := hval.good (.inl (hfull h)) r hr
      obtain ⟨q,hq,hloc,hway⟩ := raw_loan (c := c) (x := x) (cs := A.codes) hl
      exact ⟨q,hq,tells_loc_way ht hloc hway,fun e => hg (by rwa [hloc] at e)⟩
    · intro hshare _ _
      exact raw_node (by rw [← hD]; exact hshare)
  · have h' : handMetaNeeded c x = false := by simpa using h
    unfold handMetaNeeded at h'
    simp only [Bool.or_eq_false_iff] at h'
    obtain ⟨⟨hviews,hshares⟩,hfns⟩ := h'
    have hrefs := plain_no_refs hfit (by rw [hD]; exact hviews) (by rw [hD]; exact hshares)
    have hcodes := plain_no_codes hfit (by rw [hD]; exact hfns)
    refine ⟨⟨?_,fun _ => hv,?_,?_,?_⟩,?_⟩
    · intro he; cases he
    · simp [hrefs]
    · simp [hcodes]
    · simp [hrefs]
    · simp [hrefs]

/-- E: the transported value remains Said after removing the source
variable, provided no transported loan leads back into that source.
This is the local Off condition, not a requested post-Cov. -/
theorem said_after_move {c : Cx} {g : Call} {ρ : Env} {st s : St}
    {v : Val} {A : VF} {t : Ty} {x o : Nat}
    (h : Said g ρ st v t A) (left : Left o st s)
    (lone : Lone g ρ x o) (tab : Tab c g ρ st) (off : Off x A.loans) :
    Said g ρ s v t A := by
  refine ⟨⟨h.val.empty,h.val.full,h.val.loans,?_,?_⟩,h.node⟩
  · intro k hk
    obtain ⟨h1,h2⟩ := h.val.codes k hk
    exact ⟨h1,fun nb p hp => by
      obtain ⟨l,hl,hi⟩ := h2 nb p hp
      exact ⟨l,hl,left.is hi⟩⟩
  · intro hfull r hr
    obtain ⟨l,hl,ht,hg⟩ := h.val.good hfull r hr
    exact ⟨l,hl,ht,left.good lone tab ht hg (off l hl)⟩

theorem handMeta_ok {c : Cx} {w : W} {x : Nat}
    (ok : Ok c (hand x c w).2) : Ok c (handMeta c w x).2 := by
  rw [hand_eval] at ok
  change Ok c (if c.D.own (handTy c x) then
    (moveOut x false c (handMeta c w x).2).2 else (handMeta c w x).2) at ok
  split at ok
  · exact (tri_moveOut (c := c) (f := (handMeta c w x).2.f)
      (H := (handMeta c w x).2.held) (x := x) (over := false)).mono _ ok
  · exact ok

theorem hand_meta_cov {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {x : Nat} (h : Before c g ρ st w)
    (full : (w.f.vs.getD x {}).has = .full)
    (ok : Ok c (handMeta c w x).2) :
    Cov g ρ st (handMeta c w x).2.f ∧
      (handMeta c w x).1 = (if handMetaNeeded c x then
        (((handMeta c w x).2.f.vs.getD x {}).loans,
         ((handMeta c w x).2.f.vs.getD x {}).codes) else ([],[])) ∧
      (handMetaNeeded c x = true → ((handMeta c w x).2.f.vs.getD x {}).has = .full) := by
  have hr : Rooted g ρ (.var x) := by
    obtain ⟨o,b,ho,hb,hl⟩ := h.cov.there x full
    exact ⟨o,ho⟩
  have ok' : Ok c (handRead c w x) := by
    unfold handMeta at ok
    split at ok
    · exact (tri_inLoc_var (c := c) (f := (handRead c w x).f) (x := x)).mono _ ok
    · exact ok
  obtain ⟨hc,_⟩ := (tri_there (p := ⟨.var x,[]⟩) (t := handTy c x)
    (b := false) h.tab h.typ hr rfl (by simp)).spec w h.cov ok'
  by_cases hm : handMetaNeeded c x = true
  · have ht := (tri_inLoc_var (c := c) (f := (handRead c w x).f) (x := x))
    have okm : Ok c ((inLoc (.var x) c) (handRead c w x)).2 := by
      simpa only [handMeta,hm,ite_true] using ok
    obtain ⟨hfact,hpair,hfull⟩ := ht.spec _ rfl okm
    simp only [handMeta,hm,ite_true]
    rw [hfact,hpair]
    exact ⟨hc,rfl,fun _ => hfull⟩
  · have hm' : handMetaNeeded c x = false := by simpa using hm
    simp only [handMeta,hm',Bool.false_eq_true,ite_false]
    exact ⟨hc,trivial,fun h => h.elim⟩

theorem hand_value_eq (c : Cx) (w : W) (x : Nat) :
    (hand x c w).1.v = (fitG c.D (handTy c x) (handRawGot c w x)).v := by
  rw [hand_eval]
  rfl

theorem hand_state_eq (c : Cx) (w : W) (x : Nat) :
    (hand x c w).2 =
      (if c.D.own (handTy c x) then (moveOut x false c (handMeta c w x).2).2
       else (handMeta c w x).2) := by
  rw [hand_eval]
  rfl

/-- The actual hand metadata has Said before the machine transfer, and
fitG preserves it. There is no assumed post-Cov or Said. -/
theorem hand_said_before {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {x : Nat} (h : Before c g ρ st w)
    (full : (w.f.vs.getD x {}).has = .full) (ok : Ok c (hand x c w).2) :
    ∃ o b, ρ.lookup x = some o ∧ st.objs[o]? = some b ∧ b.live = true ∧
      st.var ρ x = .ok b.val ∧ b.val ≠ .none ∧
      Fits g.S false g.T b.val (handTy c x) ∧
      Cov g ρ st (handMeta c w x).2.f ∧
      Said g ρ st b.val (handTy c x) (hand x c w).1.v ∧
      (hand x c w).1.v.has = .full := by
  obtain ⟨o,b,hl,hb,hlive,hr,hne,_⟩ := hand_source h.cov full
  have hf : Fits g.S false g.T b.val (handTy c x) := by
    rcases h.typ.typed.fits o b hb with e | e
    · exact (hne e).elim
    · rw [(h.typ.vars x o hl).1] at e; exact e
  obtain ⟨hc,hpair,hfull⟩ := hand_meta_cov h full (handMeta_ok ok)
  have hval := hc.vars x o b hl hb hlive
  have hraw : Said g ρ st b.val (handTy c x) (handRawGot c w x).v := by
    change Said g ρ st b.val (handTy c x)
      (handRawVF c x (handMeta c w x).1.1 (handMeta c w x).1.2)
    rw [hpair]
    exact hand_raw_said h.typ.D hf hval hfull hne
  obtain ⟨hsaid,hhas⟩ := said_fit h.typ.D hf hraw
  refine ⟨o,b,hl,hb,hlive,hr,hne,hf,hc,?_,?_⟩
  · rw [hand_value_eq]
    exact hsaid
  · rw [hand_value_eq,hhas]
    rfl

/-- H/G/I for the actual source invalidation. Moving an arena handle is
not included by NoArenaAt. The transported value must not depend on
the very source object which is made empty (Off). -/
structure HandMoveRule (c : Cx) (g : Call) (ρ : Env) (st : St)
    (w : W) (x : Nat) : Prop where
  lone : ∀ o, ρ.lookup x = some o → Lone g ρ x o
  arena : ∀ o, ρ.lookup x = some o → NoArenaAt st o
  off : Off x (hand x c w).1.v.loans
  aside : ∀ o s, ρ.lookup x = some o → st.write {o := o} .none = .ok s →
    Aside g ρ s (hand x c w).2.f

/-- General variable hand: references, captured code and ownership
metadata are allowed. Copy vs move agrees with the static owner flag.
In the move branch E's Left and Went prove the actual post-Cov and
the transported value's Said, subject to the named per-source rule. -/
theorem hand_general {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {x : Nat} {own : Bool}
    (h : Before c g ρ st w)
    (full : (w.f.vs.getD x {}).has = .full)
    (agree : own = c.D.own (handTy c x))
    (ok : Ok c (hand x c w).2)
    (rule : own = true → HandMoveRule c g ρ st w x) :
    Safe (st.hand ρ x own) fun (v,s) =>
      Cov g ρ s (hand x c w).2.f ∧
      Said g ρ s v (handTy c x) (hand x c w).1.v ∧
      (hand x c w).1.v.has = .full ∧ Fits g.S false g.T v (handTy c x) := by
  obtain ⟨o,b,hl,hb,hlive,hr,hne,hfit,hcov,hsaid,hfull⟩ := hand_said_before h full ok
  cases own with
  | false =>
    have ho : c.D.own (handTy c x) = false := agree.symm
    have howned := plain_no_owned hfit (by rw [h.typ.D]; exact ho)
    rw [hand_copy hr hne (by simp [howned])]
    have he : (hand x c w).2 = (handMeta c w x).2 := by rw [hand_state_eq,ho]; rfl
    exact ⟨by rw [he]; exact hcov,hsaid,hfull,hfit⟩
  | true =>
    have ho : c.D.own (handTy c x) = true := agree.symm
    have r := rule rfl
    have he : (hand x c w).2 = (moveOut x false c (handMeta c w x).2).2 := by
      rw [hand_state_eq,ho]; rfl
    obtain ⟨s,hw,hh⟩ := hand_write hl hb hlive hne (.inr rfl : b.val.owned.isEmpty = false ∨ true = true)
    have ok' : Ok c ((moveOut x false c) (handMeta c w x).2).2 := by rwa [← he]
    have hj := (tri_moveOut (c := c) (f := (handMeta c w x).2.f)
      (H := (handMeta c w x).2.held) (x := x) (over := false)).spec _ ⟨rfl,rfl⟩ ok'
    have left := write_left hw (hand_write_lasts hw (r.arena o hl))
    have hc : Cov g ρ s (hand x c w).2.f := by
      rw [he]
      exact gone_cov hcov left (r.lone o hl) h.tab hj.1 (by rw [← he]; exact r.aside o s hl hw)
    rw [hh]
    exact ⟨hc,said_after_move hsaid left (r.lone o hl) h.tab r.off,hfull,hfit⟩

#print axioms hand_value_eq
#print axioms hand_state_eq
#print axioms hand_said_before
#print axioms hand_general

#print axioms hand_eval
#print axioms handMeta_ok
#print axioms hand_meta_cov

#print axioms tri_inLoc_var
#print axioms raw_loan
#print axioms raw_node
#print axioms tells_loc_way
#print axioms hand_raw_said
#print axioms said_after_move
end Ku.Event
