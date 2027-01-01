import Ku.EventAlikeOrder
import Ku.EventAssignGrow
import Ku.EventFInduction
import Ku.EventHandMore
import Ku.EventJoin
import Ku.EventMoreJudge
import Ku.EventNicheMatch
import Ku.EventNumCore
import Ku.EventOpenSerial
import Ku.EventPastHand
import Ku.EventPastSwapOther
import Ku.EventRead

/-! # `open_`, what lies in a variable or in its variant gets names

One name after the other (`openSerialJ`): what a part is when it is made is a rule of its own (`OpenPartRule`), and so is the name
that gets it. Then what is left is given up, if it is taken apart. That this order comes out at the same fact as the judge's own
is asked of the program (`openMidJ` and `openSerialJ` are run). The rules speak of the memory that is really reached: an address that
was found before is of no use in any other. -/

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem scalar_ready_int (t : Ty) : ScalarReady t (.int n) := by intro _ h; cases h

end Ku.Event.Revised
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem open_machine {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {names : List (Nat × Part)} {apart : Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .open_ p names apart) :
    step pr rest n (.ev k i ρ) st = (do
      let (a, s) ← st.find ρ (knownE st p) p
      St.right pr ρ k p a
      let (s, r) ← names.foldlM (openE p a) (s, ρ)
      let s ← if pr.spent k p names apart then s.spend a else if apart then apartE s a else .ok s
      doneE rest k e s r) := by
  rw [step_ev hf he]
  simp only [evE, hw]

end Ku.Event
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

theorem open_judge {node : Ku.Mean.Node} {p : Place} {names : List (Nat × Part)} {apart : Bool}
    (h : node.what = .open_ p names apart) (gone : List (Nat × Bool)) :
    Ku.Judge.does node (some gone) = openFullJ p names apart gone := by
  unfold Ku.Judge.does openFullJ openPartsJ openBindJ openFinishJ
  rw [h]
  simp only [pure_bind]
  rfl

/-- The names=true path has the same fact-preserving read effect,
independent of how the actual discriminant location is chosen. -/
theorem tri_open_there {c : Cx} {g : Call} {ρ : Env} {st : St} {p : Place} {m : Option Place} :
    Tri c (fun w => Cov g ρ st w.f ∧ w.f.more = m) (there p true)
      fun _ w => Cov g ρ st w.f ∧ w.f.more = m := by
  unfold there
  have findKeep : Tri c (fun w => Cov g ρ st w.f ∧ w.f.more = m) (find p true)
      fun _ w => Cov g ρ st w.f ∧ w.f.more = m := by
    exact tri_fix (F := fun f => Cov g ρ st f ∧ f.more = m) (find_f (f := default)) fun f h =>
      find_f.post (fun _ w hw => by rwa [hw])
  refine by_seq findKeep fun r => ?_
  refine by_seq ((tri_forM (c := c) (P := fun w => Cov g ρ st w.f ∧ w.f.more = m)
    (Z := fun _ => True) (l := r.at_)
    (fun q _ => by_seq (usableAt_f (F := fun f => Cov g ρ st f ∧ f.more = m)) fun _ => ?_)).post fun _ _ h => h.1)
    fun _ => tri_pure fun _ h => h
  have h : Tri c (fun w => Cov g ρ st w.f ∧ w.f.more = m) (act q .read r.by_)
      fun _ w => Cov g ρ st w.f ∧ w.f.more = m := by
    apply (tri_act (c := c) (how := .read) (a := q) (by_ := r.by_)
      (F := fun f => Cov g ρ st f ∧ f.more = m) (G := fun f => Cov g ρ st f ∧ f.more = m))
    intro now f hf
    exact ⟨(less_read (c := c)).cov hf.1,by simpa [Cx.actOn] using hf.2⟩
  exact h.post fun _ _ h => ⟨h,trivial⟩

/-- This is a cached-place correspondence only. It does not assume
the safety or postcondition of the Part, get, or whole event. -/
def OpenKnownRead (g : Call) (ρ : Env) (st : St) (p : Place) (a : Base.At)
    (q : Place) (r : Found) (t : Ty) : Prop :=
  st.find ρ (some (p,a)) q = .stop ∨
    ∃ b s, Same st s ∧ st.find ρ (some (p,a)) q = .ok (b,s) ∧
      FoundZ g ρ s b r t false

/-- Same actual starting-address correspondence for cached or uncached
open. This contains no assigned values and no post-event invariant. -/
def OpenStartReady (pr : Prog) (g : Call) (k : Nat) (ρ : Env) (st : St)
    (p : Place) (r : Found) (t : Ty) (b : Bool) : Prop :=
  st.find ρ (knownE st p) p = .stop ∨
    ∃ a s, Same st s ∧ st.find ρ (knownE st p) p = .ok (a,s) ∧
      FoundZ g ρ s a r t b ∧ St.right pr ρ k p a = .ok ()

theorem open_start_core_live {S : World} {pr : Prog} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {p : Place} {t : Ty} {b : Bool} {d : List Nat}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (hP : FindReady c g ρ st w.f p) (ty : ReadType c g ρ p t b) (ok : Ok c (there p false c w).2)
    (ready : OpenStartReady pr g k ρ st p (there p false c w).1 t b) :
    Safe (st.find ρ (knownE st p) p) fun (a,s) =>
      AtCore c g ρ s (there p false c w).2.f ∧ Live S g k ρ s d ∧
      FoundZ g ρ s a (there p false c w).1 t b ∧ St.right pr ρ k p a = .ok () := by
  obtain ⟨hr,hp,hi⟩ := ty
  obtain ⟨hc,_⟩ := there_ready h.tab h.typ hr hp hi hP h.cov ok
  have hm := (tri_there_more (m := w.f.more) (c := c) (p := p)).spec w rfl ok
  rcases ready with stop | ⟨a,s,same,place,fnd,right⟩
  · rw [stop]; trivial
  · rw [place]
    exact ⟨⟨same.cov hc,h.typ.same same,same.tab h.tab,
      fun q hq => h.more.same same q (hm.symm.trans hq)⟩,live.same same,fnd,right⟩

/-! ## More may be known of marks -/

theorem cov_more_marks {g : Call} {ρ : Env} {st : St} {f : Fact} {l : List MF}
    (h : Cov g ρ st f) : Cov g ρ st {f with marks := l ++ f.marks} := by
  refine {h with marks := ?_,made := ?_,classes := ?_}
  · intro z n v k a s e hv hk
    obtain ⟨m,h1,h2⟩ := h.marks z n v k a s e hv hk
    exact ⟨m,List.mem_append_right _ h1,h2⟩
  · obtain ⟨m,h1,h2⟩ := h.made
    exact ⟨m,List.mem_append_right _ h1,h2⟩
  · intro z v a h1 h2 h3 r hr h4
    obtain ⟨m,h5,h6⟩ := h.classes z v a h1 h2 h3 r hr h4
    exact ⟨m,List.mem_append_right _ h5,h6⟩

def addMarks (l : List MF) (w : W) : W := {w with f := {w.f with marks := l ++ w.f.marks}}

/-- `openMarksJ`, as what it does to the state. -/
def openMarksW (c : Cx) (r : Found) (marks : List Nat) (x : Nat) (w : W) : W :=
  if marky c.D (c.f.types.getD x .void) then
    let w := addMarks ((w.f.marks.filter fun (m : MF) => marks.contains m.var).map (fun m => { m with var := 1000005 })) w
    if marks.isEmpty && (match r.ty with | .enum .. => true | _ => false) then addMarks [⟨1000005, [], [], [], []⟩] w else w
  else w

def openGot (c : Cx) (x : Nat) (G : Judge.Got) : Judge.Got :=
  {G with marks := if marky c.D (c.f.types.getD x .void) then [1000005] else []}

theorem openMarks_eq (c : Cx) (r : Found) (marks : List Nat) (x : Nat) (w : W) :
    (openMarksJ c r marks x c w).2 = openMarksW c r marks x w := by
  unfold openMarksJ openMarksW
  split
  · generalize r.ty = t; cases t <;> cases marks <;> rfl
  · rfl

theorem openBindOne_eq (c : Cx) (r : Found) (marks : List Nat) (x : Nat) (G : Judge.Got) (w : W) :
    (openBindOneJ c r marks (x,G) c w).2 = (gets x (openGot c x G) c (openMarksW c r marks x w)).2 := by
  unfold openBindOneJ openMarksW openGot
  split
  · generalize r.ty = t; cases t <;> cases marks <;> rfl
  · rfl

theorem openMarksW_core {c : Cx} {g : Call} {ρ : Env} {st : St} {r : Found} {marks : List Nat} {x : Nat} {w : W}
    (h : AtCore c g ρ st w.f) : AtCore c g ρ st (openMarksW c r marks x w).f := by
  have one : ∀ (l : List MF) (w : W), AtCore c g ρ st w.f → AtCore c g ρ st (addMarks l w).f :=
    fun _ _ h => ⟨cov_more_marks h.cov,h.typ,h.tab,h.more⟩
  unfold openMarksW
  split
  · dsimp only
    by_cases e : (marks.isEmpty && (match r.ty with | .enum .. => true | _ => false)) = true
    · rw [ite_eq_left e]; exact one _ _ (one _ _ h)
    · rw [ite_eq_right e]; exact one _ _ h
  · exact h

theorem openMarksW_ok {c : Cx} {r : Found} {marks : List Nat} {x : Nat} {w : W}
    (h : Ok c (openMarksW c r marks x w)) : Ok c w := by
  unfold openMarksW at h
  split at h
  · dsimp only at h
    by_cases e : (marks.isEmpty && (match r.ty with | .enum .. => true | _ => false)) = true
    · rw [ite_eq_left e] at h; exact h
    · rw [ite_eq_right e] at h; exact h
  · exact h

/-! ## One name after the other -/

/-- What one name needs of its part: made where it is, it is of the type of the name and as the judge says. -/
def OpenPartRule (S : World) (c : Cx) (g : Call) (k : Nat) (d : List Nat) (ρ : Env) (st : St)
    (p : Place) (a : Base.At) (q : Part) (t : Ty) (w : W) : Prop :=
  AtCore c g ρ st w.f → Live S g k ρ st d → AskT g.S g.T k (some (p,a)) → Ok c (part q true c w).2 →
  Safe (q.make st ρ (some (p,a))) fun (v,s) =>
    AtCore c g ρ s (part q true c w).2.f ∧ Live S g k ρ s d ∧ Said g ρ s v t (part q true c w).1.v ∧
      Fits g.S false g.T v t ∧ ScalarReady t v ∧ (part q true c w).1.v.has = .full

/-- The judge's state when a name is about to get its part, and when it has it. -/
def openGetW (c : Cx) (r : Found) (marks : List Nat) (x : Nat) (q : Part) (w : W) : W := openMarksW c r marks x (part q true c w).2
def openNextW (c : Cx) (r : Found) (marks : List Nat) (x : Nat) (q : Part) (w : W) : W :=
  (gets x (openGot c x (part q true c w).1) c (openGetW c r marks x q w)).2
def openNamesW (c : Cx) (r : Found) (marks : List Nat) : List (Nat × Part) → W → W
  | [],w => w
  | (x,q)::l,w => openNamesW c r marks l (openNextW c r marks x q w)

theorem openNames_eq (c : Cx) (r : Found) (marks : List Nat) (l : List (Nat × Part)) (w : W) :
    (l.forM (openStepJ c r marks) c w).2 = openNamesW c r marks l w := by
  induction l generalizing w with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨x,q⟩ := x
    show (l.forM (openStepJ c r marks) c (openStepJ c r marks (x,q) c w).2).2 = _
    rw [ih]
    show openNamesW c r marks l (openBindOneJ c r marks (x,(part q true c w).1) c (part q true c w).2).2 = _
    rw [openBindOne_eq]
    rfl

/-- What the names need, each in the memory that the ones before it left. -/
def OpenNamesRules (S : World) (c : Cx) (g : Call) (k : Nat) (d : List Nat) (m : Fun) (e : Ev) (p : Place) (a : Base.At)
    (r : Found) (marks : List Nat) : List (Nat × Part) → W → Env → St → Prop
  | [],_,_,_ => True
  | (x,q)::l,w,ρ,st =>
    x ∈ writesSlot e.what ∧ Ok c (part q true c w).2 ∧ Ok c (openNextW c r marks x q w) ∧
    (assignSiteCheck c.f m e d (openGetW c r marks x q w).f = true ∧ arenaNamesCheck (openGetW c r marks x q w).f = true) ∧
    (∀ g', Grown g g' → AtCore c g' ρ st w.f → Live S g' k ρ st d →
      g'.S.ty k x = handTy c x ∧ OpenPartRule S c g' k d ρ st p a q (handTy c x) w ∧
      ∀ v s, q.make st ρ (some (p,a)) = .ok (v,s) → AtCore c g' ρ s (part q true c w).2.f → Live S g' k ρ s d →
        AssignAfterContracts c g' k ρ s (openGetW c r marks x q w) x v (openGot c x (part q true c w).1)) ∧
    ∀ v s s' ρ', q.make st ρ (some (p,a)) = .ok (v,s) → Base.set s ρ x v = .ok (s',ρ') →
      OpenNamesRules S c g k d m e p a r marks l (openNextW c r marks x q w) ρ' s'

theorem open_names_core {S : World} {c : Cx} {g g' : Call} {k : Nat} {d : List Nat} {m : Fun} {e : Ev}
    {p : Place} {a : Base.At} {r : Found} {marks : List Nat} {l : List (Nat × Part)} {w : W} {ρ : Env} {st : St}
    (he : e ∈ m.evs) (grow : Grown g g') (h : AtCore c g' ρ st w.f) (live : Live S g' k ρ st d)
    (ask : AskT g'.S g'.T k (some (p,a)))
    (rules : OpenNamesRules S c g k d m e p a r marks l w ρ st) :
    Safe (l.foldlM (openE p a) (st,ρ)) fun (s,ρ') =>
      ∃ g'', Grown g g'' ∧ AtCore c g'' ρ' s (openNamesW c r marks l w).f ∧ Live S g'' k ρ' s d := by
  induction l generalizing w g' ρ st with
  | nil => exact ⟨g',grow,h,live⟩
  | cons y l ih =>
    obtain ⟨x,q⟩ := y
    obtain ⟨hx,ok,okGets,check,now,next⟩ := rules
    obtain ⟨world,rule,assign⟩ := now g' grow h live
    have eq : ((x,q)::l).foldlM (openE p a) (st,ρ) =
        (q.make st ρ (some (p,a))).bind fun (v,s) => (Base.set s ρ x v).bind fun sr => l.foldlM (openE p a) sr := by
      rw [List.foldlM_cons]
      simp only [openE,bind]
      cases q.make st ρ (some (p,a)) <;> rfl
    rw [eq]
    refine Safe.bind (rule h live ask ok) fun (v,s) hv ⟨ha,hl,hs,hfit,hscalar,full⟩ => ?_
    have set := assign_checked_grow_core (openMarksW_core (r := r) (marks := marks) (x := x) ha) hl (world.symm ▸ hfit)
      (world.symm ▸ hscalar) world (G := openGot c x (part q true c w).1) hs full he hx check (assign v s hv ha hl) okGets
    refine Safe.bind set fun (s',ρ') hset ⟨g'',gg,_,ha',hl'⟩ => ?_
    refine ih (grow.trans gg) ha' hl' ?_ (next v s s' ρ' hv hset)
    obtain ⟨T,rfl,le⟩ := gg
    exact ask.le le

/-! ## What is left is given up -/

/-- What was looked into has no value any more, and its marks are gone. -/
theorem tri_openRest {c : Cx} {r : Found} {y : Nat} {asked : Option (Place × List Nat × List Loc)}
    {names : List (Nat × Part)} {took apart : Bool} {f : Fact} (go : (took || apart) = true) :
    Tri c (fun w => w.f = f) (openRestJ c r (some y) asked names took apart) fun _ w => Went y f w.f ∧ w.f.more = none := by
  unfold openRestJ
  simp only [go,ite_true]
  refine tri_bind (Q := fun _ w => w.f = f) ?_ fun _ => ?_
  · refine tri_for (I := fun _ w => w.f = f) fun x _ b => ?_
    obtain ⟨s,t⟩ := x
    dsimp only
    exact tri_ite (fun _ => by_seq tri_err fun _ => tri_pure fun _ h => h) fun _ => tri_pure fun _ h => h
  · have move : Tri c (fun w => w.f = f) (moveOut y) fun _ w => Went y f w.f ∧ w.f.more = none := by
      have fix : ∀ H, Tri c (fun w => w.f = f ∧ w.held = H) (moveOut y) fun _ w => Went y f w.f ∧ w.held = H ∧ ∀ A ∈ H, Off y A.loans :=
        fun H => tri_moveOut
      exact ⟨(fix []).mono,fun w h ok => ⟨((fix w.held).spec w ⟨h,rfl⟩ ok).1,(tri_move_more_none (c := c) (x := y) (over := false)).spec w trivial ok⟩⟩
    refine tri_bind move fun _ => tri_upd fun f' h => ?_
    exact ⟨⟨h.1.size,h.1.vs,h.1.it,h.1.outs,h.1.flags,h.1.rest,h.1.asked⟩,h.2⟩

/-- H/G, for what is given up: nobody else leads there, it is the arena of no node, and marks and numbers after it. -/
structure GiveUpRule (g : Call) (ρ : Env) (st : St) (f : Fact) (y : Nat) : Prop where
  lone : ∀ o, ρ.lookup y = some o → Lone g ρ y o
  arena : ∀ o, ρ.lookup y = some o → NoArenaAt st o
  aside : ∀ o s, ρ.lookup y = some o → st.write {o := o} .none = .ok s → Aside g ρ s f

theorem spend_eq {st : St} {a : Base.At} (way : a.way = []) :
    st.spend a = (st.read a).bind fun v => (v.left.foldl St.loses st).write {o := a.o} .none := by
  unfold St.spend
  show ((st.read a).bind fun v => (v.left.foldl St.loses st).write a .none) = _
  have e : ∀ (s : St) (v : Val), s.write a v = s.write {o := a.o} v := by intro s v; simp only [St.write,way]
  simp only [e]

theorem give_up_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {d : List Nat}
    {f f' : Fact} {a : Base.At} {y : Nat}
    (h : AtCore c g ρ st f) (live : Live S g k ρ st d)
    (full : (f.vs.getD y {}).has = .full) (at_ : ρ.lookup y = some a.o) (way : a.way = [])
    (went : Went y f f') (more : f'.more = none) (rule : GiveUpRule g ρ st f' y) :
    Safe (st.spend a) fun s => AtCore c g ρ s f' ∧ Live S g k ρ s d ∧ ∃ t, st.write {o := a.o} .none = .ok t ∧ Alike t s := by
  obtain ⟨o,b,ho,hb,hlive⟩ := h.cov.there y full
  have eo : o = a.o := Option.some.inj (ho.symm.trans at_)
  subst eo
  rw [spend_eq way]
  have read : st.read a = .ok b.val := by simp [St.read,St.obj,hb,hlive,way,bind,Got.bind,Val.get]
  rw [read]
  show Safe ((b.val.left.foldl St.loses st).write {o := a.o} .none) _
  have same : Same st (b.val.left.foldl St.loses st) := same_foldl (fun _ _ => same_loses) _
  generalize b.val.left.foldl St.loses st = s0 at same
  have hb0 : s0.objs[a.o]? = some b := by rw [same.objs]; exact hb
  have wr : ∀ z : St, z.objs[a.o]? = some b → ∃ s, z.write {o := a.o} .none = .ok s := by
    intro z hz
    simp [St.write,St.obj,hz,hlive,bind,Got.bind,Val.set]
  obtain ⟨s,hw⟩ := wr s0 hb0
  obtain ⟨t,ht⟩ := wr st hb
  rw [hw]
  have last : Lasts st t := hand_write_lasts ht (rule.arena _ at_)
  have left := write_left ht last
  have ⟨typ,tab⟩ := move_typ_tab_core h.typ h.tab live.fine.mem at_ (live.toLiveBase.local_bound at_) ht last
  have fine := live.fine.write (live.fine.var_ty at_) (.none rfl) ht
  have live' := live.grown_same_env (Grown.refl _) fine (write_asked ht) (write_small ht)
    (Settled.write live.settled ht (fun _ _ _ => scalar_ready_none _)) last (live.arenas.write ht)
  have cov : Cov g ρ t f' := gone_cov h.cov left (rule.lone _ at_) h.tab went (rule.aside _ t at_ ht)
  have alike : Alike t s := by
    simp only [St.write,St.obj,hb,hb0,hlive,bind,Got.bind,Val.set,ite_true,Got.ok.injEq] at ht hw
    subst ht hw
    exact Alike.of_same ⟨by simp only [same.objs,same.now],by simp only [same.now],same.last,same.asked,same.small⟩
  have core : AtCore c g ρ t f' := ⟨cov,typ,tab,More.none more⟩
  exact ⟨core.alike alike more,live'.alike alike,t,ht,alike⟩

/-! ## The event -/

theorem openHead_there (c : Cx) (p : Place) (w : W) :
    (openHeadJ p c w).2 = (there p false c w).2 ∧ (openHeadJ p c w).1.1 = (there p false c w).1 := ⟨rfl,rfl⟩

theorem openSerial_eq (c : Cx) (p : Place) (names : List (Nat × Part)) (apart : Bool) (w : W) :
    (openSerialJ p names apart c w).2 =
      (openRestJ c (openHeadJ p c w).1.1 (openHeadJ p c w).1.2.1 (openHeadJ p c w).1.2.2.2 names (names.any fun x => tookPart x.2) apart c
        (openNamesW c (openHeadJ p c w).1.1 (openHeadJ p c w).1.2.2.1 names (openHeadJ p c w).2)).2 := by
  rw [← openNames_eq]
  rfl

theorem openFinish_eq (c : Cx) (r : Found) (v : Option Nat) (asked : Option (Place × List Nat × List Loc))
    (names : List (Nat × Part)) (took apart : Bool) (gone : List (Nat × Bool)) :
    openFinishJ c r v asked names took apart gone = openRestJ c r v asked names took apart >>= fun _ => cleanJ gone := by
  unfold openFinishJ openRestJ cleanJ
  by_cases go : (took || apart) = true
  · simp only [go,ite_true]
    cases v with
    | some x => simp only [bind_assoc]
    | none =>
      simp only [bind_assoc]
      congr 1
      funext o
      cases o <;> simp [pure_bind]
  · simp only [go,ite_false,pure_bind,Bool.false_eq_true]

/-- The judge's own order, and then it cleans up. -/
theorem open_judge_mid {c : Cx} {i : Nat} {w : W} {e : Ev} {p : Place} {names : List (Nat × Part)} {apart : Bool}
    (hj : (c.f.evs.getD i default).what = .open_ p names apart)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = (cleanJ e.gone c (openMidJ p names apart c (reset w i)).2).2 := by
  unfold judgeAfter reset
  rw [gone,open_judge hj]
  unfold openFullJ
  simp only [openFinish_eq]
  rfl

theorem set_lookup {st s : St} {ρ ρ' : Env} {x y : Nat} {v : Val}
    (h : Base.set st ρ x v = .ok (s,ρ')) (ne : y ≠ x) : ρ'.lookup y = ρ.lookup y := by
  unfold Base.set at h
  split at h
  · simp only [bind] at h
    obtain ⟨_,_,h⟩ := Got.bind_ok h
    obtain ⟨_,_,h⟩ := Got.bind_ok h
    cases h; rfl
  · cases h
    simp [List.lookup,show (y == x) = false by simpa using ne]

theorem openE_lookup {p : Place} {a : Base.At} {l : List (Nat × Part)} {st s : St} {ρ ρ' : Env} {y : Nat}
    (h : l.foldlM (openE p a) (st,ρ) = .ok (s,ρ')) (ne : ∀ x ∈ l, y ≠ x.1) : ρ'.lookup y = ρ.lookup y := by
  induction l generalizing st ρ with
  | nil => cases h; rfl
  | cons x l ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨⟨s1,ρ1⟩,h1,h⟩ := Got.bind_ok h
    simp only [openE,bind] at h1
    obtain ⟨_,_,h1⟩ := Got.bind_ok h1
    exact (ih h fun z hz => ne z (List.mem_cons_of_mem _ hz)).trans (set_lookup h1 (ne x (by simp)))

/-- The names that an `open_` gives, the program and the judge in hand: where it begins, what each name needs, and what is given up. -/
structure OpenNamesReady (S : World) (pr : Prog) (c : Cx) (g : Call) (k : Nat) (d : List Nat) (fn : Fun) (e : Ev) (ρ : Env) (st : St)
    (p : Place) (names : List (Nat × Part)) (apart : Bool) (w : W) : Prop where
  copies : (names.any fun x => tookPart x.2) = false
  /-- the machine's order comes out at the same -/
  same : (openMidJ p names apart c w).2.f = (openSerialJ p names apart c w).2.f
  okSerial : Ok c (openSerialJ p names apart c w).2
  rules : ∀ a s, st.find ρ (knownE st p) p = .ok (a,s) →
    OpenNamesRules S c g k d fn e p a (openHeadJ p c w).1.1 (openHeadJ p c w).1.2.2.1 names (openHeadJ p c w).2 ρ s
  /-- what is taken apart is a variable that has one owner, and it is given up -/
  left : apart = true → ∃ y, p = ⟨.var y,[]⟩ ∧ pr.solo k y = true ∧ (openHeadJ p c w).1.2.1 = some y ∧ (∀ x ∈ names, y ≠ x.1) ∧
    ((openNamesW c (openHeadJ p c w).1.1 (openHeadJ p c w).1.2.2.1 names (openHeadJ p c w).2).f.vs.getD y {}).has = .full ∧
    ∀ a s g' s' ρ', st.find ρ (knownE st p) p = .ok (a,s) → names.foldlM (openE p a) (s,ρ) = .ok (s',ρ') → Grown g g' →
      AtCore c g' ρ' s' (openNamesW c (openHeadJ p c w).1.1 (openHeadJ p c w).1.2.2.1 names (openHeadJ p c w).2).f → Live S g' k ρ' s' d →
        GiveUpRule g' ρ' s' (openSerialJ p names apart c w).2.f y

theorem open_names_machine {pr : Prog} {rest : Rest} {n k i : Nat} {fn : Fun} {e : Ev} {ρ : Env} {st : St}
    {p : Place} {names : List (Nat × Part)} {apart : Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e) (hw : e.what = .open_ p names apart) :
    step pr rest n (.ev k i ρ) st = (st.find ρ (knownE st p) p).bind fun (a,s) => (St.right pr ρ k p a).bind fun _ =>
      (names.foldlM (openE p a) (s,ρ)).bind fun (s,r) =>
        (if pr.spent k p names apart then s.spend a else if apart then apartE s a else .ok s).bind fun s => doneE rest k e s r := by
  rw [open_machine hf he hw]
  by_cases h1 : pr.spent k p names apart = true
  · simp only [h1,ite_true]; rfl
  · cases apart
    · simp only [h1,ite_false,Bool.false_eq_true]; rfl
    · simp only [h1,ite_true]; rfl

theorem event_open_names_core {M : Form} {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W}
    {p : Place} {names : List (Nat × Part)} {apart : Bool} {t : Ty} {b : Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .open_ p names apart)
    (hj : ((M.cx k).f.evs.getD i default).what = .open_ p names apart)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (hP : FindReady (M.cx k) g ρ st (reset w i).f p) (type : ReadType (M.cx k) g ρ p t b)
    (okThere : Ok (M.cx k) (there p false (M.cx k) (reset w i)).2)
    (start : OpenStartReady pr g k ρ st p (there p false (M.cx k) (reset w i)).1 t b)
    (ready : OpenNamesReady M.S pr (M.cx k) g k (M.dead k i) fn e ρ st p names apart (reset w i))
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (openMidJ p names apart (M.cx k) (reset w i)).2).2)
    (clean : ∀ g' s ρ', CoreCleanRule M.S (M.cx k) k rest g' ρ' s
      (openMidJ p names apart (M.cx k) (reset w i)).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [open_names_machine hf he hw]
  refine Safe.bind (open_start_core_live (w := reset w i) h live hP type okThere start)
    fun (a,s) hp ⟨ha,hl,_,right⟩ => ?_
  have ask : AskT g.S g.T k (some (p,a)) := by
    intro p' a' eq q hq
    cases eq
    exact find_adr live.fine.mem live.fine.env live.fine.glob (knownE_ask live.fine) hq hp
  dsimp only
  rw [right]
  change Safe ((names.foldlM (openE p a) (s,ρ)).bind fun (s,r) =>
    (if pr.spent k p names apart then s.spend a else if apart then apartE s a else .ok s).bind fun s => doneE rest k e s r) _
  let H := openHeadJ p (M.cx k) (reset w i)
  have named := open_names_core (w := H.2) (r := H.1.1) (marks := H.1.2.2.1) (List.mem_of_getElem? he) (Grown.refl g) ha hl ask (ready.rules a s hp)
  refine Safe.bind named fun (s',ρ') hfold ⟨g',hg,ha',hl'⟩ => ?_
  have fact := ready.same
  have serial := openSerial_eq (M.cx k) p names apart (reset w i)
  have okS := ready.okSerial
  have after := congrArg W.f (open_judge_mid (w := w) hj gone).symm
  have done : ∀ g'' s'', Grown g g'' → AtCore (M.cx k) g'' ρ' s'' (openSerialJ p names apart (M.cx k) (reset w i)).2.f →
      Live M.S g'' k ρ' s'' (M.dead k i) → Safe (doneE rest k e s'' ρ') fun (v,s) => M.Ret k g v s := by
    intro g'' s'' gr h1 h2
    exact done_core_live_dead (w := w) (i := i) (mid := (openMidJ p names apart (M.cx k) (reset w i)).2)
      gr (fact.symm ▸ h1) h2 okClean (clean g'' s'' ρ') after dead (guard ρ') (selected ρ') (edge ρ')
      (by intro r hr; rw [hw] at hr; cases hr)
  rw [ready.copies] at serial
  cases apart with
  | false =>
    have spent : pr.spent k p names false = false := by
      have cp : ∀ f : Nat × Part → Bool, (∀ x, f x = tookPart x.2) → names.any f = false :=
        fun f h => by rw [funext h]; exact ready.copies
      obtain ⟨root,way⟩ := p
      cases root <;> cases way <;> simp only [Prog.spent,Bool.false_or]
      rw [cp _ (by rintro ⟨x,q⟩; cases q <;> first | rfl | (rename_i mv; cases mv <;> rfl)),Bool.and_false]
    rw [spent]
    change Safe (doneE rest k e s' ρ') _
    refine done g' s' hg ?_ hl'
    rw [serial]
    exact ha'
  | true =>
    obtain ⟨y,rfl,solo,hv,ne,full,give⟩ := ready.left rfl
    have spent : pr.spent k ⟨.var y,[]⟩ names true = true := by simp [Prog.spent,solo]
    rw [spent]
    rw [hv] at serial
    have moved := (tri_openRest (c := M.cx k) (r := H.1.1) (y := y) (asked := H.1.2.2.2) (names := names) (took := false) (apart := true)
      (f := (openNamesW (M.cx k) H.1.1 H.1.2.2.1 names H.2).f) rfl).spec _ rfl (serial ▸ okS)
    have at_ : ρ'.lookup y = some a.o ∧ a.way = [] := by
      rw [openE_lookup hfold ne]
      simp only [St.right,solo,ite_true,Env.obj,bind] at right
      cases el : ρ.lookup y with
      | none => rw [el] at right; cases right
      | some o =>
        rw [el] at right
        simp only [Got.bind] at right
        split at right
        · rename_i hh; exact ⟨by rw [hh.1],hh.2⟩
        · cases right
    change Safe ((s'.spend a).bind fun s => doneE rest k e s ρ') _
    refine Safe.bind (give_up_core (y := y) ha' hl' full at_.1 at_.2 moved.1 moved.2 (serial ▸ give a s g' s' ρ' hp hfold hg ha' hl')) fun s'' _ ⟨h1,h2,_⟩ => ?_
    exact done g' s'' hg (serial ▸ h1) h2

/-! ## One name, and its part is taken out -/

/-- The same of a part that is taken out, when it is found and not yet taken. -/
def OpenTakenRule (S : World) (c : Cx) (g : Call) (k : Nat) (d : List Nat) (ρ : Env) (st : St)
    (p : Place) (a : Base.At) (q : Place) (mv : Bool) (t : Ty) (w : W) : Prop :=
  AtCore c g ρ st w.f → Live S g k ρ st d → Ok c (part (.take q mv) true c w).2 →
  Safe (st.find ρ (some (p,a)) q) fun (b,s) => Same st s ∧ ∃ v, s.read b = .ok v ∧ v ≠ .none ∧
    AtCore c g ρ s (part (.take q mv) true c w).2.f ∧ Said g ρ s v t (part (.take q mv) true c w).1.v ∧
      Fits g.S false g.T v t ∧ ScalarReady t v ∧ (part (.take q mv) true c w).1.v.has = .full

/-- Steps into a value that ask nothing. -/
def fixedStep : Step → Bool | .part _ | .in_ .. => true | _ => false

theorem at_fixed {st : St} {ρ : Env} {l : List Step} {a : Base.At} (h : l.all fixedStep = true) :
    ∃ b, st.at_ ρ false a l = .ok (b,st) ∧ b.o = a.o ∧ b.way.length = a.way.length + l.length := by
  induction l generalizing a with
  | nil => exact ⟨a,rfl,rfl,by simp⟩
  | cons s l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    cases s with
    | part n =>
      obtain ⟨b,h1,h2,h3⟩ := ih (a := {a with way := a.way ++ [.part n],s := .none}) h.2
      exact ⟨b,h1,h2,by simp only [h3,List.length_append,List.length_cons,List.length_nil]; omega⟩
    | in_ t n raw =>
      obtain ⟨b,h1,h2,h3⟩ := ih (a := {a with way := a.way ++ [.in_ t n raw],s := .none}) h.2
      exact ⟨b,h1,h2,by simp only [h3,List.length_append,List.length_cons,List.length_nil]; omega⟩
    | _ => simp [fixedStep] at h

theorem Alike.said {g : Call} {ρ : Env} {st s : St} {v : Val} {t : Ty} {A : VF} (a : Alike st s) (h : Said g ρ st v t A) : Said g ρ s v t A := by
  refine ⟨⟨h.val.empty,h.val.full,h.val.loans,fun k hk => ⟨(h.val.codes k hk).1,fun nb p hp => ?_⟩,fun e r hr => ?_⟩,h.node⟩
  · obtain ⟨l,h1,h2⟩ := (h.val.codes k hk).2 nb p hp
    exact ⟨l,h1,a.is.mpr h2⟩
  · obtain ⟨l,h1,h2,h3⟩ := h.val.good e r hr
    exact ⟨l,h1,h2,fun z => a.there.mpr (h3 z)⟩

theorem set_no_stop {st : St} {ρ : Env} {x : Nat} {v : Val} (h : Base.set st ρ x v = .stop) : False := by
  have obj : ∀ (s : St) o, s.obj o ≠ .stop := by
    intro s o h; unfold St.obj at h; split at h
    · split at h <;> cases h
    · cases h
  unfold Base.set at h
  cases hx : ρ.lookup x with
  | none => rw [hx] at h; cases h
  | some o =>
    rw [hx] at h
    simp only [St.var,Env.obj,hx,St.read,St.write,bind,Got.bind] at h
    cases h1 : st.obj o with
    | stop => exact obj _ _ h1
    | bad _ => rw [h1] at h; cases h
    | ok b =>
      rw [h1] at h
      simp only [Val.get] at h
      cases h2 : (st.loses b.val).obj o with
      | stop => exact obj _ _ h2
      | bad _ => rw [h2] at h; cases h
      | ok b' => rw [h2] at h; simp [Val.set] at h

/-- The states of `openTakenJ`: the part is looked at; what is left is given up. -/
def openTakenPartW (c : Cx) (y x : Nat) (q : Place) (w : W) : W :=
  openMarksW c (openHeadJ ⟨.var y,[]⟩ c w).1.1 (openHeadJ ⟨.var y,[]⟩ c w).1.2.2.1 x (part (.take q true) true c (openHeadJ ⟨.var y,[]⟩ c w).2).2
def openTakenLeftW (c : Cx) (y x : Nat) (q : Place) (apart : Bool) (w : W) : W :=
  (openRestJ c (openHeadJ ⟨.var y,[]⟩ c w).1.1 (openHeadJ ⟨.var y,[]⟩ c w).1.2.1 (openHeadJ ⟨.var y,[]⟩ c w).1.2.2.2 [(x,.take q true)] true apart c
    (openTakenPartW c y x q w)).2
def openTakenGot (c : Cx) (y : Nat) (q : Place) (w : W) : Judge.Got := (part (.take q true) true c (openHeadJ ⟨.var y,[]⟩ c w).2).1

theorem openTaken_eq (c : Cx) (y x : Nat) (q : Place) (apart : Bool) (w : W) :
    (openTakenJ ⟨.var y,[]⟩ x (.take q true) apart c w).2 =
      (gets x (openGot c x (openTakenGot c y q w)) c (openTakenLeftW c y x q apart w)).2 := by
  unfold openTakenLeftW openTakenPartW
  rw [← openMarks_eq]
  rfl

/-- What one name needs whose part is taken out of `y`. -/
structure OpenTakenReady (S : World) (pr : Prog) (c : Cx) (g : Call) (k : Nat) (d : List Nat) (fn : Fun) (e : Ev) (ρ : Env) (st : St)
    (y x : Nat) (q : Place) (apart : Bool) (w : W) : Prop where
  /-- the order in which what is left is given up first comes out at the same -/
  same : (openMidJ ⟨.var y,[]⟩ [(x,.take q true)] apart c w).2.f = (openTakenJ ⟨.var y,[]⟩ x (.take q true) apart c w).2.f
  solo : pr.solo k y = true
  owner : (openHeadJ ⟨.var y,[]⟩ c w).1.2.1 = some y
  other : y ≠ x
  root : q.root = .var y
  way : q.way ≠ [] ∧ q.way.all fixedStep = true
  full : ((openTakenPartW c y x q w).f.vs.getD y {}).has = .full
  okPart : Ok c (part (.take q true) true c (openHeadJ ⟨.var y,[]⟩ c w).2).2
  okLeft : Ok c (openTakenLeftW c y x q apart w)
  okGets : Ok c (openTakenJ ⟨.var y,[]⟩ x (.take q true) apart c w).2
  check : assignSiteCheck c.f fn e d (openTakenLeftW c y x q apart w).f = true ∧ arenaNamesCheck (openTakenLeftW c y x q apart w).f = true
  world : g.S.ty k x = handTy c x
  off : Off y (openTakenGot c y q w).v.loans
  part : ∀ a s, st.find ρ (knownE st ⟨.var y,[]⟩) ⟨.var y,[]⟩ = .ok (a,s) →
    OpenTakenRule S c g k d ρ s ⟨.var y,[]⟩ a q true (handTy c x) (openHeadJ ⟨.var y,[]⟩ c w).2
  left : ∀ a s b s1, st.find ρ (knownE st ⟨.var y,[]⟩) ⟨.var y,[]⟩ = .ok (a,s) → s.find ρ (some (⟨.var y,[]⟩,a)) q = .ok (b,s1) →
    AtCore c g ρ s1 (openTakenPartW c y x q w).f → GiveUpRule g ρ s1 (openTakenLeftW c y x q apart w).f y
  assign : ∀ a s b s1 v t, st.find ρ (knownE st ⟨.var y,[]⟩) ⟨.var y,[]⟩ = .ok (a,s) → s.find ρ (some (⟨.var y,[]⟩,a)) q = .ok (b,s1) →
    s1.read b = .ok v → s1.spend a = .ok t → AtCore c g ρ t (openTakenLeftW c y x q apart w).f → Live S g k ρ t d →
      AssignAfterContracts c g k ρ t (openTakenLeftW c y x q apart w) x v (openGot c x (openTakenGot c y q w))

theorem event_open_taken_core {M : Form} {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W}
    {y x : Nat} {q : Place} {apart : Bool} {t : Ty} {b : Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .open_ ⟨.var y,[]⟩ [(x,.take q true)] apart)
    (hj : ((M.cx k).f.evs.getD i default).what = .open_ ⟨.var y,[]⟩ [(x,.take q true)] apart)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (type : ReadType (M.cx k) g ρ ⟨.var y,[]⟩ t b)
    (okThere : Ok (M.cx k) (there ⟨.var y,[]⟩ false (M.cx k) (reset w i)).2)
    (start : OpenStartReady pr g k ρ st ⟨.var y,[]⟩ (there ⟨.var y,[]⟩ false (M.cx k) (reset w i)).1 t b)
    (ready : OpenTakenReady M.S pr (M.cx k) g k (M.dead k i) fn e ρ st y x q apart (reset w i))
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (openMidJ ⟨.var y,[]⟩ [(x,.take q true)] apart (M.cx k) (reset w i)).2).2)
    (clean : ∀ g' s ρ', CoreCleanRule M.S (M.cx k) k rest g' ρ' s
      (openMidJ ⟨.var y,[]⟩ [(x,.take q true)] apart (M.cx k) (reset w i)).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [open_names_machine hf he hw]
  refine Safe.bind (open_start_core_live (w := reset w i) h live (.inl (by simp)) type okThere start)
    fun (a,s) hp ⟨ha,hl,_,right⟩ => ?_
  dsimp only
  rw [right]
  have spent : pr.spent k ⟨.var y,[]⟩ [(x,.take q true)] apart = true := by simp [Prog.spent,ready.solo]
  rw [spent]
  have at_ : ρ.lookup y = some a.o ∧ a.way = [] := by
    have solo := ready.solo
    simp only [St.right,solo,ite_true,Env.obj,bind] at right
    cases el : ρ.lookup y with
    | none => rw [el] at right; cases right
    | some o =>
      rw [el] at right
      simp only [Got.bind] at right
      split at right
      · rename_i hh; exact ⟨by rw [hh.1],hh.2⟩
      · cases right
  obtain ⟨z,fnd,zo,zw⟩ := at_fixed (st := s) (ρ := ρ) (a := a) ready.way.2
  have fnd' : s.find ρ (some (⟨.var y,[]⟩,a)) q = .ok (z,s) := by
    unfold St.find
    dsimp only
    rw [ite_eq_left ⟨ready.root.symm,by simp⟩]
    simpa using fnd
  have zn : z.way ≠ [] := by
    intro e0; rw [e0] at zw
    have := List.length_pos_iff.mpr ready.way.1
    simp at zw; omega
  have part := ready.part a s hp ha hl ready.okPart
  rw [fnd'] at part
  obtain ⟨_,v,hv,nv,ha1,hs1,hfit,hscalar,hfull⟩ := part
  -- the judge's order
  have ha2 : AtCore (M.cx k) g ρ s (openTakenPartW (M.cx k) y x q (reset w i)).f := openMarksW_core ha1
  have give := ready.left a s z s hp fnd' ha2
  have okLeft := ready.okLeft
  unfold openTakenLeftW at okLeft
  rw [ready.owner] at okLeft
  have moved := (tri_openRest (c := M.cx k) (r := (openHeadJ ⟨.var y,[]⟩ (M.cx k) (reset w i)).1.1) (y := y)
    (asked := (openHeadJ ⟨.var y,[]⟩ (M.cx k) (reset w i)).1.2.2.2) (names := [(x,.take q true)]) (took := true) (apart := apart)
    (f := (openTakenPartW (M.cx k) y x q (reset w i)).f) rfl).spec _ rfl okLeft
  have leftEq : openTakenLeftW (M.cx k) y x q apart (reset w i) =
      (openRestJ (M.cx k) (openHeadJ ⟨.var y,[]⟩ (M.cx k) (reset w i)).1.1 (some y) (openHeadJ ⟨.var y,[]⟩ (M.cx k) (reset w i)).1.2.2.2
        [(x,.take q true)] true apart (M.cx k) (openTakenPartW (M.cx k) y x q (reset w i))).2 := by
    unfold openTakenLeftW; rw [ready.owner]
  rw [← leftEq] at moved
  have given := give_up_core (y := y) ha2 hl ready.full at_.1 at_.2 moved.1 moved.2 give
  obtain ⟨c,hc,clive⟩ : ∃ c, s.objs[a.o]? = some c ∧ c.live = true := by
    obtain ⟨o,c,h1,h2,h3⟩ := ha2.cov.there y ready.full
    rw [at_.1] at h1; cases h1; exact ⟨c,h2,h3⟩
  have plain := var_no_arena_core ha hl at_.1 hc
  cases hspend : s.spend a with
  | stop => 
    exfalso
    have : ∃ t, s.spend a = .ok t := by
      rw [spend_eq at_.2]
      have read : s.read a = .ok c.val := by simp [St.read,St.obj,hc,clive,at_.2,bind,Got.bind,Val.get]
      rw [read]
      have same : Same s (c.val.left.foldl St.loses s) := same_foldl (fun _ _ => same_loses) _
      exact write_ok (by rw [same.objs]; exact hc) clive
    rw [hspend] at this; obtain ⟨_,h⟩ := this; cases h
  | bad why => rw [hspend] at given; exact given.elim
  | ok t1 =>
    rw [hspend] at given
    obtain ⟨ht1,hl1,t0,hw0,al⟩ := given
    have left := write_left hw0 (hand_write_lasts hw0 (give.arena _ at_.1))
    have said1 : Said g ρ t1 v (handTy (M.cx k) x) (openTakenGot (M.cx k) y q (reset w i)).v :=
      al.said (said_after_move hs1 left (give.lone _ at_.1) ha.tab ready.off)
    have okGets := ready.okGets
    rw [openTaken_eq] at okGets
    have set := assign_checked_grow_core (G := openGot (M.cx k) x (openTakenGot (M.cx k) y q (reset w i))) ht1 hl1
      (ready.world.symm ▸ hfit) (ready.world.symm ▸ hscalar) ready.world said1 hfull (List.mem_of_getElem? he)
      (by simp [writesSlot,hw]) ready.check (ready.assign a s z s v t1 hp fnd' hv hspend ht1 hl1) okGets
    cases hset : Base.set t1 ρ x v with
    | stop => exact (set_no_stop hset).elim
    | bad why => rw [hset] at set; exact set.elim
    | ok sr =>
      obtain ⟨t2,ρ'⟩ := sr
      rw [hset] at set
      obtain ⟨g',hg,_,hat,hlt⟩ := set
      obtain ⟨s2,taken⟩ : ∃ s2, s.write z .none = .ok s2 := read_write_exists hv .none
      obtain ⟨s3,s4,h3,h4,al2⟩ := spend_last at_.1 (fun o ho e => ready.other (hl.injective y x a.o at_.1 (e ▸ ho))) hc clive plain
        taken zo zn rfl at_.2 hw0 al hset
      have fold : ([(x,.take q true)] : List (Nat × Part)).foldlM (openE ⟨.var y,[]⟩ a) (s,ρ) = .ok (s3,ρ') := by
        rw [List.foldlM_cons]
        have mk : (Part.take q true).make s ρ (some (⟨.var y,[]⟩,a)) = .ok (v,s2) := by
          simp only [Part.make,fnd',hv,bind,Got.bind]
          cases v <;> simp_all
        simp only [openE,mk,bind,Got.bind,h3]; rfl
      show Safe ((([(x,.take q true)] : List (Nat × Part)).foldlM (openE ⟨.var y,[]⟩ a) (s,ρ)).bind _) _
      rw [fold]
      show Safe ((s3.spend a).bind fun s => doneE rest k e s ρ') _
      rw [h4]
      have more : (openTakenJ ⟨.var y,[]⟩ x (.take q true) apart (M.cx k) (reset w i)).2.f.more = none := by
        rw [openTaken_eq,gets_more_fact okGets]
        unfold getsMore
        split
        · exact moved.2
        · rfl
      have after := congrArg W.f (open_judge_mid (w := w) hj gone).symm
      have hat' := (openTaken_eq (M.cx k) y x q apart (reset w i)).symm ▸ hat
      exact done_core_live_dead (w := w) (i := i) (mid := (openMidJ ⟨.var y,[]⟩ [(x,.take q true)] apart (M.cx k) (reset w i)).2)
        hg (ready.same.symm ▸ hat'.alike al2 more) (hlt.alike al2) okClean (clean g' s4 ρ') after dead (guard ρ') (selected ρ') (edge ρ')
        (by intro r hr; rw [hw] at hr; cases hr)

/-! ## The sites -/

/-- Names for what lies there, for copies and for what is lent; `apart`: the rest of the variable is given up. -/
structure NamesOpenSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  p : Place
  names : List (Nat × Part)
  apart : Bool
  t : Ty
  b : Bool
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .open_ p names apart
  hj : ((B.M.cx k).f.evs.getD i default).what = .open_ p names apart
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  hP : FindReady (B.M.cx k) g ρ st (reset w i).f p
  type : ReadType (B.M.cx k) g ρ p t b
  okThere : Ok (B.M.cx k) (there p false (B.M.cx k) (reset w i)).2
  start : OpenStartReady pr g k ρ st p (there p false (B.M.cx k) (reset w i)).1 t b
  ready : OpenNamesReady B.M.S pr (B.M.cx k) g k (B.M.dead k i) fn e ρ st p names apart (reset w i)
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (openMidJ p names apart (B.M.cx k) (reset w i)).2).2
  clean : ∀ g' s ρ', CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ' s (openMidJ p names apart (B.M.cx k) (reset w i)).2 e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : ∀ ρ', CoreGuardRule (B.M.cx k) ρ' e (judgeAfter (B.M.cx k) i w).f
  selected : ∀ ρ', CoreSelectedRule (B.M.cx k) i w ρ' e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem namesOpen_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : NamesOpenSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge : ∀ ρ', CoreEdgeRule B.M.toForm rest k i w g ρ' :=
    fun _ => scoped_core_edge ih ent scope site.facts site.next
  exact event_open_names_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.hP site.type site.okThere site.start site.ready site.okClean site.clean site.dead site.guard site.selected edge

/-- One name, to which a part of a variable goes: the rest is given up. -/
structure TakenOpenSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  y : Nat
  x : Nat
  q : Place
  apart : Bool
  t : Ty
  b : Bool
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .open_ ⟨.var y,[]⟩ [(x,.take q true)] apart
  hj : ((B.M.cx k).f.evs.getD i default).what = .open_ ⟨.var y,[]⟩ [(x,.take q true)] apart
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  type : ReadType (B.M.cx k) g ρ ⟨.var y,[]⟩ t b
  okThere : Ok (B.M.cx k) (there ⟨.var y,[]⟩ false (B.M.cx k) (reset w i)).2
  start : OpenStartReady pr g k ρ st ⟨.var y,[]⟩ (there ⟨.var y,[]⟩ false (B.M.cx k) (reset w i)).1 t b
  ready : OpenTakenReady B.M.S pr (B.M.cx k) g k (B.M.dead k i) fn e ρ st y x q apart (reset w i)
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (openMidJ ⟨.var y,[]⟩ [(x,.take q true)] apart (B.M.cx k) (reset w i)).2).2
  clean : ∀ g' s ρ', CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ' s (openMidJ ⟨.var y,[]⟩ [(x,.take q true)] apart (B.M.cx k) (reset w i)).2 e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : ∀ ρ', CoreGuardRule (B.M.cx k) ρ' e (judgeAfter (B.M.cx k) i w).f
  selected : ∀ ρ', CoreSelectedRule (B.M.cx k) i w ρ' e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem takenOpen_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : TakenOpenSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge : ∀ ρ', CoreEdgeRule B.M.toForm rest k i w g ρ' :=
    fun _ => scoped_core_edge ih ent scope site.facts site.next
  exact event_open_taken_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.type site.okThere site.start site.ready site.okClean site.clean site.dead site.guard site.selected edge

/-- That every `open_` that is reached is one of these is for I to show: `EventForms.lean` runs it. -/
inductive OpenSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) : Type
  | names : NamesOpenSite B pr rest k i ρ st g w → OpenSite B pr rest k i ρ st g w
  | taken : TakenOpenSite B pr rest k i ρ st g w → OpenSite B pr rest k i ρ st g w

theorem open_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .open_ (OpenSite B pr)) : B.Keeps pr .open_ := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  cases site with
  | names site => exact namesOpen_induction ih ent scope h site
  | taken site => exact takenOpen_induction ih ent scope h site

end Ku.Event.Revised
