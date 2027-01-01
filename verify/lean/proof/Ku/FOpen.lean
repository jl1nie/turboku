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
    repeat' split
    all_goals first | exact one _ _ (one _ _ h) | exact one _ _ h
  · exact h

theorem openMarksW_ok {c : Cx} {r : Found} {marks : List Nat} {x : Nat} {w : W}
    (h : Ok c (openMarksW c r marks x w)) : Ok c w := by
  unfold openMarksW at h
  split at h
  · dsimp only at h
    repeat' split at h
    all_goals exact h
  · exact h

/-! ## One name after the other -/

/-- What one name needs of its part: made where it is, it is of the type of the name and as the judge says. -/
def OpenPartRule (S : World) (c : Cx) (g : Call) (k : Nat) (d : List Nat) (ρ : Env) (st : St)
    (p : Place) (a : Base.At) (q : Part) (t : Ty) (w : W) : Prop :=
  AtCore c g ρ st w.f → Live S g k ρ st d → AskT g.S g.T k (some (p,a)) → Ok c (part q true c w).2 →
  Safe (q.make st ρ (some (p,a))) fun (v,s) =>
    AtCore c g ρ s (part q true c w).2.f ∧ Live S g k ρ s d ∧ Said g ρ s v t (part q true c w).1.v ∧
      Fits g.S false g.T v t ∧ ScalarReady t v ∧ (part q true c w).1.v.has = .full

/-- Another name for a mark: no place that the value leads to is told otherwise. -/
theorem openName_v {holds marks : List Nat} {G : Judge.Got} : (openName holds marks G).v = G.v := by
  have one : ∀ (G : Judge.Got) ms x, (G.named ms x).v = G.v := by intro G ms x; unfold Judge.Got.named; split <;> rfl
  have all : ∀ (l : List Nat) (G : Judge.Got), (l.foldl (fun g h => g.named marks h) G).v = G.v := by
    intro l; induction l with
    | nil => intro G; rfl
    | cons x l ih => intro G; exact (ih _).trans (one ..)
  unfold openName
  split
  · rfl
  · exact (all ..).trans (one ..)

/-- The judge's state when a name is about to get its part, and when it has it. -/
def openGetW (c : Cx) (r : Found) (marks : List Nat) (x : Nat) (q : Part) (w : W) : W := openMarksW c r marks x (part q true c w).2
def openNextW (c : Cx) (r : Found) (holds marks : List Nat) (x : Nat) (q : Part) (w : W) : W :=
  (gets x (openGot c x (openName holds marks (part q true c w).1)) c (openGetW c r marks x q w)).2
def openNamesW (c : Cx) (r : Found) (holds marks : List Nat) : List (Nat × Part) → W → W
  | [],w => w
  | (x,q)::l,w => openNamesW c r holds marks l (openNextW c r holds marks x q w)

theorem openNames_eq (c : Cx) (r : Found) (holds marks : List Nat) (l : List (Nat × Part)) (w : W) :
    (l.forM (openStepJ c r holds marks) c w).2 = openNamesW c r holds marks l w := by
  induction l generalizing w with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨x,q⟩ := x
    show (l.forM (openStepJ c r holds marks) c (openStepJ c r holds marks (x,q) c w).2).2 = _
    rw [ih]
    show openNamesW c r holds marks l (openBindOneJ c r marks (x,openName holds marks (part q true c w).1) c (part q true c w).2).2 = _
    rw [openBindOne_eq]
    rfl

/-! What is opened stays where it is, and what it is, if no part is taken out and no name is where it lies. -/

def Grows (st s : St) : Prop := ∀ (i : Nat) (b : Obj), st.objs[i]? = some b → s.objs[i]? = some b
theorem Grows.same {st s : St} (h : Same st s) : Grows st s := fun _ _ hb => by rw [h.objs]; exact hb
theorem Grows.push {st s : St} {b : Obj} (h : s.objs = st.objs ++ [b]) : Grows st s :=
  fun i c hc => by rw [h,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]; exact hc
theorem Grows.read {st s : St} {a : Base.At} {u : Val} (h : Grows st s) (r : st.read a = .ok u) : s.read a = .ok u := by
  obtain ⟨b,h1,h2,h3⟩ := read_get r
  simp only [St.read,St.obj,h _ _ h1,h2,ite_true,bind,Got.bind]; exact h3

theorem make_grows {st s : St} {ρ : Env} {K : Option (Place × Base.At)} {q : Part} {v : Val} (took : tookPart q = false)
    (h : q.make st ρ K = .ok (v,s)) : Grows st s := by
  have num : ∀ {t t' : St} {v : Val} {n : Int}, t.num v = .ok (n,t') → Same t t' := by
    intro t t' v n h
    unfold St.num at h; split at h <;> cases h
    · exact Same.rfl_
    · exact same_any
  cases q with
  | num e =>
    unfold Part.make at h
    split at h
    · rename_i e1; cases e1
      obtain ⟨⟨a,s1⟩,h1,h⟩ := Got.bind_ok h
      obtain ⟨u,_,h⟩ := Got.bind_ok h
      obtain ⟨⟨n,s2⟩,h2,h⟩ := Got.bind_ok h
      cases h
      exact .same (((find_same h1).trans (num h2)).trans same_saw)
    · rename_i e1; cases e1
      obtain ⟨⟨n,s1⟩,h1,h⟩ := Got.bind_ok h
      cases h
      exact .same (eval_same h1)
    all_goals rename_i e1; cases e1
  | take p mv =>
    cases mv with
    | true => cases took
    | false =>
      unfold Part.make at h
      obtain ⟨⟨a,s1⟩,h1,h⟩ := Got.bind_ok h
      obtain ⟨u,_,h⟩ := Got.bind_ok h
      split at h
      · cases h
      · simp only [Bool.false_eq_true,ite_false] at h
        split at h
        · cases h; exact .same ((find_same h1).trans same_saw)
        · cases h
  | lend p w as =>
    unfold Part.make at h
    obtain ⟨⟨a,s1⟩,h1,h⟩ := Got.bind_ok h
    obtain ⟨u,_,h⟩ := Got.bind_ok h
    have e1 := find_same h1
    have e2 := e1.trans (same_coin (st := s1))
    have e3 := e2.trans (same_coin (st := s1.coin.2))
    refine .same ?_
    cases as with
    | one => cases h; exact e1
    | all => obtain ⟨_,_,h⟩ := Got.bind_ok h; cases h; exact e1
    | some_ =>
      obtain ⟨_,_,h⟩ := Got.bind_ok h
      dsimp only at h
      split at h
      · cases h
      · cases h; exact e2
    | other =>
      obtain ⟨z,_,h⟩ := Got.bind_ok h
      cases z with
      | none => cases h; exact e2
      | some z =>
        dsimp only at h
        split at h <;> (cases h; exact e2)
    | rest => obtain ⟨_,_,h⟩ := Got.bind_ok h; cases h; exact e3
    | cut => obtain ⟨_,_,h⟩ := Got.bind_ok h; cases h; exact e3
  | text n => unfold Part.make at h; cases h; exact .push rfl
  | new => unfold Part.make at h; cases h; exact .push rfl
  | fn j => unfold Part.make at h; cases h; exact .same Same.rfl_

theorem set_read_else {st s : St} {ρ ρ' : Env} {x : Nat} {v u : Val} {a : Base.At} (h : Base.set st ρ x v = .ok (s,ρ'))
    (ne : ρ.lookup x ≠ some a.o) (arena : ∀ o, ρ.lookup x = some o → NoLiveArenaAt st o) (r : st.read a = .ok u) :
    s.read a = .ok u ∧ ∀ z, ρ.lookup z ≠ some a.o → ρ'.lookup z ≠ some a.o := by
  obtain ⟨b,h1,h2,h3⟩ := read_get r
  unfold Base.set at h
  cases hx : ρ.lookup x with
  | some ox =>
    rw [hx] at h
    dsimp only at h
    obtain ⟨old,_,h⟩ := Got.bind_ok h
    obtain ⟨t,hw,h⟩ := Got.bind_ok h
    cases h
    refine ⟨?_,fun _ h => h⟩
    have same : Same st (st.loses old) := same_loses
    obtain ⟨g,_⟩ := write_bare hw
    have nox : ¬ a.o = ox := fun e => ne (by rw [hx,e])
    have e : bareAt s a.o = some (hit ox v a.o (bareObj b)) := by rw [g,bareAt_same same,bare_obj h1]; rfl
    have ar : b.arena.any (· / 256 == ox) = false := by
      cases z : b.arena.any (· / 256 == ox) with
      | false => rfl
      | true => rw [arena ox hx a.o b h1 z] at h2; cases h2
    have l : (hit ox v a.o (bareObj b)).live = true := by
      show (if b.arena.any (· / 256 == ox) then false else b.live) = true
      rw [ar]; exact h2
    obtain ⟨d,d1,d2,d3⟩ := bare_live e l
    have val : (hit ox v a.o (bareObj b)).val = b.val := by simp [hit,bareObj,nox]
    simp only [St.read,St.obj,d1,d2,ite_true,bind,Got.bind]
    rw [d3,val]; exact h3
  | none =>
    rw [hx] at h
    have e1 : s = (Base.new st ρ x v).1 := by cases h; rfl
    have e2 : ρ' = (x,st.objs.length) :: ρ := by cases h; rfl
    have lt := (List.getElem?_eq_some_iff.mp h1).1
    refine ⟨(Grows.push (b := {val := v}) (by rw [e1]; rfl)).read r,fun z hz => ?_⟩
    rw [e2,List.lookup_cons]
    split
    · intro h; have := Option.some.inj h; omega
    · exact hz

/-- What the names need, each in the memory that the ones before it left. -/
def OpenNamesRules (S : World) (c : Cx) (g : Call) (k : Nat) (d : List Nat) (m : Fun) (e : Ev) (p : Place) (a : Base.At)
    (r : Found) (holds marks : List Nat) : List (Nat × Part) → W → Env → St → Prop
  | [],_,_,_ => True
  | (x,q)::l,w,ρ,st =>
    x ∈ writesSlot e.what ∧ Ok c (part q true c w).2 ∧ Ok c (openNextW c r holds marks x q w) ∧
    (assignSiteCheck c.f m e d (openGetW c r marks x q w).f = true ∧ arenaNamesCheck (openGetW c r marks x q w).f = true) ∧
    (∀ g', Grown g g' → AtCore c g' ρ st w.f → Live S g' k ρ st d →
      g'.S.ty k x = handTy c x ∧ OpenPartRule S c g' k d ρ st p a q (handTy c x) w ∧
      ∀ v s, q.make st ρ (some (p,a)) = .ok (v,s) → AtCore c g' ρ s (part q true c w).2.f → Live S g' k ρ s d →
        AssignAfterContracts c g' k ρ s (openGetW c r marks x q w) x v (openGot c x (openName holds marks (part q true c w).1))) ∧
    ∀ v s s' ρ', q.make st ρ (some (p,a)) = .ok (v,s) → Base.set s ρ x v = .ok (s',ρ') →
      OpenNamesRules S c g k d m e p a r holds marks l (openNextW c r holds marks x q w) ρ' s'

theorem open_names_core {S : World} {c : Cx} {g g' : Call} {k : Nat} {d : List Nat} {m : Fun} {e : Ev}
    {p : Place} {a : Base.At} {r : Found} {holds marks : List Nat} {l : List (Nat × Part)} {w : W} {ρ : Env} {st : St}
    (he : e ∈ m.evs) (grow : Grown g g') (h : AtCore c g' ρ st w.f) (live : Live S g' k ρ st d)
    (ask : AskT g'.S g'.T k (some (p,a)))
    (rules : OpenNamesRules S c g k d m e p a r holds marks l w ρ st) :
    Safe (l.foldlM (openE p a) (st,ρ)) fun (s,ρ') =>
      ∃ g'', Grown g g'' ∧ AtCore c g'' ρ' s (openNamesW c r holds marks l w).f ∧ Live S g'' k ρ' s d ∧
        ∀ u, st.read a = .ok u → (∀ x ∈ l, tookPart x.2 = false ∧ ρ.lookup x.1 ≠ some a.o) → s.read a = .ok u := by
  induction l generalizing w g' ρ st with
  | nil => exact ⟨g',grow,h,live,fun _ h _ => h⟩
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
      (world.symm ▸ hscalar) world (G := openGot c x (openName holds marks (part q true c w).1)) (by show Said _ _ _ _ _ (openName holds marks _).v; rw [openName_v]; exact hs) (by show (openName holds marks _).v.has = _; rw [openName_v]; exact full) he hx check (assign v s hv ha hl) okGets
    refine Safe.bind set fun (s',ρ') hset ⟨g'',gg,_,ha',hl'⟩ => ?_
    have ask' : AskT g''.S g''.T k (some (p,a)) := by obtain ⟨T,rfl,le⟩ := gg; exact ask.le le
    refine (ih (grow.trans gg) ha' hl' ask' (next v s s' ρ' hv hset)).map fun (z,r) ⟨g3,h1,h2,h3,h4⟩ => ⟨g3,h1,h2,h3,fun u hu hx => ?_⟩
    obtain ⟨t1,n1⟩ := hx _ (List.mem_cons_self ..)
    have keep := set_read_else hset n1 ((assign v s hv ha hl).noLive ha.typ hl) ((make_grows t1 hv).read hu)
    exact h4 u keep.1 fun z hz => ⟨(hx z (List.mem_cons_of_mem _ hz)).1,keep.2 _ (hx z (List.mem_cons_of_mem _ hz)).2⟩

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
      (openRestJ c (openHeadJ p c w).1.1 (openHeadJ p c w).1.2.1 (openHeadJ p c w).1.2.2.2 names (names.any fun x => tookPart x.2)
        (apart && c.D.own (openHeadJ p c w).1.1.ty) c
        (openNamesW c (openHeadJ p c w).1.1 (openHolds c (names.map (·.1))) (openHeadJ p c w).1.2.2.1 names (openHeadJ p c w).2)).2 := by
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
    OpenNamesRules S c g k d fn e p a (openHeadJ p c w).1.1 (openHolds c (names.map (·.1))) (openHeadJ p c w).1.2.2.1 names (openHeadJ p c w).2 ρ s
  /-- what is taken apart is a variable that has one owner, and it is given up -/
  left : (apart && c.D.own (openHeadJ p c w).1.1.ty) = true → ∃ y, p = ⟨.var y,[]⟩ ∧ pr.solo k y = true ∧ (openHeadJ p c w).1.2.1 = some y ∧ (∀ x ∈ names, y ≠ x.1) ∧
    ((openNamesW c (openHeadJ p c w).1.1 (openHolds c (names.map (·.1))) (openHeadJ p c w).1.2.2.1 names (openHeadJ p c w).2).f.vs.getD y {}).has = .full ∧
    ∀ a s g' s' ρ', st.find ρ (knownE st p) p = .ok (a,s) → names.foldlM (openE p a) (s,ρ) = .ok (s',ρ') → Grown g g' →
      AtCore c g' ρ' s' (openNamesW c (openHeadJ p c w).1.1 (openHolds c (names.map (·.1))) (openHeadJ p c w).1.2.2.1 names (openHeadJ p c w).2).f → Live S g' k ρ' s' d →
        GiveUpRule g' ρ' s' (openSerialJ p names apart c w).2.f y
  /-- without an owner in it, it stays: then no name may be where it lies -/
  stay : apart = true → c.D.own (openHeadJ p c w).1.1.ty = false → (∀ y, p = ⟨.var y,[]⟩ → pr.solo k y = false) ∧
    ∀ a s, st.find ρ (knownE st p) p = .ok (a,s) → a.s = none ∧ ∀ x ∈ names, ρ.lookup x.1 ≠ some a.o

theorem apart_stays {g : Call} {st : St} {a : Base.At} {v : Val} {t : Ty} (read : st.read a = .ok v) (fit : Fits g.S false g.T v t)
    (own : g.S.D.own t = false) : apartE st a = .ok st := by
  have o := plain_no_owned fit own
  simp only [apartE,read,bind,Got.bind]
  cases v <;> first | rfl | simp [Val.owned] at o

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
    (clean : ∀ g' s ρ', Grown g g' → EnvStep (binds e.what) ρ ρ' → CoreCleanRule M.S (M.cx k) k rest g' ρ' s
      (openMidJ p names apart (M.cx k) (reset w i)).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [open_names_machine hf he hw]
  refine Safe.bind (open_start_core_live (w := reset w i) h live hP type okThere start)
    fun (a,s) hp ⟨ha,hl,found,right⟩ => ?_
  have ask : AskT g.S g.T k (some (p,a)) := by
    intro p' a' eq q hq
    cases eq
    exact find_adr live.fine.mem live.fine.env live.fine.glob (knownE_ask live.fine) hq hp
  dsimp only
  rw [right]
  change Safe ((names.foldlM (openE p a) (s,ρ)).bind fun (s,r) =>
    (if pr.spent k p names apart then s.spend a else if apart then apartE s a else .ok s).bind fun s => doneE rest k e s r) _
  let H := openHeadJ p (M.cx k) (reset w i)
  have named := open_names_core (w := H.2) (r := H.1.1) (holds := openHolds (M.cx k) (names.map (·.1))) (marks := H.1.2.2.1) (List.mem_of_getElem? he) (Grown.refl g) ha hl ask (ready.rules a s hp)
  refine Safe.bind named fun (s',ρ') hfold ⟨g',hg,ha',hl',keep⟩ => ?_
  have fact := ready.same
  have serial := openSerial_eq (M.cx k) p names apart (reset w i)
  have okS := ready.okSerial
  have after := congrArg W.f (open_judge_mid (w := w) hj gone).symm
  have done : ∀ g'' s'', Grown g g'' → AtCore (M.cx k) g'' ρ' s'' (openSerialJ p names apart (M.cx k) (reset w i)).2.f →
      Live M.S g'' k ρ' s'' (M.dead k i) → Safe (doneE rest k e s'' ρ') fun (v,s) => M.Ret k g v s := by
    intro g'' s'' gr h1 h2
    exact done_core_live_dead (w := w) (i := i) (mid := (openMidJ p names apart (M.cx k) (reset w i)).2)
      gr (fact.symm ▸ h1) h2 okClean (clean g'' s'' ρ' gr (hw ▸ EnvStep.open_ _ hfold)) after dead (guard ρ') (selected ρ') (edge ρ')
      (by intro r hr; rw [hw] at hr; cases hr)
  rw [ready.copies] at serial
  have cp : ∀ f : Nat × Part → Bool, (∀ x, f x = tookPart x.2) → names.any f = false :=
    fun f h => by rw [funext h]; exact ready.copies
  by_cases gives : (apart && (M.cx k).D.own (openHeadJ p (M.cx k) (reset w i)).1.1.ty) = true
  case neg =>
    have gives := Bool.eq_false_iff.mpr gives
    rw [gives] at serial
    have after : (if pr.spent k p names apart then s'.spend a else if apart then apartE s' a else .ok s') = .ok s' := by
      have spent : pr.spent k p names apart = false := by
        obtain ⟨root,way⟩ := p
        cases root <;> cases way <;> simp only [Prog.spent]
        rw [cp _ (by rintro ⟨x,q⟩; cases q <;> first | rfl | (rename_i mv; cases mv <;> rfl)),Bool.or_false]
        cases apart with
        | false => simp
        | true => rw [(ready.stay rfl (by simpa using gives)).1 _ rfl]; rfl
      rw [spent]
      cases apart with
      | false => rfl
      | true =>
        have own : (M.cx k).D.own (openHeadJ p (M.cx k) (reset w i)).1.1.ty = false := by simpa using gives
        obtain ⟨none_,else_⟩ := (ready.stay rfl own).2 a s hp
        have fnd := found.resolve_right fun z => by have := z.2.2.2; rw [none_] at this; cases this
        obtain ⟨v,read,_,here⟩ := fnd.here
        rw [none_] at here
        cases b with
        | true => exact here.elim
        | false =>
          have read' := keep v read fun x hx => ⟨by
            have := List.any_eq_false.mp ready.copies x hx; simpa using this,else_ x hx⟩
          have e : (openHeadJ p (M.cx k) (reset w i)).1.1.ty = t := fnd.ty
          exact apart_stays read' here.2 (by rw [ha.typ.D,← e]; exact own)
    dsimp only
    rw [after]
    show Safe (doneE rest k e s' ρ') _
    refine done g' s' hg ?_ hl'
    rw [serial]
    exact ha'
  case pos =>
    obtain rfl : apart = true := by cases apart <;> simp_all
    rw [gives] at serial
    obtain ⟨y,rfl,solo,hv,ne,full,give⟩ := ready.left gives
    have spent : pr.spent k ⟨.var y,[]⟩ names true = true := by simp [Prog.spent,solo]
    rw [spent]
    rw [hv] at serial
    have moved := (tri_openRest (c := M.cx k) (r := H.1.1) (y := y) (asked := H.1.2.2.2) (names := names) (took := false) (apart := true)
      (f := (openNamesW (M.cx k) H.1.1 (openHolds (M.cx k) (names.map (·.1))) H.1.2.2.1 names H.2).f) rfl).spec _ rfl (serial ▸ okS)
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

end Ku.Event.Revised
