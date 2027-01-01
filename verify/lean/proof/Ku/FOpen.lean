import Ku.EventAssignGrow
import Ku.EventFInduction
import Ku.EventJoin
import Ku.EventMoreJudge
import Ku.EventNicheMatch
import Ku.EventNumCore
import Ku.EventPastSwapOther
import Ku.EventRead

/-! # `open_`: what lies in a variant gets names -/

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
set_option maxHeartbeats 400000

/-- The judge computes every Part before installing any destination.
The machine installs each result immediately; later proofs must bridge
this precise scheduling difference. -/
def openPartsJ (asked : Option (Place × List Nat × List Loc))
    (names : List (Nat × Part)) : J (Bool × List (Nat × Judge.Got)) :=
  forIn names (false,[]) fun x acc => do
    upd fun f => { f with asked := asked }
    match x.2 with
    | .take _ true => do
      let g ← part x.2 true
      pure (.yield (true, acc.2 ++ [(x.1,g)]))
    | _ => do
      let g ← part x.2 true
      pure (.yield (acc.1, acc.2 ++ [(x.1,g)]))

def openBindJ (c : Cx) (r : Found) (marks : List Nat)
    (all : List (Nat × Judge.Got)) : J Unit :=
    let holds := all.filter fun (x, _) => marky c.D (c.f.types.getD x .void)
    -- Each name that has marks in it may have any of them.
    forIn all PUnit.unit fun x _ => do
      if holds.any (·.1 == x.1) then
        upd fun f => { f with marks := (f.marks.filter fun (m : MF) => marks.contains m.var).map (fun m => { m with var := 1000005 }) ++ f.marks }
        -- An enum of which no mark is known has none: nobody gets here.
        if marks.isEmpty && (match r.ty with | .enum .. => true | _ => false) then upd fun f => { f with marks := ⟨1000005, [], [], [], []⟩ :: f.marks }
        gets x.1 { x.2 with marks := [1000005] }
        pure (.yield PUnit.unit)
      else do
        gets x.1 { x.2 with marks := [] }
        pure (.yield PUnit.unit)

def openFinishJ (c : Cx) (r : Found) (v : Option Nat)
    (asked : Option (Place × List Nat × List Loc)) (names : List (Nat × Part))
    (took apart : Bool) (gone : List (Nat × Bool)) : J Unit := do
    if took || apart then
      if let some x := v then
        -- What has an owner of its own and got no name.
        let mvs := names.filterMap fun (_, q) => match q with | .take q true => (q.way.getLast?).map (fun | .in_ t n _ => .in_ t n none | s => s) | _ => none
        let fields : List (Step × Ty) := match r.ty with
          | .struct i a => (c.D.fields i a).mapIdx fun n t => (.part n, t)
          | .enum i a => match asked with | some (_, [t], _) => ((c.D.variants i a).getD t []).mapIdx fun n u => (.in_ t n none, u) | _ => []
          | _ => []
        for (s, t) in fields do if c.D.own t && !mvs.contains s then err "R2 a part with an owner gets no name"
        moveOut x
        upd fun f => { f with marks := f.marks.filter (·.var != x) }
      else if ← isOwned r.ty then err "R2 a part is taken out of what is somewhere else"
    modify fun w => {w with gone := gone}
    gone.forM fun (x,m) => Ku.Judge.clean x m
    modify fun w => {w with held := []}

def openFullJ (p : Place) (names : List (Nat × Part)) (apart : Bool) (gone : List (Nat × Bool)) : J Unit := do
    let c ← read
    let r ← there p
    -- A variable outside of a closure stays as it is, if it has no owner in it.
    let owned ← isOwned r.ty
    let v := match p.root, p.way with | .var x, [] => if c.f.mine.getD x true || owned then some x else none | _, _ => none
    let ms : List MF := (← get).f.marks
    let marks : List Nat := match v with | some x => ms.filterMap fun (m : MF) => if m.var == x then some x else none | none => []
    let asked := (← get).f.asked
    let got ← openPartsJ asked names
    let took := got.1
    let all := got.2
    openBindJ c r marks all
    openFinishJ c r v asked names took apart gone

theorem open_judge {node : Ku.Mean.Node} {p : Place} {names : List (Nat × Part)} {apart : Bool}
    (h : node.what = .open_ p names apart) (gone : List (Nat × Bool)) :
    Ku.Judge.does node (some gone) = openFullJ p names apart gone := by
  unfold Ku.Judge.does openFullJ openPartsJ openBindJ openFinishJ
  rw [h]
  simp only [pure_bind]
  rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem open_holds_marky {c : Cx} {all : List (Nat × Judge.Got)} {x : Nat × Judge.Got}
    (hx : x ∈ all) :
    ((all.filter fun y => marky c.D (c.f.types.getD y.1 .void)).any (·.1 == x.1)) =
      marky c.D (c.f.types.getD x.1 .void) := by
  cases h : marky c.D (c.f.types.getD x.1 .void) with
  | false =>
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨y,hy,he⟩ := List.any_eq_true.mp ht
    have hmark := (List.mem_filter.mp hy).2
    have he' : y.1 = x.1 := beq_iff_eq.mp he
    rw [he',h] at hmark
    contradiction
  | true =>
    apply List.any_eq_true.mpr
    exact ⟨x,List.mem_filter.mpr ⟨hx,h⟩,by simp⟩

def openBindOneJ (c : Cx) (r : Found) (marks : List Nat) (x : Nat × Judge.Got) : J Unit := do
  if marky c.D (c.f.types.getD x.1 .void) then
    upd fun f => { f with marks := (f.marks.filter fun (m : MF) => marks.contains m.var).map (fun m => { m with var := 1000005 }) ++ f.marks }
    if marks.isEmpty && (match r.ty with | .enum .. => true | _ => false) then
      upd fun f => { f with marks := ⟨1000005, [], [], [], []⟩ :: f.marks }
    gets x.1 { x.2 with marks := [1000005] }
  else gets x.1 { x.2 with marks := [] }

theorem forIn_same_on_mem {α β : Type} (l : List α) (b : β)
    (f g : α → β → J (ForInStep β)) (h : ∀ a ∈ l, ∀ b, f a b = g a b) :
    forIn l b f = forIn l b g := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forIn_cons,h a (by simp)]
    congr 1
    funext x
    cases x with
    | done => rfl
    | yield b => exact ih b (fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- The mark decision for each name depends on that destination's type,
not on the length or remaining values of the list. -/
theorem openBindJ_forM (c : Cx) (r : Found) (marks : List Nat) (all : List (Nat × Judge.Got)) :
    openBindJ c r marks all = all.forM (openBindOneJ c r marks) := by
  rw [← forIn_unit_event]
  unfold openBindJ
  apply forIn_same_on_mem
  intro x hx b
  rw [open_holds_marky hx]
  unfold openBindOneJ
  cases b
  by_cases h : marky c.D (c.f.types.getD x.1 .void) = true
  · have h' : marky c.D (c.f.types[x.1]?.getD .void) = true := by simpa using h
    cases marks <;> cases r.ty <;> simp [h,h',bind_assoc,pure_bind]
  · have h' : ¬ marky c.D (c.f.types[x.1]?.getD .void) = true := by simpa using h
    simp [h,h',bind_assoc,pure_bind]

def openPartsFromJ (asked : Option (Place × List Nat × List Loc))
    (names : List (Nat × Part)) (acc : Bool × List (Nat × Judge.Got)) :
    J (Bool × List (Nat × Judge.Got)) :=
  forIn names acc fun x acc => do
    upd fun f => { f with asked := asked }
    match x.2 with
    | .take _ true => do
      let g ← part x.2 true
      pure (.yield (true, acc.2 ++ [(x.1,g)]))
    | _ => do
      let g ← part x.2 true
      pure (.yield (acc.1, acc.2 ++ [(x.1,g)]))

def openPartW (asked : Option (Place × List Nat × List Loc)) (w : W) : W :=
  { w with f := {w.f with asked} }

def tookPart (p : Part) : Bool := match p with | .take _ true => true | _ => false

theorem openPartsJ_eq (asked : Option (Place × List Nat × List Loc)) (names : List (Nat × Part)) :
    openPartsJ asked names = openPartsFromJ asked names (false,[]) := rfl

theorem openPartsFrom_cons (c : Cx) (asked : Option (Place × List Nat × List Loc))
    (x : Nat) (p : Part) (names : List (Nat × Part)) (acc : Bool × List (Nat × Judge.Got)) (w : W) :
    openPartsFromJ asked ((x,p)::names) acc c w =
      let step := part p true c (openPartW asked w)
      openPartsFromJ asked names (acc.1 || tookPart p,acc.2 ++ [(x,step.1)]) c step.2 := by
  unfold openPartsFromJ tookPart openPartW
  rw [List.forIn_cons]
  obtain ⟨took,gs⟩ := acc
  cases took <;> cases p <;> try rfl
  all_goals rename_i q mv
  all_goals cases mv <;> rfl

theorem openPartsFrom_nil (c : Cx) (asked : Option (Place × List Nat × List Loc))
    (acc : Bool × List (Nat × Judge.Got)) (w : W) :
    openPartsFromJ asked [] acc c w = (acc,w) := rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 400000

def openSinglePart (c : Cx) (w : W) (p : Place) (q : Part) : Judge.Got × W :=
  let s := (there p false c w).2
  part q true c s

def openSingleStored (c : Cx) (w : W) (p : Place) (x : Nat) (q : Part) : W :=
  let mid := openSinglePart c w p q
  (gets x {mid.1 with marks := []} c mid.2).2

theorem openFinish_no_move (c : Cx) (r : Found) (v : Option Nat)
    (asked : Option (Place × List Nat × List Loc)) (names : List (Nat × Part))
    (gone : List (Nat × Bool)) :
    openFinishJ c r v asked names false false gone = cleanJ gone := by
  unfold openFinishJ cleanJ
  rfl

theorem openBindOne_plain {c : Cx} {r : Found} {marks : List Nat} {x : Nat} {G : Judge.Got}
    (h : marky c.D (c.f.types.getD x .void) = false) :
    openBindOneJ c r marks (x,G) = gets x {G with marks := []} := by
  unfold openBindOneJ
  simp only [h,Bool.false_eq_true,ite_false]

theorem open_single_judge {c : Cx} {i : Nat} {w : W} {e : Ev} {p : Place} {x : Nat} {q : Part}
    (hj : (c.f.evs.getD i default).what = .open_ p [(x,q)] false)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (plain : marky c.D (c.f.types.getD x .void) = false)
    (notMove : tookPart q = false) :
    judgeAfter c i w = (cleanJ e.gone c (openSingleStored c (reset w i) p x q)).2 := by
  unfold judgeAfter reset
  rw [gone,open_judge hj]
  unfold openFullJ
  simp only [openPartsJ_eq]
  -- Express the actual reader/state sequence in terms of the prefix.
  generalize h0 : { w with gone := [], ends := false, now := i } = w0
  have hseq : ∀ u, (openPartsFromJ u.f.asked [(x,q)] (false,[]) c u) =
      ((false,[(x,(part q true c u).1)]),(part q true c u).2) := by
    intro u
    rw [openPartsFrom_cons,openPartsFrom_nil]
    simp [notMove,openPartW]
  unfold openSingleStored openSinglePart
  -- Expose only the outer state operations, without evaluating there or part.
  simp only [ReaderT.run,StateT.run,bind,ReaderT.bind,StateT.bind,isOwned,ofD,read,readThe,MonadReaderOf.read,ReaderT.read,
    get,getThe,MonadStateOf.get,liftM,monadLift,MonadLift.monadLift,StateT.get,
    pure,ReaderT.pure,StateT.pure]
  generalize hr : there p false c w0 = result
  obtain ⟨r,s⟩ := result
  simp only [Prod.snd,Prod.fst]
  rw [hseq]
  simp only [Prod.snd,Prod.fst,openBindJ_forM]
  simp only [List.forM,openBindOne_plain plain,bind_assoc,pure_bind]
  simp only [ReaderT.run,StateT.run,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
  simp only [openFinish_no_move]
  rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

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

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 500000

/-- Same actual starting-address correspondence for cached or uncached
open. This contains no assigned values and no post-event invariant. -/
def OpenStartReady (pr : Prog) (g : Call) (k : Nat) (ρ : Env) (st : St)
    (p : Place) (r : Found) (t : Ty) (b : Bool) : Prop :=
  st.find ρ (knownE st p) p = .stop ∨
    ∃ a s, Same st s ∧ st.find ρ (knownE st p) p = .ok (a,s) ∧
      FoundZ g ρ s a r t b ∧ St.right pr ρ k p a = .ok ()

theorem open_num_got (c : Cx) (w : W) (q : Place) (lo hi : Int) :
    (part (.num (.cut lo hi (.at_ q))) true c w).1 = {} := by
  unfold part
  simp [discard,Functor.mapConst,StateT.map,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
  cases there q true c w <;> rfl

theorem open_single_num_machine {pr : Prog} {rest : Rest} {n k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p q : Place} {lo hi : Int}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .open_ p [(x,.num (.cut lo hi (.at_ q)))] false) :
    step pr rest n (.ev k i ρ) st = (do
      let (a,s) ← st.find ρ (knownE st p) p
      St.right pr ρ k p a
      let (v,s) ← (Part.num (.cut lo hi (.at_ q))).make s ρ (some (p,a))
      let (s,r) ← Base.set s ρ x v
      doneE rest k e s r) := by
  rw [open_machine hf he hw]
  have spent : pr.spent k p [(x,.num (.cut lo hi (.at_ q)))] false = false := by
    cases p with | mk root way => cases root <;> cases way <;> simp [Prog.spent]
  simp only [spent,Bool.false_eq_true,ite_false,List.foldlM_cons,List.foldlM_nil,openE,bind,Got.bind,pure]
  cases hfind : st.find ρ (knownE st p) p with
  | stop => rfl
  | bad why => rfl
  | ok pair =>
    obtain ⟨a,s⟩ := pair
    simp only [Prod.fst,Prod.snd]
    cases hright : St.right pr ρ k p a with
    | stop => rfl
    | bad why => rfl
    | ok u =>
      cases hpart : (Part.num (.cut lo hi (.at_ q))).make s ρ (some (p,a)) with
      | stop => rfl
      | bad why => rfl
      | ok pair =>
        obtain ⟨v,s⟩ := pair
        simp only [Prod.fst,Prod.snd]
        cases hset : Base.set s ρ x v <;> rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

theorem open_named_num_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {p q : Place} {a : Base.At} {lo hi : Int} {d : List Nat} {t dest : Ty}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (known : OpenKnownRead g ρ st p a q (there q true c w).1 t)
    (numTy : t.int = true) (destTy : dest.int = true ∨ dest = .bool ∨ dest = .void)
    (ok : Ok c (part (.num (.cut lo hi (.at_ q))) true c w).2) :
    Safe (Part.make st ρ (some (p,a)) (.num (.cut lo hi (.at_ q)))) fun (v,s) =>
      AtCore c g ρ s (part (.num (.cut lo hi (.at_ q))) true c w).2.f ∧ Live S g k ρ s d ∧
      Said g ρ s v dest ({} : Judge.Got).v ∧ Fits g.S false g.T v dest ∧ ∃ n, v = .int n := by
  have fact : (part (.num (.cut lo hi (.at_ q))) true c w).2 = (there q true c w).2 := by
    unfold part
    simp [discard,Functor.mapConst,StateT.map,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
    cases there q true c w <;> rfl
  obtain ⟨hc,hm⟩ := (tri_open_there (m := w.f.more) (p := q) (c := c)).spec w ⟨h.cov,rfl⟩ (fact ▸ ok)
  unfold OpenKnownRead at known
  rcases known with stop | ⟨b,s,same,find,hf⟩
  · simp [Part.make,stop,bind,Got.bind,Safe]
  · rcases hf with found | ⟨bad,_⟩
    · obtain ⟨v,hr,hn,hfit⟩ := found.here
      have hs : b.s = none := by cases e : b.s <;> simp_all
      rw [hs] at hfit
      rcases int_fits hfit.2 numTy with hv | ⟨n,hv⟩
      · subst v
        simp only [Part.make,find,hr,bind,Got.bind,St.num]
        have sa : Same st ((s.any).2.saw b) := same.trans ((same_any (st := s)).trans same_saw)
        rw [fact]
        exact ⟨⟨sa.cov hc,h.typ.same sa,sa.tab h.tab,fun q hq => h.more.same sa q (hm.symm.trans hq)⟩,
          live.same sa,⟨⟨by simp,by simp,by simp [refs],by simp [codesOf],by simp [refs]⟩,by simp [refs]⟩,.int destTy,_,rfl⟩
      · subst v
        simp only [Part.make,find,hr,bind,Got.bind,St.num]
        have sa : Same st (s.saw b) := same.trans same_saw
        rw [fact]
        exact ⟨⟨sa.cov hc,h.typ.same sa,sa.tab h.tab,fun q hq => h.more.same sa q (hm.symm.trans hq)⟩,
          live.same sa,⟨⟨by simp,by simp,by simp [refs],by simp [codesOf],by simp [refs]⟩,by simp [refs]⟩,.int destTy,_,rfl⟩
    · cases bad

theorem open_start_core_live {P : Place → Prop} {S : World} {pr : Prog} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {p : Place} {t : Ty} {b : Bool} {d : List Nat}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (hT : ThereCoreFor c g ρ P) (hP : P p) (ty : ReadType c g ρ p t b) (ok : Ok c (there p false c w).2)
    (ready : OpenStartReady pr g k ρ st p (there p false c w).1 t b) :
    Safe (st.find ρ (knownE st p) p) fun (a,s) =>
      AtCore c g ρ s (there p false c w).2.f ∧ Live S g k ρ s d ∧
      FoundZ g ρ s a (there p false c w).1 t b ∧ St.right pr ρ k p a = .ok () := by
  obtain ⟨hr,hp,hi⟩ := ty
  obtain ⟨hc,_⟩ := (hT h.tab h.typ hr hp hi hP).spec w h.cov ok
  have hm := (tri_there_more (m := w.f.more) (c := c) (p := p)).spec w rfl ok
  rcases ready with stop | ⟨a,s,same,place,fnd,right⟩
  · rw [stop]; trivial
  · rw [place]
    exact ⟨⟨same.cov hc,h.typ.same same,same.tab h.tab,
      fun q hq => h.more.same same q (hm.symm.trans hq)⟩,live.same same,fnd,right⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def rootFound (c : Cx) (r : Root) : Found :=
  { at_ := [{loc := rootLoc r, w := true}], ty := rootTy c r, via := [rootLoc r] }

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 500000

def numOpenNames (l : List (Nat × NumE)) : List (Nat × Part) :=
  l.map fun (x,e) => (x,.num e)

def numOpenGots (l : List (Nat × NumE)) : List (Nat × Judge.Got) :=
  l.map fun (x,_) => (x,{})

theorem num_part_got (c : Cx) (w : W) (p : NumE) :
    (part (.num p) true c w).1 = {} := by
  cases p with
  | cut lo hi e =>
    cases e with
    | at_ q => exact open_num_got c w q lo hi
    | any | lit | len | bin | cut =>
      all_goals
        unfold part
        simp [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
        split <;> rfl
  | any | lit | at_ | len | bin =>
    all_goals
      unfold part
      simp [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
      split <;> rfl

theorem open_parts_numeric_gots (c : Cx) (asked : Option (Place × List Nat × List Loc))
    (l : List (Nat × NumE)) (acc : Bool × List (Nat × Judge.Got)) (w : W) :
    (openPartsFromJ asked (numOpenNames l) acc c w).1 =
    (acc.1,acc.2 ++ numOpenGots l) := by
  induction l generalizing acc w with
  | nil =>
    rw [numOpenNames, List.map_nil,openPartsFrom_nil]
    simp [numOpenGots]
  | cons x tail ih =>
    obtain ⟨x,e⟩ := x
    change (openPartsFromJ asked ((x,.num e)::numOpenNames tail) acc c w).1 =
      (acc.1,acc.2 ++ (x,({} : Judge.Got)) :: numOpenGots tail)
    rw [openPartsFrom_cons,ih,num_part_got]
    simp [tookPart,List.append_assoc]

/-- Each numeric name contributes a plain default Got, and receives
exactly one delayed gets. No marks originate in numeric names. -/
def numOpenGets (l : List (Nat × NumE)) : J Unit :=
  l.forM fun (x,_) => gets x {}

theorem open_bind_numeric_gots {c : Cx} {r : Found} {marks : List Nat}
    {l : List (Nat × NumE)}
    (plain : ∀ x ∈ l, marky c.D (c.f.types.getD x.1 .void) = false) :
    openBindJ c r marks (numOpenGots l) = numOpenGets l := by
  rw [openBindJ_forM]
  induction l with
  | nil => rfl
  | cons x tail ih =>
    obtain ⟨x,e⟩ := x
    have hx := plain (x,e) (by simp)
    have rest := ih (fun y hy => plain y (List.mem_cons_of_mem _ hy))
    change (((x,({} : Judge.Got)) :: numOpenGots tail).forM (openBindOneJ c r marks)) =
      ((numOpenGets ((x,e)::tail)))
    simp only [List.forM,numOpenGets]
    rw [openBindOne_plain hx]
    have eq : (numOpenGots tail).forM (openBindOneJ c r marks) = numOpenGets tail := rest
    rw [eq]
    rfl

/-- This is the judge's state after *all* numeric parts, before any gets. -/
def numOpenMid (c : Cx) (w : W) (p : Place) (l : List (Nat × NumE)) : W :=
  let s := (there p false c w).2
  (openPartsFromJ s.f.asked (numOpenNames l) (false,[]) c s).2

def numOpenStored (c : Cx) (w : W) (p : Place) (l : List (Nat × NumE)) : W :=
  (numOpenGets l c (numOpenMid c w p l)).2

theorem open_numeric_judge {c : Cx} {i : Nat} {w : W} {e : Ev} {p : Place}
    {l : List (Nat × NumE)}
    (hj : (c.f.evs.getD i default).what = .open_ p (numOpenNames l) false)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (plain : ∀ x ∈ l, marky c.D (c.f.types.getD x.1 .void) = false) :
    judgeAfter c i w = (cleanJ e.gone c (numOpenStored c (reset w i) p l)).2 := by
  unfold judgeAfter reset
  rw [gone,open_judge hj]
  unfold openFullJ
  simp only [openPartsJ_eq]
  generalize h0 : {w with gone := [],ends := false,now := i} = w0
  unfold numOpenStored numOpenMid
  simp only [ReaderT.run,StateT.run,bind,ReaderT.bind,StateT.bind,isOwned,ofD,read,readThe,MonadReaderOf.read,ReaderT.read,
    get,getThe,MonadStateOf.get,liftM,monadLift,MonadLift.monadLift,StateT.get,
    pure,ReaderT.pure,StateT.pure]
  generalize hr : there p false c w0 = result
  obtain ⟨r,s⟩ := result
  simp only [Prod.fst,Prod.snd]
  generalize hp : openPartsFromJ s.f.asked (numOpenNames l) (false,[]) c s = result
  obtain ⟨⟨took,gots⟩,s'⟩ := result
  have h := open_parts_numeric_gots c s.f.asked l (false,[]) s
  rw [hp] at h
  simp only [Prod.fst,Prod.snd,List.nil_append,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  simp only [Prod.fst,Prod.snd,open_bind_numeric_gots plain,openFinish_no_move]
  rfl

/-- The fact update for a plain default numeric value in a previously
empty destination. This is extracted from actual gets, not postulated. -/
def plainNumGet (c : Cx) (x : Nat) (f : Fact) : Fact :=
  { f with vs := f.vs.setIfInBounds x { has := .full }
           flags := f.flags.filter (·.1 != x)
           asked := match f.asked with | some (p,l,v) => if v.contains (.var x) then none else some (p,l,v) | none => none
           nums := c.loses x f.nums }

theorem fit_default_got (D : Defs) (t : Ty) :
    fitG D t {} = {} := by
  simp [fitG,un]

/-- A read leaves an empty destination and a just-installed, loan-free
numeric destination unchanged. -/
theorem left_empty_get {c : Cx} {now x : Nat} {a : Loan} {by_ : List Nat} {v : VF}
    (h : v.has = .none) :
    c.left now a .read by_ x v = v := by
  simp [Cx.left,VF.has_,h]

theorem left_full_numeric {c : Cx} {now x : Nat} {a : Loan} {by_ : List Nat} :
    c.left now a .read by_ x {has := .full} = {has := .full} := by
  simp [Cx.left,VF.has_,VF.spoilt]

/-- At the Fact level, a read commutes with a plain numeric installation:
the new loan-free variable cannot be spoiled by that read. -/
theorem plain_get_read_commute (c : Cx) (now x : Nat) (a : Loan)
    (by_ : List Nat) (busy : Bool) (f : Fact) :
    c.actOn now a .read by_ busy (plainNumGet c x f) =
      plainNumGet c x (c.actOn now a .read by_ busy f) := by
  cases busy
  · rfl
  · have vs :
        (f.vs.setIfInBounds x {has := .full}).mapIdx (c.left now a .read by_) =
        (f.vs.mapIdx (c.left now a .read by_)).setIfInBounds x {has := .full} := by
      apply Array.ext
      · simp
      · intro y hy hz
        simp only [Array.size_mapIdx,Array.size_setIfInBounds] at hy hz
        have eq :
           ((f.vs.setIfInBounds x {has := .full}).mapIdx (c.left now a .read by_)).getD y {} =
           ((f.vs.mapIdx (c.left now a .read by_)).setIfInBounds x {has := .full}).getD y {} := by
          rw [getD_mapIdx_eq,Array.size_setIfInBounds,getD_set,getD_set,Array.size_mapIdx,getD_mapIdx_eq]
          by_cases hx : x = y ∧ x < f.vs.size
          · obtain ⟨rfl,hh⟩ := hx
            simp [hh,left_full_numeric]
          · simp [hx,hy]
        simpa [Array.getD_eq_getD_getElem?,hy,hz] using eq
    simp [Cx.actOn,plainNumGet,vs]

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Explicit named variant field of a root. This is the actual Found
returned by the named field step; the root type fixes its semantic path. -/
def variantRootFound (c : Cx) (r : Root) (tag field : Nat) : Found :=
  (rootFound c r).on
    (.in_ (match (rootFound c r).ty with | .enum j _ => j+1 | _ => 0) tag field)
    (Ty.of_ c.D tag field (rootFound c r).ty)

def variantRootLoan (c : Cx) (r : Root) (tag field : Nat) : Loan :=
  {loc := rootLoc r, w := true, way := [.in_ (match rootTy c r with | .enum j _ => j+1 | _ => 0) tag field]}

theorem gets_empty_num_state {c : Cx} {w : W} {x : Nat}
    (empty : (w.f.vs.getD x {}).has = .none)
    (scalar : (shares c.D (handTy c x) || views c.D (handTy c x)) = false) :
    (gets x {} c w).2 = {w with f := plainNumGet c x w.f} := by
  have empty' : (w.f.vs[x]?.getD {}).has = .none := by simpa using empty
  have s1 : shares c.D (c.f.types[x]?.getD .void) = false := by
    have h := (Bool.or_eq_false_iff.mp scalar).1
    simpa [handTy] using h
  have s2 : views c.D (c.f.types[x]?.getD .void) = false := by
    have h := (Bool.or_eq_false_iff.mp scalar).2
    simpa [handTy] using h
  have hclear : (clears x (handTy c x) {} c w).2 = w := by
    unfold clears vf
    simp [bind,ReaderT.bind,StateT.bind,get,getThe,MonadStateOf.get,liftM,monadLift,MonadLift.monadLift,StateT.get,
      empty', pure,ReaderT.pure,StateT.pure]
  unfold gets
  simp only [ReaderT.run,StateT.run,bind,ReaderT.bind,StateT.bind,ty,fit,ofD,read,readThe,MonadReaderOf.read,ReaderT.read,
    pure,ReaderT.pure,StateT.pure]
  rw [fit_default_got]
  generalize hcl : clears x (handTy c x) {} c w = out
  obtain ⟨v,s⟩ := out
  have se : s = w := by rw [hcl] at hclear; exact hclear
  subst s
  unfold knows loses plainNumGet
  simp [upd,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,liftM,monadLift,MonadLift.monadLift,ReaderT.run,StateT.run,bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,
    pure,ReaderT.pure,StateT.pure,scalar,s1,s2,List.forM]
  cases w.f.asked <;> rfl

theorem read_keeps_empty {c : Cx} {f : Fact} {x now : Nat} {a : Loan} {by_ : List Nat}
    (empty : (f.vs.getD x {}).has = .none) :
    ((c.actOn now a .read by_ true f).vs.getD x {}).has = .none := by
  simp only [Cx.actOn,beq_self_eq_true,ite_true,getD_mapIdx_eq]
  by_cases hx : x < f.vs.size
  · rw [if_pos hx,left_empty_get empty]; exact empty
  · simp [hx]

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

def variantReadSum (c : Cx) (r : Root) (s : Sum) : Sum :=
  if mineB c (rootLoc r) || cloB c (rootLoc r) then s
  else {s with touch := un s.touch [rootLoc r]}

def variantReadState (c : Cx) (r : Root) (tag field : Nat) (w : W) : W :=
  {w with f := c.actOn w.now (variantRootLoan c r tag field) .read [] true w.f,
          sum := variantReadSum c r w.sum}

def RootUsable (r : Root) (w : W) : Prop :=
  match r with | .var x => (w.f.vs.getD x {}).has = .full | .glob _ => True

/-- With a known singleton discriminator, a usable root, and nothing
held in transit, the actual named field read updates only Fact and
the touch summary. In particular no error is introduced. -/
theorem variant_read_state {c : Cx} {w : W} {r : Root} {tag field : Nat} {ls : List Loc}
    (usable : RootUsable r w)
    (asked : w.f.asked = some (⟨r,[]⟩,[tag],ls))
    (held : w.held = []) :
    (there ⟨r,[.in_ tag field none]⟩ true c w).2 = variantReadState c r tag field w := by
  unfold there find begun stepsOn
  have full : ∀ x, r = .var x → (w.f.vs[x]?.getD {}).has = .full := by
    intro x hx; subst r; simpa [RootUsable] using usable
  cases r with
  | var x =>
    have hx := full x rfl
    cases hm : c.f.mine[x]?.getD true <;> simp [stepsOn,stepOn,knownE,rootFound,variantRootFound,variantRootLoan,Found.on,S.join,rootLoc,rootTy,usableAt,
      Judge.usable,vf,act,told,passed,holders,touch,mine,ofClo,mineB,cloB,variantReadState,variantReadSum,
      bind,ReaderT.bind,StateT.bind,ReaderT.run,StateT.run,get,getThe,MonadStateOf.get,
      read,readThe,MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure,
      upd,tell,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,StateT.get,liftM,monadLift,MonadLift.monadLift,
      List.forM,ForM.forM,-List.forM_eq_forM,asked,hx,held,hm] <;> try rfl
  | glob x =>
    simp [stepsOn,stepOn,knownE,rootFound,variantRootFound,variantRootLoan,Found.on,S.join,rootLoc,rootTy,usableAt,
      Judge.usable,vf,act,told,passed,holders,touch,mine,ofClo,mineB,cloB,variantReadState,variantReadSum,
      bind,ReaderT.bind,StateT.bind,ReaderT.run,StateT.run,get,getThe,MonadStateOf.get,
      read,readThe,MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure,
      upd,tell,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,StateT.get,liftM,monadLift,MonadLift.monadLift,
      List.forM,ForM.forM,-List.forM_eq_forM,asked,held] <;> try rfl

/-- Installing an empty numeric name outside the read root and the
Asked loan set preserves the preconditions for the next named read. -/
theorem plainNumGet_root_usable {c : Cx} {w : W} {r : Root} {x : Nat}
    (hr : RootUsable r w) (distinct : r ≠ .var x) :
    RootUsable r {w with f := plainNumGet c x w.f} := by
  cases r with
  | glob g => trivial
  | var y =>
    change (w.f.vs.getD y {}).has = .full at hr
    change ((w.f.vs.setIfInBounds x {has := .full}).getD y {}).has = .full
    rw [getD_set]
    simp only [show x ≠ y by intro eq; subst y; exact distinct rfl, false_and, ite_false]; exact hr

theorem plainNumGet_asked_same {c : Cx} {w : W} {r : Root} {tag x : Nat} {ls : List Loc}
    (asked : w.f.asked = some (⟨r,[]⟩,[tag],ls))
    (off : .var x ∉ ls) :
    (plainNumGet c x w.f).asked = w.f.asked := by
  simp [plainNumGet,asked,off]

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The W-level update of gets for an empty scalar destination. -/
def numGetState (c : Cx) (x : Nat) (w : W) : W :=
  {w with f := plainNumGet c x w.f}

theorem variant_num_step_commute (c : Cx) (r : Root) (tag field x : Nat) (w : W) :
    variantReadState c r tag field (numGetState c x w) =
    numGetState c x (variantReadState c r tag field w) := by
  unfold variantReadState numGetState
  simp only [plain_get_read_commute]

/-- All delayed reads, with no destination installation yet. -/
def variantReads (c : Cx) (r : Root) (tag : Nat) (l : List (Nat × Nat)) (w : W) : W :=
  l.foldl (fun s p => variantReadState c r tag p.2 s) w

/-- All installations, in original name order. -/
def variantGets (c : Cx) (l : List (Nat × Nat)) (w : W) : W :=
  l.foldl (fun s p => numGetState c p.1 s) w

/-- The order used by the machine: read then install each name. -/
def variantSerial (c : Cx) (r : Root) (tag : Nat) (l : List (Nat × Nat)) (w : W) : W :=
  l.foldl (fun s p => numGetState c p.1 (variantReadState c r tag p.2 s)) w

theorem variant_reads_get_commute (c : Cx) (r : Root) (tag x : Nat)
    (l : List (Nat × Nat)) (w : W) :
    variantReads c r tag l (numGetState c x w) =
      numGetState c x (variantReads c r tag l w) := by
  induction l generalizing w with
  | nil => rfl
  | cons a l ih =>
    simp only [variantReads,List.foldl_cons]
    rw [variant_num_step_commute]
    exact ih _

/-- The transformations derived from the actual judge have the same
final W for arbitrary-length lists in serial or delayed order. This
algebra does not assert that the actual reads/gets are valid; those
premises are given by variant_read_state and gets_empty_num_state. -/
theorem variant_serial_delayed (c : Cx) (r : Root) (tag : Nat)
    (l : List (Nat × Nat)) (w : W) :
    variantSerial c r tag l w = variantGets c l (variantReads c r tag l w) := by
  induction l generalizing w with
  | nil => rfl
  | cons a l ih =>
    simp only [variantSerial,variantGets,variantReads,List.foldl_cons]
    rw [show List.foldl (fun s p => numGetState c p.1 (variantReadState c r tag p.2 s))
        (numGetState c a.1 (variantReadState c r tag a.2 w)) l =
        variantGets c l (variantReads c r tag l (numGetState c a.1 (variantReadState c r tag a.2 w))) from ih _]
    rw [variant_reads_get_commute]
    rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 500000

def variantNames (r : Root) (tag : Nat) (lo hi : Nat → Int) (l : List (Nat × Nat)) : List (Nat × NumE) :=
  l.map fun (x,f) => (x,.cut (lo f) (hi f) (.at_ ⟨r,[.in_ tag f none]⟩))

def VariantReadReady (c : Cx) (r : Root) (tag : Nat) (ls : List Loc) :
    List (Nat × Nat) → W → Prop
  | [], _ => True
  | (_,f)::tl,w =>
    RootUsable r w ∧ w.f.asked = some (⟨r,[]⟩,[tag],ls) ∧ w.held = [] ∧
    VariantReadReady c r tag ls tl (variantReadState c r tag f w)

def VariantGetReady (c : Cx) : List (Nat × Nat) → W → Prop
  | [], _ => True
  | (x,_)::tl,w =>
    (w.f.vs.getD x {}).has = .none ∧
    (shares c.D (handTy c x) || views c.D (handTy c x)) = false ∧
    VariantGetReady c tl (numGetState c x w)

theorem part_variant_num_state (c : Cx) (w : W) (p : Place) (lo hi : Int) :
    (part (.num (.cut lo hi (.at_ p))) true c w).2 = (there p true c w).2 := by
  unfold part
  simp [discard,Functor.mapConst,StateT.map,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
  cases there p true c w <;> rfl

/-- Actual openPartsFromJ, including its reset of Asked at every part,
coincides with the delayed read schedule under the per-part readiness
conditions. No event safety is assumed. -/
theorem actual_variant_reads {c : Cx} {r : Root} {tag : Nat} {ls : List Loc}
    {l : List (Nat × Nat)} {w : W} (lo hi : Nat → Int)
    (acc : Bool × List (Nat × Judge.Got))
    (ready : VariantReadReady c r tag ls l w) :
    (openPartsFromJ (some (⟨r,[]⟩,[tag],ls)) (numOpenNames (variantNames r tag lo hi l)) acc c w).2 =
      variantReads c r tag l w := by
  induction l generalizing w acc with
  | nil => rfl
  | cons a tl ih =>
    obtain ⟨x,f⟩ := a
    obtain ⟨root,asked,held,tail⟩ := ready
    change (openPartsFromJ (some (⟨r,[]⟩,[tag],ls))
        ((x,.num (.cut (lo f) (hi f) (.at_ ⟨r,[.in_ tag f none]⟩)))::numOpenNames (variantNames r tag lo hi tl)) acc c w).2 =
      variantReads c r tag ((x,f)::tl) w
    rw [openPartsFrom_cons]
    have hreset : openPartW (some (⟨r,[]⟩,[tag],ls)) w = w := by
      unfold openPartW
      rw [← asked]
    rw [hreset]
    dsimp only
    rw [part_variant_num_state,variant_read_state root asked held]
    exact ih _ tail

/-- Actual numeric gets after all the reads agree with the delayed
installations under empty-destination and scalar readiness. -/
theorem actual_variant_gets {c : Cx} {r : Root} {tag : Nat}
    {l : List (Nat × Nat)} {w : W} (lo hi : Nat → Int)
    (ready : VariantGetReady c l w) :
    (numOpenGets (variantNames r tag lo hi l) c w).2 = variantGets c l w := by
  induction l generalizing w with
  | nil => rfl
  | cons a tl ih =>
    obtain ⟨x,f⟩ := a
    obtain ⟨empty,scalar,tail⟩ := ready
    change ((do gets x {}; numOpenGets (variantNames r tag lo hi tl)) c w).2 =
      variantGets c ((x,f)::tl) w
    simp only [ReaderT.run,StateT.run,bind,ReaderT.bind,StateT.bind]
    have hg := gets_empty_num_state empty scalar
    generalize he : gets x {} c w = v
    obtain ⟨u,s⟩ := v
    rw [he] at hg
    simp only [Prod.snd] at hg
    subst s
    exact ih tail

/-- The actual delayed judge part/bind state is the serial schedule
computed from its extracted updates, for any number of scalar names. -/
theorem actual_variant_delayed_serial {c : Cx} {r : Root} {tag : Nat} {ls : List Loc}
    {l : List (Nat × Nat)} {w : W} (lo hi : Nat → Int)
    (readReady : VariantReadReady c r tag ls l w)
    (getReady : VariantGetReady c l (variantReads c r tag l w)) :
    (numOpenGets (variantNames r tag lo hi l) c
      (openPartsFromJ (some (⟨r,[]⟩,[tag],ls))
        (numOpenNames (variantNames r tag lo hi l)) (false,[]) c w).2).2 =
      variantSerial c r tag l w := by
  rw [actual_variant_reads lo hi (false,[]) readReady,
      actual_variant_gets lo hi getReady, ← variant_serial_delayed]

theorem numGet_preserves_other_empty {c : Cx} {w : W} {x y : Nat}
    (distinct : x ≠ y) (empty : (w.f.vs.getD y {}).has = .none) :
    ((numGetState c x w).f.vs.getD y {}).has = .none := by
  change ((w.f.vs.setIfInBounds x {has := .full}).getD y {}).has = .none
  rw [getD_set]
  simp only [distinct,false_and,ite_false]
  exact empty

/-- Empty distinct numeric destinations suffice for every delayed
gets. There is no separate readiness assumption for each prefix. -/
theorem variant_get_ready_of_distinct {c : Cx} {l : List (Nat × Nat)} {w : W}
    (distinct : (l.map Prod.fst).Nodup)
    (empty : ∀ p ∈ l, (w.f.vs.getD p.1 {}).has = .none)
    (scalar : ∀ p ∈ l, (shares c.D (handTy c p.1) || views c.D (handTy c p.1)) = false) :
    VariantGetReady c l w := by
  induction l generalizing w with
  | nil => trivial
  | cons a tl ih =>
    obtain ⟨x,f⟩ := a
    simp only [List.map_cons,List.nodup_cons] at distinct
    refine ⟨empty (x,f) (by simp),scalar (x,f) (by simp),?_⟩
    apply ih distinct.2
    · intro p hp
      have ne : x ≠ p.1 := by
        intro eq
        apply distinct.1
        exact eq ▸ List.mem_map_of_mem hp
      exact numGet_preserves_other_empty ne (empty p (List.mem_cons_of_mem _ hp))
    · intro p hp
      exact scalar p (List.mem_cons_of_mem _ hp)

theorem variant_reads_preserve_empty {c : Cx} {r : Root} {tag x : Nat}
    {l : List (Nat × Nat)} {w : W} (empty : (w.f.vs.getD x {}).has = .none) :
    ((variantReads c r tag l w).f.vs.getD x {}).has = .none := by
  induction l generalizing w with
  | nil => exact empty
  | cons a tl ih =>
    apply ih
    unfold variantReadState
    exact read_keeps_empty empty

/-- The whole delayed gets readiness follows from the *initial*
emptiness, distinct names and scalar types: reads preserve emptiness. -/
theorem variant_get_ready_after_reads {c : Cx} {r : Root} {tag : Nat}
    {l : List (Nat × Nat)} {w : W}
    (distinct : (l.map Prod.fst).Nodup)
    (empty : ∀ p ∈ l, (w.f.vs.getD p.1 {}).has = .none)
    (scalar : ∀ p ∈ l, (shares c.D (handTy c p.1) || views c.D (handTy c p.1)) = false) :
    VariantGetReady c l (variantReads c r tag l w) :=
  variant_get_ready_of_distinct distinct (fun p hp => variant_reads_preserve_empty (empty p hp)) scalar

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A read cannot spoil a variable through a loan which points
elsewhere, or is a read-only loan. -/
theorem hits_read_off (c : Cx) (a l : Loan) (quiet : Bool)
    (h : l.loc ≠ a.loc ∨ l.w = false) :
    c.hits a .read quiet l = none := by
  rcases h with h | h
  · simp [Cx.hits,h]
  · simp [Cx.hits,h]

theorem left_read_off (c : Cx) (now x : Nat) (a : Loan) (by_ : List Nat) (v : VF)
    (off : ∀ l ∈ v.loans, l.loc ≠ a.loc ∨ l.w = false) :
    c.left now a .read by_ x v = v := by
  have hnone : ∀ q : Loan → Bool, v.loans.findSome? (fun l => c.hits a .read (q l) l) = .none := by
    intro q
    apply List.findSome?_eq_none_iff.mpr
    intro l in_
    exact hits_read_off _ _ _ _ (off l in_)
  unfold Cx.left
  dsimp only
  rw [hnone]
  simp [VF.spoilt]

/-- Root cannot be invalidated by reading one of its own fields
if its outgoing loans contain no mutable reference back to itself. -/
def RootNoWriteBack (r : Root) (w : W) : Prop :=
  match r with
  | .glob _ => True
  | .var x => ∀ l ∈ (w.f.vs.getD x {}).loans, l.loc ≠ .var x ∨ l.w = false

theorem variant_read_root_vf {c : Cx} {w : W} {x tag field : Nat}
    (off : RootNoWriteBack (.var x) w) :
    ((variantReadState c (.var x) tag field w).f.vs.getD x {}) = w.f.vs.getD x {} := by
  change ((c.actOn w.now (variantRootLoan c (.var x) tag field) .read [] true w.f).vs.getD x {}) = _
  simp only [Cx.actOn,beq_self_eq_true,ite_true,getD_mapIdx_eq]
  by_cases hx : x < w.f.vs.size
  · rw [if_pos hx]
    exact left_read_off _ _ _ _ _ _ off
  · have h := Nat.le_of_not_gt hx
    simp [hx,Array.getD_eq_getD_getElem?]

theorem variant_read_preserves_root {c : Cx} {w : W} {r : Root} {tag field : Nat}
    (root : RootUsable r w) (off : RootNoWriteBack r w) :
    RootUsable r (variantReadState c r tag field w) ∧ RootNoWriteBack r (variantReadState c r tag field w) := by
  cases r with
  | glob x => exact ⟨trivial,trivial⟩
  | var x =>
    have eq := variant_read_root_vf (c := c) (tag := tag) (field := field) off
    exact ⟨by simpa only [RootUsable,eq] using root,by simpa only [RootNoWriteBack,eq] using off⟩

/-- Derive readiness at every delayed read from its starting root
condition and cache. Read-only field accesses preserve this cache. -/
theorem variant_read_ready_of_off {c : Cx} {w : W} {r : Root} {tag : Nat} {ls : List Loc}
    {l : List (Nat × Nat)} (root : RootUsable r w) (off : RootNoWriteBack r w)
    (asked : w.f.asked = some (⟨r,[]⟩,[tag],ls)) (held : w.held = []) :
    VariantReadReady c r tag ls l w := by
  induction l generalizing w with
  | nil => trivial
  | cons a tl ih =>
    obtain ⟨x,f⟩ := a
    refine ⟨root,asked,held,?_⟩
    obtain ⟨hr,ho⟩ := variant_read_preserves_root (c := c) (tag := tag) (field := f) root off
    exact ih hr ho (by simpa [variantReadState,Cx.actOn] using asked) held

/-- The actual post-event W is the serial read/get schedule followed
by the actual Judge cleanup, with no per-prefix readiness conditions.
The conditions concern only the state right after the source read. -/
theorem open_variant_numeric_judge_serial {c : Cx} {i : Nat} {w : W} {e : Ev}
    {r : Root} {tag : Nat} {ls : List Loc} {l : List (Nat × Nat)} (lo hi : Nat → Int)
    (hj : (c.f.evs.getD i default).what = .open_ ⟨r,[]⟩ (numOpenNames (variantNames r tag lo hi l)) false)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (plain : ∀ p ∈ variantNames r tag lo hi l, marky c.D (c.f.types.getD p.1 .void) = false)
    (root : RootUsable r (there ⟨r,[]⟩ false c (reset w i)).2)
    (off : RootNoWriteBack r (there ⟨r,[]⟩ false c (reset w i)).2)
    (asked : (there ⟨r,[]⟩ false c (reset w i)).2.f.asked = some (⟨r,[]⟩,[tag],ls))
    (held : (there ⟨r,[]⟩ false c (reset w i)).2.held = [])
    (distinct : (l.map Prod.fst).Nodup)
    (empty : ∀ p ∈ l, ((there ⟨r,[]⟩ false c (reset w i)).2.f.vs.getD p.1 {}).has = .none)
    (scalar : ∀ p ∈ l, (shares c.D (handTy c p.1) || views c.D (handTy c p.1)) = false) :
    judgeAfter c i w =
      (cleanJ e.gone c (variantSerial c r tag l (there ⟨r,[]⟩ false c (reset w i)).2)).2 := by
  rw [open_numeric_judge hj gone plain]
  unfold numOpenStored numOpenMid
  dsimp only
  rw [asked,actual_variant_delayed_serial lo hi
    (variant_read_ready_of_off root off asked held)
    (variant_get_ready_after_reads distinct empty scalar)]

theorem variantReadSum_up (c : Cx) (r : Root) (s : Sum) :
    Up s (variantReadSum c r s) := by
  unfold variantReadSum
  split
  · exact Up.refl
  · exact ⟨fun _ h => mem_un.mpr (.inl h),fun _ h => h,fun _ h => h,fun _ h => h, fun _ h => h⟩

theorem variant_read_ok_back (c : Cx) (r : Root) (tag field : Nat) (w : W)
    (ok : Ok c (variantReadState c r tag field w)) : Ok c w :=
  ⟨ok.1,(variantReadSum_up c r w.sum).trans ok.2.1,ok.2.2⟩

theorem num_get_ok_iff (c : Cx) (x : Nat) (w : W) :
    Ok c (numGetState c x w) ↔ Ok c w := Iff.rfl

theorem variant_serial_ok_back {c : Cx} {r : Root} {tag : Nat} {l : List (Nat × Nat)} {w : W}
    (ok : Ok c (variantSerial c r tag l w)) : Ok c w := by
  induction l generalizing w with
  | nil => exact ok
  | cons a tl ih =>
    exact variant_read_ok_back c r tag a.2 w ((num_get_ok_iff c a.1 _).mp (ih ok))

theorem numGet_preserves_root_off {c : Cx} {w : W} {r : Root} {x : Nat}
    (off : RootNoWriteBack r w) (distinct : r ≠ .var x) :
    RootNoWriteBack r (numGetState c x w) := by
  cases r with
  | glob g => trivial
  | var y =>
    unfold RootNoWriteBack numGetState plainNumGet
    dsimp only
    rw [getD_set]
    have h : x ≠ y := fun he => distinct (by rw [he])
    simpa [h,RootNoWriteBack] using off

def VariantSerialReady (c : Cx) (r : Root) (tag : Nat) (ls : List Loc) :
    List (Nat × Nat) → W → Prop
  | [],_ => True
  | (x,f)::tl,w =>
    RootUsable r w ∧ RootNoWriteBack r w ∧
    w.f.asked = some (⟨r,[]⟩,[tag],ls) ∧ w.held = [] ∧
    (w.f.vs.getD x {}).has = .none ∧
    (shares c.D (handTy c x) || views c.D (handTy c x)) = false ∧
    VariantSerialReady c r tag ls tl (numGetState c x (variantReadState c r tag f w))

/-- A list of numeric names needs just the initial judge facts, with
distinct empty destinations which are separate from Asked and its root.
The serial schedule preserves the necessary properties at each prefix. -/
theorem variant_serial_ready {c : Cx} {r : Root} {tag : Nat} {ls : List Loc}
    {l : List (Nat × Nat)} {w : W}
    (root : RootUsable r w) (off : RootNoWriteBack r w)
    (asked : w.f.asked = some (⟨r,[]⟩,[tag],ls)) (held : w.held = [])
    (distinct : (l.map Prod.fst).Nodup)
    (empty : ∀ p ∈ l, (w.f.vs.getD p.1 {}).has = .none)
    (scalar : ∀ p ∈ l, (shares c.D (handTy c p.1) || views c.D (handTy c p.1)) = false)
    (separate : ∀ p ∈ l, r ≠ .var p.1 ∧ .var p.1 ∉ ls) :
    VariantSerialReady c r tag ls l w := by
  induction l generalizing w with
  | nil => trivial
  | cons a tl ih =>
    obtain ⟨x,f⟩ := a
    have hx := empty (x,f) (by simp)
    have hs := scalar (x,f) (by simp)
    obtain ⟨ne,nmem⟩ := separate (x,f) (by simp)
    refine ⟨root,off,asked,held,hx,hs,?_⟩
    obtain ⟨r1,o1⟩ := variant_read_preserves_root (c := c) (field := f) (tag := tag) root off
    have a1 : (variantReadState c r tag f w).f.asked = some (⟨r,[]⟩,[tag],ls) := by
      simpa [variantReadState,Cx.actOn] using asked
    have a2 : (numGetState c x (variantReadState c r tag f w)).f.asked = some (⟨r,[]⟩,[tag],ls) :=
      (plainNumGet_asked_same (c := c) (x := x) a1 nmem).trans a1
    simp only [List.map_cons,List.nodup_cons] at distinct
    apply ih (plainNumGet_root_usable r1 ne) (numGet_preserves_root_off o1 ne) a2 held distinct.2
    · intro p hp
      have diff : x ≠ p.1 := fun he => distinct.1 (he ▸ List.mem_map_of_mem hp)
      exact numGet_preserves_other_empty diff (read_keeps_empty (empty p (List.mem_cons_of_mem _ hp)))
    · intro p hp; exact scalar p (List.mem_cons_of_mem _ hp)
    · intro p hp; exact separate p (List.mem_cons_of_mem _ hp)

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

/-- Each numeric name uses the particular serial Judge prefix, rather
than assuming a read/assignment judgment for every unrelated W. The
remaining address evidence is the ordinary E read and I destination
condition at that prefix. -/
def NumOpenCoreRules (S : World) (c : Cx) (g : Call) (k : Nat)
    (d : List Nat) (r : Root) (tag : Nat) (a : Base.At) (lo hi : Nat → Int) :
    List (Nat × Nat) → W → Prop
  | [], _ => True
  | (x,f)::tl,w =>
      (∀ g' ρ st, Grown g g' → AtCore c g' ρ st w.f → Live S g' k ρ st d →
        ∃ t, t.int = true ∧
          OpenKnownRead g' ρ st ⟨r,[]⟩ a ⟨r,[.in_ tag f none]⟩
            (there ⟨r,[.in_ tag f none]⟩ true c w).1 t ∧
          (g'.S.ty k x = handTy c x) ∧
          ((handTy c x).int = true ∨ handTy c x = .bool) ∧
          ∀ v s, (Part.num (.cut (lo f) (hi f) (.at_ ⟨r,[.in_ tag f none]⟩))).make st ρ (some (⟨r,[]⟩,a)) = .ok (v,s) →
            AtCore c g' ρ s (there ⟨r,[.in_ tag f none]⟩ true c w).2.f → Live S g' k ρ s d →
            AssignDeadRule c g' k ρ s (there ⟨r,[.in_ tag f none]⟩ true c w).2 x v {} d) ∧
      NumOpenCoreRules S c g k d r tag a lo hi tl (numGetState c x (variantReadState c r tag f w))

/-- Preservation through the machine's real foldlM of numeric opens,
with the Judge serial schedule (already proved equal to its delayed
read/get sequence). -/
theorem open_many_numeric_core {S : World} {c : Cx} {g g' : Call} {k : Nat}
    {d : List Nat} {r : Root} {tag : Nat} {a : Base.At} {lo hi : Nat → Int} {ls : List Loc}
    {l : List (Nat × Nat)} {w : W} {ρ : Env} {st : St}
    (grow : Grown g g') (h : AtCore c g' ρ st w.f) (live : Live S g' k ρ st d)
    (ready : VariantSerialReady c r tag ls l w)
    (rules : NumOpenCoreRules S c g k d r tag a lo hi l w)
    (ok : Ok c (variantSerial c r tag l w)) :
    Safe ((numOpenNames (variantNames r tag lo hi l)).foldlM (fun (st,ρ) (x,q) => do
      let (v,st) ← q.make st ρ (some (⟨r,[]⟩,a)); Base.set st ρ x v) (st,ρ)) fun (s,ρ') =>
      ∃ g'', Grown g g'' ∧ AtCore c g'' ρ' s (variantSerial c r tag l w).f ∧ Live S g'' k ρ' s d := by
  induction l generalizing w g' ρ st with
  | nil => exact ⟨g',grow,h,live⟩
  | cons p tl ih =>
    obtain ⟨x,f⟩ := p
    obtain ⟨root,off,asked,held,empty,scalar,tail⟩ := ready
    obtain ⟨head,more⟩ := rules
    obtain ⟨t,num,known,world,ty,assign⟩ := head g' ρ st grow h live
    let q : Place := ⟨r,[.in_ tag f none]⟩
    let w1 := (there q true c w).2
    have hr : w1 = variantReadState c r tag f w := variant_read_state root asked held
    have empty1 : (w1.f.vs.getD x {}).has = .none := by
      rw [hr]; unfold variantReadState; exact read_keeps_empty empty
    have hg : (gets x {} c w1).2 = numGetState c x w1 := gets_empty_num_state empty1 scalar
    have hnext : (gets x {} c w1).2 = numGetState c x (variantReadState c r tag f w) := hg.trans (congrArg (numGetState c x) hr)
    have ok1 : Ok c ((gets x {} c w1).2) := hnext.symm ▸ variant_serial_ok_back (l := tl) ok
    have okread : Ok c w1 := by
      rw [hg] at ok1; exact (num_get_ok_iff c x w1).mp ok1
    have fact := part_variant_num_state c w q (lo f) (hi f)
    have hp := open_named_num_core (lo := lo f) (hi := hi f) h live known num
      (Or.imp_right Or.inl ty) (fact.symm ▸ okread)
    have eq : ((numOpenNames (variantNames r tag lo hi ((x,f)::tl))).foldlM (fun (st,ρ) (x,q) => do
        let (v,st) ← q.make st ρ (some (⟨r,[]⟩,a)); Base.set st ρ x v) (st,ρ)) =
      (((Part.num (.cut (lo f) (hi f) (.at_ q))).make st ρ (some (⟨r,[]⟩,a))).bind fun (v,s) =>
      (Base.set s ρ x v).bind fun sr => (numOpenNames (variantNames r tag lo hi tl)).foldlM
        (fun (st,ρ) (x,q) => do let (v,st) ← q.make st ρ (some (⟨r,[]⟩,a)); Base.set st ρ x v) sr) := by
      simp only [variantNames,numOpenNames,List.map_cons,List.foldlM_cons]
      cases h : (Part.num (.cut (lo f) (hi f) (.at_ q))).make st ρ (some (⟨r,[]⟩,a)) with
      | stop => rfl
      | bad z => rfl
      | ok z => cases z; rfl
    rw [eq]
    refine Safe.bind hp fun (v,s) hv ⟨ha,hl,hs,hfit,⟨z,hz⟩⟩ => ?_
    have ha' : AtCore c g' ρ s w1.f := (congrArg W.f fact) ▸ ha
    have set := assign_core ha' hl (world.symm ▸ hfit) (hz.symm ▸ scalar_ready_int _) world hs rfl (assign v s hv ha' hl) ok1
    refine Safe.bind set fun (s',ρ') _ ⟨g'',gg,_,ha'',hl''⟩ => ?_
    exact ih (grow.trans gg) ((congrArg W.f hnext) ▸ ha'') hl'' tail more ok

theorem numeric_open_not_spent (pr : Prog) (k : Nat) (r : Root) (l : List (Nat × NumE)) :
    pr.spent k ⟨r,[]⟩ (numOpenNames l) false = false := by
  cases r <;> simp [Prog.spent,numOpenNames]

def variantOpenMid (c : Cx) (i : Nat) (w : W) (r : Root) (tag : Nat) (l : List (Nat × Nat)) : W :=
  variantSerial c r tag l (there ⟨r,[]⟩ false c (reset w i)).2

/-- All numeric names of a non-apart cached variant. The only
per-prefix contracts are actual machine read and assignment evidence;
the serial schedule and final Judge state are proved from the static
initial conditions. -/
theorem event_open_many_numeric_core {P : Place → Prop} {M : Form} {pr : Prog} {rest : Rest}
    {n k i : Nat} {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W}
    {r : Root} {tag : Nat} {lo hi : Nat → Int} {ls : List Loc} {l : List (Nat × Nat)} {t : Ty} {b : Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .open_ ⟨r,[]⟩ (numOpenNames (variantNames r tag lo hi l)) false)
    (hj : ((M.cx k).f.evs.getD i default).what = .open_ ⟨r,[]⟩ (numOpenNames (variantNames r tag lo hi l)) false)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (hT : ThereCoreFor (M.cx k) g ρ P) (hP : P ⟨r,[]⟩) (type : ReadType (M.cx k) g ρ ⟨r,[]⟩ t b)
    (okThere : Ok (M.cx k) (there ⟨r,[]⟩ false (M.cx k) (reset w i)).2)
    (start : OpenStartReady pr g k ρ st ⟨r,[]⟩ (there ⟨r,[]⟩ false (M.cx k) (reset w i)).1 t b)
    (root : RootUsable r (there ⟨r,[]⟩ false (M.cx k) (reset w i)).2)
    (off : RootNoWriteBack r (there ⟨r,[]⟩ false (M.cx k) (reset w i)).2)
    (asked : (there ⟨r,[]⟩ false (M.cx k) (reset w i)).2.f.asked = some (⟨r,[]⟩,[tag],ls))
    (held : (there ⟨r,[]⟩ false (M.cx k) (reset w i)).2.held = [])
    (plain : ∀ p ∈ variantNames r tag lo hi l, marky (M.cx k).D ((M.cx k).f.types.getD p.1 .void) = false)
    (distinct : (l.map Prod.fst).Nodup)
    (empty : ∀ p ∈ l, ((there ⟨r,[]⟩ false (M.cx k) (reset w i)).2.f.vs.getD p.1 {}).has = .none)
    (scalar : ∀ p ∈ l, (shares (M.cx k).D (handTy (M.cx k) p.1) || views (M.cx k).D (handTy (M.cx k) p.1)) = false)
    (separate : ∀ p ∈ l, r ≠ .var p.1 ∧ .var p.1 ∉ ls)
    (rules : ∀ a s, st.find ρ (knownE st ⟨r,[]⟩) ⟨r,[]⟩ = .ok (a,s) →
      NumOpenCoreRules M.S (M.cx k) g k (M.dead k i) r tag a lo hi l (there ⟨r,[]⟩ false (M.cx k) (reset w i)).2)
    (okSerial : Ok (M.cx k) (variantOpenMid (M.cx k) i w r tag l))
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (variantOpenMid (M.cx k) i w r tag l)).2)
    (clean : ∀ g' s ρ', CoreCleanRule M.S (M.cx k) k rest g' ρ' s (variantOpenMid (M.cx k) i w r tag l) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [Ku.Event.open_machine hf he hw]
  simp only [numeric_open_not_spent,Bool.false_eq_true,ite_false]
  refine Safe.bind (open_start_core_live (w := reset w i) h live hT hP type okThere start) fun (a,s) hp ⟨ha,hl,_,right⟩ => ?_
  change Safe (do St.right pr ρ k ⟨r,[]⟩ a; let (s',ρ') ← (numOpenNames (variantNames r tag lo hi l)).foldlM (openE ⟨r,[]⟩ a) (s,ρ); doneE rest k e s' ρ') _
  rw [right]
  change Safe (((numOpenNames (variantNames r tag lo hi l)).foldlM (openE ⟨r,[]⟩ a) (s,ρ)).bind fun (s',ρ') => doneE rest k e s' ρ') _
  have ready := variant_serial_ready root off asked held distinct empty scalar separate
  have fold := open_many_numeric_core (lo := lo) (hi := hi) (Grown.refl g) ha hl ready (rules a s hp) okSerial
  refine Safe.bind fold fun (s',ρ') _ ⟨g',hg,ha',hl'⟩ => ?_
  have after := open_variant_numeric_judge_serial lo hi hj gone plain root off asked held distinct empty scalar
  exact done_core_live_dead (w := w) (i := i) hg ha' hl' okClean (clean g' s' ρ')
    (congrArg W.f after.symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro p hp; rw [hw] at hp; cases hp)

theorem event_open_single_num_checked_core {P : Place → Prop} {M : Form} {pr : Prog} {rest : Rest} {n k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W}
    {p q : Place} {lo hi : Int} {t source : Ty} {b : Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .open_ p [(x,.num (.cut lo hi (.at_ q)))] false)
    (hj : ((M.cx k).f.evs.getD i default).what = .open_ p [(x,.num (.cut lo hi (.at_ q)))] false)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x)
    (scalar : (g.S.ty k x).int = true ∨ g.S.ty k x = .bool)
    (plain : marky (M.cx k).D ((M.cx k).f.types.getD x .void) = false)
    (hT : ThereCoreFor (M.cx k) g ρ P) (hP : P p) (type : ReadType (M.cx k) g ρ p t b)
    (okThere : Ok (M.cx k) (there p false (M.cx k) (reset w i)).2)
    (start : OpenStartReady pr g k ρ st p (there p false (M.cx k) (reset w i)).1 t b)
    (known : ∀ a s, st.find ρ (knownE st p) p = .ok (a,s) →
      OpenKnownRead g ρ s p a q (there q true (M.cx k) (there p false (M.cx k) (reset w i)).2).1 source)
    (numTy : source.int = true)
    (okPart : Ok (M.cx k) (openSinglePart (M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2)
    (assign : ∀ a s v s', st.find ρ (knownE st p) p = .ok (a,s) →
      (Part.num (.cut lo hi (.at_ q))).make s ρ (some (p,a)) = .ok (v,s') →
      AtCore (M.cx k) g ρ s' (openSinglePart (M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2.f → Live M.S g k ρ s' (M.dead k i) →
      AssignAfterContracts (M.cx k) g k ρ s' (openSinglePart (M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2
        x v {})
    (check : assignSiteCheck (M.cx k).f fn e (M.dead k i)
      (openSinglePart (M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2.f = true ∧
      arenaNamesCheck (openSinglePart (M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2.f = true)
    (okGets : Ok (M.cx k) (openSingleStored (M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q)))))
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (openSingleStored (M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q))))).2)
    (clean : ∀ g' s ρ', CoreCleanRule M.S (M.cx k) k rest g' ρ' s
      (openSingleStored (M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q)))) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [open_single_num_machine hf he hw]
  refine Safe.bind (open_start_core_live (w := reset w i) h live hT hP type okThere start)
    fun (a,s) hp ⟨ha,hl,_,right⟩ => ?_
  change Safe (do St.right pr ρ k p a; let (v,s') ← (Part.num (.cut lo hi (.at_ q))).make s ρ (some (p,a)); let (s'',r) ← Base.set s' ρ x v; doneE rest k e s'' r) _
  rw [right]
  change Safe (((Part.num (.cut lo hi (.at_ q))).make s ρ (some (p,a))).bind fun (v,s') =>
    (Base.set s' ρ x v).bind fun (s'',r) => doneE rest k e s'' r) _
  have ht : (handTy (M.cx k) x).int = true ∨ handTy (M.cx k) x = .bool := world ▸ scalar
  have hpart := open_named_num_core (lo := lo) (hi := hi) ha hl (known a s hp) numTy
    (Or.imp_right Or.inl ht) okPart
  refine Safe.bind hpart fun (v,s') hmk ⟨ha',hl',said,fit,⟨z,hz⟩⟩ => ?_
  have stored : openSingleStored (M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q))) =
      (gets x {} (M.cx k) (openSinglePart (M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2).2 := by
    unfold openSingleStored openSinglePart
    dsimp only
    rw [open_num_got]
  have ready : ScalarReady (g.S.ty k x) v := hz.symm ▸ scalar_ready_int _
  have hs := assign_checked_grow_core ha' hl' (world.symm ▸ fit) ready world said rfl
    (List.mem_of_getElem? he) (by simp [writesSlot,hw]) check (assign a s v s' hp hmk ha' hl') (stored ▸ okGets)
  refine Safe.bind hs fun (s'',ρ') _ ⟨g',hg,_,hat,hlt⟩ => ?_
  have after := open_single_judge (w := w) (e := e) hj gone plain rfl
  exact done_core_live_dead (w := w) (i := i) (mid := openSingleStored (M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q))))
    hg (congrArg W.f stored.symm ▸ hat) hlt okClean (clean g' s'' ρ')
    (congrArg W.f after.symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro r hr; rw [hw] at hr; cases hr)

theorem take_copy_gather_names_eq {c : Cx} {w : W} {p : Place} {names : Bool}
    (nonwhole : ∀ x, p ≠ ⟨.var x,[]⟩)
    (noOwn : c.D.own (there p names c w).1.ty = false)
    (metaReady : (views c.D (there p names c w).1.ty || shares c.D (there p names c w).1.ty || fns c.D (there p names c w).1.ty) = true) :
    let r := (there p names c w).1
    let w' := (there p names c w).2
    (take p false names c w).2 = (swapWasOtherJ r c w').2 ∧
      (take p false names c w).1.v = (swapWasOtherJ r c w').1.v := by
  unfold take swapWasOtherJ gatherJ gatherStep swapWasRaw swapWasLoans isOwned ofD
  simp only [bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,
    pure,ReaderT.pure,StateT.pure]
  generalize he : there p names c w = result at noOwn metaReady ⊢
  obtain ⟨r,s⟩ := result
  dsimp only at noOwn metaReady ⊢
  simp only [metaReady,ite_true,noOwn,Bool.false_eq_true,Bool.false_and,ite_false,
    bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
  cases p with
  | mk root way =>
    cases root with
    | var x => cases way with
      | nil => exact (nonwhole x rfl).elim
      | cons a tl =>
        by_cases h : shares c.D r.ty = true <;> simp [Gathered,h,noOwn,fit,fitG,ages,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,read,readThe,MonadReaderOf.read,ReaderT.read,get,getThe,MonadStateOf.get,StateT.get,liftM,monadLift,MonadLift.monadLift] <;> (generalize hg : (forIn r.at_ (([] : List Loan),([] : List Nat)) (fun a b => ReaderT.bind (inLoc a.loc) fun q => ReaderT.pure (ForInStep.yield (un b.1 q.1,un b.2 q.2)))) c s = ge; generalize hg2 : (forIn r.at_ (([],[]) : Gathered) (fun a b => ReaderT.bind (inLoc a.loc) fun q => ReaderT.pure (ForInStep.yield (un b.1 q.1,un b.2 q.2)))) c s = ge2; have z : ge = ge2 := hg.symm.trans hg2; subst ge2; cases ge; constructor <;> rfl)
    | glob x =>
      cases way <;> by_cases h : shares c.D r.ty = true <;> simp [Gathered,h,noOwn,fit,fitG,ages,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,read,readThe,MonadReaderOf.read,ReaderT.read,get,getThe,MonadStateOf.get,StateT.get,liftM,monadLift,MonadLift.monadLift] <;> (generalize hg : (forIn r.at_ (([] : List Loan),([] : List Nat)) (fun a b => ReaderT.bind (inLoc a.loc) fun q => ReaderT.pure (ForInStep.yield (un b.1 q.1,un b.2 q.2)))) c s = ge; generalize hg2 : (forIn r.at_ (([],[]) : Gathered) (fun a b => ReaderT.bind (inLoc a.loc) fun q => ReaderT.pure (ForInStep.yield (un b.1 q.1,un b.2 q.2)))) c s = ge2; have z : ge = ge2 := hg.symm.trans hg2; subst ge2; cases ge; constructor <;> rfl)

/-- Exact cached source, with the metadata gather only for the actual
successful read. Its loan correspondence remains the E/G obligation,
as for a projected copy outside an open. -/
def OpenCopyMetaReady (c : Cx) (g : Call) (ρ : Env) (st : St)
    (p q : Place) (a : Base.At) (w : W) : Prop :=
  ∀ b s v, st.find ρ (some (p,a)) q = .ok (b,s) → s.read b = .ok v →
    let r := (there q true c w).1
    let w' := (there q true c w).2
    SwapGatherReady g ρ s w'.f r b v ∧
      SwapOldCodes g ρ s v (gatherJ r.at_ ([],[]) c w').1

/-- Active niche open takes a real copy of the selected enum field.
No nullable Shared is introduced, and no second root lookup/coin is
performed. The actual Judge names=true gather retains the value's
Said metadata. -/
theorem open_named_copy_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {p q : Place} {a : Base.At} {d : List Nat} {t : Ty}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (known : OpenKnownRead g ρ st p a q (there q true c w).1 t)
    (nonwhole : ∀ x, q ≠ ⟨.var x,[]⟩)
    (noOwn : c.D.own t = false)
    (metaReady : (views c.D t || shares c.D t || fns c.D t) = true)
    (ready : OpenCopyMetaReady c g ρ st p q a w)
    (okThere : Ok c (there q true c w).2)
    (ok : Ok c (part (.take q false) true c w).2) :
    Safe (Part.make st ρ (some (p,a)) (.take q false)) fun (v,s) =>
      AtCore c g ρ s (part (.take q false) true c w).2.f ∧ Live S g k ρ s d ∧
      Said g ρ s v t (part (.take q false) true c w).1.v ∧
      Fits g.S false g.T v t ∧ (part (.take q false) true c w).1.v.has = .full := by
  obtain ⟨cv,more⟩ := (tri_open_there (m := w.f.more) (p := q) (c := c)).spec w ⟨h.cov,rfl⟩ okThere
  rcases known with stop | ⟨b,s,same,find,fnd⟩
  · simp [Part.make,stop,bind,Got.bind,Safe]
  · rcases fnd with found | ⟨bad,_⟩
    · obtain ⟨v,read,nonnull,hfit⟩ := found.here
      have bare : b.s = none := by cases e : b.s <;> simp_all
      rw [bare] at hfit
      have fit : Fits g.S false g.T v t := hfit.2
      have cv' : AtCore c g ρ s (there q true c w).2.f :=
        ⟨same.cov cv,h.typ.same same,same.tab h.tab,fun p hp => (h.more.same same) p (more.symm.trans hp)⟩
      obtain ⟨gather,codes⟩ := ready b s v find read
      have ht : (there q true c w).1.ty = t := found.ty
      obtain ⟨state,hmeta⟩ := take_copy_gather_names_eq nonwhole (ht.symm ▸ noOwn) (ht.symm ▸ metaReady)
      have partEq : part (.take q false) true = take q false true := rfl
      rw [partEq,state] at ok
      obtain ⟨fact,said,full⟩ := swapWas_other_said_core cv' found read nonnull fit codes gather ok
      have own := plain_no_owned fit (by rw [h.typ.D]; exact noOwn)
      have made : Part.make st ρ (some (p,a)) (.take q false) = .ok (v,s.saw b) := by
        simp only [Part.make,find,read,bind,Got.bind]
        cases v <;> simp_all
      rw [made,partEq,state,hmeta]
      have sameAll : Same st (s.saw b) := same.trans same_saw
      have hc : AtCore c g ρ s (swapWasOtherJ (there q true c w).1 c (there q true c w).2).2.f := fact.symm ▸ cv'
      exact ⟨hc.same same_saw,live.same sameAll,Ku.Event.same_said same_saw said,fit,full⟩
    · cases bad

theorem open_single_copy_machine {pr : Prog} {rest : Rest} {n k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p q : Place}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .open_ p [(x,.take q false)] false) :
    step pr rest n (.ev k i ρ) st = (do
      let (a,s) ← st.find ρ (knownE st p) p
      St.right pr ρ k p a
      let (v,s) ← (Part.take q false).make s ρ (some (p,a))
      let (s,r) ← Base.set s ρ x v
      doneE rest k e s r) := by
  rw [open_machine hf he hw]
  have spent : pr.spent k p [(x,.take q false)] false = false := by
    cases p with | mk root way => cases root <;> cases way <;> simp [Prog.spent]
  simp only [spent,Bool.false_eq_true,ite_false,List.foldlM_cons,List.foldlM_nil,openE,bind,Got.bind,pure]
  cases hfind : st.find ρ (knownE st p) p with
  | stop => rfl
  | bad why => rfl
  | ok pair =>
    obtain ⟨a,s⟩ := pair
    simp only [Prod.fst,Prod.snd]
    cases hright : St.right pr ρ k p a with
    | stop => rfl
    | bad why => rfl
    | ok u =>
      cases hpart : (Part.take q false).make s ρ (some (p,a)) with
      | stop => rfl
      | bad why => rfl
      | ok pair =>
        obtain ⟨v,s⟩ := pair
        simp only [Prod.fst,Prod.snd]
        cases hset : Base.set s ρ x v <;> rfl

theorem niche_ready_scalar {t : Ty} {v : Val} (kind : nicheDestination t = true) : ScalarReady t v := by
  cases t <;> simp [nicheDestination,ScalarReady,Ty.int] at *

theorem event_open_single_copy_checked_core {P : Place → Prop} {M : Form} {pr : Prog} {rest : Rest} {n k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W}
    {p q : Place} {t source : Ty} {b : Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .open_ p [(x,.take q false)] false)
    (hj : ((M.cx k).f.evs.getD i default).what = .open_ p [(x,.take q false)] false)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x)
    (dest : source = handTy (M.cx k) x)
    (kind : nicheDestination source = true)
    (plain : marky (M.cx k).D ((M.cx k).f.types.getD x .void) = false)
    (hT : ThereCoreFor (M.cx k) g ρ P) (hP : P p) (type : ReadType (M.cx k) g ρ p t b)
    (okThere : Ok (M.cx k) (there p false (M.cx k) (reset w i)).2)
    (start : OpenStartReady pr g k ρ st p (there p false (M.cx k) (reset w i)).1 t b)
    (known : ∀ a s, st.find ρ (knownE st p) p = .ok (a,s) →
      OpenKnownRead g ρ s p a q (there q true (M.cx k) (there p false (M.cx k) (reset w i)).2).1 source)
    (nonwhole : ∀ y, q ≠ ⟨.var y,[]⟩)
    (noOwn : (M.cx k).D.own source = false)
    (metaReady : (views (M.cx k).D source || shares (M.cx k).D source || fns (M.cx k).D source) = true)
    (readyMeta : ∀ a s, st.find ρ (knownE st p) p = .ok (a,s) →
      OpenCopyMetaReady (M.cx k) g ρ s p q a (there p false (M.cx k) (reset w i)).2)
    (okNamed : Ok (M.cx k) (there q true (M.cx k) (there p false (M.cx k) (reset w i)).2).2)
    (okPart : Ok (M.cx k) (openSinglePart (M.cx k) (reset w i) p (.take q false)).2)
    (assign : ∀ a s v s', st.find ρ (knownE st p) p = .ok (a,s) →
      (Part.take q false).make s ρ (some (p,a)) = .ok (v,s') →
      AtCore (M.cx k) g ρ s' (openSinglePart (M.cx k) (reset w i) p (.take q false)).2.f → Live M.S g k ρ s' (M.dead k i) →
      AssignAfterContracts (M.cx k) g k ρ s' (openSinglePart (M.cx k) (reset w i) p (.take q false)).2
        x v { (openSinglePart (M.cx k) (reset w i) p (.take q false)).1 with marks := [] })
    (check : assignSiteCheck (M.cx k).f fn e (M.dead k i)
      (openSinglePart (M.cx k) (reset w i) p (.take q false)).2.f = true ∧
      arenaNamesCheck (openSinglePart (M.cx k) (reset w i) p (.take q false)).2.f = true)
    (okGets : Ok (M.cx k) (openSingleStored (M.cx k) (reset w i) p x (.take q false)))
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (openSingleStored (M.cx k) (reset w i) p x (.take q false))).2)
    (clean : ∀ g' s ρ', CoreCleanRule M.S (M.cx k) k rest g' ρ' s
      (openSingleStored (M.cx k) (reset w i) p x (.take q false)) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [open_single_copy_machine hf he hw]
  refine Safe.bind (open_start_core_live (w := reset w i) h live hT hP type okThere start)
    fun (a,s) hp ⟨ha,hl,_,right⟩ => ?_
  change Safe (do St.right pr ρ k p a; let (v,s') ← (Part.take q false).make s ρ (some (p,a)); let (s'',r) ← Base.set s' ρ x v; doneE rest k e s'' r) _
  rw [right]
  change Safe (((Part.take q false).make s ρ (some (p,a))).bind fun (v,s') =>
    (Base.set s' ρ x v).bind fun (s'',r) => doneE rest k e s'' r) _
  have hpart := open_named_copy_core ha hl (known a s hp) nonwhole noOwn metaReady
    (readyMeta a s hp) okNamed okPart
  refine Safe.bind hpart fun (v,s') hmk ⟨ha',hl',said,fit,full⟩ => ?_
  let G : Judge.Got := { (openSinglePart (M.cx k) (reset w i) p (.take q false)).1 with marks := [] }
  have ready : ScalarReady (g.S.ty k x) v := by
    rw [world, ← dest]
    exact niche_ready_scalar kind
  have hs := assign_checked_grow_core (G := G) ha' hl'
    (by rw [world, ← dest]; exact fit) ready world
    (by rw [← dest]; exact said) full
    (List.mem_of_getElem? he) (by simp [writesSlot,hw]) check (assign a s v s' hp hmk ha' hl') okGets
  refine Safe.bind hs fun (s'',ρ') _ ⟨g',hg,_,hat,hlt⟩ => ?_
  have after := open_single_judge (w := w) (e := e) hj gone plain rfl
  exact done_core_live_dead (w := w) (i := i) (mid := openSingleStored (M.cx k) (reset w i) p x (.take q false))
    hg hat hlt okClean (clean g' s'' ρ')
    (congrArg W.f after.symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro r hr; rw [hw] at hr; cases hr)

structure SingleNumOpenSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  P : Place → Prop
  x : Nat
  p : Place
  q : Place
  lo : Int
  hi : Int
  t : Ty
  source : Ty
  b : Bool
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .open_ p [(x,.num (.cut lo hi (.at_ q)))] false
  hj : ((B.M.cx k).f.evs.getD i default).what = .open_ p [(x,.num (.cut lo hi (.at_ q)))] false
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  world : g.S.ty k x = handTy (B.M.cx k) x
  scalar : (g.S.ty k x).int = true ∨ g.S.ty k x = .bool
  plain : marky (B.M.cx k).D ((B.M.cx k).f.types.getD x .void) = false
  hT : ThereCoreFor (B.M.cx k) g ρ P
  hP : P p
  type : ReadType (B.M.cx k) g ρ p t b
  okThere : Ok (B.M.cx k) (there p false (B.M.cx k) (reset w i)).2
  start : OpenStartReady pr g k ρ st p (there p false (B.M.cx k) (reset w i)).1 t b
  known : ∀ a s, st.find ρ (knownE st p) p = .ok (a,s) →
        OpenKnownRead g ρ s p a q (there q true (B.M.cx k) (there p false (B.M.cx k) (reset w i)).2).1 source
  numTy : source.int = true
  okPart : Ok (B.M.cx k) (openSinglePart (B.M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2
  assign : ∀ a s v s', st.find ρ (knownE st p) p = .ok (a,s) →
        (Part.num (.cut lo hi (.at_ q))).make s ρ (some (p,a)) = .ok (v,s') →
        AtCore (B.M.cx k) g ρ s' (openSinglePart (B.M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2.f → Live B.M.S g k ρ s' (B.M.dead k i) →
        AssignAfterContracts (B.M.cx k) g k ρ s' (openSinglePart (B.M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2
          x v {}
  check : assignSiteCheck (B.M.cx k).f fn e (B.M.dead k i)
        (openSinglePart (B.M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2.f = true ∧
        arenaNamesCheck (openSinglePart (B.M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2.f = true
  okGets : Ok (B.M.cx k) (openSingleStored (B.M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q))))
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (openSingleStored (B.M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q))))).2
  clean : ∀ g' s ρ', CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ' s
        (openSingleStored (B.M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q)))) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : ∀ ρ', CoreGuardRule (B.M.cx k) ρ' e (judgeAfter (B.M.cx k) i w).f
  selected : ∀ ρ', CoreSelectedRule (B.M.cx k) i w ρ' e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem singleNumOpen_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : SingleNumOpenSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge : ∀ ρ', CoreEdgeRule B.M.toForm rest k i w g ρ' :=
    fun _ => scoped_core_edge ih ent scope site.facts site.next
  exact event_open_single_num_checked_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.world site.scalar site.plain site.hT site.hP site.type site.okThere site.start site.known site.numTy site.okPart site.assign site.check site.okGets site.okClean site.clean site.dead site.guard site.selected edge

structure ManyNumOpenSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  P : Place → Prop
  r : Root
  tag : Nat
  lo : Nat → Int
  hi : Nat → Int
  ls : List Loc
  l : List (Nat × Nat)
  t : Ty
  b : Bool
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .open_ ⟨r,[]⟩ (numOpenNames (variantNames r tag lo hi l)) false
  hj : ((B.M.cx k).f.evs.getD i default).what = .open_ ⟨r,[]⟩ (numOpenNames (variantNames r tag lo hi l)) false
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  hT : ThereCoreFor (B.M.cx k) g ρ P
  hP : P ⟨r,[]⟩
  type : ReadType (B.M.cx k) g ρ ⟨r,[]⟩ t b
  okThere : Ok (B.M.cx k) (there ⟨r,[]⟩ false (B.M.cx k) (reset w i)).2
  start : OpenStartReady pr g k ρ st ⟨r,[]⟩ (there ⟨r,[]⟩ false (B.M.cx k) (reset w i)).1 t b
  root : RootUsable r (there ⟨r,[]⟩ false (B.M.cx k) (reset w i)).2
  off : RootNoWriteBack r (there ⟨r,[]⟩ false (B.M.cx k) (reset w i)).2
  asked : (there ⟨r,[]⟩ false (B.M.cx k) (reset w i)).2.f.asked = some (⟨r,[]⟩,[tag],ls)
  held : (there ⟨r,[]⟩ false (B.M.cx k) (reset w i)).2.held = []
  plain : ∀ p ∈ variantNames r tag lo hi l, marky (B.M.cx k).D ((B.M.cx k).f.types.getD p.1 .void) = false
  distinct : (l.map Prod.fst).Nodup
  empty : ∀ p ∈ l, ((there ⟨r,[]⟩ false (B.M.cx k) (reset w i)).2.f.vs.getD p.1 {}).has = .none
  scalar : ∀ p ∈ l, (shares (B.M.cx k).D (handTy (B.M.cx k) p.1) || views (B.M.cx k).D (handTy (B.M.cx k) p.1)) = false
  separate : ∀ p ∈ l, r ≠ .var p.1 ∧ .var p.1 ∉ ls
  rules : ∀ a s, st.find ρ (knownE st ⟨r,[]⟩) ⟨r,[]⟩ = .ok (a,s) →
        NumOpenCoreRules B.M.S (B.M.cx k) g k (B.M.dead k i) r tag a lo hi l (there ⟨r,[]⟩ false (B.M.cx k) (reset w i)).2
  okSerial : Ok (B.M.cx k) (variantOpenMid (B.M.cx k) i w r tag l)
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (variantOpenMid (B.M.cx k) i w r tag l)).2
  clean : ∀ g' s ρ', CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ' s (variantOpenMid (B.M.cx k) i w r tag l) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : ∀ ρ', CoreGuardRule (B.M.cx k) ρ' e (judgeAfter (B.M.cx k) i w).f
  selected : ∀ ρ', CoreSelectedRule (B.M.cx k) i w ρ' e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem manyNumOpen_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : ManyNumOpenSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge : ∀ ρ', CoreEdgeRule B.M.toForm rest k i w g ρ' :=
    fun _ => scoped_core_edge ih ent scope site.facts site.next
  exact event_open_many_numeric_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.hT site.hP site.type site.okThere site.start site.root site.off site.asked site.held site.plain site.distinct site.empty site.scalar site.separate site.rules site.okSerial site.okClean site.clean site.dead site.guard site.selected edge

structure CopyOpenSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  P : Place → Prop
  x : Nat
  p : Place
  q : Place
  t : Ty
  source : Ty
  b : Bool
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .open_ p [(x,.take q false)] false
  hj : ((B.M.cx k).f.evs.getD i default).what = .open_ p [(x,.take q false)] false
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  world : g.S.ty k x = handTy (B.M.cx k) x
  dest : source = handTy (B.M.cx k) x
  kind : nicheDestination source = true
  plain : marky (B.M.cx k).D ((B.M.cx k).f.types.getD x .void) = false
  hT : ThereCoreFor (B.M.cx k) g ρ P
  hP : P p
  type : ReadType (B.M.cx k) g ρ p t b
  okThere : Ok (B.M.cx k) (there p false (B.M.cx k) (reset w i)).2
  start : OpenStartReady pr g k ρ st p (there p false (B.M.cx k) (reset w i)).1 t b
  known : ∀ a s, st.find ρ (knownE st p) p = .ok (a,s) →
        OpenKnownRead g ρ s p a q (there q true (B.M.cx k) (there p false (B.M.cx k) (reset w i)).2).1 source
  nonwhole : ∀ y, q ≠ ⟨.var y,[]⟩
  noOwn : (B.M.cx k).D.own source = false
  metaReady : (views (B.M.cx k).D source || shares (B.M.cx k).D source || fns (B.M.cx k).D source) = true
  readyMeta : ∀ a s, st.find ρ (knownE st p) p = .ok (a,s) →
        OpenCopyMetaReady (B.M.cx k) g ρ s p q a (there p false (B.M.cx k) (reset w i)).2
  okNamed : Ok (B.M.cx k) (there q true (B.M.cx k) (there p false (B.M.cx k) (reset w i)).2).2
  okPart : Ok (B.M.cx k) (openSinglePart (B.M.cx k) (reset w i) p (.take q false)).2
  assign : ∀ a s v s', st.find ρ (knownE st p) p = .ok (a,s) →
        (Part.take q false).make s ρ (some (p,a)) = .ok (v,s') →
        AtCore (B.M.cx k) g ρ s' (openSinglePart (B.M.cx k) (reset w i) p (.take q false)).2.f → Live B.M.S g k ρ s' (B.M.dead k i) →
        AssignAfterContracts (B.M.cx k) g k ρ s' (openSinglePart (B.M.cx k) (reset w i) p (.take q false)).2
          x v { (openSinglePart (B.M.cx k) (reset w i) p (.take q false)).1 with marks := [] }
  check : assignSiteCheck (B.M.cx k).f fn e (B.M.dead k i)
        (openSinglePart (B.M.cx k) (reset w i) p (.take q false)).2.f = true ∧
        arenaNamesCheck (openSinglePart (B.M.cx k) (reset w i) p (.take q false)).2.f = true
  okGets : Ok (B.M.cx k) (openSingleStored (B.M.cx k) (reset w i) p x (.take q false))
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (openSingleStored (B.M.cx k) (reset w i) p x (.take q false))).2
  clean : ∀ g' s ρ', CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ' s
        (openSingleStored (B.M.cx k) (reset w i) p x (.take q false)) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : ∀ ρ', CoreGuardRule (B.M.cx k) ρ' e (judgeAfter (B.M.cx k) i w).f
  selected : ∀ ρ', CoreSelectedRule (B.M.cx k) i w ρ' e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem copyOpen_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : CopyOpenSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge : ∀ ρ', CoreEdgeRule B.M.toForm rest k i w g ρ' :=
    fun _ => scoped_core_edge ih ent scope site.facts site.next
  exact event_open_single_copy_checked_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.world site.dest site.kind site.plain site.hT site.hP site.type site.okThere site.start site.known site.nonwhole site.noOwn site.metaReady site.readyMeta site.okNamed site.okPart site.assign site.check site.okGets site.okClean site.clean site.dead site.guard site.selected edge

/-- The three implemented open families. Coverage is an I obligation;
the constructor only holds the local premises for the chosen family. -/
inductive OpenSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) : Type
  | singleNumOpen : SingleNumOpenSite B pr rest k i ρ st g w → OpenSite B pr rest k i ρ st g w
  | manyNumOpen : ManyNumOpenSite B pr rest k i ρ st g w → OpenSite B pr rest k i ρ st g w
  | copyOpen : CopyOpenSite B pr rest k i ρ st g w → OpenSite B pr rest k i ρ st g w

theorem open_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .open_ (OpenSite B pr)) : B.Keeps pr .open_ := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  cases site with
  | singleNumOpen site => exact singleNumOpen_induction ih ent scope h site
  | manyNumOpen site => exact manyNumOpen_induction ih ent scope h site
  | copyOpen site => exact copyOpen_induction ih ent scope h site

end Ku.Event.Revised
