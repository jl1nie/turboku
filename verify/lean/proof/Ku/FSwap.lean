import Ku.EventFInduction
import Ku.EventJoin
import Ku.EventNumCore
import Ku.EventPastHand
import Ku.EventPastSet
import Ku.EventPastSwapOther
import Ku.EventRead

/-! # `swap`: a value goes to a place, and what was there comes back -/

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem swap_machine {pr : Prog} {rest : Rest} {n k i old x : Nat}
    {f : Fun} {e : Ev} {p : Place} {ρ : Env} {st : St}
    (hf : pr.funs[k]? = some f) (he : f.evs[i]? = some e)
    (hw : e.what = .swap old p x)
    (fresh : e.anew = false) :
    step pr rest n (.ev k i ρ) st = (do
      let (v, s) ← st.hand ρ x (pr.solo k x)
      let (a, s) ← s.place ρ p
      let was ← s.read a
      if was.isNone then .bad .empty
      let (s, r) ← Base.set (← s.write a v) ρ old was
      doneE rest k e s r) := by
  rw [step_ev hf he]
  simp only [evE, hw, fresh, writeAnew_no]

end Ku.Event
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem put_root_suffix_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {a : Base.At} {d : List Nat} {t : Ty} {v u : Val} {q : Loan} {r : Found}
    {A : VF} {f f1 f2 : Fact}
    (at_ : AtCore c g ρ st f) (live : Live S g k ρ st d)
    (read : st.read a = .ok u) (root : a.way = []) (oldNonempty : u ≠ .none) (noArena : NoArenaAt st a.o)
    (ready : ∀ x, ρ.lookup x = some a.o → ScalarReady (g.T a.o).ty v)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some t)
    (fit : Fits g.S false g.T v t) (way : Way g ρ q false a.o a.way)
    (apart : Apart c g ρ q (turns g.S.D t))
    (node : (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r)
    (rely : Rely c g ρ) (hq : q ∈ r.at_) (said : Said g ρ st v t A)
    (full : A.has = .full) (act : Acts c r.at_ (turns g.S.D t) f f1)
    (free : Free c q (turns g.S.D t) A.loans)
    (store : Sto c r.at_ A (putStrong r) f1 f2) (kept : Kept c q A)
    (aside : ∀ s, st.write a v = .ok s → Aside g ρ s f2)
    (more : f2.more = none) :
    ∃ s, st.write a v = .ok s ∧ AtCore c g ρ s f2 ∧ Live S g k ρ s d := by
  obtain ⟨s,hw⟩ := read_write_exists read v
  have hw0 : st.write {o := a.o} v = .ok s := by
    cases a with
    | mk o path sl since =>
      change path = [] at root
      subst path
      exact hw
  have wr : Wr c g ρ st a v s q t := by
    refine ⟨live.fine.mem,hw,?_,ty,fit,way,at_.tab,apart,node⟩
    exact whole_write_lasts hw0 noArena
  have cov := put_cov_nested at_.cov wr rely hq (put_strong_spec hq) said full act free store kept (.inr ⟨u,read,oldNonempty⟩) (aside s hw)
  have typ := root_write_typ_core wr at_.typ root
  have tab := nested_write_tab wr at_.tab rely said full kept
  have live' := live.write_core at_ (live.fine.write ty (fits_relax fit) hw) hw (fun x hx _ => ready x hx)
  exact ⟨s,hw,⟨cov,typ,tab,More.none more⟩,live'⟩

end Ku.Event.Revised
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true

end Ku.Cover
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- E preserves a value held across a real write, provided the same
Free condition checked by Judge.bringing holds for its loans. -/
theorem said_after_write {c : Cx} {g : Call} {ρ : Env} {st s : St}
    {a : Base.At} {v u : Val} {t tw : Ty} {q : Loan} {A : VF}
    (wr : Wr c g ρ st a v s q tw)
    (fit : Fits g.S false g.T u t) (said : Said g ρ st u t A)
    (free : Free c q (turns g.S.D tw) A.loans) : Said g ρ s u t A := by
  exact ⟨wr.val_else said.val (fun r hr => reft_of (refs_sees (fits_relax fit) hr)) (fun _ => .inr free),said.node⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 400000

def swapJ (old : Nat) (p : Place) (x : Nat) (gone : List (Nat × Bool)) : J Unit := do
  let c ← read
  let g ← hand x
  let r ← there p
  -- A variable outside of a closure is a place like any other.
  let whole := match p.root, p.way with | .var y, [] => if c.f.mine.getD y true then some y else none | _, _ => none
  let was ← match whole with
    | some y => do
      -- What goes there may lead into what was there.
      let held := (← get).held
      modify fun w => { w with held := held ++ [g.v] }
      let was ← take p true false
      modify fun w => { w with held := held }
      pure was
    | none => do
      let mut loans : List Loan := []; let mut codes : List Nat := []
      for a in r.at_ do let (l, k) ← inLoc a.loc; loans := un loans l; codes := un codes k
      if ← ofD (shares · r.ty) then loans := un loans [loan (.node) (true)]
      fit r.ty { v := { has := .full, loans, codes }, young := ← ages r.via }
  if arenaTy c.D r.ty then anew
  let turn ← ofD (turns · r.ty)
  match whole with
  | some y =>
    -- The mark that it had goes with what it had: what comes now is another one.
    if was.marks.contains y then renames y old
    bringing [was.v] (gets y g)
  | none =>
    bringing [g.v, was.v] (for a in r.at_ do write a (.of turn) r.by_)
    for a in r.at_ do store a g r.ty false (r.at_.length == 1 && a.way.isEmpty)
    -- A mark that lies in something is known by the variable that this is in; there may be others beside it.
    if ← ofD (marky · r.ty) then
      for a in r.at_ do match a.loc.mark with
        | none => err "R5 a mark is taken out of what nobody follows"
        | some y =>
          if !(← mine a.loc) then tell fun s => { s with swaps := un s.swaps [a.loc] }
          let was ← pure ((← get).f.marks.find? (·.var == y))
          if let some m := was then
            let m := { m with var := old }
            upd fun f => { f with marks := m :: (if a.way.isEmpty then f.marks.filter (·.var != y) else f.marks) }
          g.marks.forM fun n => renames n y
  gets old { was with marks := if whole.any was.marks.contains then [old] else was.marks }
  cleanJ gone

theorem swap_judge {node : Ku.Mean.Node} {old x : Nat} {p : Place}
    (hw : node.what = .swap old p x) (gone : List (Nat × Bool)) :
    Ku.Judge.does node (some gone) = swapJ old p x gone := by
  unfold Ku.Judge.does swapJ cleanJ
  rw [hw]
  rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def swapWasOtherActualJ (r : Found) : J Judge.Got := do
  let mut loans : List Loan := []; let mut codes : List Nat := []
  for a in r.at_ do let (l,k) ← inLoc a.loc; loans := un loans l; codes := un codes k
  if ← ofD (shares · r.ty) then loans := un loans [loan .node true]
  fit r.ty {v := {has := .full,loans,codes}, young := ← ages r.via}

theorem swapWas_other_actual (r : Found) :
    swapWasOtherActualJ r = swapWasOtherJ r := by
  unfold swapWasOtherActualJ swapWasOtherJ gatherJ gatherStep swapWasRaw swapWasLoans
  funext c w
  simp only [bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,
    ofD,pure,ReaderT.pure,StateT.pure]
  by_cases h : shares c.D r.ty = true <;> simp only [h,ite_true,ite_false,ReaderT.bind,StateT.bind] <;> rfl

def swapWritesJ (r : Found) (G was : Judge.Got) : J Unit := do
  let turn ← ofD (turns · r.ty)
  bringing [G.v,was.v] (for a in r.at_ do write a (.of turn) r.by_)

/-- The actual swap write checks the freedom of both values carried
through it. In particular the old value has not been assumed disjoint
from the changed object simply because it was successfully read. -/
theorem swap_writes_relation {c : Cx} {r : Found} {G was : Judge.Got} {w : W}
    (ok : Ok c (swapWritesJ r G was c w).2) :
    Acts c r.at_ (turns c.D r.ty) w.f (swapWritesJ r G was c w).2.f ∧
      ∀ q ∈ r.at_, Told c q (.of (turns c.D r.ty)) ∧
        Free c q (turns c.D r.ty) (fitG c.D r.ty G).v.loans ∧
        Free c q (turns c.D r.ty) was.v.loans := by
  have h : Tri c (fun s => s.f = w.f)
      (bringing [G.v,was.v] (for a in r.at_ do write a (.of (turns c.D r.ty)) r.by_)) fun _ s =>
    Acts c r.at_ (turns c.D r.ty) w.f s.f ∧
      ∀ q ∈ r.at_, Told c q (.of (turns c.D r.ty)) ∧
        Free c q (turns c.D r.ty) (fitG c.D r.ty G).v.loans ∧
        Free c q (turns c.D r.ty) was.v.loans := by
    apply tri_bringing
    · intro s H hs; exact hs
    · intro s H hs; exact hs
    · intro H
      exact (tri_writes (c := c) (L := r.at_) (H := H ++ [G.v,was.v]) (f := w.f)
        (es := turns c.D r.ty) (by_ := r.by_)).post fun _ _ h =>
        ⟨h.1,fun q hq => ⟨(h.2 q hq).1,((h.2 q hq).2 G.v (by simp)).fit,
          (h.2 q hq).2 was.v (by simp)⟩⟩
  exact h.spec w rfl ok

/-- When the old value is held, the E write relation proves that its
metadata stays valid through the concrete machine write. -/
theorem swap_old_after_write {c : Cx} {g : Call} {ρ : Env} {st s : St}
    {a : Base.At} {v u : Val} {t : Ty} {q : Loan} {r : Found}
    {G was : Judge.Got} {w : W}
    (hD : g.S.D = c.D) (ht : r.ty = t)
    (wr : Wr c g ρ st a v s q t) (fit : Fits g.S false g.T u t)
    (said : Said g ρ st u t was.v) (hq : q ∈ r.at_)
    (ok : Ok c (swapWritesJ r G was c w).2) :
    Said g ρ s u t was.v := by
  apply said_after_write wr fit said
  have hh := ((swap_writes_relation ok).2 q hq).2.2
  simpa only [hD,ht] using hh

def swapStoresJ (r : Found) (G : Judge.Got) : J Unit := do
  for a in r.at_ do store a G r.ty false (r.at_.length == 1 && a.way.isEmpty)

theorem swap_stores_eq (r : Found) (G : Judge.Got) :
    swapStoresJ r G = putStoresJ r G {} := rfl

def swapWritten (c : Cx) (r : Found) (G was : Judge.Got) (w : W) :=
  (swapWritesJ r G was c w).2

def swapStored (c : Cx) (r : Found) (G was : Judge.Got) (w : W) :=
  (swapStoresJ r G c (swapWritten c r G was w)).2

theorem swap_writes_more_none {c : Cx} {r : Found} {G was : Judge.Got} {w : W}
    (nonempty : r.at_ ≠ []) (ok : Ok c (swapWritten c r G was w)) :
    (swapWritten c r G was w).f.more = none := by
  have h : Tri c (fun _ => True)
      (bringing [G.v,was.v] (for a in r.at_ do write a (.of (turns c.D r.ty)) r.by_)) fun _ w =>
        w.f.more = none := by
    apply tri_bringing
    · intro _ _ _; trivial
    · intro w H h; exact h
    · intro H
      exact (tri_put_writes_none (c := c) (L := r.at_) (es := turns c.D r.ty)
        (by_ := r.by_) nonempty).pre fun _ _ => trivial
  exact h.spec w trivial ok

def swapBindJ (old : Nat) (was : Judge.Got) (whole : Option Nat) : J Unit :=
  gets old { was with marks := if whole.any was.marks.contains then [old] else was.marks }

theorem swapBind_other (old : Nat) (was : Judge.Got) :
    swapBindJ old was none = gets old was := by
  cases was; rfl

def swapMarksJ (old : Nat) (r : Found) (G : Judge.Got) : J Unit := do
  if ← ofD (marky · r.ty) then
    for a in r.at_ do match a.loc.mark with
      | none => err "R5 a mark is taken out of what nobody follows"
      | some y =>
        if !(← mine a.loc) then tell fun s => { s with swaps := un s.swaps [a.loc] }
        let was ← pure ((← get).f.marks.find? (·.var == y))
        if let some m := was then
          let m := { m with var := old }
          upd fun f => { f with marks := m :: (if a.way.isEmpty then f.marks.filter (·.var != y) else f.marks) }
        G.marks.forM fun n => renames n y

def swapMarked (c : Cx) (r : Found) (G was : Judge.Got) (w : W) (old : Nat) :=
  (swapMarksJ old r G c (swapStored c r G was w)).2

def swapBound (c : Cx) (r : Found) (G was : Judge.Got) (w : W) (old : Nat) :=
  (swapBindJ old was none c (swapMarked c r G was w old)).2

def swapOtherTailJ (c : Cx) (old : Nat) (r : Found) (G was : Judge.Got) (gone : List (Nat × Bool)) : J Unit := do
  if arenaTy c.D r.ty then anew
  let turn ← ofD (turns · r.ty)
  bringing [G.v,was.v] (for a in r.at_ do write a (.of turn) r.by_)
  for a in r.at_ do store a G r.ty false (r.at_.length == 1 && a.way.isEmpty)
  if ← ofD (marky · r.ty) then
    for a in r.at_ do match a.loc.mark with
      | none => err "R5 a mark is taken out of what nobody follows"
      | some y =>
        if !(← mine a.loc) then tell fun s => { s with swaps := un s.swaps [a.loc] }
        let was ← pure ((← get).f.marks.find? (·.var == y))
        if let some m := was then
          let m := { m with var := old }
          upd fun f => { f with marks := m :: (if a.way.isEmpty then f.marks.filter (·.var != y) else f.marks) }
        G.marks.forM fun n => renames n y
  gets old was
  cleanJ gone

def swapWasOtherContJ (r : Found) (F : Judge.Got → J Unit) : J Unit := do
  let mut loans : List Loan := []; let mut codes : List Nat := []
  for a in r.at_ do let (l,k) ← inLoc a.loc; loans := un loans l; codes := un codes k
  if ← ofD (shares · r.ty) then loans := un loans [loan .node true]
  let was ← fit r.ty {v := {has := .full,loans,codes}, young := ← ages r.via}
  F was

theorem swapWasOtherCont_eq (r : Found) (F : Judge.Got → J Unit) :
    swapWasOtherContJ r F = (swapWasOtherActualJ r >>= F) := by
  unfold swapWasOtherContJ swapWasOtherActualJ
  simp only [bind_assoc,judge_bind_ite,pure_bind]

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 500000

def swapWhole (c : Cx) (p : Place) : Option Nat :=
  match p.root, p.way with
  | .var y, [] => if c.f.mine.getD y true then some y else none
  | _, _ => none

def swapTailJ (c : Cx) (old : Nat) (r : Found) (G was : Judge.Got) (whole : Option Nat) (gone : List (Nat × Bool)) : J Unit := do
  if arenaTy c.D r.ty then anew
  let turn ← ofD (turns · r.ty)
  match whole with
  | some y =>
    -- The mark that it had goes with what it had: what comes now is another one.
    if was.marks.contains y then renames y old
    bringing [was.v] (gets y G)
  | none =>
    bringing [G.v, was.v] (for a in r.at_ do write a (.of turn) r.by_)
    for a in r.at_ do store a G r.ty false (r.at_.length == 1 && a.way.isEmpty)
    -- A mark that lies in something is known by the variable that this is in; there may be others beside it.
    if ← ofD (marky · r.ty) then
      for a in r.at_ do match a.loc.mark with
        | none => err "R5 a mark is taken out of what nobody follows"
        | some y =>
          if !(← mine a.loc) then tell fun s => { s with swaps := un s.swaps [a.loc] }
          let was ← pure ((← get).f.marks.find? (·.var == y))
          if let some m := was then
            let m := { m with var := old }
            upd fun f => { f with marks := m :: (if a.way.isEmpty then f.marks.filter (·.var != y) else f.marks) }
          G.marks.forM fun n => renames n y
  gets old { was with marks := if whole.any was.marks.contains then [old] else was.marks }
  cleanJ gone

def swapWasWholeJ (p : Place) (G : Judge.Got) : J Judge.Got := do
  let held := (← get).held
  modify fun w => {w with held := held ++ [G.v]}
  let was ← take p true false
  modify fun w => {w with held := held}
  pure was

def swapWasWholeContJ (p : Place) (G : Judge.Got) (F : Judge.Got → J Unit) : J Unit := do
  let held := (← get).held
  modify fun w => {w with held := held ++ [G.v]}
  let was ← take p true false
  modify fun w => {w with held := held}
  F was

theorem swapWasWholeCont_eq (p : Place) (G : Judge.Got) (F : Judge.Got → J Unit) :
    swapWasWholeContJ p G F = (swapWasWholeJ p G >>= F) := by
  unfold swapWasWholeContJ swapWasWholeJ
  simp only [bind_assoc,pure_bind]

def swapContJ (old : Nat) (p : Place) (x : Nat) (gone : List (Nat × Bool)) : J Unit := do
  let c ← read
  let G ← hand x
  let r ← there p
  let whole := swapWhole c p
  let F := fun was => swapTailJ c old r G was whole gone
  match whole with
  | some _ => swapWasWholeContJ p G F
  | none => swapWasOtherContJ r F

theorem swap_cont_eq (old : Nat) (p : Place) (x : Nat) (gone : List (Nat × Bool)) :
    swapJ old p x gone = swapContJ old p x gone := by
  unfold swapJ swapContJ swapWhole swapWasWholeContJ swapWasOtherContJ swapTailJ
  rfl

def swapWasJ (p : Place) (r : Found) (G : Judge.Got) (whole : Option Nat) : J Judge.Got :=
  match whole with
  | some _ => swapWasWholeJ p G
  | none => swapWasOtherJ r

theorem swapJ_stages {c : Cx} {w : W} {old x : Nat} {p : Place}
    {gone : List (Nat × Bool)} :
    swapJ old p x gone c w =
      (let h := hand x c w
       let r := there p false c h.2
       let whole := swapWhole c p
       let was := swapWasJ p r.1 h.1 whole c r.2
       swapTailJ c old r.1 h.1 was.1 whole gone c was.2) := by
  rw [swap_cont_eq]
  change (match swapWhole c p with
    | some _ => swapWasWholeContJ p (hand x c w).1
        (fun was => swapTailJ c old (there p false c (hand x c w).2).1 (hand x c w).1 was (swapWhole c p) gone)
    | none => swapWasOtherContJ (there p false c (hand x c w).2).1
        (fun was => swapTailJ c old (there p false c (hand x c w).2).1 (hand x c w).1 was (swapWhole c p) gone)) c
          (there p false c (hand x c w).2).2 = _
  generalize eq : swapWhole c p = whole
  cases whole
  · rw [swapWasOtherCont_eq,swapWas_other_actual]
    rfl
  · rw [swapWasWholeCont_eq]
    rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem swapTail_other (c : Cx) (old : Nat) (r : Found) (G was : Judge.Got) (gone : List (Nat × Bool)) :
    swapTailJ c old r G was none gone = swapOtherTailJ c old r G was gone := rfl

/-- No arena reset is needed here. The marks step is isolated regardless
of whether it has work; a separate H rule can therefore cover it. -/
theorem swapOtherTail_noarena {c : Cx} {old : Nat} {r : Found} {G was : Judge.Got} {gone : List (Nat × Bool)}
    (ha : arenaTy c.D r.ty = false) (w : W) :
    swapOtherTailJ c old r G was gone c w =
      cleanJ gone c (swapBound c r G was w old) := by
  unfold swapOtherTailJ swapBound swapMarked swapStored swapWritten swapWritesJ swapStoresJ swapMarksJ
  rw [swapBind_other]
  simp only [ha,Bool.false_eq_true,ite_false,bind,ReaderT.bind,StateT.bind,ofD,read,readThe,
    MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure]
  by_cases hm : marky c.D r.ty = true <;> simp only [hm,ite_true,ite_false,ReaderT.bind,StateT.bind] <;> rfl

def swapHandW (c : Cx) (w : W) (x : Nat) := hand x c w

def swapThereW (c : Cx) (w : W) (x : Nat) (p : Place) :=
  there p false c (swapHandW c w x).2

def swapWasW (c : Cx) (w : W) (x : Nat) (p : Place) :=
  swapWasOtherJ (swapThereW c w x p).1 c (swapThereW c w x p).2

def swapMidW (c : Cx) (w : W) (old x : Nat) (p : Place) :=
  swapBound c (swapThereW c w x p).1 (swapHandW c w x).1
    (swapWasW c w x p).1 (swapWasW c w x p).2 old

theorem swap_after_other {c : Cx} {i : Nat} {w : W} {e : Ev} {old x : Nat} {p : Place}
    (hj : (c.f.evs.getD i default).what = .swap old p x)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (other : swapWhole c p = none)
    (ha : arenaTy c.D (swapThereW c (reset w i) x p).1.ty = false) :
    judgeAfter c i w = (cleanJ e.gone c (swapMidW c (reset w i) old x p)).2 := by
  unfold judgeAfter
  rw [gone,swap_judge hj]
  change (swapJ old p x e.gone c (reset w i)).2 = _
  rw [swapJ_stages,other]
  simp only [swapWasJ,swapTail_other]
  unfold swapThereW swapHandW at ha
  rw [swapOtherTail_noarena ha]
  rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

theorem swap_machine_read {st : St} {ρ : Env} {p : Place} {v : Val} {old : Nat}
    {rest : Rest} {k : Nat} {e : Ev} :
    (do let (a,s) ← st.place ρ p
        let was ← s.read a
        if was.isNone then .bad .empty
        let (s,r) ← Base.set (← s.write a v) ρ old was
        doneE rest k e s r) =
    (readP st ρ p).bind fun (a,s,was) =>
      if was.isNone then .bad .empty
      else ((s.write a v).bind fun s' => Base.set s' ρ old was).bind fun (s',r) => doneE rest k e s' r := by
  unfold readP
  cases hp : st.place ρ p with
  | bad z => rfl
  | stop => rfl
  | ok result =>
    rcases result with ⟨a,s⟩
    cases hr : s.read a with
    | bad z => simp [bind,Got.bind,hr,pure]
    | stop => simp [bind,Got.bind,hr,pure]
    | ok u =>
      by_cases h : u.isNone = true
      · simp [bind,Got.bind,hr,h,pure]
      · simp only [bind,Got.bind,hr,h,ite_false,pure]
        cases s.write a v <;> rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A proof-only empty slot between taking the old value and putting the
new one. It does not perform a second concrete write, change the clock,
or add an extra log entry. -/
def swapGhost (st : St) (o : Nat) (b : Obj) : St :=
  {st with objs := st.objs.set o {b with val := .none}}

theorem swapGhost_slot {st : St} {o : Nat} {b : Obj}
    (hb : st.objs[o]? = some b) :
    (swapGhost st o b).objs[o]? = some {b with val := .none} := by
  unfold swapGhost
  have h := (List.getElem?_eq_some_iff.mp hb).1
  simp [List.getElem?_set,h]

theorem swapGhost_other {st : St} {o i : Nat} {b : Obj}
    (h : i ≠ o) : (swapGhost st o b).objs[i]? = st.objs[i]? := by
  simp [swapGhost,List.getElem?_set_ne,h.symm]

theorem swapGhost_read {st : St} {o : Nat} {b : Obj}
    (hb : st.objs[o]? = some b) (hl : b.live = true) :
    (swapGhost st o b).read {o := o} = .ok .none := by
  simp [St.read,St.obj,swapGhost_slot hb,hl,Val.get,bind,Got.bind]

theorem swapGhost_left {st : St} {o : Nat} {b : Obj}
    (hb : st.objs[o]? = some b) : Left o st (swapGhost st o b) := by
  refine ⟨?_,?_,rfl⟩
  · intro i z hz
    by_cases h : i = o
    · subst i
      rw [hb] at hz; cases hz
      exact ⟨_,swapGhost_slot hb,rfl,fun h => (h rfl).elim,fun _ _ => rfl⟩
    · exact ⟨z,(swapGhost_other h).trans hz,rfl,fun _ => rfl,fun he _ => (h he).elim⟩
  · intro i z hz
    by_cases h : i = o
    · subst i; exact ⟨b,hb⟩
    · exact ⟨z,(swapGhost_other h).symm.trans hz⟩

theorem swapGhost_lasts {st : St} {o : Nat} {b : Obj}
    (hb : st.objs[o]? = some b) : Lasts st (swapGhost st o b) := by
  intro i z z' hz hz'
  by_cases h : i = o
  · subst i
    rw [hb] at hz; cases hz
    rw [swapGhost_slot hb] at hz'; cases hz'; rfl
  · rw [swapGhost_other h,hz] at hz'; cases hz'; rfl

/-- The only concrete write is the final one. The ghost has the same
clock and object log, so the result is exactly, not approximately,
the actual machine result (including resetArena). -/
theorem swapGhost_write {st : St} {o : Nat} {b : Obj} {v : Val}
    (hb : st.objs[o]? = some b) (hl : b.live = true) :
    (swapGhost st o b).write {o := o} v = st.write {o := o} v := by
  unfold St.write
  simp only [St.obj,swapGhost_slot hb,hb,hl,ite_true,bind,Got.bind,Val.set,List.isEmpty_nil]
  simp [swapGhost,List.set_set]

theorem swapGhost_mem {S : World} {T : Objs} {st : St} {o : Nat} {b : Obj}
    (mem : Mem S T st) (hb : st.objs[o]? = some b) :
    Mem S T (swapGhost st o b) := by
  refine ⟨by simp [swapGhost,mem.size],mem.first,mem.plain,?_,?_,?_⟩
  · intro i z hz
    by_cases h : i = o
    · subst i; rw [swapGhost_slot hb] at hz; cases hz; exact .none rfl
    · rw [swapGhost_other h] at hz; exact mem.fits i z hz
  · intro i z hz
    by_cases h : i = o
    · subst i; rw [swapGhost_slot hb] at hz; cases hz; exact mem.node o b hb
    · rw [swapGhost_other h] at hz; exact mem.node i z hz
  · intro i z hz ht
    by_cases h : i = o
    · subst i; rw [swapGhost_slot hb] at hz; cases hz; exact mem.text o b hb ht
    · rw [swapGhost_other h] at hz; exact mem.text i z hz ht

theorem swapGhost_live {S : World} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {o : Nat} {b : Obj} {d : List Nat}
    (h : Live S g k ρ st d) (hb : st.objs[o]? = some b) :
    Live S g k ρ (swapGhost st o b) d := by
  have fine : Fine g.S g.T k ρ (swapGhost st o b) :=
    ⟨swapGhost_mem h.fine.mem hb,h.fine.env,h.fine.glob,h.fine.ask⟩
  have settled : Settled g ρ (swapGhost st o b) := by
    rw [settled_iff_objects]
    intro x i z ho hz hl
    by_cases e : i = o
    · subst i; rw [swapGhost_slot hb] at hz; cases hz; exact scalar_ready_none _
    · rw [swapGhost_other e] at hz
      exact settled_iff_objects.mp h.settled x i z ho hz hl
  have arenas : ArenasOk g.S g.T (swapGhost st o b) := h.arenas.frame Objs.le_refl (fun i z a hz ha => by
    by_cases e : i = o
    · subst i; rw [swapGhost_slot hb] at hz; cases hz; exact .inr ⟨o,b,hb,ha⟩
    · rw [swapGhost_other e] at hz; exact .inr ⟨i,z,hz,ha⟩) rfl
  refine ⟨h.toLiveBase.grown_same_env (Grown.refl _) fine rfl rfl settled arenas,h.injective,?_⟩
  intro x i hm hd ho
  obtain ⟨z,hz,hl⟩ := h.alive x i hm hd ho
  obtain ⟨z',hz',_,_,_⟩ := (swapGhost_left hb).objs i z hz
  exact ⟨z',hz',((swapGhost_lasts hb) i z z' hz hz').trans hl⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

/-- Whole swap forces a take, even for a type for which ordinary hand
would copy. The metadata calculation is the same; only moveOut and
mark transfer are unconditional. -/
def swapTakeEval (c : Cx) (w : W) (x : Nat) : Judge.Got × W :=
  let s := (handMeta c w x).2
  let G := handRawGot c w x
  let marks := s.f.marks.filterMap fun m => if m.var == x then some x else none
  let s := (moveOut x false c s).2
  ({fitG c.D (handTy c x) G with marks},s)

theorem swapTake_eval (c : Cx) (w : W) (x : Nat) :
    take ⟨.var x,[]⟩ true false c w = swapTakeEval c w x := by
  unfold take isOwned ofD swapTakeEval handRawGot handMeta handRead handMetaNeeded handTy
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

theorem swapTake_value (c : Cx) (w : W) (x : Nat) :
    (take ⟨.var x,[]⟩ true false c w).1.v = (hand x c w).1.v := by
  rw [swapTake_eval,hand_value_eq]
  rfl

theorem swapTake_state (c : Cx) (w : W) (x : Nat) :
    (take ⟨.var x,[]⟩ true false c w).2 = (moveOut x false c (handMeta c w x).2).2 := by
  rw [swapTake_eval]; rfl

theorem swapTake_hand_ok {c : Cx} {w : W} {x : Nat}
    (ok : Ok c (take ⟨.var x,[]⟩ true false c w).2) :
    Ok c (hand x c w).2 := by
  rw [swapTake_state] at ok
  rw [hand_state_eq]
  split
  · exact ok
  · exact (tri_moveOut (c := c) (f := (handMeta c w x).2.f)
      (H := (handMeta c w x).2.held) (x := x) (over := false)).mono _ ok

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem tri_touch_held {c : Cx} {l : Loc} {H : List VF} :
    Tri c (fun w => w.held = H) (touch l) fun _ w => w.held = H := by
  unfold touch
  refine by_mine fun b => by_ofClo fun b' => tri_ite (fun _ => ?_) fun _ => tri_pure fun _ h => h
  exact tri_tell (fun s => ⟨fun _ h => mem_un.mpr (.inl h),fun _ h => h,fun _ h => h,fun _ h => h, fun _ h => h, fun _ h => by first | exact h | exact mem_un.mpr (.inl h) | cases h⟩) fun _ h _ => h

theorem tri_act_held {c : Cx} {q : Loan} {how : Hit} {by_ : List Nat} {H : List VF} :
    Tri c (fun w => w.held = H) (act q how by_) fun _ w => w.held = H := by
  unfold act
  refine by_seq ((tri_told' (F := fun w => w.held = H) fun _ _ h => h).post fun _ _ h => h.1) fun _ => ?_
  refine by_seq (tri_passed_frame fun _ _ h => h) fun _ => by_read (by_get fun w0 => ?_)
  refine tri_bind (Q := fun _ w => w.held = H) (tri_upd fun w h => h.2) fun _ => ?_
  exact tri_ite (fun _ => tri_holders) fun _ => tri_pure fun _ h => h

theorem tri_find_bare_held {c : Cx} {x : Nat} {H : List VF} :
    Tri c (fun w => w.held = H) (find ⟨.var x,[]⟩ false) fun _ w => w.held = H := by
  unfold find begun stepsOn
  simp only [List.isEmpty_nil,ite_true]
  refine by_pure (by_read (by_pure ?_))
  refine by_seq ((tri_forM (Z := fun (_ : Loan) => True) fun a _ =>
    (tri_touch_held (l := a.loc)).post fun _ _ h => ⟨h,trivial⟩).post fun _ _ h => h.1) fun _ => ?_
  exact tri_pure fun _ h => h

theorem tri_usableAt_held {c : Cx} {l : Loc} {H : List VF} :
    Tri c (fun w => w.held = H) (usableAt l) fun _ w => w.held = H := by
  cases l <;> unfold usableAt
  · exact tri_usable.post fun _ _ h => h.1
  all_goals exact tri_pure fun _ h => h

theorem tri_there_bare_held {c : Cx} {x : Nat} {H : List VF} :
    Tri c (fun w => w.held = H) (there ⟨.var x,[]⟩ false) fun _ w => w.held = H := by
  unfold there
  refine by_seq tri_find_bare_held fun r => ?_
  refine by_seq ((tri_forM (Z := fun (_ : Loan) => True) fun a _ =>
    by_seq (tri_usableAt_held (l := a.loc)) fun _ =>
      (tri_act_held (q := a) (how := .read) (by_ := r.by_)).post fun _ _ h => ⟨h,trivial⟩).post fun _ _ h => h.1) fun _ => ?_
  exact tri_pure fun _ h => h

theorem tri_looks_var_held {c : Cx} {x : Nat} {H : List VF} :
    Tri c (fun w => w.held = H) (looks (.var x)) fun _ w => w.held = H := by
  unfold looks
  rw [stales_split]
  unfold stalesCheck
  simp only [bind_assoc]
  refine by_seq (tri_passed_frame (P := fun w => w.held = H) fun _ _ h => h) fun _ => ?_
  refine by_read (by_get fun w0 => ?_)
  refine tri_ite (fun _ => by_pure (tri_pure fun w h => h.2)) fun _ => ?_
  refine by_get fun w1 => ?_
  refine tri_ite (fun _ => by_read (by_pure (tri_pure fun w h => h.2.2))) fun _ => by_pure (tri_pure fun w h => h.2.2)

theorem tri_inLoc_var_held {c : Cx} {x : Nat} {H : List VF} :
    Tri c (fun w => w.held = H) (inLoc (.var x)) fun _ w => w.held = H := by
  unfold inLoc
  refine by_seq tri_touch_held fun _ => by_seq tri_looks_var_held fun _ => ?_
  refine by_seq (tri_usable.post fun _ _ h => h.1) fun _ => ?_
  exact by_vf fun v => tri_pure fun _ h => h.2

theorem handMeta_held {c : Cx} {w : W} {x : Nat} (ok : Ok c (handMeta c w x).2) :
    (handMeta c w x).2.held = w.held := by
  by_cases hm : handMetaNeeded c x = true
  · simp only [handMeta,hm,ite_true,handRead] at ok ⊢
    have t := tri_inLoc_var_held (c := c) (x := x) (H := w.held)
    exact t.spec _ ((tri_there_bare_held (c := c) (x := x) (H := w.held)).spec w rfl (t.mono _ ok)) ok
  · simp only [handMeta,hm,ite_false,handRead] at ok ⊢
    exact (tri_there_bare_held (c := c) (x := x) (H := w.held)).spec w rfl ok

def swapHeldW (w : W) (G : Judge.Got) : W :=
  {w with held := w.held ++ [G.v]}

theorem swapWasWhole_eq (c : Cx) (w : W) (y : Nat) (G : Judge.Got) :
    swapWasWholeJ ⟨.var y,[]⟩ G c w =
      (let taken := take ⟨.var y,[]⟩ true false c (swapHeldW w G)
       (taken.1,{taken.2 with held := w.held})) := rfl

/-- G/H/I local obligations for the ghost invalidation. The carried
new value's Off is *not* assumed here: Judge.held checks it during
actual moveOut. Old value's self-borrow restriction is explicit. -/
structure SwapGhostRule (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W)
    (y : Nat) (G : Judge.Got) : Prop where
  lone : ∀ o, ρ.lookup y = some o → Lone g ρ y o
  oldOff : Off y (swapWasWholeJ ⟨.var y,[]⟩ G c w).1.v.loans
  aside : ∀ o b, ρ.lookup y = some o → st.objs[o]? = some b →
    Aside g ρ (swapGhost st o b) (swapWasWholeJ ⟨.var y,[]⟩ G c w).2.f

theorem swap_whole_more_none {c : Cx} {w : W} {y : Nat} {G : Judge.Got}
    (ok : Ok c (swapWasWholeJ ⟨.var y,[]⟩ G c w).2) :
    (swapWasWholeJ ⟨.var y,[]⟩ G c w).2.f.more = none := by
  rw [swapWasWhole_eq] at ok ⊢
  have ht : Ok c (take ⟨.var y,[]⟩ true false c (swapHeldW w G)).2 := ok
  rw [swapTake_state] at ht
  change (take ⟨.var y,[]⟩ true false c (swapHeldW w G)).2.f.more = _
  rw [swapTake_state]
  exact (tri_move_more_none (c := c) (x := y) (over := false)).spec _ trivial ht

def swapWholeRenameJ (y old : Nat) (was : Judge.Got) : J Unit := do
  if was.marks.contains y then renames y old

def swapWholeGetsJ (y : Nat) (G was : Judge.Got) : J Unit :=
  bringing [was.v] (gets y G)

theorem swapWholeGets_eq (c : Cx) (w : W) (y : Nat) (G was : Judge.Got) :
    swapWholeGetsJ y G was c w =
      (let gotten := gets y G c (swapHeldW w was)
       (gotten.1,{gotten.2 with held := w.held})) := rfl

theorem swapGhost_set {st : St} {ρ : Env} {y o : Nat} {b : Obj} {v : Val}
    (ho : ρ.lookup y = some o) (hb : st.objs[o]? = some b) (hl : b.live = true) :
    Base.set (swapGhost st o b) ρ y v = (st.write {o := o} v).bind (fun s => .ok (s,ρ)) := by
  have hr : (swapGhost st o b).var ρ y = .ok .none := by
    simp [St.var,Env.obj,ho,bind,Got.bind,swapGhost_read hb hl]
  simp only [Base.set,ho,hr,bind,Got.bind,St.loses,Val.owned,List.isEmpty_nil,ite_true]
  rw [swapGhost_write hb hl]

theorem off_free {c : Cx} {y : Nat} {es : List Nat} {l : List Loan}
    (h : Off y l) : Free c {loc := .var y} es l := by
  intro q hq e _ _
  exact (h q hq e).elim

theorem swap_whole_gets_more_none {c : Cx} {w : W} {y : Nat} {G was : Judge.Got}
    (more : w.f.more = none) (ok : Ok c (swapWholeGetsJ y G was c w).2) :
    (swapWholeGetsJ y G was c w).2.f.more = none := by
  rw [swapWholeGets_eq] at ok ⊢
  have ok' : Ok c (gets y G c (swapHeldW w was)).2 := ok
  change (gets y G c (swapHeldW w was)).2.f.more = _
  rw [gets_more_fact ok']; unfold getsMore; split <;> simp [swapHeldW,more]

def swapWholeOld (y old : Nat) (was : Judge.Got) : Judge.Got :=
  {was with marks := if was.marks.contains y then [old] else was.marks}

theorem swapBind_whole (y old : Nat) (was : Judge.Got) :
    swapBindJ old was (some y) = gets old (swapWholeOld y old was) := rfl

def swapRenamedW (c : Cx) (w : W) (y old : Nat) (was : Judge.Got) :=
  (swapWholeRenameJ y old was c w).2

def swapReplacedW (c : Cx) (w : W) (y old : Nat) (G was : Judge.Got) :=
  (swapWholeGetsJ y G was c (swapRenamedW c w y old was)).2

def swapWholeBoundW (c : Cx) (w : W) (y old : Nat) (G was : Judge.Got) :=
  (swapBindJ old was (some y) c (swapReplacedW c w y old G was)).2

theorem swapTail_whole_noarena {c : Cx} {old y : Nat} {r : Found} {G was : Judge.Got}
    {gone : List (Nat × Bool)} (ha : arenaTy c.D r.ty = false) (w : W) :
    swapTailJ c old r G was (some y) gone c w =
      cleanJ gone c (swapWholeBoundW c w y old G was) := by
  unfold swapTailJ swapWholeBoundW swapReplacedW swapRenamedW swapWholeRenameJ swapWholeGetsJ
  rw [swapBind_whole]
  unfold swapWholeOld
  simp only [ha,Bool.false_eq_true,ite_false,bind,ReaderT.bind,StateT.bind,ofD,read,readThe,
    MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure]
  by_cases h : was.marks.contains y = true <;>
    simp only [Option.any,h,Bool.false_eq_true,ite_true,ite_false,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure] <;> rfl

def swapWasWholeW (c : Cx) (w : W) (x y : Nat) :=
  swapWasWholeJ ⟨.var y,[]⟩ (swapHandW c w x).1 c
    (swapThereW c w x ⟨.var y,[]⟩).2

def swapMidWholeW (c : Cx) (w : W) (old x y : Nat) :=
  swapWholeBoundW c (swapWasWholeW c w x y).2 y old (swapHandW c w x).1
    (swapWasWholeW c w x y).1

theorem swap_after_whole {c : Cx} {i : Nat} {w : W} {e : Ev} {old x y : Nat}
    (hj : (c.f.evs.getD i default).what = .swap old ⟨.var y,[]⟩ x)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (mine : c.f.mine.getD y true = true)
    (ha : arenaTy c.D (swapThereW c (reset w i) x ⟨.var y,[]⟩).1.ty = false) :
    judgeAfter c i w = (cleanJ e.gone c (swapMidWholeW c (reset w i) old x y)).2 := by
  unfold judgeAfter
  rw [gone,swap_judge hj]
  change (swapJ old ⟨.var y,[]⟩ x e.gone c (reset w i)).2 = _
  rw [swapJ_stages]
  have hwhole : swapWhole c ⟨.var y,[]⟩ = some y := by simp [swapWhole,mine]
  rw [hwhole]
  simp only [swapWasJ]
  unfold swapThereW swapHandW at ha
  rw [swapTail_whole_noarena ha]
  rfl

theorem hand_read_value {st s : St} {ρ : Env} {x : Nat} {own : Bool} {v : Val}
    (h : st.hand ρ x own = .ok (v,s)) : st.var ρ x = .ok v := by
  unfold St.hand at h
  obtain ⟨u,hr,h⟩ := Got.bind_ok h
  split at h
  · cases h
  · split at h
    · cases h; exact hr
    · obtain ⟨o,ho,h⟩ := Got.bind_ok h
      obtain ⟨s',hw,h⟩ := Got.bind_ok h
      cases h; exact hr

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

theorem readP_var_success {st s : St} {ρ : Env} {y o : Nat} {a : Base.At} {u : Val}
    (ho : ρ.lookup y = some o)
    (h : readP st ρ ⟨.var y,[]⟩ = .ok (a,s,u)) :
    a = {o := o} ∧ s = st ∧ st.var ρ y = .ok u := by
  unfold readP at h
  simp only [St.place,St.at_,Env.obj,ho,bind,Got.bind] at h
  cases hr : st.read {o := o} with
  | bad z => rw [hr] at h; cases h
  | stop => rw [hr] at h; cases h
  | ok v =>
    rw [hr] at h
    have eq := Base.Got.ok.inj h
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact ⟨rfl,rfl,by simp [St.var,Env.obj,ho,hr,bind,Got.bind]⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

theorem swap_root_write_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {a : Base.At} {r : Found}
    {t : Ty} {v u : Val} {q : Loan} {G was : Judge.Got} {w : W}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (read : st.read a = .ok u) (root : a.way = []) (oldNonempty : u ≠ .none)
    (noArena : NoArenaAt st a.o)
    (ready : ∀ x, ρ.lookup x = some a.o → ScalarReady (g.T a.o).ty v)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some t)
    (ht : r.ty = t) (fit : Fits g.S false g.T v t)
    (oldfit : Fits g.S false g.T u t) (oldsaid : Said g ρ st u t was.v)
    (way : Way g ρ q false a.o a.way) (hq : q ∈ r.at_)
    (apart : Apart c g ρ q (turns g.S.D t))
    (node : (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r)
    (rely : Rely c g ρ) (said : Said g ρ st v t G.v) (full : G.v.has = .full)
    (okW : Ok c (swapWritten c r G was w))
    (okS : Ok c (swapStored c r G was w))
    (aside : ∀ s, st.write a v = .ok s → Aside g ρ s (swapStored c r G was w).f) :
    ∃ s, st.write a v = .ok s ∧ AtCore c g ρ s (swapStored c r G was w).f ∧
      Live S g k ρ s d ∧ Said g ρ s u t was.v := by
  have eq : swapStored c r G was w = putStoresW c r G {} (swapWritten c r G was w) := by
    unfold swapStored putStoresW; rw [swap_stores_eq]
  rw [eq] at okS
  obtain ⟨acts,free⟩ := swap_writes_relation okW
  obtain ⟨store,kept⟩ := put_stores_general okS
  have act := ht ▸ acts
  rw [← at_.typ.D] at act
  have sto := ht ▸ store
  rw [← eq] at sto
  have fr : Free c q (turns g.S.D t) (fitG c.D t G).v.loans := by
    simpa only [at_.typ.D,ht] using (free q hq).2.1
  have ke := ht ▸ kept q hq
  have ne : r.at_ ≠ [] := by intro h; rw [h] at hq; cases hq
  have hm : (swapStored c r G was w).f.more = none := by
    rw [eq,put_stores_more okS]
    exact swap_writes_more_none ne okW
  obtain ⟨sf,sh⟩ := said_fit at_.typ.D fit said
  obtain ⟨s,hw,after,later⟩ := put_root_suffix_core at_ live read root oldNonempty noArena ready ty fit way apart node rely hq sf
    (sh.trans full) act fr sto ke aside hm
  have hw0 : st.write {o := a.o} v = .ok s := by
    cases a with
    | mk o path sl since =>
      change path = [] at root
      subst path
      exact hw
  have wr : Wr c g ρ st a v s q t := by
    refine ⟨live.fine.mem,hw,?_,ty,fit,way,at_.tab,apart,node⟩
    exact whole_write_lasts hw0 noArena
  exact ⟨s,hw,after,later,swap_old_after_write at_.typ.D ht wr oldfit oldsaid hq okW⟩

theorem swap_nested_write_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {a : Base.At} {r : Found}
    {t : Ty} {v u : Val} {q : Loan} {G was : Judge.Got} {w : W}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (read : st.read a = .ok u) (nested : a.way ≠ [])
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some t)
    (ht : r.ty = t) (fit : Fits g.S false g.T v t)
    (oldfit : Fits g.S false g.T u t) (oldsaid : Said g ρ st u t was.v)
    (way : Way g ρ q false a.o a.way) (hq : q ∈ r.at_)
    (apart : Apart c g ρ q (turns g.S.D t))
    (node : (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r)
    (rely : Rely c g ρ) (said : Said g ρ st v t G.v) (full : G.v.has = .full)
    (okW : Ok c (swapWritten c r G was w))
    (okS : Ok c (swapStored c r G was w))
    (aside : ∀ s, st.write a v = .ok s → Aside g ρ s (swapStored c r G was w).f) :
    ∃ s, st.write a v = .ok s ∧ AtCore c g ρ s (swapStored c r G was w).f ∧
      Live S g k ρ s d ∧ Said g ρ s u t was.v := by
  have eq : swapStored c r G was w = putStoresW c r G {} (swapWritten c r G was w) := by
    unfold swapStored putStoresW; rw [swap_stores_eq]
  rw [eq] at okS
  obtain ⟨acts,free⟩ := swap_writes_relation okW
  obtain ⟨store,kept⟩ := put_stores_general okS
  have act := ht ▸ acts
  rw [← at_.typ.D] at act
  have sto := ht ▸ store
  rw [← eq] at sto
  have fr : Free c q (turns g.S.D t) (fitG c.D t G).v.loans := by
    simpa only [at_.typ.D,ht] using (free q hq).2.1
  have ke := ht ▸ kept q hq
  have ne : r.at_ ≠ [] := by intro h; rw [h] at hq; cases hq
  have hm : (swapStored c r G was w).f.more = none := by
    rw [eq,put_stores_more okS]
    exact swap_writes_more_none ne okW
  obtain ⟨sf,sh⟩ := said_fit at_.typ.D fit said
  obtain ⟨s,hw,after,later⟩ := put_nested_suffix_core at_ live read nested ty fit way apart node rely hq sf
    (sh.trans full) act fr sto ke aside hm
  obtain ⟨s',hw',wr⟩ := Ku.Event.nested_write_wr read nested live.fine.mem ty fit way at_.tab apart node
  have eqs : s' = s := by rw [hw] at hw'; exact (Base.Got.ok.inj hw').symm
  subst s'
  exact ⟨s,hw,after,later,swap_old_after_write at_.typ.D ht wr oldfit oldsaid hq okW⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

theorem swap_read_prefix_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {w : W} {p : Place} {t : Ty}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (hP : FindReady c g ρ st w.f p) (ty : ReadType c g ρ p t false)
    (ok : Ok c (there p false c w).2) :
    Safe (readP st ρ p) fun (a,s,v) =>
      Same st s ∧ AtCore c g ρ s (there p false c w).2.f ∧ Live S g k ρ s d ∧
      Found' g ρ s a (there p false c w).1 t false ∧
      s.read a = .ok v ∧ v ≠ .none ∧ a.s = none ∧
      tyAt g.S.D (g.T a.o).ty a.way = some t ∧ Fits g.S false g.T v t := by
  obtain ⟨hr, hp, hi⟩ := ty
  obtain ⟨hc, hfind⟩ := there_ready at_.tab at_.typ hr hp hi hP at_.cov ok
  have hm := (tri_there_more (c := c) (m := w.f.more) (p := p)).spec w rfl ok
  unfold readP
  rcases hfind with hstop | ⟨a,s,hs,hp,hfound⟩
  · simp [hstop,bind,Base.Got.bind,Safe]
  · rcases hfound with found | ⟨bad,_⟩
    · obtain ⟨v,hv,hn,hf⟩ := found.here
      have ha : a.s = none := by
        cases h : a.s <;> simp_all
      rw [ha] at hf
      simp only [hp,bind,Base.Got.bind,hv]
      refine ⟨hs,⟨hs.cov hc,at_.typ.same hs,hs.tab at_.tab,?_⟩,live.same hs,found,hv,hn,ha,hf.1,hf.2⟩
      intro q hq
      exact (at_.more.same hs) q (hm.symm.trans hq)
    · cases bad

def SwapCoreMarkRule (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W)
    (old : Nat) (r : Found) (G was : Judge.Got) (u : Val) : Prop :=
  AtCore c g ρ st w.f → w.f.more = none → Said g ρ st u r.ty was.v →
    Ok c (swapMarksJ old r G c w).2 →
    AtCore c g ρ st (swapMarksJ old r G c w).2.f ∧
      (swapMarksJ old r G c w).2.f.more = none ∧ Said g ρ st u r.ty was.v

theorem swap_other_after_read_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {a : Base.At} {r : Found}
    {t : Ty} {v u : Val} {q : Loan} {G was : Judge.Got} {w : W} {old : Nat}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (read : st.read a = .ok u) (hn : u ≠ .none)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some t)
    (ht : r.ty = t) (fit : Fits g.S false g.T v t)
    (oldfit : Fits g.S false g.T u t) (oldsaid : Said g ρ st u t was.v)
    (oldfull : was.v.has = .full)
    (way : Way g ρ q false a.o a.way) (hq : q ∈ r.at_)
    (apart : Apart c g ρ q (turns g.S.D t))
    (node : (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r)
    (rely : Rely c g ρ) (said : Said g ρ st v t G.v) (full : G.v.has = .full)
    (noArena : a.way = [] → NoArenaAt st a.o)
    (ready : a.way = [] → ∀ x, ρ.lookup x = some a.o → ScalarReady (g.T a.o).ty v)
    (okW : Ok c (swapWritten c r G was w))
    (okS : Ok c (swapStored c r G was w))
    (okM : Ok c (swapMarked c r G was w old))
    (okB : Ok c (swapBound c r G was w old))
    (aside : ∀ s, st.write a v = .ok s → Aside g ρ s (swapStored c r G was w).f)
    (mark : ∀ s, st.write a v = .ok s →
      SwapCoreMarkRule c g ρ s (swapStored c r G was w) old r G was u)
    (oldTy : g.S.ty k old = t)
    (oldWorld : g.S.ty k old = handTy c old)
    (oldReady : ScalarReady (g.S.ty k old) u)
    (assign : ∀ s, st.write a v = .ok s →
      AssignDeadRule c g k ρ s (swapMarked c r G was w old) old u was d) :
    Safe (do let s ← st.write a v; Base.set s ρ old u) fun (s,ρ') =>
      ∃ g', Grown g g' ∧ s.var ρ' old = .ok u ∧
        AtCore c g' ρ' s (swapBound c r G was w old).f ∧ Live S g' k ρ' s d := by
  have step : ∃ s, st.write a v = .ok s ∧ AtCore c g ρ s (swapStored c r G was w).f ∧
      Live S g k ρ s d ∧ Said g ρ s u t was.v := by
    by_cases root : a.way = []
    · exact swap_root_write_core at_ live read root hn (noArena root) (ready root)
        ty ht fit oldfit oldsaid way hq apart node rely said full okW okS aside
    · exact swap_nested_write_core at_ live read root ty ht fit oldfit oldsaid way hq apart node rely said full okW okS aside
  obtain ⟨s,hw,after,hl,hs⟩ := step
  have hm : (swapStored c r G was w).f.more = none := by
    have ne : r.at_ ≠ [] := by intro h; rw [h] at hq; cases hq
    have eq : swapStored c r G was w = putStoresW c r G {} (swapWritten c r G was w) := by
      unfold swapStored putStoresW; rw [swap_stores_eq]
    rw [eq] at okS ⊢
    rw [put_stores_more okS]
    exact swap_writes_more_none ne okW
  obtain ⟨am,more,carried⟩ := mark s hw after hm (ht.symm ▸ hs) okM
  simp only [hw,bind,Got.bind]
  exact assign_core am hl (oldTy.symm ▸ oldfit) oldReady oldWorld
    ((oldTy.symm.trans oldWorld) ▸ (ht ▸ carried)) oldfull (assign s hw) okB

structure SwapOtherCoreSide (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St)
    (a : Base.At) (r : Found) (t : Ty) (d : List Nat) (w : W)
    (G was : Judge.Got) (old : Nat) (v u : Val) : Prop where
  apart : ∀ q ∈ r.at_, Apart c g ρ q (turns g.S.D t)
  node : (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r
  rely : Rely c g ρ
  noArena : a.way = [] → NoArenaAt st a.o
  ready : a.way = [] → ∀ x, ρ.lookup x = some a.o → ScalarReady (g.T a.o).ty v
  aside : ∀ s, st.write a v = .ok s → Aside g ρ s (swapStored c r G was w).f
  mark : ∀ s, st.write a v = .ok s → SwapCoreMarkRule c g ρ s (swapStored c r G was w) old r G was u
  oldTy : g.S.ty k old = t
  oldWorld : g.S.ty k old = handTy c old
  oldReady : ScalarReady (g.S.ty k old) u
  assign : ∀ s, st.write a v = .ok s →
    AssignDeadRule c g k ρ s (swapMarked c r G was w old) old u was d

theorem swap_other_event_core {pr : Prog} {rest : Rest} {fuel k i x old : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W} {p : Place} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .swap old p x)
    (fresh : e.anew = false)
    (hj : ((M.cx k).f.evs.getD i default).what = .swap old p x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (agree : pr.solo k x = (M.cx k).D.own (handTy (M.cx k) x))
    (move : pr.solo k x = true → HandMoveRule (M.cx k) g ρ st (reset w i) x)
    (okHand : Ok (M.cx k) (swapHandW (M.cx k) (reset w i) x).2)
    (other : swapWhole (M.cx k) p = none)
    (arena : arenaTy (M.cx k).D (swapThereW (M.cx k) (reset w i) x p).1.ty = false)
    (sameTy : handTy (M.cx k) x = t)
    (hP : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) → FindReady (M.cx k) g ρ s (swapHandW (M.cx k) (reset w i) x).2.f p)
    (typeRead : ReadType (M.cx k) g ρ p t false)
    (okThere : Ok (M.cx k) (swapThereW (M.cx k) (reset w i) x p).2)
    (okWas : Ok (M.cx k) (swapWasW (M.cx k) (reset w i) x p).2)
    (codes : ∀ a s0 s v u, st.hand ρ x (pr.solo k x) = .ok (v,s0) → readP s0 ρ p = .ok (a,s,u) → Found' g ρ s a (swapThereW (M.cx k) (reset w i) x p).1 t false →
      s.read a = .ok u →
      SwapOldCodes g ρ s u
        (gatherJ (swapThereW (M.cx k) (reset w i) x p).1.at_ ([],[]) (M.cx k)
          (swapThereW (M.cx k) (reset w i) x p).2).1)
    (gatherReady : ∀ a s0 s v u, st.hand ρ x (pr.solo k x) = .ok (v,s0) → readP s0 ρ p = .ok (a,s,u) → Found' g ρ s a (swapThereW (M.cx k) (reset w i) x p).1 t false →
      s.read a = .ok u → SwapGatherReady g ρ s (swapThereW (M.cx k) (reset w i) x p).2.f
        (swapThereW (M.cx k) (reset w i) x p).1 a u)
    (okWrite : Ok (M.cx k) (swapWritten (M.cx k) (swapThereW (M.cx k) (reset w i) x p).1
      (swapHandW (M.cx k) (reset w i) x).1 (swapWasW (M.cx k) (reset w i) x p).1 (swapWasW (M.cx k) (reset w i) x p).2))
    (okStore : Ok (M.cx k) (swapStored (M.cx k) (swapThereW (M.cx k) (reset w i) x p).1
      (swapHandW (M.cx k) (reset w i) x).1 (swapWasW (M.cx k) (reset w i) x p).1 (swapWasW (M.cx k) (reset w i) x p).2))
    (okMark : Ok (M.cx k) (swapMarked (M.cx k) (swapThereW (M.cx k) (reset w i) x p).1
      (swapHandW (M.cx k) (reset w i) x).1 (swapWasW (M.cx k) (reset w i) x p).1 (swapWasW (M.cx k) (reset w i) x p).2 old))
    (okBind : Ok (M.cx k) (swapMidW (M.cx k) (reset w i) old x p))
    (side : ∀ a s0 s v u, st.hand ρ x (pr.solo k x) = .ok (v,s0) → readP s0 ρ p = .ok (a,s,u) →
      s.read a = .ok u → Found' g ρ s a (swapThereW (M.cx k) (reset w i) x p).1 t false →
      AtCore (M.cx k) g ρ s (swapWasW (M.cx k) (reset w i) x p).2.f →
      Live M.S g k ρ s (M.dead k i) →
      Said g ρ s v t (swapHandW (M.cx k) (reset w i) x).1.v → Fits g.S false g.T v t →
      Said g ρ s u t (swapWasW (M.cx k) (reset w i) x p).1.v → Fits g.S false g.T u t →
      SwapOtherCoreSide (M.cx k) g k ρ s a (swapThereW (M.cx k) (reset w i) x p).1 t
        (M.dead k i) (swapWasW (M.cx k) (reset w i) x p).2
        (swapHandW (M.cx k) (reset w i) x).1 (swapWasW (M.cx k) (reset w i) x p).1 old v u)
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (swapMidW (M.cx k) (reset w i) old x p)).2)
    (clean : ∀ g' r s, Grown g g' →
      AtCore (M.cx k) g' r s (swapMidW (M.cx k) (reset w i) old x p).f →
      Live M.S g' k r s (M.dead k i) →
      CoreCleanRule M.S (M.cx k) k rest g' r s (swapMidW (M.cx k) (reset w i) old x p) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ r, CoreGuardRule (M.cx k) r e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ r, CoreSelectedRule (M.cx k) i w r e)
    (edge : ∀ r, CoreEdgeRule M rest k i w g r) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [Ku.Event.swap_machine hf he hw fresh]
  refine Safe.bind (hand_live_core (w := reset w i) h live agree okHand move) fun (v,s) hh hs => ?_
  obtain ⟨hat,hlive,hsaid,hfull,hfit,hne⟩ := hs
  dsimp only
  rw [swap_machine_read]
  let c := M.cx k
  let r := swapThereW c (reset w i) x p
  let G := (swapHandW c (reset w i) x).1
  let was := swapWasW c (reset w i) x p
  refine Safe.bind (swap_read_prefix_core hat hlive (hP v s hh) typeRead okThere) fun (a,s',u) hr ⟨same,hat',hlive',found,read,hnone,atNone,ty,oldfit⟩ => ?_
  have nb : u.isNone = false := by cases u <;> simp_all [Val.isNone]
  simp only [nb,Bool.false_eq_true,ite_false]
  obtain ⟨feq,oldsaid,oldfull⟩ := swapWas_other_said_core hat' found read hnone oldfit (codes a s s' v u hh hr found read) (gatherReady a s s' v u hh hr found read) okWas
  have hat'' : AtCore c g ρ s' was.2.f := feq.symm ▸ hat'
  let ss := side a s s' v u hh hr read found hat'' hlive' (sameTy ▸ Ku.Event.same_said same hsaid) (sameTy ▸ hfit) oldsaid oldfit
  obtain ⟨q,hq,way⟩ := found.loan
  have wr := swap_other_after_read_core hat'' hlive' read hnone ty found.ty (sameTy ▸ hfit) oldfit oldsaid oldfull way hq
    (ss.apart q hq) ss.node ss.rely (sameTy ▸ Ku.Event.same_said same hsaid) hfull
    ss.noArena ss.ready okWrite okStore okMark okBind ss.aside ss.mark ss.oldTy ss.oldWorld ss.oldReady ss.assign
  refine Safe.bind wr fun (s'',r') he ⟨g',grow,val,after,hl⟩ => ?_
  have eq := swap_after_other hj gone other arena
  exact done_core_live_dead grow after hl okClean (clean g' r' s'' grow after hl)
    (congrArg W.f eq).symm dead (guard r') (selected r') (edge r')
    (by intro q hbad; rw [hw] at hbad; cases hbad)

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2500000

theorem swapGhost_typ_tab_core {c : Cx} {g : Call} {ρ : Env} {st : St} {o x : Nat} {b : Obj}
    (h : TypCore c g ρ st) (tab : Tab c g ρ st)
    (mem : Mem g.S g.T st) (hx : ρ.lookup x = some o)
    (local_ : g.globs ≤ o) (hb : st.objs[o]? = some b) :
    TypCore c g ρ (swapGhost st o b) ∧ Tab c g ρ (swapGhost st o b) := by
  let s := swapGhost st o b
  have newMem := swapGhost_mem mem hb
  have left := swapGhost_left hb
  have last := swapGhost_lasts hb
  have typed : Typed g.S g.T s := by
    refine ⟨?_,newMem.node,fun i z hz ht => (newMem.text i z hz ht).1⟩
    intro i z hz
    by_cases e : i = o
    · subst i
      change (swapGhost st o b).objs[o]? = some z at hz
      rw [swapGhost_slot hb] at hz
      cases hz
      exact .inl rfl
    · rw [left.else_ e] at hz
      exact h.typed.fits i z hz
  have typ : TypCore c g ρ s := by
    refine {h with typed := typed,full := ?_,first := ?_}
    · intro n hn
      obtain ⟨b,hb,hl,hv⟩ := h.full n hn
      exact ⟨b,by rw [left.else_ (by omega)]; exact hb,hl,hv⟩
    · obtain ⟨b,hb,hl⟩ := h.first
      obtain ⟨b',hb',_,_,_⟩ := left.objs 0 b hb
      exact ⟨b',hb',(last 0 b b' hb hb').trans hl⟩
  have tab' : Tab c g ρ s := by
    refine {tab with globs := ?_,nodes := ?_}
    · intro n v hv r hr
      obtain ⟨j,b,hi,hb,hl,hv⟩ := hv
      have hn : j ≠ o := by obtain ⟨rfl,hj⟩ := hi; omega
      rw [left.else_ hn] at hb
      exact tab.globs n v ⟨j,b,hi,hb,hl,hv⟩ r hr
    · intro v hv r hr
      obtain ⟨j,b,hi,hb,hl,hv⟩ := hv
      have hn : j ≠ o := by
        intro e
        obtain ⟨b',hb',ha⟩ := hi
        have no : (g.T j).node = true := (newMem.node j b' hb').mpr (by simpa using ha)
        rw [e,(h.vars x o hx).2] at no; cases no
      have old := left_ofNode_back (r := ⟨j,[],false,none,0,false⟩) left hi
      rw [left.else_ hn] at hb
      exact tab.nodes v ⟨j,b,old,hb,hl,hv⟩ r hr
  exact ⟨typ,tab'⟩

theorem swap_whole_ghost_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {w : W} {y : Nat}
    {v : Val} {G : Judge.Got} {t : Ty}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (newSaid : Said g ρ st v t G.v)
    (rule : SwapGhostRule c g ρ st w y G)
    (ok : Ok c (swapWasWholeJ ⟨.var y,[]⟩ G c w).2) :
    ∃ o b, ρ.lookup y = some o ∧ st.objs[o]? = some b ∧ b.live = true ∧
      st.var ρ y = .ok b.val ∧ b.val ≠ .none ∧
      Fits g.S false g.T b.val (handTy c y) ∧
      AtCore c g ρ (swapGhost st o b) (swapWasWholeJ ⟨.var y,[]⟩ G c w).2.f ∧
      Live S g k ρ (swapGhost st o b) d ∧
      Said g ρ (swapGhost st o b) b.val (handTy c y) (swapWasWholeJ ⟨.var y,[]⟩ G c w).1.v ∧
      (swapWasWholeJ ⟨.var y,[]⟩ G c w).1.v.has = .full ∧
      Said g ρ (swapGhost st o b) v t G.v := by
  let wH := swapHeldW w G
  let taken := take ⟨.var y,[]⟩ true false c wH
  have okTake : Ok c taken.2 := by
    rw [swapWasWhole_eq] at ok
    exact ok
  have okHand := swapTake_hand_ok okTake
  obtain ⟨o,b,ho,hb,hl,hr,hn,hfit,hcov,hs,hfull⟩ :=
    hand_said_before_core (w := wH) at_ (hand_full_ok okHand) okHand
  have he : taken.2 = (moveOut y false c (handMeta c wH y).2).2 := swapTake_state c wH y
  have okM : Ok c (moveOut y false c (handMeta c wH y).2).2 := he ▸ okTake
  have held : (handMeta c wH y).2.held = w.held ++ [G.v] :=
    handMeta_held (handMeta_ok okHand)
  have went := (tri_moveOut (c := c) (f := (handMeta c wH y).2.f)
    (H := w.held ++ [G.v]) (x := y) (over := false)).spec _ ⟨rfl,held⟩ okM
  have fEq : (swapWasWholeJ ⟨.var y,[]⟩ G c w).2.f = (moveOut y false c (handMeta c wH y).2).2.f := by
    rw [swapWasWhole_eq]; change taken.2.f = _; exact congrArg W.f he
  have Aeq : (swapWasWholeJ ⟨.var y,[]⟩ G c w).1.v = (hand y c wH).1.v := by
    rw [swapWasWhole_eq]; exact swapTake_value c wH y
  have offNew : Off y G.v.loans := went.2.2 G.v (by simp)
  have left := swapGhost_left hb
  have cov : Cov g ρ (swapGhost st o b) (swapWasWholeJ ⟨.var y,[]⟩ G c w).2.f := by
    rw [fEq]
    exact gone_cov hcov left (rule.lone o ho) at_.tab went.1 (fEq ▸ rule.aside o b ho hb)
  obtain ⟨typ,tab⟩ := swapGhost_typ_tab_core at_.typ at_.tab live.fine.mem ho (live.local_bound ho) hb
  have more : (swapWasWholeJ ⟨.var y,[]⟩ G c w).2.f.more = none := by
    rw [fEq]
    exact (tri_move_more_none (c := c) (x := y) (over := false)).spec _ trivial okM
  have oldGhost : Said g ρ (swapGhost st o b) b.val (handTy c y) (swapWasWholeJ ⟨.var y,[]⟩ G c w).1.v :=
    Ku.Event.said_after_move (Aeq.symm ▸ hs) left (rule.lone o ho) at_.tab rule.oldOff
  exact ⟨o,b,ho,hb,hl,hr,hn,hfit,⟨cov,typ,tab,More.none more⟩,swapGhost_live live hb,
    oldGhost,Aeq.symm ▸ hfull,Ku.Event.said_after_move newSaid left (rule.lone o ho) at_.tab offNew⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

def SwapRenameCoreRule (c : Cx) (g : Call) (ρ : Env) (st : St)
    (w : W) (y old : Nat) (was : Judge.Got) : Prop :=
  AtCore c g ρ st w.f → w.f.more = none →
  AtCore c g ρ st (swapWholeRenameJ y old was c w).2.f ∧
    (swapWholeRenameJ y old was c w).2.f.more = none

theorem swap_whole_set_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {w : W} {y o : Nat} {b : Obj}
    {v : Val} {G was : Judge.Got}
    (ho : ρ.lookup y = some o) (hb : st.objs[o]? = some b) (hl : b.live = true)
    (at_ : AtCore c g ρ (swapGhost st o b) w.f)
    (live : Live S g k ρ (swapGhost st o b) d)
    (more : w.f.more = none)
    (fit : Fits g.S false g.T v (g.S.ty k y))
    (ready : ScalarReady (g.S.ty k y) v)
    (world : g.S.ty k y = handTy c y)
    (said : Said g ρ (swapGhost st o b) v (handTy c y) G.v) (full : G.v.has = .full)
    (oldfit : Fits g.S false g.T b.val (handTy c y))
    (oldsaid : Said g ρ (swapGhost st o b) b.val (handTy c y) was.v)
    (oldOff : Off y was.v.loans)
    (dest : ExistingSlot c g ρ (swapGhost st o b) y d)
    (mine : g.mine y = true)
    (ok : Ok c (swapWholeGetsJ y G was c w).2)
    (aside : ∀ s, st.write {o := o} v = .ok s → Aside g ρ s (swapWholeGetsJ y G was c w).2.f) :
    ∃ s, st.write {o := o} v = .ok s ∧
      AtCore c g ρ s (swapWholeGetsJ y G was c w).2.f ∧
      Live S g k ρ s d ∧ Said g ρ s b.val (handTy c y) was.v := by
  let ghost := swapGhost st o b
  let wH := swapHeldW w was
  have ok' : Ok c (gets y G c wH).2 := by rw [swapWholeGets_eq] at ok; exact ok
  have feq : (swapWholeGetsJ y G was c w).2.f = (gets y G c wH).2.f := by rw [swapWholeGets_eq]
  have aside' : ∀ s, Base.set ghost ρ y v = .ok (s,ρ) → Aside g ρ s (gets y G c wH).2.f := by
    intro s hs
    unfold ghost at hs; rw [swapGhost_set ho hb hl] at hs
    obtain ⟨s',hw,he⟩ := Got.bind_ok hs
    cases he
    rw [← feq]; exact aside s hw
  obtain ⟨s,hw⟩ := read_write_exists (swapGhost_read hb hl) v
  have machine : st.write {o := o} v = .ok s := (swapGhost_write hb hl).symm ▸ hw
  have setOk : Base.set ghost ρ y v = .ok (s,ρ) := by
    unfold ghost; rw [swapGhost_set ho hb hl,machine]; rfl
  have hset := existing_set_core (w := wH) at_ live fit ready world said full (dest.base live mine) ok' aside'
  rw [setOk] at hset
  obtain ⟨_,_,after,later⟩ := hset
  have wr : Wr c g ρ ghost {o := o} v s {loc := .var y} (handTy c y) := by
    refine ⟨live.fine.mem,hw,whole_write_lasts hw (dest.arena o ho),
      ?_,world ▸ fit,variable_way ho,at_.tab,dest.apart,?_⟩
    · simpa [tyAt,handTy] using (at_.typ.vars y o ho).1
    · intro h; rw [(at_.typ.vars y o ho).2] at h; cases h
  have hm : (gets y G c wH).2.f.more = none := by
    rw [gets_more_fact ok']; unfold getsMore; split <;> simp [wH,swapHeldW,more]
  have oldAfter := said_after_write wr oldfit oldsaid (off_free oldOff)
  exact ⟨s,machine,feq.symm ▸ after,later,oldAfter⟩

theorem swap_bind_whole_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {y old : Nat} {w : W}
    {u : Val} {was : Judge.Got}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (more : w.f.more = none)
    (fit : Fits g.S false g.T u (g.S.ty k old))
    (ready : ScalarReady (g.S.ty k old) u)
    (world : g.S.ty k old = handTy c old)
    (said : Said g ρ st u (handTy c old) was.v) (full : was.v.has = .full)
    (rule : AssignDeadRule c g k ρ st w old u (swapWholeOld y old was) d)
    (ok : Ok c (swapBindJ old was (some y) c w).2) :
    Safe (Base.set st ρ old u) fun (s,r) =>
      ∃ g', Grown g g' ∧ s.var r old = .ok u ∧
        AtCore c g' r s (swapBindJ old was (some y) c w).2.f ∧
        Live S g' k r s d := by
  rw [swapBind_whole] at ok ⊢
  have hm : (gets old (swapWholeOld y old was) c w).2.f.more = none := by
    rw [gets_more_fact ok]; unfold getsMore; split <;> simp [more]
  exact (assign_core (G := swapWholeOld y old was) at_ live fit ready world said full rule ok).map
    fun (s,r) ⟨g',grow,read,after,hl⟩ => ⟨g',grow,read,after,hl⟩

theorem swap_whole_old_ready_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {f : Fact}
    {y old o : Nat} {b : Obj}
    (at_ : AtCore c g ρ st f) (live : Live S g k ρ st d)
    (ho : ρ.lookup y = some o) (hb : st.objs[o]? = some b) (hl : b.live = true)
    (ty : g.S.ty k old = handTy c y) :
    ScalarReady (g.S.ty k old) b.val := by
  rw [ty]
  change ScalarReady (c.f.types.getD y .void) b.val
  rw [← (at_.typ.vars y o ho).1]
  exact settled_iff_objects.mp live.settled y o b ho hb hl

theorem hand_scalar_ready_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st s : St} {d : List Nat} {f : Fact}
    {x : Nat} {v : Val} {own : Bool}
    (at_ : AtCore c g ρ st f) (live : Live S g k ρ st d)
    (h : st.hand ρ x own = .ok (v,s)) :
    ScalarReady (handTy c x) v := by
  have hr := hand_read_value h
  intro ht hj
  unfold St.var at hr
  obtain ⟨o,ho,hr⟩ := Got.bind_ok hr
  have ho' := env_ok ho
  have hty : (g.T o).ty = handTy c x := (at_.typ.vars x o ho').1
  exact live.settled x o ho' (hty.symm ▸ ht) (hj ▸ hand_read_value h)

structure SwapWholeCoreSide (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St)
    (w : W) (d : List Nat) (y old o : Nat) (b : Obj) (v : Val) (G was : Judge.Got) : Prop where
  rename : SwapRenameCoreRule c g ρ (swapGhost st o b) w y old was
  dest : ExistingSlot c g ρ (swapGhost st o b) y d
  aside : ∀ s, st.write {o := o} v = .ok s → Aside g ρ s (swapReplacedW c w y old G was).f
  oldTy : g.S.ty k old = handTy c y
  oldWorld : g.S.ty k old = handTy c old
  assign : ∀ s, st.write {o := o} v = .ok s →
    AssignDeadRule c g k ρ s (swapReplacedW c w y old G was) old b.val (swapWholeOld y old was) d

theorem swap_whole_after_read_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {w : W} {y old o : Nat}
    {v u : Val} {G : Judge.Got}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (ho : ρ.lookup y = some o) (read : st.var ρ y = .ok u)
    (mine : g.mine y = true)
    (fit : Fits g.S false g.T v (handTy c y))
    (ready : ScalarReady (handTy c y) v)
    (said : Said g ρ st v (handTy c y) G.v) (full : G.v.has = .full)
    (gr : SwapGhostRule c g ρ st w y G)
    (okWas : Ok c (swapWasWholeJ ⟨.var y,[]⟩ G c w).2)
    (okGet : let taken := swapWasWholeJ ⟨.var y,[]⟩ G c w
      Ok c (swapReplacedW c taken.2 y old G taken.1))
    (okBind : let taken := swapWasWholeJ ⟨.var y,[]⟩ G c w
      Ok c (swapWholeBoundW c taken.2 y old G taken.1))
    (side : ∀ b, st.objs[o]? = some b →
      AtCore c g ρ (swapGhost st o b) (swapWasWholeJ ⟨.var y,[]⟩ G c w).2.f →
      Live S g k ρ (swapGhost st o b) d →
      Fits g.S false g.T b.val (handTy c y) →
      Said g ρ (swapGhost st o b) b.val (handTy c y) (swapWasWholeJ ⟨.var y,[]⟩ G c w).1.v →
      Said g ρ (swapGhost st o b) v (handTy c y) G.v →
      SwapWholeCoreSide c g k ρ st (swapWasWholeJ ⟨.var y,[]⟩ G c w).2 d y old o b v G
        (swapWasWholeJ ⟨.var y,[]⟩ G c w).1) :
    Safe (do let s ← st.write {o := o} v; Base.set s ρ old u) fun (s,r) =>
      ∃ g', Grown g g' ∧ s.var r old = .ok u ∧
        AtCore c g' r s (swapWholeBoundW c (swapWasWholeJ ⟨.var y,[]⟩ G c w).2
          y old G (swapWasWholeJ ⟨.var y,[]⟩ G c w).1).f ∧ Live S g' k r s d := by
  obtain ⟨o',b,ho',hb,hl,oldRead,oldNe,ofit,ghostAt,ghostLive,oldSaid,oldFull,newSaid⟩ :=
    swap_whole_ghost_core (S := S) (c := c) (g := g) (k := k) (ρ := ρ) (st := st)
      (d := d) (w := w) (y := y) (v := v) (G := G) (t := handTy c y) at_ live said gr okWas
  have ff := swap_whole_more_none okWas
  have off := gr.oldOff
  rw [ho] at ho'; have heo := Option.some.inj ho'; subst o'
  rw [read] at oldRead; have hev := Base.Got.ok.inj oldRead; subst u
  generalize eWas : swapWasWholeJ ⟨.var y,[]⟩ G c w = was at ghostAt oldSaid oldFull okGet okBind side ff off ⊢
  let ss := side b hb ghostAt ghostLive ofit oldSaid newSaid
  have fmore : was.2.f.more = none := ff
  obtain ⟨renameAt,renameMore⟩ := ss.rename ghostAt fmore
  have world : g.S.ty k y = handTy c y := by
    rw [← (live.fine.env y o ho).2.1]; exact (at_.typ.vars y o ho).1
  have oldReady : ScalarReady (g.S.ty k old) b.val :=
    swap_whole_old_ready_core at_ live ho hb hl ss.oldTy
  obtain ⟨s,write,after,later,carried⟩ := swap_whole_set_core (S := S) (c := c) (g := g) (k := k) (ρ := ρ) (st := st)
    (d := d) (w := swapRenamedW c was.2 y old was.1) (y := y) (o := o) (b := b)
    (v := v) (G := G) (was := was.1) ho hb hl renameAt ghostLive renameMore
    (world.symm ▸ fit) (world.symm ▸ ready) world newSaid full ofit oldSaid off ss.dest mine okGet ss.aside
  have more' : (swapReplacedW c was.2 y old G was.1).f.more = none :=
    swap_whole_gets_more_none renameMore okGet
  simp only [write,bind,Got.bind]
  exact swap_bind_whole_core (S := S) (c := c) (g := g) (k := k) (ρ := ρ) (st := s)
    (d := d) (y := y) (old := old) (w := swapReplacedW c was.2 y old G was.1)
    (u := b.val) (was := was.1) after later more' (ss.oldTy.symm ▸ ofit) oldReady ss.oldWorld
    ((ss.oldTy.symm.trans ss.oldWorld) ▸ carried) oldFull (ss.assign s write) okBind

theorem swap_whole_event_core {pr : Prog} {rest : Rest} {fuel k i x old y : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .swap old ⟨.var y,[]⟩ x)
    (fresh : e.anew = false)
    (hj : ((M.cx k).f.evs.getD i default).what = .swap old ⟨.var y,[]⟩ x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (agree : pr.solo k x = (M.cx k).D.own (handTy (M.cx k) x))
    (move : pr.solo k x = true → HandMoveRule (M.cx k) g ρ st (reset w i) x)
    (okHand : Ok (M.cx k) (swapHandW (M.cx k) (reset w i) x).2)
    (mine : (M.cx k).f.mine.getD y true = true)
    (arena : arenaTy (M.cx k).D (swapThereW (M.cx k) (reset w i) x ⟨.var y,[]⟩).1.ty = false)
    (sameTy : handTy (M.cx k) x = handTy (M.cx k) y)
    (typeRead : ReadType (M.cx k) g ρ ⟨.var y,[]⟩ (handTy (M.cx k) y) false)
    (okThere : Ok (M.cx k) (swapThereW (M.cx k) (reset w i) x ⟨.var y,[]⟩).2)
    (okWas : Ok (M.cx k) (swapWasWholeW (M.cx k) (reset w i) x y).2)
    (ghostRule : ∀ s0 s v u a, st.hand ρ x (pr.solo k x) = .ok (v,s0) → readP s0 ρ ⟨.var y,[]⟩ = .ok (a,s,u) → AtCore (M.cx k) g ρ s (swapThereW (M.cx k) (reset w i) x ⟨.var y,[]⟩).2.f →
      Live M.S g k ρ s (M.dead k i) →
      SwapGhostRule (M.cx k) g ρ s (swapThereW (M.cx k) (reset w i) x ⟨.var y,[]⟩).2 y
        (swapHandW (M.cx k) (reset w i) x).1)
    (okGet : Ok (M.cx k) (swapReplacedW (M.cx k) (swapWasWholeW (M.cx k) (reset w i) x y).2
      y old (swapHandW (M.cx k) (reset w i) x).1 (swapWasWholeW (M.cx k) (reset w i) x y).1))
    (okBind : Ok (M.cx k) (swapMidWholeW (M.cx k) (reset w i) old x y))
    (side : ∀ s0 s o b v u, st.hand ρ x (pr.solo k x) = .ok (v,s0) →
      readP s0 ρ ⟨.var y,[]⟩ = .ok ({o := o},s,u) → ρ.lookup y = some o → s.objs[o]? = some b →
      AtCore (M.cx k) g ρ (swapGhost s o b) (swapWasWholeW (M.cx k) (reset w i) x y).2.f →
      Live M.S g k ρ (swapGhost s o b) (M.dead k i) →
      Fits g.S false g.T v (handTy (M.cx k) y) → Fits g.S false g.T b.val (handTy (M.cx k) y) →
      Said g ρ (swapGhost s o b) v (handTy (M.cx k) y) (swapHandW (M.cx k) (reset w i) x).1.v →
      Said g ρ (swapGhost s o b) b.val (handTy (M.cx k) y) (swapWasWholeW (M.cx k) (reset w i) x y).1.v →
      SwapWholeCoreSide (M.cx k) g k ρ s (swapWasWholeW (M.cx k) (reset w i) x y).2
        (M.dead k i) y old o b v (swapHandW (M.cx k) (reset w i) x).1 (swapWasWholeW (M.cx k) (reset w i) x y).1)
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (swapMidWholeW (M.cx k) (reset w i) old x y)).2)
    (clean : ∀ g' r s, Grown g g' →
      AtCore (M.cx k) g' r s (swapMidWholeW (M.cx k) (reset w i) old x y).f →
      Live M.S g' k r s (M.dead k i) →
      CoreCleanRule M.S (M.cx k) k rest g' r s (swapMidWholeW (M.cx k) (reset w i) old x y) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ r, CoreGuardRule (M.cx k) r e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ r, CoreSelectedRule (M.cx k) i w r e)
    (edge : ∀ r, CoreEdgeRule M rest k i w g r) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [Ku.Event.swap_machine hf he hw fresh]
  refine Safe.bind (hand_live_core (w := reset w i) h live agree okHand move) fun (v,s) hh hs => ?_
  obtain ⟨hat,hlive,hsaid,hfull,hfit,hne⟩ := hs
  dsimp only
  rw [swap_machine_read]
  let c := M.cx k
  let G := (swapHandW c (reset w i) x).1
  let was := swapWasWholeW c (reset w i) x y
  refine Safe.bind (swap_read_prefix_core hat hlive (.inl (by simp)) typeRead okThere) fun (a,s',u) hr ⟨same,hat',hlive',found,read,hnone,atNone,ty,oldfit⟩ => ?_
  obtain ⟨o,ho⟩ := typeRead.1
  obtain ⟨rfl,rfl,oldRead⟩ := readP_var_success ho hr
  have nb : u.isNone = false := by cases u <;> first | rfl | exact (hnone rfl).elim
  simp only [nb,Bool.false_eq_true,ite_false]
  let gr := ghostRule s' s' v u {o := o} hh hr hat' hlive'
  have mine' : g.mine y = true := (hat'.typ.mine y).trans mine
  have newReady : ScalarReady (handTy c y) v := sameTy ▸ hand_scalar_ready_core h live hh
  have wr := swap_whole_after_read_core (S := M.S) (c := c) (g := g) (k := k) (ρ := ρ) (st := s')
    (d := M.dead k i) (w := (swapThereW c (reset w i) x ⟨.var y,[]⟩).2)
    (y := y) (old := old) (o := o) (v := v) (u := u) (G := G)
    hat' hlive' ho oldRead mine' (sameTy ▸ hfit) newReady (sameTy ▸ Ku.Event.same_said same hsaid) hfull gr
    okWas okGet okBind (fun b hb ha hl oldFit oldSaid newSaid => side s' s' o b v u hh hr ho hb ha hl (sameTy ▸ hfit) oldFit newSaid oldSaid)
  refine Safe.bind wr fun (sFinal,rFinal) hset ⟨g',grow,_,after',hliveFinal⟩ => ?_
  have eq := swap_after_whole hj gone mine arena
  exact done_core_live_dead grow after' hliveFinal okClean (clean g' rFinal sFinal grow after' hliveFinal)
    (congrArg W.f eq).symm dead (guard rFinal) (selected rFinal) (edge rFinal)
    (by intro p hn; rw [hw] at hn; cases hn)

structure OtherSwapSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  old : Nat
  p : Place
  t : Ty
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .swap old p x
  fresh : e.anew = false
  hj : ((B.M.cx k).f.evs.getD i default).what = .swap old p x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  agree : pr.solo k x = (B.M.cx k).D.own (handTy (B.M.cx k) x)
  move : pr.solo k x = true → HandMoveRule (B.M.cx k) g ρ st (reset w i) x
  okHand : Ok (B.M.cx k) (swapHandW (B.M.cx k) (reset w i) x).2
  other : swapWhole (B.M.cx k) p = none
  arena : arenaTy (B.M.cx k).D (swapThereW (B.M.cx k) (reset w i) x p).1.ty = false
  sameTy : handTy (B.M.cx k) x = t
  hP : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) → FindReady (B.M.cx k) g ρ s (swapHandW (B.M.cx k) (reset w i) x).2.f p
  typeRead : ReadType (B.M.cx k) g ρ p t false
  okThere : Ok (B.M.cx k) (swapThereW (B.M.cx k) (reset w i) x p).2
  okWas : Ok (B.M.cx k) (swapWasW (B.M.cx k) (reset w i) x p).2
  codes : ∀ a s0 s v u, st.hand ρ x (pr.solo k x) = .ok (v,s0) → readP s0 ρ p = .ok (a,s,u) → Found' g ρ s a (swapThereW (B.M.cx k) (reset w i) x p).1 t false →
        s.read a = .ok u →
        SwapOldCodes g ρ s u
          (gatherJ (swapThereW (B.M.cx k) (reset w i) x p).1.at_ ([],[]) (B.M.cx k)
            (swapThereW (B.M.cx k) (reset w i) x p).2).1
  gatherReady : ∀ a s0 s v u, st.hand ρ x (pr.solo k x) = .ok (v,s0) → readP s0 ρ p = .ok (a,s,u) → Found' g ρ s a (swapThereW (B.M.cx k) (reset w i) x p).1 t false →
        s.read a = .ok u → SwapGatherReady g ρ s (swapThereW (B.M.cx k) (reset w i) x p).2.f
          (swapThereW (B.M.cx k) (reset w i) x p).1 a u
  okWrite : Ok (B.M.cx k) (swapWritten (B.M.cx k) (swapThereW (B.M.cx k) (reset w i) x p).1
        (swapHandW (B.M.cx k) (reset w i) x).1 (swapWasW (B.M.cx k) (reset w i) x p).1 (swapWasW (B.M.cx k) (reset w i) x p).2)
  okStore : Ok (B.M.cx k) (swapStored (B.M.cx k) (swapThereW (B.M.cx k) (reset w i) x p).1
        (swapHandW (B.M.cx k) (reset w i) x).1 (swapWasW (B.M.cx k) (reset w i) x p).1 (swapWasW (B.M.cx k) (reset w i) x p).2)
  okMark : Ok (B.M.cx k) (swapMarked (B.M.cx k) (swapThereW (B.M.cx k) (reset w i) x p).1
        (swapHandW (B.M.cx k) (reset w i) x).1 (swapWasW (B.M.cx k) (reset w i) x p).1 (swapWasW (B.M.cx k) (reset w i) x p).2 old)
  okBind : Ok (B.M.cx k) (swapMidW (B.M.cx k) (reset w i) old x p)
  side : ∀ a s0 s v u, st.hand ρ x (pr.solo k x) = .ok (v,s0) → readP s0 ρ p = .ok (a,s,u) →
        s.read a = .ok u → Found' g ρ s a (swapThereW (B.M.cx k) (reset w i) x p).1 t false →
        AtCore (B.M.cx k) g ρ s (swapWasW (B.M.cx k) (reset w i) x p).2.f →
        Live B.M.S g k ρ s (B.M.dead k i) →
        Said g ρ s v t (swapHandW (B.M.cx k) (reset w i) x).1.v → Fits g.S false g.T v t →
        Said g ρ s u t (swapWasW (B.M.cx k) (reset w i) x p).1.v → Fits g.S false g.T u t →
        SwapOtherCoreSide (B.M.cx k) g k ρ s a (swapThereW (B.M.cx k) (reset w i) x p).1 t
          (B.M.dead k i) (swapWasW (B.M.cx k) (reset w i) x p).2
          (swapHandW (B.M.cx k) (reset w i) x).1 (swapWasW (B.M.cx k) (reset w i) x p).1 old v u
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (swapMidW (B.M.cx k) (reset w i) old x p)).2
  clean : ∀ g' r s, Grown g g' →
        AtCore (B.M.cx k) g' r s (swapMidW (B.M.cx k) (reset w i) old x p).f →
        Live B.M.S g' k r s (B.M.dead k i) →
        CoreCleanRule B.M.S (B.M.cx k) k rest g' r s (swapMidW (B.M.cx k) (reset w i) old x p) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : ∀ r, CoreGuardRule (B.M.cx k) r e (judgeAfter (B.M.cx k) i w).f
  selected : ∀ r, CoreSelectedRule (B.M.cx k) i w r e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem otherSwap_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : OtherSwapSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge : ∀ ρ', CoreEdgeRule B.M.toForm rest k i w g ρ' :=
    fun _ => scoped_core_edge ih ent scope site.facts site.next
  exact swap_other_event_core site.hf site.he site.hw site.fresh site.hj site.gone ha h.2.1 site.agree site.move site.okHand site.other site.arena site.sameTy site.hP site.typeRead site.okThere site.okWas site.codes site.gatherReady site.okWrite site.okStore site.okMark site.okBind site.side site.okClean site.clean site.dead site.guard site.selected edge

structure WholeSwapSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  old : Nat
  y : Nat
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .swap old ⟨.var y,[]⟩ x
  fresh : e.anew = false
  hj : ((B.M.cx k).f.evs.getD i default).what = .swap old ⟨.var y,[]⟩ x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  agree : pr.solo k x = (B.M.cx k).D.own (handTy (B.M.cx k) x)
  move : pr.solo k x = true → HandMoveRule (B.M.cx k) g ρ st (reset w i) x
  okHand : Ok (B.M.cx k) (swapHandW (B.M.cx k) (reset w i) x).2
  mine : (B.M.cx k).f.mine.getD y true = true
  arena : arenaTy (B.M.cx k).D (swapThereW (B.M.cx k) (reset w i) x ⟨.var y,[]⟩).1.ty = false
  sameTy : handTy (B.M.cx k) x = handTy (B.M.cx k) y
  typeRead : ReadType (B.M.cx k) g ρ ⟨.var y,[]⟩ (handTy (B.M.cx k) y) false
  okThere : Ok (B.M.cx k) (swapThereW (B.M.cx k) (reset w i) x ⟨.var y,[]⟩).2
  okWas : Ok (B.M.cx k) (swapWasWholeW (B.M.cx k) (reset w i) x y).2
  ghostRule : ∀ s0 s v u a, st.hand ρ x (pr.solo k x) = .ok (v,s0) → readP s0 ρ ⟨.var y,[]⟩ = .ok (a,s,u) → AtCore (B.M.cx k) g ρ s (swapThereW (B.M.cx k) (reset w i) x ⟨.var y,[]⟩).2.f →
        Live B.M.S g k ρ s (B.M.dead k i) →
        SwapGhostRule (B.M.cx k) g ρ s (swapThereW (B.M.cx k) (reset w i) x ⟨.var y,[]⟩).2 y
          (swapHandW (B.M.cx k) (reset w i) x).1
  okGet : Ok (B.M.cx k) (swapReplacedW (B.M.cx k) (swapWasWholeW (B.M.cx k) (reset w i) x y).2
        y old (swapHandW (B.M.cx k) (reset w i) x).1 (swapWasWholeW (B.M.cx k) (reset w i) x y).1)
  okBind : Ok (B.M.cx k) (swapMidWholeW (B.M.cx k) (reset w i) old x y)
  side : ∀ s0 s o b v u, st.hand ρ x (pr.solo k x) = .ok (v,s0) →
        readP s0 ρ ⟨.var y,[]⟩ = .ok ({o := o},s,u) → ρ.lookup y = some o → s.objs[o]? = some b →
        AtCore (B.M.cx k) g ρ (swapGhost s o b) (swapWasWholeW (B.M.cx k) (reset w i) x y).2.f →
        Live B.M.S g k ρ (swapGhost s o b) (B.M.dead k i) →
        Fits g.S false g.T v (handTy (B.M.cx k) y) → Fits g.S false g.T b.val (handTy (B.M.cx k) y) →
        Said g ρ (swapGhost s o b) v (handTy (B.M.cx k) y) (swapHandW (B.M.cx k) (reset w i) x).1.v →
        Said g ρ (swapGhost s o b) b.val (handTy (B.M.cx k) y) (swapWasWholeW (B.M.cx k) (reset w i) x y).1.v →
        SwapWholeCoreSide (B.M.cx k) g k ρ s (swapWasWholeW (B.M.cx k) (reset w i) x y).2
          (B.M.dead k i) y old o b v (swapHandW (B.M.cx k) (reset w i) x).1 (swapWasWholeW (B.M.cx k) (reset w i) x y).1
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (swapMidWholeW (B.M.cx k) (reset w i) old x y)).2
  clean : ∀ g' r s, Grown g g' →
        AtCore (B.M.cx k) g' r s (swapMidWholeW (B.M.cx k) (reset w i) old x y).f →
        Live B.M.S g' k r s (B.M.dead k i) →
        CoreCleanRule B.M.S (B.M.cx k) k rest g' r s (swapMidWholeW (B.M.cx k) (reset w i) old x y) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : ∀ r, CoreGuardRule (B.M.cx k) r e (judgeAfter (B.M.cx k) i w).f
  selected : ∀ r, CoreSelectedRule (B.M.cx k) i w r e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem wholeSwap_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : WholeSwapSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge : ∀ ρ', CoreEdgeRule B.M.toForm rest k i w g ρ' :=
    fun _ => scoped_core_edge ih ent scope site.facts site.next
  exact swap_whole_event_core site.hf site.he site.hw site.fresh site.hj site.gone ha h.2.1 site.agree site.move site.okHand site.mine site.arena site.sameTy site.typeRead site.okThere site.okWas site.ghostRule site.okGet site.okBind site.side site.okClean site.clean site.dead site.guard site.selected edge

inductive SwapSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) : Type
  | otherSwap : OtherSwapSite B pr rest k i ρ st g w → SwapSite B pr rest k i ρ st g w
  | wholeSwap : WholeSwapSite B pr rest k i ρ st g w → SwapSite B pr rest k i ρ st g w

theorem swap_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .swap (SwapSite B pr)) : B.Keeps pr .swap := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  cases site with
  | otherSwap site => exact otherSwap_induction ih ent scope h site
  | wholeSwap site => exact wholeSwap_induction ih ent scope h site

end Ku.Event.Revised
