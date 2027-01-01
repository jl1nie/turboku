import Ku.EventPutElementHere
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

def elemPlace (p : Place) (i : Idx) : Place := {p with way := p.way ++ [.elem i]}

/-- For names=false, only the root is relevant to stepOn. -/
theorem stepOn_root_false {p q : Place} {k : Nat} {r : Found} {s : Step}
    (root : p.root = q.root) : stepOn p false k r s = stepOn q false k r s := by
  cases s with
  | part n => rfl
  | elem i => cases i <;> rfl
  | to => exact stepOn_root root (.inr rfl)
  | in_ j n raw => simp [stepOn]

theorem stepsOn_elem_prefix {c : Cx} {p q : Place} {w : List Step} {k : Nat}
    {r : Found} {i : Idx} (root : p.root = q.root) (notNear : i ≠ .near) :
    stepsOn p false k r (w ++ [.elem i]) c =
      (do let rr ← stepsOn q false k r w
          idx i
          pure (lastFound c rr)) c := by
  induction w generalizing k r with
  | nil =>
    cases i
    all_goals try contradiction
    all_goals funext st
    all_goals simp only [List.nil_append,stepsOn,stepOn,lastFound,bind,ReaderT.bind,StateT.bind,
      read,readThe,MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure]
    all_goals rfl
  | cons s w ih =>
    simp only [List.cons_append,stepsOn,bind,ReaderT.bind,StateT.bind]
    rw [stepOn_root_false root]
    funext st
    simp only [StateT.bind,bind]
    generalize he : stepOn q false k r s c st = z
    cases z with
    | mk r' st' =>
      try dsimp only
      exact congrFun (ih (k := k+1) (r := r')) st'

def IdxReady (f : Fact) : Idx → Prop
  | .var x sure => sure = false ∧ (f.vs.getD x {}).has = .full
  | .lit _ sure => sure = false
  | _ => True

theorem idx_ready_noop {c : Cx} {w : W} {i : Idx} (h : IdxReady w.f i) :
    idx i c w = ((),w) := by
  cases i with
  | any => rfl
  | last => rfl
  | near => rfl
  | lit n s => have hs : s = false := h; subst s; rfl
  | var x s =>
    obtain ⟨rfl,hfull⟩ := h
    unfold idx
    change ((usable x >>= fun _ => pure ()) c w) = _
    rw [show ((usable x >>= fun _ => pure ()) c w) = ((),(usable x c w).2) from rfl,usable_noop hfull]

theorem begun_elem_noop {c : Cx} {w : W} {p : Place} {i : Idx}
    (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full) :
    begun (elemPlace p i) c w = ((),w) ∧ begun p c w = ((),w) := by
  cases p with
  | mk root way =>
    cases root with
    | glob o => exact ⟨rfl,rfl⟩
    | var x =>
      cases way with
      | nil => exact ⟨usable_noop (full x rfl),rfl⟩
      | cons q l => exact ⟨usable_noop (full x rfl),usable_noop (full x rfl)⟩

theorem find_elem_eq {c : Cx} {w : W} {p : Place} {i : Idx}
    (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (ready : IdxReady w.f i) (notNear : i ≠ .near)
    (okPrefix : Ok c (find p false c w).2) :
    find (elemPlace p i) false c w =
      (lastFound c (find p false c w).1,(find p false c w).2) := by
  have hb := begun_elem_noop (c := c) (w := w) (p := p) (i := i) full
  unfold find at okPrefix ⊢
  simp only [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,
    read,readThe,MonadReaderOf.read,ReaderT.read,hb.1,hb.2] at okPrefix ⊢
  have eq := stepsOn_elem_prefix (c := c) (p := elemPlace p i) (q := p)
    (w := p.way) (k := 0) (r := {at_ := [{loc := rootLoc p.root,w := true}],ty := rootTy c p.root,via := [rootLoc p.root]})
    (i := i) rfl notNear
  simp only [elemPlace] at eq
  simp only [elemPlace]
  rw [eq]
  simp only [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
  generalize he : stepsOn p false 0 {at_ := [{loc := rootLoc p.root,w := true}],ty := rootTy c p.root,via := [rootLoc p.root]} p.way c w = z at okPrefix ⊢
  cases z with
  | mk r s' =>
    have hOk : Ok c s' := (forM_touch (c := c) (l := r.at_) (f := w.f)).mono s' okPrefix
    have hFact := (steps_f (c := c) (f := w.f) (p := p) (names := false) (k := 0)
      (r := {at_ := [{loc := rootLoc p.root,w := true}],ty := rootTy c p.root,via := [rootLoc p.root]}) (l := p.way)).spec w rfl (he.symm ▸ hOk)
    rw [he] at hFact
    have hidx : idx i c s' = ((),s') := idx_ready_noop (hFact.symm ▸ ready)
    dsimp only
    rw [hidx]
    simp only [touch_lastFound]
    generalize ht : (r.at_.forM fun a => touch a.loc) c s' = z
    cases z
    rfl

#print axioms stepOn_root_false
#print axioms stepsOn_elem_prefix
#print axioms idx_ready_noop
#print axioms find_elem_eq
end Ku.Event.Revised
