import Ku.EventPastAroundOther
import Ku.EventIteratorShapeBoundary
import Ku.EventPastDefLendSome
import Ku.EventRestReady
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

/-- Candidate extension of Shape for compiler-created iterator views.
It does not silently admit raw pointers or change the established
Shape checker. 'rest' is admitted only for an explicit element path;
the semantic parent-path obligation remains in E. -/
def iteratorPartShape (S : World) (k : Nat) (t : Ty) (p : Place) (wr : Bool) (as : View) : Bool :=
  match Shape.place S k p with
  | none => false
  | some (u,b,m) => (m || !wr) && match as with
    | .some_ => match stepTy S.D (u,b) (.elem .any) with
      | some (v,false) => same t (.lent v wr)
      | _ => false
    | .other => !b && same t (.lent u wr)
    | .rest => !b && (match p.way.getLast? with | some (.elem _) => true | _ => false) && same t (.slice u wr)
    | _ => false

def partShapeExtended (S : World) (k : Nat) (t : Ty) (p : Part) : Bool :=
  Shape.part S k t p || match p with
    | .lend q wr as => iteratorPartShape S k t q wr as
    | _ => false

theorem iterator_some_shape {S : World} {k : Nat} {p : Place} {wr : Bool} {t : Ty}
    (check : iteratorPartShape S k t p wr .some_ = true) :
    ∃ u b m v, Shape.place S k p = some (u,b,m) ∧
      stepTy S.D (u,b) (.elem .any) = some (v,false) ∧ (m || !wr) = true ∧
      t = .lent v wr := by
  unfold iteratorPartShape at check
  cases eq : Shape.place S k p with
  | none => simp [eq] at check
  | some q =>
    obtain ⟨u,b,m⟩ := q
    rw [eq] at check
    simp only [Bool.and_eq_true] at check
    cases step : stepTy S.D (u,b) (.elem .any) with
    | none => simp [step] at check
    | some v =>
      obtain ⟨v,b'⟩ := v
      cases b' with
      | true => simp [step] at check
      | false =>
        exact ⟨u,b,m,v,rfl,step,check.1,same_eq _ _ (by simpa [step] using check.2)⟩

theorem iterator_other_shape {S : World} {k : Nat} {p : Place} {wr : Bool} {t : Ty}
    (check : iteratorPartShape S k t p wr .other = true) :
    ∃ u m, Shape.place S k p = some (u,false,m) ∧ (m || !wr) = true ∧ t = .lent u wr := by
  unfold iteratorPartShape at check
  cases eq : Shape.place S k p with
  | none => simp [eq] at check
  | some q =>
    obtain ⟨u,b,m⟩ := q
    cases b <;> simp [eq] at check
    exact ⟨u,m,rfl,(by simpa using check.1),same_eq _ _ check.2⟩

theorem iterator_rest_shape {S : World} {k : Nat} {p : Place} {wr : Bool} {t : Ty}
    (check : iteratorPartShape S k t p wr .rest = true) :
    ∃ u m i, Shape.place S k p = some (u,false,m) ∧
      (m || !wr) = true ∧ p.way.getLast? = some (.elem i) ∧ t = .slice u wr := by
  unfold iteratorPartShape at check
  cases eq : Shape.place S k p with
  | none => simp [eq] at check
  | some q =>
    obtain ⟨u,b,m⟩ := q
    cases b <;> simp [eq] at check
    cases last : p.way.getLast? with
    | none => simp [last] at check
    | some s =>
      cases s <;> simp [last] at check
      case elem i => exact ⟨u,m,i,rfl,(by simpa using check.1),rfl,same_eq _ _ check.2⟩

/-- The new executable some_ clause supplies the actual element type
and mutability premises to the previously proved E/F part. -/
theorem dead_core_part_some_checked {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr : Bool} {t : Ty} {w : W} {prior : List Judge.Got}
    (path : .to ∉ p.way ∨ w.f.old = false)
    (check : iteratorPartShape S k t p wr .some_ = true)
    (rules : ∀ (g : Call) (st : St) u b m, Shape.place S k p = some (u,b,m) →
      AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p u b ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .some_) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr .some_) t d w prior := by
  obtain ⟨u,b,m,v,source,element,writable,rfl⟩ := iterator_some_shape check
  exact dead_core_part_lend_some_rule path source element writable (by rfl)
    (fun g st h live => rules g st u b m source h live)

theorem dead_core_part_other_checked {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr : Bool} {t : Ty} {w : W} {prior : List Judge.Got}
    (path : .to ∉ p.way ∨ w.f.old = false)
    (check : iteratorPartShape S k t p wr .other = true)
    (rules : ∀ g st u m, Shape.place S k p = some (u,false,m) →
      AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p u false ∧ OtherParentReady c g ρ st p (find p false c w).1 u ∧
      (∀ a s, st.place ρ p = .ok (a,s) → (g.T a.o).text = true → wr = false ∧ u = .u8) ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .other) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr .other) t d w prior := by
  obtain ⟨u,m,source,_,rfl⟩ := iterator_other_shape check
  refine dead_core_part_lend_other_rule path (fun g st h live => ?_)
  obtain ⟨ty,ready,text,nums⟩ := rules g st u m source h live
  exact ⟨ty,ready,text,by rfl,nums⟩

theorem dead_core_part_rest_checked {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr : Bool} {t : Ty} {w : W} {prior : List Judge.Got}
    (path : .to ∉ p.way ∨ w.f.old = false)
    (check : iteratorPartShape S k t p wr .rest = true)
    (rules : ∀ g st u m i, Shape.place S k p = some (u,false,m) →
      p.way.getLast? = some (.elem i) →
      AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p u false ∧ RestReady c g ρ st p (find p false c w).1 u wr ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .rest) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr .rest) t d w prior := by
  obtain ⟨u,m,i,source,_,last,rfl⟩ := iterator_rest_shape check
  exact dead_core_part_lend_rest_ready_rule path (fun g st h live => rules g st u m i source last h live)

theorem shape_extended_iterator_iff (S : World) (k : Nat) (t : Ty) (p : Place) (wr : Bool) (as : View)
    (kind : as = .some_ ∨ as = .other ∨ as = .rest) :
    partShapeExtended S k t (.lend p wr as) = true ↔ iteratorPartShape S k t p wr as = true := by
  simp [partShapeExtended, iterator_lend_shape_false S k p t wr as kind]

#print axioms shape_extended_iterator_iff
#print axioms dead_core_part_other_checked
#print axioms dead_core_part_rest_checked
#print axioms iterator_some_shape
#print axioms iterator_other_shape
#print axioms iterator_rest_shape
#print axioms dead_core_part_some_checked
end Ku.Event.Revised
