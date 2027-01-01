import Ku.EventIteratorShapeBoundary
import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

/-- Candidate extension of Shape for compiler-created iterator views.
Raw pointers have a check of their own (`pointerPartShape`). It does not change the established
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

/-- Lent to a pointer of the source: the place itself, or one of its elements. Nothing is asked of what lies there, because the value
says nothing of it (`Fits.raw`). -/
def PtrView (D : Defs) (t : Ty) (b : Bool) (as : View) : Prop :=
  as = .one ∧ b = false ∨ as = .some_ ∧ ∃ u, stepTy D (t,b) (.elem .any) = some (u,false)

def pointerPartShape (S : World) (k : Nat) (t : Ty) (p : Place) (as : View) : Bool := !S.bare && match t, Shape.place S k p with
  | .ptr _, some (u,b,_) => match as with
    | .one => !b
    | .some_ => match stepTy S.D (u,b) (.elem .any) with | some (_,false) => true | _ => false
    | _ => false
  | _, _ => false

theorem pointer_shape {S : World} {k : Nat} {p : Place} {t : Ty} {as : View} (check : pointerPartShape S k t p as = true) :
    ∃ u b m v, Shape.place S k p = some (u,b,m) ∧ PtrView S.D u b as ∧ t = .ptr v ∧ S.bare = false := by
  unfold pointerPartShape at check
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at check
  obtain ⟨nb,check⟩ := check
  split at check
  · rename_i v u b m eq
    refine ⟨u,b,m,v,eq,?_,rfl,nb⟩
    cases as <;> simp only [Bool.false_eq_true] at check
    · exact .inl ⟨rfl,by simpa using check⟩
    · refine .inr ⟨rfl,?_⟩
      split at check
      · rename_i u' e; exact ⟨u',e⟩
      · cases check
  · cases check

def partShapeExtended (S : World) (k : Nat) (t : Ty) (p : Part) : Bool :=
  Shape.part S k t p || match p with
    | .lend q wr as => iteratorPartShape S k t q wr as || pointerPartShape S k t q as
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

theorem shape_extended_iterator_iff (S : World) (k : Nat) (t : Ty) (p : Place) (wr : Bool) (as : View)
    (kind : as = .some_ ∨ as = .other ∨ as = .rest) :
    partShapeExtended S k t (.lend p wr as) = true ↔ iteratorPartShape S k t p wr as = true ∨ pointerPartShape S k t p as = true := by
  simp [partShapeExtended, iterator_lend_shape_false S k p t wr as kind]

end Ku.Event.Revised
