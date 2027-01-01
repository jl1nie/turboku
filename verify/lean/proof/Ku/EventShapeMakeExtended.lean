import Ku.EventShapeIterator
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

def partsShapeExtended (S : World) (k : Nat) : List Ty → List Part → Bool
  | [], [] => true
  | t :: r, p :: l => partShapeExtended S k t p && partsShapeExtended S k r l
  | _, _ => false

theorem parts_extended_repeat {S : World} {k : Nat} {u : Ty} {ps : List Part}
    (h : ps.all (partShapeExtended S k u) = true) :
    partsShapeExtended S k (List.replicate ps.length u) ps = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    simp only [List.length_cons,List.replicate_succ,partsShapeExtended,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

def makeShapeExtended (S : World) (k : Nat) (t : Ty) (how : Make) (l : List Part) : Bool := match how with
  | .same => match l with | [p] => partShapeExtended S k t p | _ => false
  | .tup => match Shape.fields S t, Shape.element t with | some ts, _ => partsShapeExtended S k ts l | none, some (n, u) => l.length == n && l.all (partShapeExtended S k u) | none, none => false
  | .empty room slot => match Shape.listed t with
    | some (n, u) => room == n && l.all (partShapeExtended S k .u8) &&
        (if l.isEmpty then S.D.numbers Defs.deep u && slot == Mean.shape S.D u
         else !S.D.numbers Defs.deep u)
    | none => false
  | .alt n => match Shape.variant S n t with | some ts => partsShapeExtended S k ts l | none => false
  | .wrap n => match Shape.variant S n t, Shape.variant S (1 - n) t, l with | some [u], some [], [p] => partShapeExtended S k u p | _, _, _ => false
  | .own j => (sameL (S.params j) [t] && S.D.isOwn t) && match Shape.fields S t with | some ts => partsShapeExtended S k ts l | none => false
  | .mark .. => (!S.bare && (Mean.isMark S.D t).isSome) && match Shape.fields S t with | some ts => partsShapeExtended S k ts l | none => false
  | .clo j xs => (!S.bare && same t (.clo (S.params j) (S.ret j))) && (xs.all fun x => same (S.ty k x) (S.ty j x)) && l.all (partShapeExtended S k .u8)
  | .bare _ => false

theorem part_shape_extended_old {S : World} {k : Nat} {t : Ty} {p : Part}
    (h : Shape.part S k t p = true) : partShapeExtended S k t p = true := by
  simp [partShapeExtended,h]

theorem parts_shape_extended_old {S : World} {k : Nat} {ts : List Ty} {ps : List Part}
    (h : Shape.parts S k ts ps = true) : partsShapeExtended S k ts ps = true := by
  induction ts generalizing ps with
  | nil => cases ps <;> simp_all [Shape.parts,partsShapeExtended]
  | cons t ts ih =>
    cases ps with
    | nil => simp [Shape.parts] at h
    | cons p ps =>
      simp only [Shape.parts,Bool.and_eq_true] at h
      simp only [partsShapeExtended,Bool.and_eq_true]; exact ⟨part_shape_extended_old h.1,ih h.2⟩

theorem all_shape_extended_old {S : World} {k : Nat} {t : Ty} {ps : List Part}
    (h : ps.all (Shape.part S k t) = true) : ps.all (partShapeExtended S k t) = true :=
  List.all_eq_true.mpr fun p hp => part_shape_extended_old (List.all_eq_true.mp h p hp)

theorem make_shape_extended_old {S : World} {k : Nat} {t : Ty} {how : Make} {ps : List Part}
    (h : Shape.make S k t how ps = true) : makeShapeExtended S k t how ps = true := by
  cases how <;> simp only [Shape.make,makeShapeExtended] at h ⊢
  all_goals
    repeat' first
      | (split at h <;> simp_all only [Bool.false_eq_true])
      | (split <;> simp_all only [Bool.false_eq_true])
    all_goals
      first
      | exact part_shape_extended_old h
      | exact parts_shape_extended_old h
      | exact all_shape_extended_old h
      | (simp only [Bool.and_eq_true,ite_true,ite_false] at h ⊢; exact ⟨h.1,all_shape_extended_old h.2⟩)
      | (simp only [Bool.and_eq_true,ite_true,ite_false] at h ⊢; exact ⟨h.1,parts_shape_extended_old h.2⟩)
      | (simp only [Bool.and_eq_true,ite_true,ite_false] at h ⊢; exact ⟨⟨h.1.1,all_shape_extended_old h.1.2⟩,h.2⟩)
      | exact h

-- The first event-level extension changes only the constructors that

-- contain Parts. All other events use the established checker unchanged.

def evShapeExtended (S : World) (k : Nat) : Do → Option String
  | .def_ x how ps => if makeShapeExtended S k (S.ty k x) how ps then none else some "def"
  | .open_ p names _ => if (Shape.place S k p).isSome &&
      names.all (fun (x,q) => partShapeExtended S k (S.ty k x) q) then none else some "open"
  | e => Shape.ev S k e

theorem ev_shape_extended_old {S : World} {k : Nat} {e : Do}
    (h : Shape.ev S k e = none) : evShapeExtended S k e = none := by
  cases e <;> try exact h
  case def_ x how ps =>
    simp [Shape.ev] at h
    simp [evShapeExtended,make_shape_extended_old h]
  case open_ p names apart =>
    simp [Shape.ev] at h
    simp only [evShapeExtended,h.1,Bool.true_and]
    have h' : names.all (fun (x,q) => partShapeExtended S k (S.ty k x) q) = true := by
      apply List.all_eq_true.mpr
      intro p hp
      exact part_shape_extended_old (h.2 p.1 p.2 hp)
    simp [h']

private def iteratorTestWorld : World :=
  { D := default, ty := fun _ x => match x with
      | 0 => .arr 4 .u8
      | 1 => .lent .u8 false
      | 2 => .slice .u8 false
      | 3 => .ptr .u8
      | _ => .bool
    params := fun _ => [], ret := fun _ => .void, globs := 0, glob := fun _ => .void }

-- Exact positive and negative checker regressions. This is not an

-- empirical corpus result and not a change to the production checker.

example : evShapeExtended iteratorTestWorld 0 (.def_ 1 .same [.lend ⟨.var 0,[]⟩ false .some_]) = none := rfl

example : evShapeExtended iteratorTestWorld 0 (.def_ 1 .same [.lend ⟨.var 0,[.elem (.lit 1 true)]⟩ false .other]) = none := rfl

example : evShapeExtended iteratorTestWorld 0 (.def_ 2 .same [.lend ⟨.var 0,[.elem (.lit 1 true)]⟩ false .rest]) = none := rfl

example : evShapeExtended iteratorTestWorld 0 (.def_ 3 .same [.lend ⟨.var 0,[]⟩ false .some_]) = none := rfl

example : evShapeExtended iteratorTestWorld 0 (.def_ 3 .same [.lend ⟨.var 0,[]⟩ true .one]) = none := rfl

example : evShapeExtended iteratorTestWorld 0 (.def_ 3 .same [.lend ⟨.var 0,[]⟩ false .cut]) = some "def" := rfl

example : evShapeExtended iteratorTestWorld 0 (.def_ 4 .same [.lend ⟨.var 0,[]⟩ false .some_]) = some "def" := rfl

end Ku.Event.Revised
