import Ku.EventShapeIterator
import Ku.EventMakeShapeReady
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
  | .mark .. => (Mean.isMark S.D t).isSome && match Shape.fields S t with | some ts => partsShapeExtended S k ts l | none => false
  | .clo j xs => same t (.clo (S.params j) (S.ret j)) && (xs.all fun x => same (S.ty k x) (S.ty j x)) && l.all (partShapeExtended S k .u8)
  | .bare _ => false

theorem shape_make_extended_ready {g : Call} {k : Nat} {how : Make} {t : Ty} {ps : List Part}
    (ordinary : defOrdinary how) (shape : makeShapeExtended g.S k t how ps = true) :
    partsShapeExtended g.S k (makeTypes g.S t how ps) ps = true ∧ ∀ vs, vs.length = ps.length → MakeReady g how t (makeTypes g.S t how ps) vs := by
  cases how with
  | same =>
    cases ps with
    | nil => simp [makeShapeExtended] at shape
    | cons p ps =>
      cases ps with
      | nil =>
        simp only [makeTypes]
        refine ⟨by simpa [makeShapeExtended,partsShapeExtended] using shape,?_⟩
        intro vs len
        have l : vs.length = 1 := by simpa using len
        cases vs with
        | nil => simp at l
        | cons v vs =>
          cases vs with
          | nil => exact .same
          | cons => simp at l
      | cons => simp [makeShapeExtended] at shape
  | tup =>
    cases t <;> simp only [makeShapeExtended,Shape.fields,Shape.element] at shape <;> try contradiction
    case struct i a => exact ⟨shape,fun _ _ => .struct⟩
    case arr n u =>
      simp only [Bool.and_eq_true,beq_iff_eq] at shape
      exact ⟨by rw [← shape.1];exact parts_extended_repeat shape.2,fun _ _ => .array⟩
  | alt tag =>
    cases t <;> simp only [makeShapeExtended,Shape.variant] at shape <;> try contradiction
    case enum i a =>
      cases eq : (g.S.D.variants i a)[tag]? with
      | none => simp [eq] at shape
      | some ts => rw [eq] at shape; simp only [makeTypes,Shape.variant,eq,Option.getD_some]; exact ⟨shape,fun _ _ => .alt eq⟩
  | own j =>
    cases t <;> simp only [makeShapeExtended,Shape.fields,Bool.and_eq_true] at shape <;> try exact (Bool.noConfusion shape.2)
    case struct i a =>
      exact ⟨shape.2,fun _ _ => .own ⟨sameL_eq _ _ shape.1.1,shape.1.2⟩⟩
  | empty room slot =>
    cases t <;> simp only [makeShapeExtended,Shape.listed] at shape <;> try contradiction
    case list n u =>
      simp only [Bool.and_eq_true,beq_iff_eq] at shape
      obtain ⟨⟨rfl,all⟩,h⟩ := shape
      refine ⟨parts_extended_repeat all,?_⟩
      intro vs len
      refine .empty ?_
      constructor
      · intro empty
        cases ps with
        | nil => simpa [List.isEmpty,Bool.and_eq_true,beq_iff_eq] using h
        | cons p ps => simp [empty] at len
      · intro nonempty
        cases ps with
        | nil => have z : vs = [] := List.length_eq_zero_iff.mp (by simpa using len); exact (nonempty z).elim
        | cons p ps => simpa [List.isEmpty] using h
  | wrap tag =>
    cases t <;> simp only [makeShapeExtended,Shape.variant] at shape <;> try contradiction
    case enum i a =>
      cases h1 : (g.S.D.variants i a)[tag]? with
      | none => simp [h1] at shape
      | some us =>
        cases us with
        | nil => simp [h1] at shape
        | cons u us =>
          cases us with
          | cons => simp [h1] at shape
          | nil =>
            cases h2 : (g.S.D.variants i a)[1-tag]? with
            | none => simp [h1,h2] at shape
            | some ts =>
              cases ts with
              | cons => simp [h1,h2] at shape
              | nil =>
                cases ps with
                | nil => simp [h1,h2] at shape
                | cons p ps =>
                  cases ps with
                  | cons => simp [h1,h2] at shape
                  | nil =>
                    simp only [makeTypes,Shape.variant,h1,Option.getD_some]
                    refine ⟨by simpa [h1,h2,partsShapeExtended] using shape,?_⟩
                    intro vs len
                    have l : vs.length = 1 := by simpa using len
                    cases vs with
                    | nil => simp at l
                    | cons v vs =>
                      cases vs with
                      | nil => exact .wrap h1 h2
                      | cons => simp at l
  | clo => cases ordinary
  | mark => cases ordinary
  | bare => simp [makeShapeExtended] at shape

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
example : evShapeExtended iteratorTestWorld 0 (.def_ 3 .same [.lend ⟨.var 0,[]⟩ false .some_]) = some "def" := rfl
example : evShapeExtended iteratorTestWorld 0 (.def_ 4 .same [.lend ⟨.var 0,[]⟩ false .some_]) = some "def" := rfl

#print axioms ev_shape_extended_old
#print axioms make_shape_extended_old
#print axioms shape_make_extended_ready
#print axioms parts_extended_repeat
end Ku.Event.Revised
