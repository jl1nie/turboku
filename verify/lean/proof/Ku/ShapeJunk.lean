import Ku.Fits
namespace Ku.Cover
open Ku.Base
set_option autoImplicit true

/-- The fold used for the shape of a tuple builds exactly its components. -/
theorem shape_fold_junk (zs : List Shp) :
    (zs.foldr Shp.cons Shp.nil).junk = .tup (zs.map Shp.junk) := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp [List.foldr, Shp.junk, ih]

def clipped (D : Defs) (d : Nat) (t : Ty) : Bool :=
  D.some_ (fun | .arr n _ | .list n _ => n > Mean.ROOM | _ => false) d t

/-- For a numerical type whose arrays are not clipped, machine junk has
every field of the declared type. The fuel is shared with Defs.numbers. -/
theorem numerical_shape_fits {S : World} {H : Bool} {T : Objs} (d : Nat) (t : Ty)
    (hn : S.D.numbers d t = true) (hc : clipped S.D d t = false) :
    Fits S H T (Mean.shapeAt S.D d t).junk t := by
  induction d generalizing t with
  | zero => simp [Defs.numbers] at hn
  | succ d ih =>
    cases t <;> simp [Defs.numbers, Ty.int] at hn
    all_goals try (exact .junk (by simp [Ty.int]); done)
    case arr n u =>
      simp [clipped, Defs.some_, Defs.inside] at hc
      rw [Mean.shapeAt, shape_fold_junk, List.map_replicate, Nat.min_eq_left hc.1]
      refine .arr (by simp) ?_
      intro v hv
      rw [(List.mem_replicate.mp hv).2]
      exact ih u hn hc.2
    case struct i a =>
      simp [clipped, Defs.some_, Defs.inside, List.any_eq_false] at hc
      rw [Mean.shapeAt, shape_fold_junk, List.map_map]
      refine .tup (by simp) ?_
      intro n v u hv ht
      rw [List.getElem?_map, ht] at hv
      simp at hv
      subst v
      exact ih u (hn u (List.mem_of_getElem? ht)) (hc u (List.mem_of_getElem? ht))

#print axioms numerical_shape_fits
end Ku.Cover
