import Ku.Fits
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true

/-- A numerical list's physical slots are typed regardless of its
logical count. This explains the 4402 comparison stop: clearing
the count does not invalidate a previously captured numeric slot. -/
theorem numeric_list_physical_slot {S : World} {T : Objs}
    {l : List Val} {k room i : Nat} {t : Ty}
    (h : Fits S false T (.list l k) (.list room t))
    (numeric : S.D.numbers Defs.deep t = true) (bound : i < l.length) :
    ∃ v, (Val.list l k).sel (.idx i) = .ok v ∧ v ≠ .none ∧ Fits S false T v t := by
  cases h with
  | list hlen hcount hfit =>
    have get : l[i]? = some l[i] := List.getElem?_eq_getElem bound
    have fits := hfit i l[i] (.inr (.inr numeric)) get
    refine ⟨l[i],?_,fits.some,fits⟩
    unfold Val.sel nth
    rw [get]

/-- More generally any nonempty physical slot is typed even outside the
logical count. The lemma says nothing about a none slot. -/
theorem retained_list_slot {S : World} {T : Objs}
    {l : List Val} {k room i : Nat} {t : Ty} {v : Val}
    (h : Fits S false T (.list l k) (.list room t))
    (get : (Val.list l k).sel (.idx i) = .ok v) (present : v ≠ .none) :
    Fits S false T v t := by
  cases h with
  | list hlen hcount hfit =>
    apply hfit i v (.inl present)
    exact nth_ok get

#print axioms numeric_list_physical_slot
#print axioms retained_list_slot
end Ku.Cover
