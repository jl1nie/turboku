import Ku.EventRead
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def lentVal (a : Base.At) (s : St) (wr : Bool) : Val :=
  .ref a.o a.way wr a.s (match a.since with | some t => t | _ => s.now) false

theorem lend_one_machine (st : St) (ρ : Env) (p : Place) (wr : Bool) :
    Part.make st ρ none (.lend p wr .one) =
      (readP st ρ p).bind fun (a,s,_) => .ok (lentVal a s wr,s) := by
  unfold readP lentVal
  simp only [Part.make,St.find,bind,Got.bind]
  split <;> try rfl
  split <;> try rfl

theorem ref_fit_strict {S : World} {T : Objs} {o : Nat} {way : List Sel} {wr : Bool}
    {slice : Option (Nat × Nat)} {born : Nat} {node : Bool} {t : Ty}
    (h : Fit_ S T (.ref o way wr slice born node) t) : Fits S false T (.ref o way wr slice born node) t := by
  cases h with
  | lent ho ht hw hx => exact .lent ho ht hw hx
  | shared ho ht hn nb => exact .shared ho ht hn nb
  | slice ho ht hw hx => exact .slice ho ht hw hx
  | zero => exact .zero
  | raw ho ht nb => exact .raw ho ht nb

end Ku.Event.Revised
