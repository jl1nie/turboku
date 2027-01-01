import Ku.EventSwapWholeBind
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Unlike a projected old value, a whole variable's scalar old value
already satisfies Live.Settled. No independent ScalarReady hypothesis
for this value is necessary. -/
theorem swap_whole_old_ready {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {f : Fact}
    {y old o : Nat} {b : Obj}
    (at_ : At c g ρ st f) (live : Live S g k ρ st d)
    (ho : ρ.lookup y = some o) (hb : st.objs[o]? = some b) (hl : b.live = true)
    (ty : g.S.ty k old = handTy c y) :
    ScalarReady (g.S.ty k old) b.val := by
  rw [ty]
  change ScalarReady (c.f.types.getD y .void) b.val
  rw [← (at_.typ.vars y o ho).1]
  exact settled_iff_objects.mp live.settled y o b ho hb hl

#print axioms swap_whole_old_ready
end Ku.Event.Revised
