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

theorem hand_scalar_ready {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st s : St} {d : List Nat} {f : Fact}
    {x : Nat} {v : Val} {own : Bool}
    (at_ : At c g ρ st f) (live : Live S g k ρ st d)
    (h : st.hand ρ x own = .ok (v,s)) :
    ScalarReady (handTy c x) v := by
  have hr := hand_read_value h
  intro ht hj
  unfold St.var at hr
  obtain ⟨o,ho,hr⟩ := Got.bind_ok hr
  have ho' := env_ok ho
  have hty : (g.T o).ty = handTy c x := (at_.typ.vars x o ho').1
  exact live.settled x o ho' (hty.symm ▸ ht) (hj ▸ hand_read_value h)

#print axioms hand_read_value
#print axioms hand_scalar_ready
#print axioms swap_whole_old_ready
end Ku.Event.Revised
