import Ku.EventLiveWrite
import Ku.EventCallBody
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- G's caller-frame condition. The actual selected callee and arguments are
fixed. Unlike Lasts, this permits killing nodes and the callee's own slots.
Cov/Typ/Tab of CallRule say nothing about an empty-but-live caller slot. -/
def KeepsCallerSlots (g : Call) (ρ : Env) (st s : St) : Prop :=
  ∀ x o b, g.mine x = true → ρ.lookup x = some o →
    st.objs[o]? = some b → b.live = true → ∃ b', s.objs[o]? = some b' ∧ b'.live = true

def CallFrameRule (rest : Rest) (g : Call) (ρ : Env) (st : St)
    (j : Nat) (vs : List Val) (vars : Env) : Prop :=
  ∀ v s, rest (.call j vs vars) st = .ok (v,s) → KeepsCallerSlots g ρ st s

theorem Live.call_frame {S : World} {g g' : Call} {k : Nat} {ρ : Env} {st s : St} {d : List Nat}
    (h : Live S g k ρ st d) (gr : Grown g g') (fine : Fine g'.S g'.T k ρ s)
    (asked : s.asked = st.asked) (small : s.small = st.small) (settled : Settled g' ρ s) (keeps : KeepsCallerSlots g ρ st s)
    (arenas : ArenasOk g'.S g'.T s) : Live S g' k ρ s d := by
  obtain ⟨U,rfl,le⟩ := gr
  refine ⟨h.toLiveBase.grown_same_env ⟨U,rfl,le⟩ fine asked small settled arenas,h.injective,?_⟩
  intro x o mx hd ho
  obtain ⟨b,hb,hl⟩ := h.alive x o mx hd ho
  exact keeps x o b mx ho hb hl

#print axioms Live.call_frame
end Ku.Event.Revised
