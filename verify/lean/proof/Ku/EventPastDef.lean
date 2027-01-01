import Ku.EventPastControl
import Ku.EventPutWholeFacts
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

theorem def_says_core {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {y : Nat} {n : Option Int}
    (h : AtCore c g ρ st f) (known : ∀ z, n = some z → st.var ρ y = .ok (.int z)) :
    AtCore c g ρ st (sayFact c f y n) := by
  refine ⟨{h.cov with flags := ?_},h.typ,h.tab,h.more⟩
  intro x l hm
  unfold sayFact at hm
  dsimp only at hm
  cases n with
  | none => exact h.cov.flags x l (List.mem_filter.mp hm).1
  | some z =>
    have hv := known z rfl
    by_cases zero : z = 0
    · subst z
      simp only at hm
      rcases List.mem_cons.mp hm with he | he
      · cases he
        intro v he
        rw [hv] at he
        cases he; exact .inr rfl
      · exact h.cov.flags x l (List.mem_filter.mp he).1
    · have hm' : (x,l) ∈ (y,some ((List.range c.f.names.size).filter fun x => (f.vs.getD x {}).has == .full)) :: f.flags.filter (·.1 != y) := by
        cases z with
        | ofNat n => cases n <;> simp_all
        | negSucc n => exact hm
      have hm := hm'
      rcases List.mem_cons.mp hm with he | he
      · cases he
        intro n' hn _ x hx
        have full : (f.vs.getD x {}).has = .full := by simpa using (List.mem_filter.mp hx).2
        obtain ⟨o,b,ho,hb,hl⟩ := h.cov.there x full
        have hv' : st.var ρ x = .ok b.val := by simp [St.var,Env.obj,ho,St.read,St.obj,hb,hl,bind,Got.bind,Val.get]
        exact ⟨b.val,hv',(h.cov.vars x o b ho hb hl).full full⟩
      · exact h.cov.flags x l (List.mem_filter.mp he).1

end Ku.Event.Revised
