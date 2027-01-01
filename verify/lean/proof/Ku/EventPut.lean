import Ku.EventDef
/-! F, put: the exact machine order and the covariance proof of the write suffix. -/
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem put_machine_anew {pr : Prog} {rest : Rest} {n k i x : Nat}
    {f : Fun} {e : Ev} {p : Place} {ρ : Env} {st : St}
    (hf : pr.funs[k]? = some f) (he : f.evs[i]? = some e)
    (hw : e.what = .put p x) :
    step pr rest n (.ev k i ρ) st = (do
      let (v, s) ← st.hand ρ x (pr.solo k x)
      s.kept pr ρ k p
      let (_, s) ← rest (.vars e.gone ρ) s
      let (a, s) ← s.place ρ p true
      let was := match s.read a with | .ok w => w | _ => .none
      onE rest k e (← (s.loses was).writeAnew e.anew a v) ρ) := by
  rw [step_ev hf he]
  simp only [evE, hw]
  rfl

theorem put_machine {pr : Prog} {rest : Rest} {n k i x : Nat}
    {f : Fun} {e : Ev} {p : Place} {ρ : Env} {st : St}
    (hf : pr.funs[k]? = some f) (he : f.evs[i]? = some e)
    (hw : e.what = .put p x)
    (fresh : e.anew = false) :
    step pr rest n (.ev k i ρ) st = (do
      let (v, s) ← st.hand ρ x (pr.solo k x)
      s.kept pr ρ k p
      let (_, s) ← rest (.vars e.gone ρ) s
      let (a, s) ← s.place ρ p true
      let was := match s.read a with | .ok w => w | _ => .none
      onE rest k e (← (s.loses was).write a v) ρ) := by
  rw [step_ev hf he]
  simp only [evE, hw, fresh, writeAnew_no]
  rfl

/-- The actual write after hand/cleanup/place: keep the proof of Cov
separate from the unproved composition of those earlier parts. -/
theorem put_write_cov {c : Cx} {g : Call} {ρ : Env} {st st' : St}
    {a : Base.At} {v : Val} {q : Loan} {tw : Ty} {L : List Loan}
    {A : VF} {f f1 f2 : Fact} {strong : Bool}
    (hc : Cov g ρ st f) (wr : Wr c g ρ st a v st' q tw)
    (rely : Rely c g ρ) (hq : q ∈ L)
    (hs : strong = true → L = [q] ∧ q.way = [])
    (hv : Said g ρ st v tw A) (full : A.has = .full)
    (act : Acts c L (turns g.S.D tw) f f1)
    (free : Free c q (turns g.S.D tw) A.loans)
    (store : Sto c L A strong f1 f2) (kept : Ku.Cover.Kept c q A)
    (was : ∃ v, st.read a = .ok v ∧ v ≠ .none)
    (aside : Aside g ρ st' f2) :
    Cov g ρ st' f2 :=
  put_cov hc wr rely hq hs hv full act free store kept was aside

#print axioms put_machine
#print axioms put_write_cov
end Ku.Event
