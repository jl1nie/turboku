import Ku.EventSwapRoot
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def swapBindJ (old : Nat) (was : Judge.Got) (whole : Option Nat) : J Unit :=
  gets old { was with marks := if whole.any was.marks.contains then [old] else was.marks }

theorem swapBind_other (old : Nat) (was : Judge.Got) :
    swapBindJ old was none = gets old was := by
  cases was; rfl

/-- The actual non-whole swap binds the transported old value with
Base.set. Since the preceding write cleared More, gets can only keep
it empty or clear it again. New slots grow the type table as in C. -/
theorem swap_bind_old {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {old : Nat} {w : W}
    {u : Val} {was : Judge.Got}
    (at_ : AtMore c g ρ st w.f) (live : Live S g k ρ st d)
    (none : w.f.more = Option.none)
    (fit : Fits g.S false g.T u (g.S.ty k old))
    (ready : ScalarReady (g.S.ty k old) u)
    (world : g.S.ty k old = handTy c old)
    (said : Said g ρ st u (handTy c old) was.v) (full : was.v.has = .full)
    (rule : AssignDeadRule c g k ρ st w old u was d)
    (ok : Ok c (swapBindJ old was Option.none c w).2) :
    Safe (Base.set st ρ old u) fun (s,r) =>
      ∃ g', Grown g g' ∧ s.var r old = .ok u ∧
        AtMore c g' r s (swapBindJ old was Option.none c w).2.f ∧
        Live S g' k r s d := by
  rw [swapBind_other] at ok ⊢
  have hm : (gets old was c w).2.f.more = Option.none := by
    rw [gets_more_fact ok]
    unfold getsMore
    split <;> simp [none]
  exact (assign_dead at_.toAt live fit ready world said full rule ok).map
     fun (s,r) ⟨g',grow,read,after,hl⟩ => ⟨g',grow,read,AtMore.no_more after hm,hl⟩

#print axioms swapBind_other
#print axioms swap_bind_old
end Ku.Event.Revised
