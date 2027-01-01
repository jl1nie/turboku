import Ku.EventCore
import Ku.Keep
/-! # Review of the common form of F

1. what `done_cov` asks for cannot be had as it is written (`guard_never`);
2. a form that does come from the induction hypothesis (`edge_of`);
3. with the weaker `Val'` (val-loans.patch) a node that is not filled yet has a place in `Cov` (`pending_val`). -/
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
/-! ## 1. The guard -/
/-- Nothing is there. -/
def nowhere : St := { objs := [], orc := [] }
/-- `done_cov` wants the guard for every state. For a condition on a number that lies in a variable there is none: where the
variable is not there, the number breaks. So of such an event the theorem says nothing. -/
theorem guard_never (ρ : Env) (e : Ev) (x : Nat) (l : List (Nat × Bool)) (h : e.by_ = .when l true (.at_ ⟨.var x, []⟩)) :
    ¬ ∀ s, GuardRule ρ s e := by
  intro g
  rcases g nowhere l true _ h with h1 | ⟨n, s, _, h2, _⟩
  · revert h1
    simp only [NumE.eval, St.place, Env.obj, bind]
    cases ρ.lookup x <;> simp [Got.bind, St.at_, St.read, St.obj, nowhere, bind]
  · revert h2
    simp only [NumE.eval, St.place, Env.obj, bind]
    cases ρ.lookup x <;> simp [Got.bind, St.at_, St.read, St.obj, nowhere, bind]
/-! ## 2. What goes from one event to the next -/
/-- All of it goes on, not `Cov` alone; of a fact, not of all that the judge has in its hands. -/
structure At (c : Cx) (g : Call) (ρ : Env) (st : St) (f : Fact) : Prop where
  cov : Cov g ρ st f
  typ : Typ c g ρ st
  tab : Ku.Cover.Tab c g ρ st
/-- Less is known, where ways meet. -/
theorem At.has (h : a.has b = true) (hs : a.vs.size = b.vs.size) (k : At c g ρ st b) : At c g ρ st a := ⟨cov_has h hs k.cov, k.typ, k.tab⟩
/-- The same call, with more objects: what a clean-up or a call inside leaves. -/
def Grown (g g' : Call) : Prop := ∃ T, g' = { g with T } ∧ Objs.le g.T T
/-- `F k i`: what the judge knows before event `i` of `k`. `Ret`: what a function leaves for who called it (G). -/
structure Form where
  cx : Nat → Cx
  F : Nat → Nat → Fact
  Ret : Nat → Call → Val → St → Prop
  /-- what is so for more objects is so for who knew fewer -/
  ret : Grown g g' → Ret k g' v st → Ret k g v st
variable (M : Form)
def Form.pre (k i : Nat) (ρ : Env) (st : St) : Prop := ∃ g, At (M.cx k) g ρ st (M.F k i)
/-- `Pre` and `Post` are two statements, so `Post` is told for each `g` that would do for `Pre`. -/
def Form.post (k i : Nat) (ρ : Env) (st : St) (v : Val) (st' : St) : Prop := ∀ g, At (M.cx k) g ρ st (M.F k i) → M.Ret k g v st'
/-- **The edge comes from the induction hypothesis**, for the edge that is taken and the fact that the judge has for it. Nothing is
asked of the event before, so there is no circle. -/
theorem edge_of {M : Form} {rest : Rest} {I : Theorems.Inv} (hI : I.does rest)
    (pre : ∀ k i ρ st, M.pre k i ρ st → I.Pre (.ev k i ρ) st) (post : ∀ k i ρ st v st', I.Post (.ev k i ρ) st v st' → M.post k i ρ st v st')
    (w : Grown g g') (h : At (M.cx k) g' ρ s f') (hs : (M.F k t).vs.size = f'.vs.size) (hh : (M.F k t).has f' = true) :
    Safe (rest (.ev k t ρ) s) fun (v, s') => M.Ret k g v s' := by
  have a := h.has hh hs
  have := hI (.ev k t ρ) s (pre k t ρ s ⟨g', a⟩)
  unfold Safe
  split at this <;> simp_all
  exact M.ret w (post k t ρ s _ _ this g' a)
/-! ## 3. A node that is not filled yet -/
/-- What the judge knows, but that `x` is good for nothing until it is filled. -/
def mask (x : Nat) (f : Fact) : Fact := { f with vs := f.vs.modify x fun v => { v with has := .bad "not filled yet" } }
/-- With the weaker `Val'`: nothing is asked of a value that is good for nothing, wherever its references lead. -/
theorem pending_val {A : VF} (h : A.has = .bad w) (hc : codesOf v = []) : Val' g ρ st v A :=
  ⟨fun e => by (rw [h] at e; cases e), fun e => by (rw [h] at e; cases e), fun n => absurd h (n w), fun k hk => by (rw [hc] at hk; cases hk),
    fun e => by rcases e with e | e <;> (rw [h] at e; cases e)⟩
#print axioms guard_never
#print axioms edge_of
#print axioms pending_val
end Ku.Event
