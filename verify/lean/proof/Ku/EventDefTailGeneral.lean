import Ku.EventDefLiteralMore
import Ku.EventDefOrdinary
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def defLit (how : Make) (ps : List Part) : Option Int :=
  match how,ps with
  | .same,[.num (.lit n)] => some n
  | _,_ => none

def defFlagsJ (c : Cx) (x : Nat) (how : Make) (ps : List Part) : J Unit := do
  let n := defLit how ps
  if x < c.f.names.size then says x n
  else upd fun f => {f with lit := n.map (x, ·)}

def defNumsJ (x : Nat) (how : Make) (ps : List Part) (known : Num.State) : J Unit := do
  match how,ps with
  | .same,[.num n] => counts known x n
  | .same,[.take ⟨.var y,[]⟩ _] => countsAs known x y
  | .same,[.lend ⟨.var y,[.to]⟩ _ .all] => countsAs known x y
  | .same,[.text n] => counts known x (.lit n)
  | _,_ => pure ()

theorem defTail_split (c : Cx) (x : Nat) (how : Make) (ps : List Part) (known : Num.State) :
    defTail c x how ps known = (do defFlagsJ c x how ps; defNumsJ x how ps known) := by
  unfold defTail defFlagsJ defNumsJ defLit
  simp only [bind_assoc,judge_bind_ite,pure_bind]
  rfl

theorem defNums_only {c : Cx} {x : Nat} {how : Make} {ps : List Part} {known : Num.State} {w : W} :
    NumOnly w.f (defNumsJ x how ps known c w).2.f := by
  unfold defNumsJ
  split <;> first | exact counts_only | exact countsAs_only | rfl

theorem defFlags_at_more {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {x : Nat} {how : Make} {ps : List Part}
    (h : AtMore c g ρ st w.f)
    (lit : ∀ z, defLit how ps = some z → st.var ρ x = .ok (.int z)) :
    AtMore c g ρ st (defFlagsJ c x how ps c w).2.f := by
  unfold defFlagsJ
  split
  · rw [says_fact]
    exact ⟨says_at h.toAt lit,fun p hp => h.more p (by exact hp)⟩
  · exact ⟨⟨{h.cov with},h.typ,h.tab⟩,h.more⟩

/-- The ordinary def tail modifies only flags/lit and numeric facts.
I supplies the actual valuation for those numbers, not a post-Cov.
In particular More is unaffected for all four number-producing forms. -/
theorem defTail_at_more_general {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {x : Nat} {how : Make} {ps : List Part} {known : Num.State}
    (h : AtMore c g ρ st w.f)
    (lit : ∀ z, defLit how ps = some z → st.var ρ x = .ok (.int z))
    (nums : ∃ ν, numOf ρ st ν ∧ Num.Holds (defTail c x how ps known c w).2.f.nums ν) :
    AtMore c g ρ st (defTail c x how ps known c w).2.f := by
  rw [defTail_split] at nums ⊢
  let wf := (defFlagsJ c x how ps c w).2
  have hf := defFlags_at_more (w := w) h lit
  have hn : (defNumsJ x how ps known c wf).2.f =
      {wf.f with nums := (defNumsJ x how ps known c wf).2.f.nums} := defNums_only
  change AtMore c g ρ st (defNumsJ x how ps known c wf).2.f
  rw [hn]
  exact ⟨at_nums hf.toAt nums,hf.more⟩

#print axioms defTail_split
#print axioms defNums_only
#print axioms defTail_at_more_general
end Ku.Event.Revised
