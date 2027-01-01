import Ku.EventPastAssignSetup
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- The address partition, the mine-name injectivity already in Live,
and the variable type table exclude all other abstract locations from
a mine object's root. This includes the firm fallback of an out. -/
theorem mine_from_unique {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {d : List Nat}
    {x : Nat} {a b : Ref} {l : Loc}
    (ht : TypCore c g ρ st) (live : Live S g k ρ st d)
    (mine : g.mine x = true) (hfrom : From g ρ (.var x) a)
    (other : From g ρ l b) (same : b.o = a.o) : l = .var x := by
  have lookup : ρ.lookup x = some a.o := hfrom.1
  have local_ : g.start ≤ a.o := live.mine_after lookup mine
  have globBound := live.globals_le
  have node : (g.T a.o).node = false := (ht.vars x a.o lookup).2
  have text : (g.T a.o).text = false := (live.fine.env x a.o lookup).2.2
  cases l with
  | var y =>
    have hy : ρ.lookup y = some a.o := by rw [← same]; exact other.1
    by_cases my : g.mine y = true
    · exact congrArg Loc.var (live.inj y x a.o my mine hy lookup)
    · have before := live.locals y a.o hy
      simp only [Bool.not_eq_true] at my
      simp only [my,Bool.false_eq_true,ite_false] at before
      omega
  | glob n =>
    obtain ⟨eq,bound,_,_⟩ := other
    omega
  | text =>
    have ht' := other.1
    rw [same,text] at ht'
    cases ht'
  | node =>
    have hn := other.1
    rw [same,node] at hn
    cases hn
  | out y e =>
    rcases other with direct | ⟨_,_,firm⟩
    · have before := live.outs_before y e b direct
      omega
    · rcases firm.1 with global | isText | isNode
      · omega
      · rw [same,text] at isText; cases isText
      · rw [same,node] at isNode; cases isNode
  | raw => exact other.elim

/-- The two remaining caller-entry properties are independent of the
written variable or event. They belong to G, not a per-write Apart
assumption. -/
structure ApartEntry (c : Cx) (g : Call) : Prop where
  one : ∀ x d k k', c.exact (.out x d) = true → g.outs x d k → g.outs x d k' → k = k' ∧ d < 2
  noin : ∀ x d m, g.firm x → (.out x d, m) ∉ g.inner

theorem apart_mine {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {d : List Nat}
    {x : Nat} {es : List Nat} (ht : TypCore c g ρ st) (live : Live S g k ρ st d)
    (mine : g.mine x = true) (entry : ApartEntry c g) : Apart c g ρ {loc := .var x} es := by
  refine ⟨?_,?_,?_,entry.one,entry.noin,?_,?_⟩
  · intro y a my ha l b hb eq
    exact mine_from_unique ht live my ha hb eq
  · intro y a ha b hb eq
    have h := mine_from_unique ht live mine hb ha eq.symm
    exact h.symm
  · intro y a eq ha l b _ hb same
    cases eq
    exact mine_from_unique ht live mine ha hb same
  · intro h
    simp [mineOf,mine] at h
  · intro h
    simp [mineOf,mine] at h

#print axioms mine_from_unique
#print axioms apart_mine
end Ku.Event.Revised
