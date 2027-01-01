import Ku.Put
/-! # `Rely.over` as it was: for every way to the place, and not only for the one that is written

    struct H { r: &u8, n: u8 }
    fn two(p: &mut H, q: &u8, z: &u8) { p.r = z
     print("{q.*} ") }
    fn main() { … two(&mut h, &h.n, &b) … }

The judge takes it, and nothing goes wrong on the machine (`entry-examples.txt`): what is written is `h.r`, and `q` leads to `h.n`. But `over` was
asked of each loan `q` with `q.loc = l`, so also of the whole of `h`, and from there on the way to `h.n` something is put that is neither a global
variable nor a text nor a node. Now it is asked only of what is `Listed`: of the ways in `Sum.writes`. -/
namespace Ku.Event.Revised.HoleOver
open Ku Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit false

/-- The field as it was. -/
def OldOver (c : Cx) (g : Call) (ρ : Env) : Prop :=
  ∀ l m, (l, m) ∈ c.said.stores → ∀ (q : Loan) (a : Base.At), q.loc = l → Way g ρ q false a.o a.way → ∀ y d k, g.hot (.out y d) → g.outs y d k → k.o = a.o → Over a.way k.way → l ≠ .out y d →
    ∀ r, Tells g ρ m r → Firm g r
/-- Object 1 is `h` of main, object 2 is `b` of main. -/
def types : Objs := { n := 3, of := fun o => match o with | 2 => ⟨.u8, false, false⟩ | _ => ⟨.struct 0 [], false, false⟩ }
def h (way : List Sel) : Ref := ⟨1, way, false, none, 0, false⟩
def b : Ref := ⟨2, [], false, none, 0, false⟩
def entry (S : World) : Call where
  start := 3
  globs := 1
  mine := fun _ => true
  hot := fun l => l = .out 0 1 ∨ l = .out 1 1
  inner := []
  S := S
  T := types
  firm := fun _ _ _ => False
  asks := fun _ => False
  outs := fun x d k => d = 1 ∧ (x = 0 ∧ k = h [] ∨ x = 1 ∧ k = h [.part 1] ∨ x = 2 ∧ k = b)

theorem two_cannot_begin {c : Cx} {S : World} {ρ : Env} (puts : (.out 0 1, { loc := .out 2 1 }) ∈ c.said.stores) : ¬ OldOver c (entry S) ρ := fun old => by
  have way : ∀ x k, (entry S).outs x 1 k → k.way = [] → k.s = none → (k.o = 1 ∨ k.o = 2) → Way (entry S) ρ { loc := .out x 1 } false k.o k.way := by
    intro x k hk e1 e2 e3
    refine ⟨k, types.of k.o |>.ty, [], .inl hk, rfl, by rw [List.append_nil], by simp [e2], ⟨_, by rw [e1]; rfl, by rw [e2]; rfl⟩, ?_⟩
    rcases e3 with e | e <;> rw [e] <;> rfl
  have firm := old _ _ puts { loc := .out 0 1 } ⟨1, [], none, none⟩ rfl (way 0 (h []) ⟨rfl, .inl ⟨rfl, rfl⟩⟩ rfl rfl (.inl rfl)) 1 1 (h [.part 1]) (.inr rfl) ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩ rfl
    ⟨[.part 1], .inl .nil⟩ (by simp) b ⟨way 2 b ⟨rfl, .inr (.inr ⟨rfl, rfl⟩)⟩ rfl rfl (.inr rfl), fun _ => rfl, fun _ _ h => by cases h⟩
  rcases firm.1 with h | h | h
  · exact absurd h (show ¬ (2 < 1) by decide)
  · cases h
  · cases h
#print axioms two_cannot_begin
end Ku.Event.Revised.HoleOver
