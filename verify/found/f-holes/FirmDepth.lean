import Ku.EventMineApart
/-! # Two promises of F that cannot both be kept (`firm` did not say how deep)

    var g: [4]u8
    fn ss(s: [][]u8) { for q in s { print("{q.len} ") } }
    fn sh(p: &[..3][]u8) { ss(p[..]) }
    fn main() { var l: [..3][]u8 = []
     l.push(g[..])
     sh(&l) }

The judge takes it, and nothing goes wrong on the machine. In `sh`, `out p 1` is `l` and `out p 2` is the global variable `g`; and `p[..]` leads
into a list, so the judge notes `(out p 1, CELLS)` in `Sum.inner` (`firm-depth-examples.txt`, as printed by the judge itself). -/
namespace Ku.Event.Revised.FirmDepth
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event.Revised
set_option autoImplicit false

/-- **Whatever `firm` is chosen**: if one place behind a parameter is a global variable, and into another one there is a reference that a write may
turn into something else, then one of both promises is broken. -/
theorem no_firm {c : Cx} {g : Call} {ρ : Env} {y d d' m : Nat} {k : Ref} (h1 : g.outs y d k) (h2 : k.o < g.globs) (h3 : (.out y d', m) ∈ g.inner) :
    ¬ (Rely c g ρ ∧ ApartEntry c g) := fun ⟨r, a⟩ => a.noin y d' m (r.shown y d k h1 (.inl h2)).1 h3

/-- `sh`, when it begins: object 1 is `g`, object 2 is `l` of main, object 3 is `p`. -/
def types : Objs := { n := 4, of := fun o => match o with
  | 1 => ⟨.arr 4 .u8, false, false⟩ | 2 => ⟨.list 3 (.slice .u8 false), false, false⟩ | 3 => ⟨.lent (.list 3 (.slice .u8 false)) false, false, false⟩ | _ => ⟨.void, false, false⟩ }
/-- What the judge printed of `sh`. -/
def sum : Judge.Sum := { inner := [(.out 0 1, CELLS)], touch := [.out 0 1] }
def entry (S : World) (firm : Nat → Prop) : Call where
  start := 3
  globs := 2
  mine := fun _ => true
  hot := fun l => l = .out 0 1
  inner := sum.inner
  S := S
  T := types
  firm := firm
  outs := fun x d k => x = 0 ∧ (d = 1 ∧ k = ⟨2, [], false, none, 0, false⟩ ∨ d = 2 ∧ k = ⟨1, [], false, some (0, 4), 0, false⟩)
theorem sh_cannot_begin (S : World) (firm : Nat → Prop) (c : Cx) (ρ : Env) : ¬ (Rely c (entry S firm) ρ ∧ ApartEntry c (entry S firm)) :=
  no_firm (y := 0) (d := 2) (d' := 1) (m := CELLS) (k := ⟨1, [], false, some (0, 4), 0, false⟩) ⟨rfl, .inr ⟨rfl, rfl⟩⟩ (by show 1 < 2; decide) (by simp [entry, sum])
#print axioms sh_cannot_begin
end Ku.Event.Revised.FirmDepth
