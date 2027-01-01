import Ku.Put
/-! # `Rely.tabs` and where somebody else may have led: more than what the tables say

    let b0: [2]u8 = [7, 8]
    var g: []u8
    var h: []u8
    fn put(p: &[]u8) { g = p.* }
    fn main() { h = b0[..]
     put(&h) … }

The judge takes it. Its tables say: `g` and `h` lead to `b0` as a whole; and `put` says of itself that it stores what `out 0 2` leads to in `g`.
When `put` begins, `p` leads to the global variable `h`, so by `Rely.shown` also somebody else may put there what the tables say: `firm 0 2 b0`. But
`firm` only had the place `b0`, and no way into it. So `From (.out 0 2)` took every reference into `b0` in which nothing turns into something else, also
`&b0[0]`, which no table tells. And `Rely.tabs` wants each of them in the table of `g`. So `put` could not begin: nobody could show `Rely` for it.

What was done: `Call.near` has the loans of the tables, with their ways, and `From` takes what one of them tells (`ByOther`). -/
namespace Ku.Event.Revised.HoleTabs
open Ku Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit false
/-- Object 3 is `b0`, 4 is `g`, 5 is `h`. -/
def types : Objs := { n := 6, of := fun o => if o < 4 then ⟨.arr 2 .u8, false, false⟩ else ⟨.slice .u8 false, false, false⟩ }
/-- **As it was read before (only by the place), a reference counts as led to that the table of `g` does not tell.** -/
theorem place_is_too_much {c : Cx} {g : Call} {ρ : Env} (globs : g.globs = 6) (T : g.T = types)
    (g_ : ∀ l ∈ (c.t.globs.getD 4 {}).loans, l.loc = .glob 3 ∧ l.way = []) :
    ∃ r, Spot g (.glob 3) r ∧ Firm g r ∧ ¬ ∃ l ∈ (c.t.globs.getD 4 {}).loans, Tells g ρ l r := by
  let r : Ref := ⟨3, [.idx 0], false, none, 0, false⟩
  have tr : g.T 3 = ⟨.arr 2 .u8, false, false⟩ := by rw [T]; rfl
  have plain : Plain g.S.D (g.T r.o).ty r := by
    rintro e (rfl | ⟨h, _⟩)
    · show marksOf _ (g.T 3).ty [.idx 0] = []; rw [tr]; rfl
    · cases h
  refine ⟨r, ⟨rfl, by omega⟩, ⟨.inl (by show 3 < _; omega), plain⟩, ?_⟩
  rintro ⟨l, hl, ⟨k0, t, r0, h1, _, h3, _, h5, h6⟩, _⟩
  obtain ⟨e1, e2⟩ := g_ l hl
  rw [e1] at h1
  obtain ⟨e3, _, e4, e5⟩ := h1
  have h3 : ([.idx 0] : List Sel) = k0.way ++ r0 := h3
  rw [e4, List.nil_append] at h3
  subst h3
  rw [e2] at h6
  exact h6
/-- **As it is read now, all of it is told**, when the loans of `h` are among those of `g`: the judge has them there, for it stores what `out 0 2` leads to. -/
theorem now_told {c : Cx} {g : Call} {ρ : Env} {l : Loc} {r : Ref} (near : ∀ a, g.near 0 2 a → a ∈ (c.t.globs.getD 5 {}).loans)
    (sub : ∀ a ∈ (c.t.globs.getD 5 {}).loans, a ∈ (c.t.globs.getD 4 {}).loans) (h : ByOther g 0 2 l r) :
    ∃ a ∈ (c.t.globs.getD 4 {}).loans, Tells g ρ a r :=
  have ⟨a, h1, _, h3⟩ := h; ⟨a, sub a (near a h1), tells_of_near h3⟩
#print axioms place_is_too_much
#print axioms now_told
end Ku.Event.Revised.HoleTabs
