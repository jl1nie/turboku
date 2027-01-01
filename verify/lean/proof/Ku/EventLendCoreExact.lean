import Ku.EventLendCore
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true
set_option maxHeartbeats 2000000

/-- Expose the actual suffix after find, including exactly the same
viewed loan list and ages/marks result as Judge.lend. -/
def lendCoreSuffix (p : Place) (w : Bool) (as : View) (r : Found) : J Judge.Got := do
  let r := viewed (← read).D as r
  r.at_.forM (lendAt (if w && as != .other && !false then .value else .read) r.by_)
  r.at_.forM insider
  let ms := (← get).f.marks
  let sure := match p.root, r.hops with | .var x, 1 => if r.nodes == 1 then ms.filterMap fun m => if m.sure.contains x then some m.var else none else [] | _, _ => []
  return { v := { has := .full, loans := r.at_.map fun l => {l with w := l.w && w, by_ := r.by_} }, young := ← ages r.via, sure, from_ := r.at_.map (·.loc) }

theorem lend_core_suffix_eq (p : Place) (w : Bool) (as : View) : lend p w false as = (find p false >>= lendCoreSuffix p w as) := rfl

theorem tri_lend_suffix_core {c : Cx} {f : Fact} {p : Place} {w : Bool} {as : View} {r : Found} :
    Tri c (fun w => w.f = f) (lendCoreSuffix p w as r) fun G w' => Lent f w'.f ∧
      (∀ l ∈ (viewed c.D as r).at_, Firmly c l) ∧ G.v.has = .full ∧ G.marks = [] ∧
      ∀ l ∈ (viewed c.D as r).at_, ∃ l' ∈ G.v.loans, l'.loc = l.loc ∧ l'.way = l.way := by
  unfold lendCoreSuffix
  refine by_read ?_
  have hw : ∀ r : Found, (if (w && as != .other && !false) = true then Hit.value else Hit.read) = if (w && as != .other) then .value else .read := fun _ => by simp
  refine tri_bind (Q := fun _ w' => (Lent f w'.f ∧ ∀ l ∈ (viewed c.D as r).at_, (Still l.loc → insides l.way = []))) ?_ fun _ => ?_
  · have T : Tri c (fun w' => Lent f w'.f) ((viewed c.D as r).at_.forM (lendAt (if (w && as != .other && !false) = true then .value else .read) (viewed c.D as r).by_)) fun _ w' => Lent f w'.f ∧ ∀ l ∈ (viewed c.D as r).at_, (Still l.loc → insides l.way = []) := by
      rw [hw r]; exact tri_forM fun l _ => tri_lendAt
    exact T.pre fun w h => by rw [h]; exact .refl
  · let p0 : Prop := (∀ l ∈ (viewed c.D as r).at_, (Still l.loc → insides l.way = []))
    have T : Tri c (fun w' => Lent f w'.f) ((viewed c.D as r).at_.forM insider) fun _ w' => Lent f w'.f ∧ ∀ l ∈ (viewed c.D as r).at_, (mineB c l.loc = false → ∀ m ∈ insides l.way, (l.loc, m) ∈ c.said.inner) := tri_forM fun l _ => tri_insider
    refine tri_bind ((tri_pull (p := p0) (P := fun w' => Lent f w'.f) T fun h => T.post (Q' := fun _ w' => (Lent f w'.f ∧ ∀ l ∈ (viewed c.D as r).at_, (mineB c l.loc = false → ∀ m ∈ insides l.way, (l.loc, m) ∈ c.said.inner)) ∧ p0) fun _ _ h' => ⟨h', h⟩).pre fun w h => ⟨h.1,h.2⟩) fun _ => ?_
    refine by_get fun w0 => ?_
    unfold ages
    refine tri_bind (Q := fun _ w' => w' = w0 ∧ (Lent f w'.f ∧ ∀ l ∈ (viewed c.D as r).at_, (mineB c l.loc = false → ∀ m ∈ insides l.way, (l.loc, m) ∈ c.said.inner)) ∧ p0) (by_read (by_get fun w1 => tri_pure fun w' h => h.2)) fun _ => tri_pure fun w' h => ?_
    obtain ⟨_, ⟨h1, h2⟩, h3⟩ := h
    exact ⟨h1, fun l hl => ⟨h3 l hl, h2 l hl⟩, rfl, rfl, fun l hl => ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, rfl, rfl⟩⟩

/-- The witness now is the actual result of the initial find at the
particular W, not merely an existential that satisfies Finds. -/
theorem lend_core_exact {c : Cx} {g : Call} {ρ : Env} {st : St} {z : W}
    {p : Place} {w : Bool} {as : View} {t : Ty} {b : Bool}
    (hb : Tab c g ρ st) (ht : TypCore c g ρ st) (hc : Cov g ρ st z.f)
    (hr : Rooted g ρ p.root) (hs : wayTy g.S.D (rootTy c p.root, false) p.way = some (t,b))
    (ready : .to ∉ p.way ∨ z.f.old = false) (hi : ∀ i, .elem i ∈ p.way → okIdx c i)
    (hu : ∀ x, p.root = .var x → (z.f.vs.getD x {}).has = .full) (ok : Ok c (lend p w false as false c z).2) :
    Lent z.f (lend p w false as false c z).2.f ∧
      Finds g ρ st p (find p false c z).1 t b ∧
      (∀ l ∈ (viewed c.D as (find p false c z).1).at_, Firmly c l) ∧
      (lend p w false as false c z).1.v.has = .full ∧ (lend p w false as false c z).1.marks = [] ∧
      ∀ l ∈ (viewed c.D as (find p false c z).1).at_, ∃ l' ∈ (lend p w false as false c z).1.v.loans, l'.loc = l.loc ∧ l'.way = l.way := by
  let r := (find p false c z).1
  let s := (find p false c z).2
  have htail := tri_lend_suffix_core (c := c) (f := z.f) (p := p) (w := w) (as := as) (r := r)
  have okTail : Ok c (lendCoreSuffix p w as r c s).2 := by rwa [lend_core_suffix_eq] at ok
  have hfind := ready.elim (fun noTo => tri_find_no_to hb ht hc hr hs noTo hi hu) (fun old => tri_find_before_reset hb ht hc hr hs old hi hu)
  obtain ⟨hf,found⟩ := hfind.spec z rfl (htail.mono s okTail)
  have out := htail.spec s hf okTail
  rw [lend_core_suffix_eq]
  exact ⟨out.1,found,out.2⟩

#print axioms tri_lend_suffix_core
#print axioms lend_core_exact
end Ku.Cover
