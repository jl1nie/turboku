import Ku.EventDefLend
import Ku.EventDefTakeFull
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The two actual tail phases of a one-reference lend, obtained by
specializing Judge.lend, without any Cov premise. -/
def lendOneRest (p : Place) (wr : Bool) (r : Found) : J Judge.Got := do
  r.at_.forM insider
  let ms := (← get).f.marks
  let sure := match p.root, r.hops with | .var x, 1 => if r.nodes == 1 then ms.filterMap fun m => if m.sure.contains x then some m.var else none else [] | _, _ => []
  return { v := { has := .full, loans := r.at_.map fun l => { l with w := l.w && wr, by_ := r.by_ } }, young := ← ages r.via, sure, from_ := r.at_.map (·.loc) }

def lendOneTail (p : Place) (wr : Bool) (r : Found) : J Judge.Got := do
  r.at_.forM (lendAt (if wr then .value else .read) r.by_)
  lendOneRest p wr r

theorem lend_one_split (p : Place) (wr : Bool) :
    lend p wr false .one = (find p false >>= lendOneTail p wr) := by
  cases wr <;> rfl

theorem lendOneRest_mono {c : Cx} {p : Place} {wr : Bool} {r : Found} :
    Tri c (fun _ => False) (lendOneRest p wr r) (fun _ _ => False) := by
  unfold lendOneRest
  have t : Tri c (fun w => Lent (default : Fact) w.f) (r.at_.forM insider) fun _ w =>
      Lent default w.f ∧ ∀ l ∈ r.at_, (mineB c l.loc = false → ∀ m ∈ insides l.way, (l.loc,m) ∈ c.said.inner) :=
    tri_forM fun l _ => tri_insider
  refine tri_bind (Q := fun _ _ => False) t.no fun _ => ?_
  refine by_get fun z => ?_
  have ta : Tri c (fun w => w = z ∧ False) (ages r.via) (fun _ _ => False) := by
    unfold ages
    refine by_read ?_
    refine by_get fun _ => ?_
    exact tri_pure fun _ h => h.2.2.elim
  exact tri_bind ta fun _ => tri_pure fun _ h => h.elim

theorem lendOneTail_mono {c : Cx} {p : Place} {wr : Bool} {r : Found} :
    Tri c (fun _ => False) (lendOneTail p wr r) (fun _ _ => False) := by
  unfold lendOneTail
  have t : Tri c (fun w => Lent (default : Fact) w.f)
      (r.at_.forM (lendAt (if wr then .value else .read) r.by_)) fun _ w =>
      Lent default w.f ∧ ∀ l ∈ r.at_, (Still l.loc → insides l.way = []) :=
    tri_forM fun l _ => tri_lendAt
  exact tri_bind (Q := fun _ _ => False) t.no fun _ => lendOneRest_mono

theorem find_begun_ok {c : Cx} {p : Place} {w : W} {names : Bool}
    (ok : Ok c (find p names c w).2) : Ok c (begun p c w).2 := by
  unfold find at ok
  have t : Tri c (fun _ => False) (do
      let c ← read
      let r ← stepsOn p names 0 { at_ := [{ loc := rootLoc p.root, w := true }], ty := rootTy c p.root, via := [rootLoc p.root] } p.way
      r.at_.forM fun a => touch a.loc
      return r) (fun _ _ => False) := by
    refine by_read ?_
    refine tri_bind (Q := fun _ _ => False) (steps_f (f := default)).no fun r => ?_
    exact tri_bind (Q := fun _ _ => False) (forM_touch (f := default)).no fun _ => tri_pure fun _ h => h.elim
  exact t.mono _ ok

theorem lend_one_root_full {c : Cx} {p : Place} {w : W} {wr : Bool} {x : Nat}
    (root : p.root = .var x) (ok : Ok c (lend p wr false .one false c w).2) :
    (w.f.vs.getD x {}).has = .full := by
  rw [lend_one_split] at ok
  have findOk : Ok c (find p false c w).2 := lendOneTail_mono.mono _ ok
  by_cases hway : p.way = []
  · obtain ⟨pr,pw⟩ := p
    dsimp only at root hway
    subst pr; subst pw
    have he := find_bare_var c w x
    have hFact := (find_f (c := c) (f := w.f) (p := ⟨.var x,[]⟩) (names := false)).spec w rfl findOk
    have tailOk : Ok c (lendOneTail ⟨.var x,[]⟩ wr (bareVar c x) c (find ⟨.var x,[]⟩ false c w).2).2 := by
      rw [← he]; exact ok
    have firstOk := (lendOneRest_mono (c := c) (p := ⟨.var x,[]⟩) (wr := wr) (r := bareVar c x)).mono _ tailOk
    change Ok c (lendAt (if wr then .value else .read) [] {loc := .var x,w := true} c (find ⟨.var x,[]⟩ false c w).2).2 at firstOk
    have actMono := tri_act (c := c) (a := {loc := .var x,w := true}) (by_ := []) (busy := none)
      (how := if wr then .value else .read) (F := fun _ => True) (G := fun _ => True) (fun _ _ _ => trivial)
    have actOk : Ok c (act {loc := .var x,w := true} (if wr then .value else .read) [] none c
      (usable x c (find ⟨.var x,[]⟩ false c w).2).2).2 := by
      simp only [lendAt,usableAt,lone,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure] at firstOk
      generalize hu : usable x c (find ⟨.var x,[]⟩ false c w).2 = u at firstOk ⊢
      obtain ⟨_,s⟩ := u
      dsimp only at firstOk ⊢
      generalize ha : act {loc := .var x,w := true} (if wr then .value else .read) [] none c s = a at firstOk ⊢
      cases a; exact firstOk
    have h := (tri_usable (c := c) (x := x) (P := fun u => u.f = w.f)).spec _ hFact (actMono.mono _ actOk)
    rw [h.1] at h; exact h.2
  · have okBegun := find_begun_ok findOk
    unfold begun at okBegun
    rw [root] at okBegun
    have hNE : p.way.isEmpty = false := by cases e : p.way <;> simp_all
    simp only [hNE,Bool.false_eq_true,ite_false] at okBegun
    have h := (tri_usable (c := c) (x := x) (P := fun u => u.f = w.f)).spec w rfl okBegun
    rw [h.1] at h; exact h.2

#print axioms lend_one_split
#print axioms lendOneRest_mono
#print axioms lendOneTail_mono
#print axioms find_begun_ok
#print axioms lend_one_root_full
end Ku.Event.Revised
