import Ku.EventDefLendFull
import Ku.EventPastAround
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- When other goes to a sibling rather than returning its original
referent, relate the actual parent to the same actual Judge loan path.
This is an E/I obligation on the source and its immediate parent, not
on the result or the poststate of the event. -/
def OtherParentReady (c : Cx) (g : Call) (ρ : Env) (st : St) (p : Place) (r : Found) (u : Ty) : Prop :=
  ∀ a s v w n, st.place ρ p = .ok (a,s) → s.read a = .ok v →
    actualAround s a = .ok (some (w,n)) → 0 < n →
    ∃ b par ty value, b.o = a.o ∧ b.way = w ∧ Found' g ρ s b par ty false ∧
      (∃ room, ty = .arr room u ∨ ty = .list room u) ∧
      s.read b = .ok value ∧ count value = .ok n ∧
      (par.on (Ty.elem_ c.D par.bare par.ty).1 (Ty.elem_ c.D par.bare par.ty).2).at_ = (viewed c.D .other r).at_

def lendOtherTail (p : Place) (wr : Bool) (r : Found) : J Judge.Got := do
  r.at_.forM (lendAt .read r.by_)
  lendOneRest p wr r

theorem lend_other_split (p : Place) (wr : Bool) (as : View) (kind : as = .other) :
    lend p wr false as false = (find p false >>= fun r => do
      let c ← read
      lendOtherTail p wr (viewed c.D as r)) := by
  subst as; cases wr <;> rfl

theorem lendOtherTail_mono {c : Cx} {p : Place} {wr : Bool} {r : Found} :
    Tri c (fun _ => False) (lendOtherTail p wr r) (fun _ _ => False) := by
  unfold lendOtherTail
  have t : Tri c (fun w => Lent (default : Fact) w.f)
      (r.at_.forM (lendAt .read r.by_)) fun _ w =>
      Lent default w.f ∧ ∀ l ∈ r.at_, (Still l.loc → insides l.way = []) :=
    tri_forM fun l _ => tri_lendAt (w := false)
  exact tri_bind (Q := fun _ _ => False) t.no fun _ => lendOneRest_mono

theorem viewed_other_bare_loan {c : Cx} {x : Nat} {as : View}
    (kind : as = .other) :
    ∃ q, (viewed c.D as (bareVar c x)).at_ = [q] ∧ q.loc = .var x := by
  subst as; exact ⟨_,rfl,rfl⟩

theorem lend_other_root_full {c : Cx} {p : Place} {w : W} {wr : Bool} {x : Nat} {as : View}
    (root : p.root = .var x) (kind : as = .other)
    (ok : Ok c (lend p wr false as false c w).2) :
    (w.f.vs.getD x {}).has = .full := by
  rw [lend_other_split p wr as kind] at ok
  have t (r : Found) : Tri c (fun _ => False)
      (do let c ← read; lendOtherTail p wr (viewed c.D as r)) (fun _ _ => False) :=
    by_read lendOtherTail_mono
  have findOk : Ok c (find p false c w).2 := (t _).mono _ ok
  by_cases hway : p.way = []
  · obtain ⟨pr,pw⟩ := p
    dsimp only at root hway
    subst pr; subst pw
    have he := find_bare_var c w x
    have hFact := (find_f (c := c) (f := w.f) (p := ⟨.var x,[]⟩) (names := false)).spec w rfl findOk
    let r := viewed c.D as (bareVar c x)
    have tailOk : Ok c (lendOtherTail ⟨.var x,[]⟩ wr r c (find ⟨.var x,[]⟩ false c w).2).2 := by
      change Ok c (lendOtherTail ⟨.var x,[]⟩ wr (viewed c.D as (bareVar c x)) c (find ⟨.var x,[]⟩ false c w).2).2
      rw [← he]; exact ok
    have firstOk := (lendOneRest_mono (c := c) (p := ⟨.var x,[]⟩) (wr := wr) (r := r)).mono _ tailOk
    obtain ⟨q,hq,loc⟩ := viewed_other_bare_loan (c := c) (x := x) kind
    change r.at_ = [q] at hq
    change Ok c (r.at_.forM (lendAt .read r.by_) c _).2 at firstOk
    rw [hq] at firstOk
    change Ok c (lendAt .read r.by_ q c (find ⟨.var x,[]⟩ false c w).2).2 at firstOk
    have actMono := tri_act (c := c) (a := q) (by_ := r.by_) (busy := none)
      (how := .read) (F := fun _ => True) (G := fun _ => True) (fun _ _ _ => trivial)
    have actOk : Ok c (act q .read r.by_ none c
      (usable x c (find ⟨.var x,[]⟩ false c w).2).2).2 := by
      simp only [lendAt,loc,usableAt,lone,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure] at firstOk
      generalize hu : usable x c (find ⟨.var x,[]⟩ false c w).2 = u at firstOk ⊢
      obtain ⟨_,s⟩ := u
      dsimp only at firstOk ⊢
      generalize ha : act q .read r.by_ none c s = a at firstOk ⊢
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

end Ku.Event.Revised
