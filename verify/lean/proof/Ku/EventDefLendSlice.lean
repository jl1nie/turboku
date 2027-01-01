import Ku.EventDefLendFull
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Array/list values accepted by Fits have a concrete count. -/
theorem fits_count {S : World} {T : Objs} {v : Val} {t : Ty}
    (fit : Fits S false T v t)
    (ht : ∃ n u, t = .arr n u ∨ t = .list n u) :
    ∃ n, count v = .ok n := by
  obtain ⟨n,u,h⟩ := ht
  rcases h with rfl | rfl
  · cases fit with
    | arr => exact ⟨_,rfl⟩
    | none h => cases h
    | int h => rcases h with h | h | h <;> simp [Ty.int] at h
    | junk h => rcases h with h | h | h <;> simp [Ty.int] at h
    | code h => rcases h with h | h <;> cases h
  · cases fit with
    | list => exact ⟨_,rfl⟩
    | none h => cases h
    | int h => rcases h with h | h | h <;> simp [Ty.int] at h
    | junk h => rcases h with h | h | h <;> simp [Ty.int] at h
    | code h => rcases h with h | h <;> cases h

theorem lend_slice_split (p : Place) (wr : Bool) (as : View)
    (kind : as = .all ∨ as = .cut) :
    lend p wr false as false = (find p false >>= fun r => do
      let c ← read
      lendOneTail p wr (viewed c.D as r)) := by
  rcases kind with rfl | rfl <;> cases wr <;> rfl

theorem viewed_bare_loan {c : Cx} {x : Nat} {as : View}
    (kind : as = .all ∨ as = .cut) :
    ∃ q, (viewed c.D as (bareVar c x)).at_ = [q] ∧ q.loc = .var x := by
  rcases kind with rfl | rfl <;> unfold viewed bareVar <;> dsimp only
  all_goals split <;> try split <;> exact ⟨_,rfl,rfl⟩
  all_goals exact ⟨_,rfl,rfl⟩

theorem lend_slice_root_full {c : Cx} {p : Place} {w : W} {wr : Bool} {x : Nat} {as : View}
    (root : p.root = .var x) (kind : as = .all ∨ as = .cut)
    (ok : Ok c (lend p wr false as false c w).2) :
    (w.f.vs.getD x {}).has = .full := by
  rw [lend_slice_split p wr as kind] at ok
  have t (r : Found) : Tri c (fun _ => False)
      (do let c ← read; lendOneTail p wr (viewed c.D as r)) (fun _ _ => False) :=
    by_read lendOneTail_mono
  have findOk : Ok c (find p false c w).2 := (t _).mono _ ok
  by_cases hway : p.way = []
  · obtain ⟨pr,pw⟩ := p
    dsimp only at root hway
    subst pr; subst pw
    have he := find_bare_var c w x
    have hFact := (find_f (c := c) (f := w.f) (p := ⟨.var x,[]⟩) (names := false)).spec w rfl findOk
    let r := viewed c.D as (bareVar c x)
    have tailOk : Ok c (lendOneTail ⟨.var x,[]⟩ wr r c (find ⟨.var x,[]⟩ false c w).2).2 := by
      change Ok c (lendOneTail ⟨.var x,[]⟩ wr (viewed c.D as (bareVar c x)) c (find ⟨.var x,[]⟩ false c w).2).2
      rw [← he]; exact ok
    have firstOk := (lendOneRest_mono (c := c) (p := ⟨.var x,[]⟩) (wr := wr) (r := r)).mono _ tailOk
    obtain ⟨q,hq,loc⟩ := viewed_bare_loan (c := c) (x := x) kind
    change r.at_ = [q] at hq
    change Ok c (r.at_.forM (lendAt (if wr then .value else .read) r.by_) c _).2 at firstOk
    rw [hq] at firstOk
    change Ok c (lendAt (if wr then .value else .read) r.by_ q c (find ⟨.var x,[]⟩ false c w).2).2 at firstOk
    have actMono := tri_act (c := c) (a := q) (by_ := r.by_) (busy := none)
      (how := if wr then .value else .read) (F := fun _ => True) (G := fun _ => True) (fun _ _ _ => trivial)
    have actOk : Ok c (act q (if wr then .value else .read) r.by_ none c
      (usable x c (find ⟨.var x,[]⟩ false c w).2).2).2 := by
      simp only [lendAt,loc,usableAt,lone,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure] at firstOk
      generalize hu : usable x c (find ⟨.var x,[]⟩ false c w).2 = u at firstOk ⊢
      obtain ⟨_,s⟩ := u
      dsimp only at firstOk ⊢
      generalize ha : act q (if wr then .value else .read) r.by_ none c s = a at firstOk ⊢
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
