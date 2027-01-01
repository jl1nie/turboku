import Ku.EventPutMoreNone
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def putStrong (r : Found) : Bool := r.at_.length == 1 && (r.at_.headD default).way.isEmpty

theorem put_strong_member {r : Found} {a : Loan} (ha : a ∈ r.at_) :
    (r.at_.length == 1 && a.way.isEmpty) = putStrong r := by
  unfold putStrong
  cases eq : r.at_ with
  | nil => simp [eq] at ha
  | cons q tail =>
    cases tail with
    | nil => simp [eq] at ha; subst a; simp
    | cons q' tail => simp

theorem put_strong_spec {r : Found} {q : Loan} (hq : q ∈ r.at_) (h : putStrong r = true) :
    r.at_ = [q] ∧ q.way = [] := by
  unfold putStrong at h
  simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at h
  cases eq : r.at_ with
  | nil => simp [eq] at h
  | cons a l =>
    cases l with
    | nil =>
      simp [eq] at hq; subst q
      exact ⟨rfl,by simpa [eq] using h.2⟩
    | cons b l => simp [eq] at h

theorem put_stores_general {c : Cx} {r : Found} {G : Judge.Got}
    {base : Judge.Base} {w : W} (ok : Ok c (putStoresW c r G base w)) :
    Sto c r.at_ (fitG c.D r.ty G).v (putStrong r) w.f (putStoresW c r G base w).f ∧
      ∀ a ∈ r.at_, Kept c a (fitG c.D r.ty G).v := by
  have eq : putStoresJ r G base =
      (for a in r.at_ do store a G r.ty false (putStrong r) base) := by
    unfold putStoresJ
    apply forIn_same
    intro a ha b
    rw [put_strong_member ha]
  have h := tri_stores (c := c) (L := r.at_) (G := G) (t := r.ty)
    (sure := false) (strong := putStrong r) (b := base) (f := w.f)
  unfold putStoresW at ok ⊢
  rw [eq] at ok ⊢
  exact h.spec w rfl ok

#print axioms put_strong_member
#print axioms put_strong_spec
#print axioms put_stores_general
end Ku.Event.Revised
