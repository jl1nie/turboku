import Ku.EventPutJudge
import Ku.EventPutSuffix
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem put_base_unchanged {c : Cx} {p : Place} {r : Found} {w : W} :
    (putBaseW c p r w).2 = w := by
  unfold putBaseW putBaseJ
  cases p.root <;> try rfl
  split <;> rfl

theorem put_prep_plain {c : Cx} {r : Found} {w : W}
    (arena : arenaTy c.D r.ty = false) (ok : Ok c (putPrepW c r w)) :
    putPrepW c r w = w := by
  have eq : (putPrepJ c r c w).2 =
    (if c.D.own r.ty then (err "R2 what was there is lost" c w).2 else w) := by
    unfold putPrepJ
    simp only [arena, Bool.false_eq_true, ite_false]
    change ((if c.D.own r.ty then (do err "R2 what was there is lost"; pure ()) else pure ()) c w).2 = _
    split <;> rfl
  unfold putPrepW at ok ⊢
  rw [eq] at ok ⊢
  split
  · rename_i h
    simp only [h,ite_true] at ok
    exact ((tri_err (c := c) (P := fun _ => True) (Q := fun _ _ => False)
      (s := "R2 what was there is lost")).spec w trivial ok).elim
  · rfl

theorem put_writes_relation {c : Cx} {r : Found} {G : Judge.Got} {w : W}
    (ok : Ok c (putWritesW c r G w)) :
    Acts c r.at_ (turns c.D r.ty) w.f (putWritesW c r G w).f ∧
      ∀ q ∈ r.at_, Told c q (.of (turns c.D r.ty)) ∧ Free c q (turns c.D r.ty) (fitG c.D r.ty G).v.loans := by
  have h : Tri c (fun s => s.f = w.f) (bringing [G.v] (for a in r.at_ do write a (.of (turns c.D r.ty)) r.by_))
      (fun _ s => Acts c r.at_ (turns c.D r.ty) w.f s.f ∧
      ∀ q ∈ r.at_, Told c q (.of (turns c.D r.ty)) ∧ Free c q (turns c.D r.ty) (fitG c.D r.ty G).v.loans) := by
    apply tri_bringing
    · intro s H hs; exact hs
    · intro s H hs; exact hs
    · intro H
      exact (tri_writes (c := c) (L := r.at_) (H := H ++ [G.v]) (f := w.f)
        (es := turns c.D r.ty) (by_ := r.by_)).post fun _ _ h =>
        ⟨h.1,fun q hq => ⟨(h.2 q hq).1,((h.2 q hq).2 G.v (by simp)).fit⟩⟩
  exact h.spec w rfl ok

theorem join_last_nonempty (w : List S) (a : S) : S.join w [a] ≠ [] := by
  cases w with
  | nil => simp [S.join]
  | cons b w =>
    cases w <;> cases b <;> cases a <;> simp [S.join]

theorem last_found_nonempty {c : Cx} {r : Found} {q : Loan}
    (h : q ∈ (lastFound c r).at_) : q.way ≠ [] := by
  simp only [lastFound,Found.on,List.mem_map] at h
  obtain ⟨b,_,rfl⟩ := h
  exact join_last_nonempty _ _

theorem forIn_same {L : List α} {β : Type} {f h : α → β → J (ForInStep β)} {init : β}
    (eq : ∀ a ∈ L, ∀ b, f a b = h a b) : forIn L init f = forIn L init h := by
  induction L generalizing init with
  | nil => rfl
  | cons a L ih =>
    simp only [List.forIn_cons,eq a (by simp)]
    congr 1
    funext v
    cases v with
    | done => rfl
    | yield b => exact ih (fun q hq => eq q (by simp [hq]))

theorem put_stores_weak {c : Cx} {r : Found} {G : Judge.Got}
    {base : Judge.Base} {w : W}
    (nested : ∀ a ∈ r.at_, a.way ≠ [])
    (ok : Ok c (putStoresW c r G base w)) :
    Sto c r.at_ (fitG c.D r.ty G).v false w.f (putStoresW c r G base w).f ∧
      ∀ a ∈ r.at_, Kept c a (fitG c.D r.ty G).v := by
  have eq : putStoresJ r G base =
      (for a in r.at_ do store a G r.ty false false base) := by
    unfold putStoresJ
    apply forIn_same
    intro a ha b
    have e : a.way.isEmpty = false := by cases h : a.way <;> simp_all
    simp [e]
  have h := tri_stores (c := c) (L := r.at_) (G := G) (t := r.ty)
    (sure := false) (strong := false) (b := base) (f := w.f)
  unfold putStoresW at ok ⊢
  rw [eq] at ok ⊢
  exact h.spec w rfl ok

#print axioms put_base_unchanged
#print axioms put_prep_plain
#print axioms put_writes_relation
#print axioms last_found_nonempty
#print axioms put_stores_weak
end Ku.Event.Revised
