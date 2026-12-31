import Ku.Moves
import Ku.Keep
/-! # What is still there when something else was written

`Has v k`: there is something at `k` in `v`. A write puts another value at `w`; what lies somewhere else is as it was, and what lies in it is there if the
new value has it (`set_has`). -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
variable {S : World} {T U : Objs}
def Has (v : Val) (k : List Sel) : Prop := ∃ y, v.get k = .ok y ∧ y ≠ .none
/-- Which part of what it is in. -/
def pos : Sel → Nat | .part n | .idx n | .in_ _ n _ => n
/-- `k` goes through where `w` ends, and `r` is what is left of it. -/
inductive Und : List Sel → List Sel → List Sel → Prop
  | nil : Und [] k k
  | cons : pos s = pos s' → Und w k r → Und (s :: w) (s' :: k) r
theorem has_nil (h : v ≠ .none) : Has v [] := ⟨v, rfl, h⟩
theorem has_cons : Has v (s :: k) ↔ ∃ y, v.sel s = .ok y ∧ Has y k := by
  constructor
  · rintro ⟨y, h, hn⟩
    simp only [Val.get] at h; obtain ⟨z, h1, h2⟩ := Got.bind_ok h; exact ⟨z, h1, y, h2, hn⟩
  · rintro ⟨y, h, z, h1, hn⟩; exact ⟨z, by simp only [Val.get, h, Got.bind]; exact h1, hn⟩
theorem has_app : Has v (k ++ r) ↔ ∃ y, v.get k = .ok y ∧ Has y r := by
  constructor
  · rintro ⟨y, h, hn⟩
    rw [get_app] at h; obtain ⟨z, h1, h2⟩ := Got.bind_ok h; exact ⟨z, h1, y, h2, hn⟩
  · rintro ⟨y, h, z, h1, hn⟩; exact ⟨z, by rw [get_app, h]; exact h1, hn⟩
/-- Where a reference leads there is something, said by ways. -/
theorem leads_iff : Leads st r ↔ ∃ b, st.objs[r.o]? = some b ∧ b.live = true ∧ Has b.val r.way ∧ ∀ i n, r.s = some (i, n) → ∀ j, j < n → Has b.val (r.way ++ [.idx (i + j)]) := by
  constructor
  · rintro ⟨v, h, hn, hs⟩
    obtain ⟨b, h1, h2, h3⟩ := read_get h
    exact ⟨b, h1, h2, ⟨v, h3, hn⟩, fun i n e j hj => has_app.mpr ⟨v, h3, has_cons.mpr (by obtain ⟨y, h4, h5⟩ := hs i n e j hj; exact ⟨y, h4, has_nil h5⟩)⟩⟩
  · rintro ⟨b, h1, h2, ⟨v, h3, hn⟩, hs⟩
    refine ⟨v, by simp [St.read, St.obj, h1, h2, h3, bind, Got.bind], hn, fun i n e j hj => ?_⟩
    obtain ⟨y, h4, h5⟩ := has_app.mp (hs i n e j hj)
    rw [h3] at h4; cases h4
    obtain ⟨z, h6, u, h7, h8⟩ := has_cons.mp h5; cases h7; exact ⟨z, h6, h8⟩
theorem spoilt_has (h : Has v k) : Has v.spoilt k := by
  induction k generalizing v with
  | nil => obtain ⟨y, h, hn⟩ := h; cases h; exact has_nil (by cases v <;> simp_all [Val.spoilt])
  | cons s k ih =>
    obtain ⟨y, h1, h2⟩ := has_cons.mp h
    cases v with
    | tup l =>
      have : ∀ n w, nth l n w = .ok y → ∃ z, nth (spoiltL l) n w = .ok z ∧ Has z k := fun n w e => by
        have e1 := nth_ok e
        have hl := (List.getElem?_eq_some_iff.mp e1).1
        obtain ⟨z, hz⟩ := nth_in (l := spoiltL l) (n := n) (by rw [spoiltL_len]; exact hl) w
        obtain ⟨u, h3, rfl⟩ := spoiltL_get (nth_ok hz)
        rw [e1] at h3; cases h3; exact ⟨_, hz, ih h2⟩
      cases s <;> simp only [Val.sel] at h1 <;> try simp at h1
      all_goals (obtain ⟨z, h3, h4⟩ := this _ _ h1; exact has_cons.mpr ⟨z, h3, h4⟩)
    | int n => cases s <;> simp [Val.sel] at h1
    | _ => exact h
/-- One of these is another one now. -/
theorem nth_set {l : List Val} (h : nth l n w = .ok y) : nth (l.set m x) n w = .ok (if n = m then x else y) := by
  have h := nth_ok h; have hl := (List.getElem?_eq_some_iff.mp h).1
  unfold nth; rw [List.getElem?_set]
  by_cases e : m = n
  · subst e; simp [hl]
  · simp [e, h, Ne.symm e]
/-- **What is there behind a write.** -/
theorem set_has (hs : v.set w x = .ok v') (hk : Has v k) (hx : ∀ r, Und w k r → Has x r) : Has v' k := by
  induction w generalizing v v' k with
  | nil => cases hs; exact hx k .nil
  | cons s w ih =>
    have none_ : v' ≠ .none := by
      rintro rfl; cases v <;> cases s <;> simp only [Val.set] at hs <;> try simp at hs
      all_goals first
        | (obtain ⟨_, _, hs⟩ := Got.bind_ok hs; obtain ⟨_, _, hs⟩ := Got.bind_ok hs; simp at hs)
        | (split at hs
           · obtain ⟨_, _, hs⟩ := Got.bind_ok hs; obtain ⟨_, _, hs⟩ := Got.bind_ok hs; simp at hs
           · split at hs <;> simp at hs)
    cases k with
    | nil => exact has_nil none_
    | cons s' k =>
      obtain ⟨y, h1, h2⟩ := has_cons.mp hk
      -- The part that is written, and the one that is looked at.
      have go : ∀ {l : List Val} {n m : Nat} {a c : Why} {u u' : Val}, nth l n a = .ok u → u.set w x = .ok u' → pos s = n → nth l m c = .ok y → pos s' = m → ∃ z, nth (l.set n u') m c = .ok z ∧ Has z k := by
        intro l n m a c u u' h3 h4 h5 h6 h7
        refine ⟨_, nth_set h6, ?_⟩
        split
        · rename_i e; subst e
          have : u = y := by have := nth_ok h3; rw [nth_ok h6] at this; cases this; rfl
          subst this
          exact ih h4 h2 fun r hr => hx r (.cons (h5.trans h7.symm) hr)
        · exact h2
      cases v with
      | tup l =>
        cases s <;> simp only [Val.set] at hs <;> try simp at hs
        all_goals
          obtain ⟨u, h3, hs⟩ := Got.bind_ok hs; obtain ⟨u', h4, e⟩ := Got.bind_ok hs; cases e
          cases s' <;> simp only [Val.sel] at h1 h3 <;> try simp at h1
          all_goals (obtain ⟨z, h5, h6⟩ := go h3 h4 rfl h1 rfl; exact has_cons.mpr ⟨z, h5, h6⟩)
      | list l c =>
        cases s <;> simp only [Val.set] at hs <;> try simp at hs
        obtain ⟨u, h3, hs⟩ := Got.bind_ok hs; obtain ⟨u', h4, e⟩ := Got.bind_ok hs; cases e
        cases s' <;> simp only [Val.sel] at h1 h3 <;> try simp at h1
        obtain ⟨z, h5, h6⟩ := go h3 h4 rfl h1 rfl; exact has_cons.mpr ⟨z, h5, h6⟩
      | own j l =>
        cases s <;> simp only [Val.set] at hs <;> try simp at hs
        obtain ⟨u, h3, hs⟩ := Got.bind_ok hs; obtain ⟨u', h4, e⟩ := Got.bind_ok hs; cases e
        cases s' <;> simp only [Val.sel] at h1 h3 <;> try simp at h1
        obtain ⟨z, h5, h6⟩ := go h3 h4 rfl h1 rfl; exact has_cons.mpr ⟨z, h5, h6⟩
      | alt t l =>
        have put : ∀ {n : Nat} {u u'}, nth l n .shape = .ok u → u.set w x = .ok u' → pos s = n → Has (.alt t (l.set n u')) (s' :: k) := by
          intro n u u' h3 h4 h5
          cases s' with
          | idx => simp [Val.sel] at h1
          | part m => obtain ⟨z, h6, h7⟩ := go h3 h4 h5 h1 rfl; exact has_cons.mpr ⟨z, h6, h7⟩
          | in_ q m raw =>
            simp only [Val.sel] at h1; split at h1
            · rename_i e; obtain ⟨z, h6, h7⟩ := go h3 h4 h5 h1 rfl; exact has_cons.mpr ⟨z, by simp only [Val.sel, e, ite_true]; exact h6, h7⟩
            · rename_i e; exact has_cons.mpr ⟨y, by simp only [Val.sel, e, ite_false]; exact h1, h2⟩
        cases s with
        | idx => simp [Val.set] at hs
        | part n =>
          simp only [Val.set] at hs
          obtain ⟨u, h3, hs⟩ := Got.bind_ok hs; obtain ⟨u', h4, e⟩ := Got.bind_ok hs; cases e
          exact put h3 h4 rfl
        | in_ q n raw =>
          simp only [Val.set] at hs; split at hs
          · rename_i e
            obtain ⟨u, h3, hs⟩ := Got.bind_ok hs; obtain ⟨u', h4, e⟩ := Got.bind_ok hs; cases e
            exact put (by simpa only [Val.sel, e, ite_true] using h3) h4 rfl
          · split at hs
            · cases hs
              have sp : ∀ m, nth l m .shape = .ok y → ∃ z, nth (spoiltL l) m .shape = .ok z ∧ Has z k := fun m e => by
                have e1 := nth_ok e
                obtain ⟨z, hz⟩ := nth_in (l := spoiltL l) (n := m) (by rw [spoiltL_len]; exact (List.getElem?_eq_some_iff.mp e1).1) .shape
                obtain ⟨u, h3, rfl⟩ := spoiltL_get (nth_ok hz)
                rw [e1] at h3; cases h3; exact ⟨_, hz, spoilt_has h2⟩
              cases s' with
              | idx => simp [Val.sel] at h1
              | part m => obtain ⟨z, h6, h7⟩ := sp m h1; exact has_cons.mpr ⟨z, h6, h7⟩
              | in_ q' m raw' =>
                simp only [Val.sel] at h1; split at h1
                · rename_i e; obtain ⟨z, h6, h7⟩ := sp m h1; exact has_cons.mpr ⟨z, by simp only [Val.sel, e, ite_true]; exact h6, h7⟩
                · rename_i e; exact has_cons.mpr ⟨y, by simp only [Val.sel, e, ite_false]; exact h1, h2⟩
            · simp at hs
      | none => cases s <;> simp [Val.set] at hs
      | junk => cases s <;> simp [Val.set] at hs
      | int => cases s <;> simp [Val.set] at hs
      | ref => cases s <;> simp [Val.set] at hs
      | code => cases s <;> simp [Val.set] at hs
      | mark => cases s <;> simp [Val.set] at hs
/-! ## Another value of the same type has the same places, if none of them is in something that has another shape then -/
/-- On this way there is no variant that may be another one, and no list whose places may be empty. -/
def Calm (D : Defs) : Ty → List Sel → Prop
  | _, [] => True
  | t, s :: k => (match t, s with | .enum .., .in_ _ _ raw => raw ≠ none | .list _ u, .idx _ => D.numbers Defs.deep u = true | _, _ => True) ∧ ∀ u, tySel D t s = some u → Calm D u k
theorem calm_has {v x : Val} (hv : Fit_ S T v t) (hk : Has v k) (hx : Fits S false U x t) (ht : tyAt S.D t k = some u) (hc : Calm S.D t k) : Has x k := by
  induction k generalizing v x t with
  | nil => exact has_nil hx.some
  | cons s k ih =>
    obtain ⟨y, h1, h2⟩ := has_cons.mp hk
    simp only [tyAt, Option.bind_eq_some_iff] at ht; obtain ⟨w, h3, h4⟩ := ht
    have hy := sel_weak hv h3 h1
    have go : ∀ z, x.sel s = .ok z → (z = .none → False) → Has x (s :: k) := fun z hz hn => by
      have hf : Fits S false U z w := by
        rcases sel_fits hx h3 hz with ⟨e, _⟩ | h
        · exact absurd e hn
        · exact h
      exact has_cons.mpr ⟨z, hz, ih hy h2 hf h4 (hc.2 w h3)⟩
    have ft : ∀ {l : List Val} {ts : List Ty} {n : Nat}, l.length = ts.length → (∀ (n : Nat) v t, l[n]? = some v → ts[n]? = some t → Fits S false U v t) → ts[n]? = some w → ∀ a, ∃ z, nth l n a = .ok z ∧ z ≠ .none := fun h5 h6 h7 a => by
      obtain ⟨z, hz⟩ := nth_in (by rw [h5]; exact (List.getElem?_eq_some_iff.mp h7).1) a
      exact ⟨z, hz, (h6 _ z w (nth_ok hz) h7).some⟩
    have num : (t.int = true ∨ t = .bool ∨ t = .void) → False := by
      rintro (h | h | h) <;> cases t <;> simp [Ty.int] at h <;> cases s <;> simp [tySel] at h3
    cases hx with
    | none h => simp at h
    | int h => exact (num h).elim
    | junk h => exact (num h).elim
    | lent => cases s <;> simp [tySel] at h3
    | shared => cases s <;> simp [tySel] at h3
    | slice => cases s <;> simp [tySel] at h3
    | zero => cases s <;> simp [tySel] at h3
    | code h => rcases h with h | h <;> subst h <;> cases s <;> simp [tySel] at h3
    | mark h => cases s <;> simp only [tySel] at h3 <;> try simp at h3
                rw [h3.1] at h; simp at h
    | tup hl h =>
      cases s <;> simp only [tySel] at h3 <;> try simp at h3
      obtain ⟨z, hz, hn⟩ := ft hl h h3.2 .shape
      exact go z hz hn
    | own _ hl h =>
      cases s <;> simp only [tySel] at h3 <;> try simp at h3
      obtain ⟨z, hz, hn⟩ := ft hl h h3.2 .shape
      exact go z hz hn
    | @arr l0 _ _ hl h =>
      cases s <;> simp only [tySel] at h3 <;> try simp at h3
      rename_i i; subst h3
      have hi : i < l0.length := by
        cases hv with
        | arr hl' _ =>
          simp only [Val.sel] at h1
          have := (List.getElem?_eq_some_iff.mp (nth_ok h1)).1
          rw [hl', ← hl] at this; exact this
        | none => simp [Val.sel] at h1
        | int h => exact (num h).elim
        | junk h => exact (num h).elim
        | code h => simp at h
      obtain ⟨z, hz⟩ := nth_in hi .outside
      exact go z hz (h z (List.mem_of_getElem? (nth_ok hz))).some
    | @list l0 _ _ _ hl hk' h =>
      cases s <;> simp only [tySel] at h3 <;> try simp at h3
      rename_i i; subst h3
      have hi : i < l0.length := by
        cases hv with
        | list hl' _ _ =>
          simp only [Val.sel] at h1
          have := (List.getElem?_eq_some_iff.mp (nth_ok h1)).1
          rw [hl', ← hl] at this; exact this
        | none => simp [Val.sel] at h1
        | int h => exact (num h).elim
        | junk h => exact (num h).elim
        | code h => simp at h
      obtain ⟨z, hz⟩ := nth_in hi .outside
      exact go z hz (h _ z (.inr (.inr hc.1)) (nth_ok hz)).some
    | @alt l0 j tag a ts ht hl h =>
      cases s with
      | idx => simp [tySel] at h3
      | part n =>
        obtain ⟨z, hz, hn⟩ := ft hl h (part_all h3 (List.mem_of_getElem? ht)) .shape
        exact go z hz hn
      | in_ i n raw =>
        have hr : raw ≠ none := hc.1
        have ht3 := h3
        simp only [tySel] at h3; split at h3
        · rename_i u' e
          split at h3
          · cases h3
            by_cases e1 : tag = i
            · subst e1; simp only [ht, Option.bind] at e
              obtain ⟨z, hz, hn⟩ := ft hl h e .shape
              exact go z (by simp only [Val.sel, ite_true]; exact hz) hn
            · cases raw with
              | none => exact absurd rfl hr
              | some q =>
                rename_i hq
                exact go q.junk (by simp only [Val.sel, e1, ite_false]) (value_fits (S := S) (T := U) (K := false) (by simp only [Bool.and_eq_true] at hq; exact hq.1) (by simp)).some
          · simp at h3
        · simp at h3
end Ku.Cover
