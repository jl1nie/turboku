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
/-- The type of the part that such a step leads to, in this variant or struct. -/
theorem sel_alt {i : Nat} {a ts : List Ty} (ht : (S.D.variants i a)[tag]? = some ts) (hs : tySel S.D (.enum i a) s = some u) (h : (∃ n, s = .part n) ∨ ∃ n raw, s = .in_ tag n raw) : ts[pos s]? = some u := by
  rcases h with ⟨n, rfl⟩ | ⟨n, raw, rfl⟩
  · exact part_all hs (List.mem_of_getElem? ht)
  · simp only [tySel, ht, Option.bind] at hs
    split at hs
    · rename_i e; split at hs
      · cases hs; exact e
      · simp at hs
    · simp at hs
/-- **What is there behind a write, by types.** Only what lies in the written place has to be looked for in the new value, and there the old one had it. -/
theorem write_has {v x : Val} {t : Ty} (hv : Fit_ S T v t) (hs : v.set w x = .ok v') (hk : Has v k) (hw : tyAt S.D t w = some tw) (ht : tyAt S.D t k = some tk)
    (hx : ∀ k1 r y, Und w k r → k = k1 ++ r → tyAt S.D t k1 = some tw → Fit_ S T y tw → Has y r → tyAt S.D tw r = some tk → Has x r) : Has v' k := by
  -- Where the ways part, all is as it was; else it is the same part, of the same type.
  by_cases hu : ∃ k1 r y, Und w k r ∧ (k = k1 ++ r ∧ tyAt S.D t k1 = some tw) ∧ Fit_ S T y tw ∧ Has y r ∧ tyAt S.D tw r = some tk
  · obtain ⟨k1, r, y, h1, ⟨h0, h00⟩, h2, h3, h4⟩ := hu
    refine set_has hs hk fun r' h5 => ?_
    have : r' = r := by
      clear h0 h00 h2 h3 h4 hx hs hw ht hk
      induction h1 with
      | nil => cases h5; rfl
      | cons _ _ ih => cases h5 with | cons _ h => exact ih h
    subst this; exact hx k1 _ y h1 h0 h00 h2 h3 h4
  · clear hx
    induction w generalizing v v' k t with
    | nil => cases hs; simp only [tyAt, Option.some.injEq] at hw; subst hw; exact absurd ⟨[], k, v, .nil, ⟨rfl, rfl⟩, hv, hk, ht⟩ hu
    | cons s w ih =>
      cases k with
      | nil => exact set_has hs hk fun r h => by cases h
      | cons s' k =>
        obtain ⟨y, h1, h2⟩ := has_cons.mp hk
        simp only [tyAt, Option.bind_eq_some_iff] at hw ht
        obtain ⟨t1, h3, h4⟩ := hw; obtain ⟨t2, h5, h6⟩ := ht
        -- The same part.
        have go : ∀ {l : List Val} {n : Nat} {a c : Why} {u u' : Val}, nth l n a = .ok u → u.set w x = .ok u' → Fit_ S T u t1 → t1 = t2 → pos s = pos s' → nth l n c = .ok y → Has u' k := by
          intro l n a c u u' g1 g2 g3 g4 g5 g6
          subst g4
          have : u = y := by have := nth_ok g1; rw [nth_ok g6] at this; cases this; rfl
          subst this
          exact ih g3 g2 h2 h4 h6 fun ⟨k1, r, z, q1, ⟨q0, q00⟩, q2, q3, q4⟩ => hu ⟨s' :: k1, r, z, .cons g5 q1, ⟨by rw [q0]; rfl, by simp only [tyAt, h5, Option.bind]; exact q00⟩, q2, q3, q4⟩
        have all : ∀ {l : List Val} {n m : Nat} {a c : Why} {u u' : Val}, nth l n a = .ok u → u.set w x = .ok u' → Fit_ S T u t1 → (n = m → t1 = t2) → pos s = n → pos s' = m → nth l m c = .ok y → ∃ z, nth (l.set n u') m c = .ok z ∧ Has z k := by
          intro l n m a c u u' g1 g2 g3 g4 g5 g6 g7
          refine ⟨_, nth_set g7, ?_⟩
          split
          · rename_i e; subst e; exact go g1 g2 g3 (g4 rfl) (g5.trans g6.symm) g7
          · exact h2
        have hw1 : ∀ {u}, v.sel s = .ok u → Fit_ S T u t1 := fun e => sel_weak hv h3 e
        cases v with
        | tup l =>
          cases s <;> simp only [Val.set] at hs <;> try simp at hs
          all_goals
            obtain ⟨u, g1, hs⟩ := Got.bind_ok hs; obtain ⟨u', g2, e⟩ := Got.bind_ok hs; cases e
            have g3 := hw1 g1
            cases s' <;> simp only [Val.sel] at h1 g1 <;> try simp at h1
          all_goals first
            | (exfalso; cases t <;> simp [tySel] at h3 h5; done)
            | (obtain ⟨z, q1, q2⟩ := all g1 g2 g3 (fun e => by subst e; rw [h3] at h5; cases h5; rfl) rfl rfl h1; exact has_cons.mpr ⟨z, q1, q2⟩)
        | list l c =>
          cases s <;> simp only [Val.set] at hs <;> try simp at hs
          obtain ⟨u, g1, hs⟩ := Got.bind_ok hs; obtain ⟨u', g2, e⟩ := Got.bind_ok hs; cases e
          have g3 := hw1 g1
          cases s' <;> simp only [Val.sel] at h1 g1 <;> try simp at h1
          obtain ⟨z, q1, q2⟩ := all g1 g2 g3 (fun e => by subst e; rw [h3] at h5; cases h5; rfl) rfl rfl h1; exact has_cons.mpr ⟨z, q1, q2⟩
        | own j l =>
          cases s <;> simp only [Val.set] at hs <;> try simp at hs
          obtain ⟨u, g1, hs⟩ := Got.bind_ok hs; obtain ⟨u', g2, e⟩ := Got.bind_ok hs; cases e
          have g3 := hw1 g1
          cases s' <;> simp only [Val.sel] at h1 g1 <;> try simp at h1
          obtain ⟨z, q1, q2⟩ := all g1 g2 g3 (fun e => by subst e; rw [h3] at h5; cases h5; rfl) rfl rfl h1; exact has_cons.mpr ⟨z, q1, q2⟩
        | alt tag l =>
          cases hv with
          | @alt _ i _ a ts ht0 hl h0 =>
          -- Into another variant than it is: only numbers, and those are anything.
          by_cases hb : ∃ n raw, s' = .in_ tag n raw ∨ s' = .part n
          · obtain ⟨n', raw', hb⟩ := hb
            have h7 : ts[pos s']? = some t2 := sel_alt ht0 h5 (by rcases hb with rfl | rfl; exact .inr ⟨_, _, rfl⟩; exact .inl ⟨_, rfl⟩)
            have h8 : nth l (pos s') .shape = .ok y := by rcases hb with rfl | rfl <;> simpa [Val.sel, pos] using h1
            have fin : ∀ {l'}, (∃ z, nth l' (pos s') .shape = .ok z ∧ Has z k) → Has (.alt tag l') (s' :: k) := fun ⟨z, q1, q2⟩ => has_cons.mpr ⟨z, by rcases hb with rfl | rfl <;> simpa [Val.sel, pos] using q1, q2⟩
            cases s with
            | idx => simp [Val.set] at hs
            | part n =>
              simp only [Val.set] at hs
              obtain ⟨u, g1, hs⟩ := Got.bind_ok hs; obtain ⟨u', g2, e⟩ := Got.bind_ok hs; cases e
              have g3 := hw1 g1
              exact fin (all (m := pos s') g1 g2 g3 (fun e => by have := sel_alt ht0 h3 (.inl ⟨_, rfl⟩); rw [show pos (.part n) = pos s' from e, h7] at this; cases this; rfl) rfl rfl h8)
            | in_ q n raw =>
              simp only [Val.set] at hs; split at hs
              · rename_i e; subst e
                obtain ⟨u, g1, hs⟩ := Got.bind_ok hs; obtain ⟨u', g2, e⟩ := Got.bind_ok hs; cases e
                have g3 := hw1 g1
                exact fin (all (m := pos s') (by simpa [Val.sel] using g1) g2 g3 (fun e => by have := sel_alt ht0 h3 (.inr ⟨_, _, rfl⟩); rw [show pos (.in_ tag n raw) = pos s' from e, h7] at this; cases this; rfl) rfl rfl h8)
              · split at hs
                · cases hs
                  have e1 := nth_ok h8
                  obtain ⟨z, hz⟩ := nth_in (l := spoiltL l) (n := pos s') (by rw [spoiltL_len]; exact (List.getElem?_eq_some_iff.mp e1).1) .shape
                  obtain ⟨u, q3, rfl⟩ := spoiltL_get (nth_ok hz)
                  rw [e1] at q3; cases q3; exact fin ⟨_, hz, spoilt_has h2⟩
                · simp at hs
          · -- It says the same of any value with this variant.
            have : ∀ l', (Val.alt tag l').sel s' = .ok y := by
              intro l'
              cases s' with
              | idx => simp [Val.sel] at h1
              | part n => exact absurd ⟨n, none, .inr rfl⟩ hb
              | in_ q n raw =>
                have e : tag ≠ q := fun e => hb ⟨n, raw, .inl (by rw [e])⟩
                simp only [Val.sel, e, ite_false] at h1 ⊢; exact h1
            have key : ∃ l', v' = .alt tag l' := by
              cases s <;> simp only [Val.set] at hs <;> try simp at hs
              · obtain ⟨_, _, hs⟩ := Got.bind_ok hs; obtain ⟨_, _, hs⟩ := Got.bind_ok hs; cases hs; exact ⟨_, rfl⟩
              · split at hs
                · obtain ⟨_, _, hs⟩ := Got.bind_ok hs; obtain ⟨_, _, hs⟩ := Got.bind_ok hs; cases hs; exact ⟨_, rfl⟩
                · split at hs
                  · cases hs; exact ⟨_, rfl⟩
                  · simp at hs
            obtain ⟨l', rfl⟩ := key
            exact has_cons.mpr ⟨y, this l', h2⟩
        | none => cases s <;> simp [Val.set] at hs
        | junk => cases s <;> simp [Val.set] at hs
        | int => cases s <;> simp [Val.set] at hs
        | ref => cases s <;> simp [Val.set] at hs
        | code => cases s <;> simp [Val.set] at hs
        | mark => cases s <;> simp [Val.set] at hs
/-! ## What another value may turn into something else -/
/-- What this way goes through that may be something else then: variants, by the enum, and lists of more than numbers. -/
def marksOf (D : Defs) : Ty → List Sel → List Nat
  | _, [] => []
  | t, s :: k => (match t, s with | .enum i _, .in_ .. => [i] | .list _ u, .idx _ => if D.numbers Defs.deep u then [] else [CELLS] | _, _ => []) ++ match tySel D t s with | some u => marksOf D u k | none => []
theorem sel_inside {D : Defs} (h : tySel D t s = some u) : u ∈ D.inside t := by
  cases t <;> cases s <;> simp only [tySel] at h <;> try simp at h
  · subst h; simp [Defs.inside]
  · subst h; simp [Defs.inside]
  · exact List.mem_of_getElem? h.2
  · split at h
    · rename_i w e
      split at h
      · cases h
        cases hv : Defs.variants D _ _ with
        | nil => rw [hv] at e; simp at e
        | cons a r => rw [hv] at e; simp only [Defs.inside, hv, List.flatten_cons, List.mem_append]; exact .inl (List.mem_of_getElem? e)
      · simp at h
    · simp at h
  · split at h
    · rename_i w e
      split at h
      · cases h
        simp only [Option.bind_eq_some_iff] at e; obtain ⟨ts, e1, e2⟩ := e
        exact List.mem_flatten.mpr ⟨ts, List.mem_of_getElem? e1, List.mem_of_getElem? e2⟩
      · simp at h
    · simp at h
/-- **Nothing on this way turns into something else, if the judge finds nothing of it among what may.** -/
theorem calm_of {D : Defs} (ht : tyAt D t k = some u) (h : ∀ e ∈ marksOf D t k, e ∉ turnsN D d t) : Calm D t k := by
  induction k generalizing t d with
  | nil => trivial
  | cons s k ih =>
    simp only [tyAt, Option.bind_eq_some_iff] at ht; obtain ⟨w, h1, h2⟩ := ht
    simp only [marksOf, h1, List.mem_append] at h
    refine ⟨?_, fun w' e => ?_⟩
    · split
      · rename_i i a q n raw
        intro e; subst e
        -- One that can be something else is among them.
        have hh : hard D i a = true := by
          simp only [tySel] at h1; split at h1
          · split at h1
            · rename_i e; simpa using (by simpa using e : _ ∧ _).2
            · simp at h1
          · simp at h1
        refine h i (.inl (List.mem_singleton.mpr rfl)) ?_
        cases d with
        | zero =>
          refine List.mem_cons_of_mem _ (List.mem_range.mpr ?_)
          apply Classical.byContradiction; intro hn
          have : D.variants i a = [] := by simp only [Defs.variants, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hn), Option.getD_none]; rfl
          simp [hard, this] at hh
        | succ d => simp only [turnsN, List.mem_eraseDups, List.mem_append]; left; unfold hard at hh; rw [ite_eq_left hh]; exact List.mem_singleton.mpr rfl
      · rename_i n v i
        by_cases hn : D.numbers Defs.deep v = true
        · exact hn
        · refine absurd ?_ (h CELLS (.inl (by simp [hn])))
          cases d with
          | zero => exact List.mem_cons_self ..
          | succ d => simp only [turnsN, List.mem_eraseDups, List.mem_append]; left; simp [hn]
      · trivial
    · rw [h1] at e; cases e
      cases d with
      | zero => exact ih (d := 0) h2 fun e he => h e (.inr he)
      | succ d =>
        refine ih (d := d) h2 fun e he hm => h e (.inr he) ?_
        simp only [turnsN, List.mem_eraseDups, List.mem_append]; right
        exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, sel_inside h1, rfl⟩, hm⟩
/-! ## Where references lead behind a write -/
mutual
theorem refs_spoilt : ∀ v : Val, refs v.spoilt = refs v := by
  intro v; cases v with
  | tup l => simp only [Val.spoilt, refs]; exact refsL_spoilt l
  | int n => rfl
  | _ => rfl
theorem refsL_spoilt : ∀ l : List Val, refsL (spoiltL l) = refsL l := by
  intro l; cases l with
  | nil => rfl
  | cons v l => simp only [spoiltL, refsL, refs_spoilt v, refsL_spoilt l]
end
theorem refsL_set {l : List Val} (h : nth l n a = .ok u) (hr : r ∈ refsL (l.set n u')) (hu : r ∈ refs u' → r ∈ refs u ∨ r ∈ refs x) : r ∈ refsL l ∨ r ∈ refs x := by
  obtain ⟨v, hv, hq⟩ := refsL_mem.mp hr
  rcases List.mem_or_eq_of_mem_set hv with h1 | rfl
  · exact .inl (refsL_mem.mpr ⟨v, h1, hq⟩)
  · exact (hu hq).imp (fun h2 => refsL_mem.mpr ⟨u, List.mem_of_getElem? (nth_ok h), h2⟩) id
/-- What is in it behind a write was in it, or came with the new value. -/
theorem refs_set {v x : Val} (hs : v.set w x = .ok v') (hr : r ∈ refs v') : r ∈ refs v ∨ r ∈ refs x := by
  induction w generalizing v v' with
  | nil => cases hs; exact .inr hr
  | cons s w ih =>
    have one : ∀ {l : List Val} {n : Nat} {a : Why} {u u' : Val}, nth l n a = .ok u → u.set w x = .ok u' → r ∈ refsL (l.set n u') → r ∈ refsL l ∨ r ∈ refs x := fun h1 h2 h3 => refsL_set h1 h3 (ih h2)
    cases v with
    | alt t l =>
      cases s <;> simp only [Val.set] at hs <;> try simp at hs
      · obtain ⟨u, g1, hs⟩ := Got.bind_ok hs; obtain ⟨u', g2, e⟩ := Got.bind_ok hs; cases e
        exact one g1 g2 hr
      · split at hs
        · rename_i e
          obtain ⟨u, g1, hs⟩ := Got.bind_ok hs; obtain ⟨u', g2, e⟩ := Got.bind_ok hs; cases e
          exact one (by simpa only [Val.sel, e, ite_true] using g1) g2 hr
        · split at hs
          · cases hs; simp only [refs, refsL_spoilt] at hr; exact .inl hr
          · simp at hs
    | tup l =>
      cases s <;> simp only [Val.set] at hs <;> try simp at hs
      all_goals (obtain ⟨u, g1, hs⟩ := Got.bind_ok hs; obtain ⟨u', g2, e⟩ := Got.bind_ok hs; cases e; exact one g1 g2 hr)
    | list l n =>
      cases s <;> simp only [Val.set] at hs <;> try simp at hs
      obtain ⟨u, g1, hs⟩ := Got.bind_ok hs; obtain ⟨u', g2, e⟩ := Got.bind_ok hs; cases e; exact one g1 g2 hr
    | own j l =>
      cases s <;> simp only [Val.set] at hs <;> try simp at hs
      obtain ⟨u, g1, hs⟩ := Got.bind_ok hs; obtain ⟨u', g2, e⟩ := Got.bind_ok hs; cases e; exact one g1 g2 hr
    | _ => cases s <;> simp [Val.set] at hs
/-- All that this one leads to by nodes is there, and stays there behind the write (`F`). -/
def Stays (st : St) (F : Ref → Prop) (r : Ref) : Prop := ∀ k, Reach st r k → Leads st k ∧ F k
theorem Stays.next (h : Stays st F r) (hb : st.objs[r.o]? = some b) (ha : b.arena.isSome = true) (hl : l ∈ refs b.val) : Stays st F l := fun k hk => by
  refine h k ?_
  clear h
  induction hk with
  | here => exact .on .here hb ha hl
  | on _ h1 h2 h3 ih => exact .on ih h1 h2 h3
/-- **Behind a write all that was there, and stays, is there.** -/
theorem there_write {st st' : St} (ho : ∀ (o : Nat) (b' : Obj), st'.objs[o]? = some b' → ∃ b, st.objs[o]? = some b ∧ b'.arena = b.arena ∧ (b'.val = b.val ∨ ∃ w v, b.val.set w x = .ok v ∧ b'.val = v))
    (hF : ∀ k, Leads st k → F k → Leads st' k) (hx : ∀ l ∈ refs x, Stays st F l) (hr : Stays st F r) : There st' r := by
  intro k hk
  have : Stays st F k := by
    induction hk with
    | here => exact hr
    | on _ h1 h2 h3 ih =>
      obtain ⟨b, g1, g2, g3⟩ := ho _ _ h1
      rcases g3 with g3 | ⟨w, v, g3, g4⟩
      · exact ih.next g1 (by rw [← g2]; exact h2) (by rw [← g3]; exact h3)
      · rw [g4] at h3
        rcases refs_set g3 h3 with h4 | h4
        · exact ih.next g1 (by rw [← g2]; exact h2) h4
        · exact hx _ h4
  exact hF k (this k .here).1 (this k .here).2
/-! ## What the judge compares -/
theorem und_split (h : Und w k r) : ∃ k1, k = k1 ++ r ∧ k1.length = w.length := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons _ _ ih => obtain ⟨k1, h1, h2⟩ := ih; exact ⟨_ :: k1, by rw [h1]; rfl, by simp [h2]⟩
theorem stp_pos {x y : Judge.S} {s s' : Sel} (h1 : Stp D t x s) (h2 : Stp D t' y s') (h : pos s = pos s') (hm : meets l k = true) : meets (x :: l) (y :: k) = true := by
  have ex : ∀ {t x s}, Stp D t x s → (∃ n, x = .part n ∧ n = pos s) ∨ (∃ e u n, x = .in_ e u n ∧ n = pos s) ∨ x = .elem ∨ x = .cell := by
    intro t x s h
    cases s with
    | part n => cases x <;> (try cases t) <;> simp [Stp] at h; all_goals exact .inl ⟨_, rfl, h⟩
    | idx n =>
      cases t with
      | arr => have h : x = .elem := by cases x <;> exact h
               exact .inr (.inr (.inl h))
      | list _ t =>
        have h : x = cellOf D t := by cases x <;> exact h
        rw [h]; unfold cellOf; split; exact .inr (.inr (.inl rfl)); exact .inr (.inr (.inr rfl))
      | _ => simp [Stp] at h
    | in_ u n raw =>
      cases t <;> (try cases x) <;> simp [Stp] at h
      exact .inr (.inl ⟨_, _, _, rfl, h.2.2⟩)
  rcases ex h1 with ⟨n, rfl, e1⟩ | ⟨e, u, n, rfl, e1⟩ | rfl | rfl <;> rcases ex h2 with ⟨m, rfl, e2⟩ | ⟨e', u', m, rfl, e2⟩ | rfl | rfl <;> simp only [meets, hm, Bool.and_true, beq_iff_eq, Bool.or_eq_true]
  · rw [e1, e2, h]
  · exact .inr (by rw [e1, e2, h])
theorem endOf_two : endOf D b t = [] ∨ endOf D b t = [.run] := by
  unfold endOf; split
  · split; exact .inr rfl; exact .inl rfl
  · exact .inl rfl
/-- **Ways that can be told apart part somewhere.** `e`: further, into what a slice leads to. -/
theorem meets_und (hu : Und w (k ++ e) r) (hl : Along D b t l k) (ha : Along D false t' a w) : meets l a = true := by
  induction w generalizing k t t' l a r with
  | nil =>
    simp only [Along, endOf] at ha
    have : a = [] := by rw [ha]; cases t' <;> simp
    subst this; cases l with | nil => simp [meets] | cons x l => cases x <;> simp [meets]
  | cons s w ih =>
    cases a with
    | nil => simp [Along] at ha
    | cons y a =>
      obtain ⟨h1, u, _, h2⟩ := ha
      cases k with
      | nil =>
        simp only [Along] at hl
        have : l = [] ∨ l = [.run] := by rw [hl]; exact endOf_two
        rcases this with rfl | rfl
        · simp [meets]
        · cases a <;> simp [meets]
      | cons s' k =>
        cases l with
        | nil => simp [Along] at hl
        | cons x l =>
          obtain ⟨g1, u', _, g2⟩ := hl
          cases hu with
          | cons hp hu => exact stp_pos g1 h1 hp.symm (ih hu g2 h2)
theorem along_drop (h : Along D b t l (k1 ++ r)) (ht : tyAt D t k1 = some u) : Along D b u (l.drop k1.length) r := by
  induction k1 generalizing t l with
  | nil => simp only [tyAt, Option.some.injEq] at ht; subst ht; exact h
  | cons s k1 ih =>
    cases l with
    | nil => simp [Along] at h
    | cons x l =>
      obtain ⟨_, u', h1, h2⟩ := h
      simp only [tyAt, h1, Option.bind] at ht
      exact ih h2 ht
theorem along_len (h : Along D false t a w) : a.length = w.length := by
  induction w generalizing t a with
  | nil => simp only [Along, endOf] at h; rw [h]; cases t <;> simp
  | cons s w ih =>
    cases a with
    | nil => simp [Along] at h
    | cons x a => obtain ⟨_, _, _, h⟩ := h; simp [ih h]
/-- The way of the judge tells all that may be something else. -/
theorem along_marks (h : Along D b t l r) (hi : e = [] ∨ b = true ∧ ∃ i, e = [.idx i]) : ∀ m ∈ marksOf D t (r ++ e), m ∈ insides l := by
  induction r generalizing t l with
  | nil =>
    rcases hi with rfl | ⟨rfl, i, rfl⟩
    · simp [marksOf]
    · intro m hm
      simp only [Along] at h
      cases t <;> simp [marksOf, tySel] at hm
      · rename_i n t
        by_cases hn : D.numbers Defs.deep t = true
        · simp [hn] at hm
        · simp only [endOf, hn, Bool.not_false, Bool.and_self, ite_true, Bool.true_and, Bool.not_eq_true'] at h hm
          simp at hm h; subst h hm; simp [insides]
      all_goals (try (split at hm <;> simp [marksOf] at hm))
  | cons s r ih =>
    cases l with
    | nil => simp [Along] at h
    | cons x l =>
      obtain ⟨h1, u, h2, h3⟩ := h
      intro m hm
      simp only [List.cons_append, marksOf, h2, List.mem_append] at hm
      have tail : ∀ {z}, z ∈ insides l → z ∈ insides (x :: l) := fun hz => by
        unfold insides at hz ⊢; rw [List.filterMap_cons]; split
        · exact hz
        · exact List.mem_cons_of_mem _ hz
      rcases hm with hm | hm
      · cases t <;> cases s <;> simp only [List.not_mem_nil] at hm
        · rename_i n t i
          by_cases hn : D.numbers Defs.deep t = true
          · simp [hn] at hm
          · simp [hn] at hm; subst hm
            have : x = .cell := by simpa [Stp, cellOf, hn] using h1
            subst this; simp [insides]
        · simp at hm; subst hm
          cases x <;> simp [Stp] at h1
          rw [h1.1]; simp [insides]
      · exact tail (ih h3 m hm)
/-! ## A reference behind a write -/
/-- Where it leads by the types, also into what a slice shows. -/
def Ext (k : Ref) (e : List Sel) : Prop := e = [] ∨ ∃ i n j, k.s = some (i, n) ∧ j < n ∧ e = [.idx (i + j)]
def RefT (S : World) (T : Objs) (k : Ref) : Prop := ∀ e, Ext k e → ∃ t, tyAt S.D (T k.o).ty (k.way ++ e) = some t
/-- If it leads into what is written, then nothing on the rest of its way may be something else then. -/
def Safe (S : World) (T : Objs) (tw : Ty) (a : Base.At) (k : Ref) : Prop := k.o = a.o → ∀ e, Ext k e → ∀ k1 r, Und a.way (k.way ++ e) r → k.way ++ e = k1 ++ r →
  tyAt S.D (T k.o).ty k1 = some tw → ∀ m ∈ marksOf S.D tw r, m ∉ turns S.D tw
/-- Nothing dies by it: it is no arena that is written as a whole. -/
def Lasts (st st' : St) : Prop := ∀ (o : Nat) (b b' : Obj), st.objs[o]? = some b → st'.objs[o]? = some b' → b'.live = b.live
/-- What a write does to memory. -/
theorem write_objs {st st' : St} {a : Base.At} {x : Val} (h : st.write a x = .ok st') : st'.objs.length = st.objs.length ∧ ∀ (o : Nat) (b : Obj), st.objs[o]? = some b → ∃ b' : Obj, st'.objs[o]? = some b' ∧ b'.arena = b.arena ∧
    (o ≠ a.o ∧ b'.val = b.val ∨ o = a.o ∧ b.live = true ∧ b.val.set a.way x = .ok b'.val) := by
  simp only [St.write, bind] at h
  obtain ⟨c, h1, h⟩ := Got.bind_ok h; obtain ⟨v, h2, h⟩ := Got.bind_ok h; cases h
  have hc : st.objs[a.o]? = some c ∧ c.live = true := by
    unfold St.obj at h1; split at h1
    · split at h1
      · rename_i e e2; cases h1; exact ⟨e, e2⟩
      · simp at h1
    · simp at h1
  have hlt := (List.getElem?_eq_some_iff.mp hc.1).1
  refine ⟨by dsimp only; split <;> simp, fun o b hb => ?_⟩
  have one : ∃ b' : Obj, (st.objs.set a.o { c with val := v, log := (a.way, st.now + 1) :: c.log })[o]? = some b' ∧ b'.arena = b.arena ∧ (o ≠ a.o ∧ b'.val = b.val ∨ o = a.o ∧ b.live = true ∧ b.val.set a.way x = .ok b'.val) := by
    by_cases e : a.o = o
    · subst e; rw [hc.1] at hb; cases hb
      exact ⟨{ c with val := v, log := (a.way, st.now + 1) :: c.log }, by rw [List.getElem?_set_self hlt], rfl, .inr ⟨rfl, hc.2, h2⟩⟩
    · exact ⟨b, by rw [List.getElem?_set_ne e]; exact hb, rfl, .inl ⟨Ne.symm e, rfl⟩⟩
  obtain ⟨b', h3, h4, h5⟩ := one
  dsimp only; split
  · refine ⟨if b'.arena.any (· / 256 == a.o) then { b' with live := false } else b', by rw [List.getElem?_map, h3]; rfl, ?_⟩
    split <;> exact ⟨h4, h5⟩
  · exact ⟨b', h3, h4, h5⟩
/-- **What a reference leads to is there behind the write.** -/
theorem leads_write (hm : Mem S T st) (hw : st.write a x = .ok st') (hl : Lasts st st') (ha : tyAt S.D (T a.o).ty a.way = some tw) (hx : Fits S false U x tw)
    (hk : Leads st k) (ht : RefT S T k) (hs : Safe S T tw a k) : Leads st' k := by
  obtain ⟨b, h1, h2, h3, h4⟩ := leads_iff.mp hk
  obtain ⟨b', g1, _, g2⟩ := (write_objs hw).2 _ _ h1
  have hv : b'.live = true := by rw [hl _ _ _ h1 g1]; exact h2
  have key : ∀ e, Ext k e → Has b.val (k.way ++ e) → Has b'.val (k.way ++ e) := by
    intro e he hh
    rcases g2 with ⟨_, g2⟩ | ⟨e1, _, g2⟩
    · rw [g2]; exact hh
    · obtain ⟨tk, htk⟩ := ht e he
      rw [← e1] at ha
      refine write_has (hm.fits _ _ h1) g2 hh ha htk fun k1 r y q1 q2 q3 q4 q5 q6 => ?_
      exact calm_has q4 q5 hx q6 (calm_of (d := Defs.deep) q6 (hs e1 e he k1 r q1 q2 q3))
  exact leads_iff.mpr ⟨b', g1, hv, by simpa using key [] (.inl rfl) (by simpa using h3), fun i n e j hj => key _ (.inr ⟨i, n, j, e, hj, rfl⟩) (h4 i n e j hj)⟩
/-! ## The judge says so -/
/-- **No hit in one and the same thing: it is safe.** `hq`: said without what is excused. -/
theorem safe_of_hits {c : Cx} {l q : Loan} (htx : q.loc ≠ .text) (ho : k.o = a.o → l.loc = q.loc) (hone : One l.loc ∨ l.loc = .node)
    (hl : One l.loc → Along S.D k.s.isSome (T k.o).ty l.way k.way) (hq : One q.loc → Along S.D false (T a.o).ty q.way a.way)
    (hn : l.loc = .node → ∀ e, Ext k e → ∀ k1 r, k.way ++ e = k1 ++ r → ∀ t, tyAt S.D (T k.o).ty k1 = some t → ∀ m ∈ marksOf S.D t r, m ∈ insides l.way)
    (hh : c.hits q (.of (turns S.D tw)) quiet l = none) : Safe S T tw a k := by
  intro eo e he k1 r hu hk1 ht m hm hin
  have eloc := ho eo
  -- What may be something else is asked for, whoever is excused.
  have hne : turns S.D tw ≠ [] := by intro h; rw [h] at hin; simp at hin
  have hof : Hit.of (turns S.D tw) = .turn (turns S.D tw) := by unfold Hit.of; cases h : turns S.D tw with | nil => exact absurd h hne | cons => rfl
  rw [hof] at hh
  have hb : e = [] ∨ k.s.isSome = true ∧ ∃ i, e = [.idx i] := he.imp id fun ⟨i, n, j, h1, _, h2⟩ => ⟨by rw [h1]; rfl, _, h2⟩
  unfold Cx.hits at hh
  rcases hone with hone | hone
  · have hx : c.exact l.loc = true := by cases h : l.loc <;> rw [h] at hone <;> simp_all [One, Cx.exact]
    have hl := hl hone; have hq := hq (by rw [← eloc]; exact hone)
    have hmeet : meets l.way q.way = true := meets_und hu hl hq
    have hdrop : m ∈ insides (l.way.drop q.way.length) := by
      -- The rest of the way is in both.
      have hlen : k1.length = q.way.length := by
        obtain ⟨k2, h1, h2⟩ := und_split hu
        rw [along_len hq, ← h2]; rw [hk1] at h1; rw [List.append_cancel_right h1]
      rw [← hlen]
      by_cases hr : k1.length ≤ k.way.length
      · obtain ⟨r0, h0⟩ : ∃ r0, k.way = k1 ++ r0 := ⟨k.way.drop k1.length, by
          have := congrArg (List.take k1.length) hk1
          rw [List.take_append_of_le_length hr, List.take_left] at this
          exact (List.take_append_drop k1.length k.way).symm.trans (by rw [this])⟩
        have h9 : r = r0 ++ e := by rw [h0, List.append_assoc] at hk1; exact (List.append_cancel_left hk1).symm
        rw [h0] at hl
        rw [h9] at hm
        exact along_marks (along_drop hl ht) hb m hm
      · -- It ends in the element itself: nothing is left of the way.
        have : r = [] := by
          have := congrArg List.length hk1
          rcases hb with rfl | ⟨_, i, rfl⟩ <;> simp at this <;> exact List.eq_nil_of_length_eq_zero (by omega)
        subst this; simp [marksOf] at hm
    have ht2 : l.loc ≠ .text := by rw [eloc]; exact htx
    have hr2 : l.loc ≠ .raw := by intro h; rw [h] at hone; exact hone
    rw [← eloc] at hh
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq, ht2, hr2, or_self, ite_false, hx, hmeet, Bool.not_true, Bool.and_false, ite_true, List.any_eq_true, Bool.false_eq_true] at hh
    split at hh
    · simp at hh
    · split at hh
      · simp at hh
      · rename_i h; exact h ⟨m, hdrop, by simpa using hin⟩
  · have hx : c.exact l.loc = false := by rw [hone]; rfl
    have h5 := hn hone e he k1 r hk1 tw ht m hm
    have ht2 : l.loc ≠ .text := by rw [hone]; simp
    have hr2 : l.loc ≠ .raw := by rw [hone]; simp
    rw [← eloc] at hh
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq, ht2, hr2, or_self, ite_false, hx, Bool.false_and, List.any_eq_true, Bool.false_eq_true] at hh
    split at hh
    · simp at hh
    · split at hh
      · simp at hh
      · rename_i h; exact h ⟨m, h5, by simpa using hin⟩
end Ku.Cover
