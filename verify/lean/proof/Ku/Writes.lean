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
    | raw => cases s <;> simp [tySel] at h3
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
/-! ## A reference behind a write -/
def RefT (S : World) (T : Objs) (k : Ref) : Prop := ∀ e, Ext k e → ∃ t, tyAt S.D (T k.o).ty (k.way ++ e) = some t
/-- If it leads into what is written, then nothing on the rest of its way may be something else then. -/
def Safe (S : World) (T : Objs) (tw : Ty) (a : Base.At) (k : Ref) : Prop := k.o = a.o → ∀ e, Ext k e → ∀ k1 r, Und a.way (k.way ++ e) r → k.way ++ e = k1 ++ r →
  tyAt S.D (T k.o).ty k1 = some tw → ∀ m ∈ marksOf S.D tw r, m ∉ turns S.D tw
/-- Nothing dies by it: it is no arena that is written as a whole. -/
def Lasts (st st' : St) : Prop := ∀ (o : Nat) (b b' : Obj), st.objs[o]? = some b → st'.objs[o]? = some b' → b'.live = b.live
/-- A write there is told to the caller. -/
def Hit (g : Call) (ρ : Env) (q : Loan) : Prop := ∀ a : Base.At, Way g ρ q false a.o a.way → a.o < g.start → g.kept a.o → g.hit a.o a.way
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
theorem und_cut (h : Und w (k1 ++ r) r) (hl : k1.length = w.length) : Und w (k1 ++ r') r' := by
  induction w generalizing k1 with
  | nil => have : k1 = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
           subst this; exact .nil
  | cons s w ih =>
    cases k1 with
    | nil => simp at hl
    | cons z k1 => cases h with | cons h1 h2 => exact .cons h1 (ih h2 (by simpa using hl))
theorem und_len (h : Und w k r) (hk : k = k1 ++ r) : k1.length = w.length := by
  obtain ⟨k2, h1, h2⟩ := und_split h
  rw [h1] at hk; rw [← h2, List.append_cancel_right hk]
theorem und_app (h : Und (p ++ w) (p ++ k) r) : Und w k r := by
  induction p with
  | nil => exact h
  | cons s p ih => cases h with | cons _ h => exact ih h
theorem app_or {k1 r b s : List α} (h : k1 ++ r = b ++ s) : (∃ x, k1 = b ++ x ∧ s = x ++ r) ∨ ∃ x, b = k1 ++ x ∧ r = x ++ s := by
  rcases List.append_eq_append_iff.mp h with ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩
  · exact .inr ⟨x, h1, h2⟩
  · exact .inl ⟨x, h1, h2⟩
/-- What may be something else behind `k1` lies on the way of the loan, or before that begins. -/
theorem split_marks {D : Defs} {X : List Nat} (hf : k1 ++ r = B ++ rest) (hB : tyAt D t B = some tb) (hr : ∀ m ∈ marksOf D tb rest, m ∈ X) (hk : tyAt D t k1 = some tw)
    (hm : m ∈ marksOf D tw r) : m ∈ X ∨ ∃ rb, B = k1 ++ rb ∧ m ∈ marksOf D tw rb := by
  rcases app_or hf with ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩
  · left; apply hr
    rw [h1, tyAt_app', hB] at hk; rw [h2, marks_app hk]; simp [hm]
  · rw [h1, tyAt_app', hk] at hB; rw [h2, marks_app hB, List.mem_append] at hm
    exact hm.elim (fun h => .inr ⟨x, h1, h⟩) fun h => .inl (hr _ h)
/-- The way of `k`, and what a slice shows, behind `k1`. -/
theorem way_split {k0 : Ref} (hw : way = k0.way ++ r0) (hs : k0.s.isSome = true → r0 = [] → b = true) (hsee : Sees D t k0 u) (hal : Along D b u l r0)
    (he : e = [] ∨ b = true ∧ ∃ i, e = [.idx i]) (hf : way ++ e = k1 ++ r) (hk : tyAt D t k1 = some tw) (hm : m ∈ marksOf D tw r) :
    m ∈ insides l ∨ ∃ e1 rb, (e1 = [] ∨ k0.s.isSome = true ∧ ∃ i, e1 = [.idx i]) ∧ k0.way ++ e1 = k1 ++ rb ∧ m ∈ marksOf D tw rb := by
  obtain ⟨v, g1, g2⟩ := hsee
  have hf' : k1 ++ r = k0.way ++ (r0 ++ e) := by rw [← hf, hw, List.append_assoc]
  cases h : k0.s.isSome with
  | false =>
    rw [h] at g2; simp only [Bool.false_eq_true, ite_false] at g2; subst g2
    exact (split_marks hf' g1 (along_marks hal he) hk hm).imp id fun ⟨rb, h1, h2⟩ => ⟨[], rb, .inl rfl, by simpa using h1, h2⟩
  | true =>
    rw [h] at g2; obtain ⟨u', g2, rfl⟩ := g2
    have key : ∀ i rest, r0 ++ e = .idx i :: rest → (∀ m ∈ marksOf D u' rest, m ∈ insides l) → m ∈ insides l ∨ ∃ e1 rb, (e1 = [] ∨ true = true ∧ ∃ i, e1 = [.idx i]) ∧ k0.way ++ e1 = k1 ++ rb ∧ m ∈ marksOf D tw rb := by
      intro i rest h1 h2
      have g3 : tySel D v (.idx i) = some u' := by cases v <;> simp [tySel] at g2 ⊢ <;> exact g2
      have g4 : tyAt D t (k0.way ++ [.idx i]) = some u' := by rw [tyAt_app', g1]; simp [tyAt, g3]
      exact (split_marks (by rw [hf', h1]; simp) g4 h2 hk hm).imp id fun ⟨rb, h1, h2⟩ => ⟨[.idx i], rb, .inr ⟨rfl, i, rfl⟩, h1, h2⟩
    cases r0 with
    | nil =>
      rcases he with rfl | ⟨_, i, rfl⟩
      · exact .inr ⟨[], r, .inl rfl, by rw [hf']; rfl, hm⟩
      · exact key i [] rfl (by simp [marksOf])
    | cons z r0 =>
      have hi : ∃ i, z = .idx i := by
        cases hz : l with
        | nil => rw [hz] at hal; simp [Along] at hal
        | cons a rest => rw [hz] at hal; obtain ⟨q1, w', q2, q3⟩ := hal; cases z <;> simp [tySel] at q2; exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ := hi
      exact key i (r0 ++ e) rfl fun m hm => along_marks hal he m (by simp [marksOf, tySel, hm])
theorem sees_uniq {D : Defs} (h : Sees D t k u) (h' : Sees D t k u') : u = u' := by
  obtain ⟨v, h1, h2⟩ := h; obtain ⟨v', h3, h4⟩ := h'
  rw [h1] at h3; cases h3
  cases e : k.s.isSome <;> rw [e] at h2 h4
  · exact h2.trans h4.symm
  · obtain ⟨x, h5, h6⟩ := h2; obtain ⟨y, h7, h8⟩ := h4; rw [h5] at h7; cases h7; exact h6.trans h8.symm
/-- **No hit where both ways begin at the same place**: what may be something else then is not on the rest of the way. -/
theorem exact_marks {D : Defs} (hl : Along D b t l rk) (hq : Along D false t q ra) (he : e = [] ∨ b = true ∧ ∃ i, e = [.idx i]) (hu : Und ra (rk ++ e) r) (hk : rk ++ e = k1 ++ r)
    (ht : tyAt D t k1 = some tw) (hm : m ∈ marksOf D tw r) : meets l q = true ∧ m ∈ insides (l.drop q.length) := by
  refine ⟨meets_und hu hl hq, ?_⟩
  have hlen : k1.length = q.length := by rw [along_len hq]; exact und_len hu hk
  rw [← hlen]
  rcases app_or hk.symm with ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩
  · -- It ends in the element itself: nothing is left of the way.
    rcases he with rfl | ⟨_, i, rfl⟩
    · simp at h2; rw [h2.2] at hm; simp [marksOf] at hm
    · cases x with
      | nil =>
        simp at h2 h1; subst h1 h2
        have := along_drop (k1 := k1) (r := []) (by simpa using hl) ht
        exact along_marks this (.inr ⟨by assumption, i, rfl⟩) m hm
      | cons z x => simp at h2; rw [h2.2.2] at hm; simp [marksOf] at hm
  · rw [h1] at hl; rw [h2] at hm
    exact along_marks (along_drop hl ht) he m hm
/-- What the judge has looked at if there was no hit. -/
def NoHit (c : Cx) (l q : Loan) (es : List Nat) : Prop := ∀ m ∈ es, (c.exact l.loc = true → meets l.way q.way = true → m ∉ insides (l.way.drop q.way.length)) ∧ (c.exact l.loc = false → m ∉ insides l.way)
theorem nohit_nil {c : Cx} {l q : Loan} (h : l.way = []) : NoHit c l q es := fun _ _ => ⟨fun _ _ => by rw [h]; simp [insides], fun _ => by rw [h]; simp [insides]⟩
/-- What the judge has looked at if there was no hit. -/
theorem no_hit {c : Cx} {l q : Loan} (h : c.hits q (.of es) quiet l = none) (e : l.loc = q.loc) (h1 : l.loc ≠ .text) (h2 : l.loc ≠ .raw) (hm : m ∈ es) :
    (c.exact l.loc = true → meets l.way q.way = true → m ∉ insides (l.way.drop q.way.length)) ∧ (c.exact l.loc = false → m ∉ insides l.way) := by
  have hof : Hit.of es = .turn es := by unfold Hit.of; cases es <;> first | rfl | simp at hm
  rw [hof] at h; unfold Cx.hits at h
  rw [e] at h h1 h2 ⊢
  simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq, h1, h2, or_self, ite_false] at h
  constructor
  · intro hx hmeet hin
    simp only [hx, hmeet, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, ite_true] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i h3; exact h3 (List.any_eq_true.mpr ⟨m, hin, by simpa using hm⟩)
  · intro hx hin
    simp only [hx, Bool.false_and, Bool.false_eq_true, ite_false] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i h3; exact h3 (List.any_eq_true.mpr ⟨m, hin, by simpa using hm⟩)
/-- What nobody follows leads nowhere where something may turn into something else. -/
theorem safe_plain (h : Plain S.D (T k.o).ty k) : Safe S T tw a k := by
  intro _ e he k1 r _ h1 h2 m hm
  have := h e (he.imp id fun ⟨i, n, j, h1, _, h2⟩ => ⟨by rw [h1]; rfl, _, h2⟩); rw [h1, marks_app h2, List.append_eq_nil_iff] at this
  rw [this.2] at hm; simp at hm
/-- A step from where it begins, for the type that is seen there. -/
theorem sees_at {D : Defs} {t0 : Ty} (h : Sees D t0 k t) (ht : tyAt D t0 (k.way ++ w) = some u) (hs : k.s.isSome = true → ∃ i r, w = .idx i :: r) : tyAt D t w = some u := by
  obtain ⟨v, h1, h2⟩ := h
  rw [tyAt_app', h1] at ht; simp only [Option.bind] at ht
  cases e : k.s.isSome with
  | false => rw [e] at h2; simp only [Bool.false_eq_true, ite_false] at h2; rw [h2]; exact ht
  | true =>
    rw [e] at h2; obtain ⟨x, h2, rfl⟩ := h2
    obtain ⟨i, r, rfl⟩ := hs e
    have : tySel D v (.idx i) = some x := by cases v <;> simp [tySel] at h2 ⊢ <;> exact h2
    simp only [tyAt, this, Option.bind] at ht
    simpa [tyAt, tySel] using ht
theorem along_idx {D : Defs} (h : Along D b (.arr n u) l (z :: r)) : ∃ i, z = .idx i := by
  cases l with
  | nil => simp [Along] at h
  | cons a l => obtain ⟨_, w, h, _⟩ := h; cases z <;> simp [tySel] at h; exact ⟨_, rfl⟩
theorem plain_from {r : Ref} (hw : k.way = r.way ++ r0) (hs : r.s.isSome = true → r0 = [] → k.s.isSome = true) (hsee : Sees D t r u) (hal : Along D k.s.isSome u l r0) (hi : insides l = [])
    (hp : Plain D t r) : Plain D t k := by
  intro e he
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro m hm
  rcases way_split (k1 := []) hw hs hsee hal he rfl rfl hm with h | ⟨e1, rb, h1, h2, h3⟩
  · rw [hi] at h; simp at h
  · simp only [List.nil_append] at h2; rw [← h2, hp e1 h1] at h3; simp at h3
/-- What whoever called this function has seen to, for what is written here: `q` is where, and `es` what is something else then. Nobody
can see that from in here, where a parameter may lead to what another one leads to. -/
structure Apart (c : Cx) (g : Call) (ρ : Env) (q : Loan) (es : List Nat) : Prop where
  /-- what the caller is promised (`Since`): a write into what was there before is told, by no name of a variable -/
  hits : ∀ a : Base.At, Way g ρ q false a.o a.way → a.o < g.start → g.kept a.o → g.hit a.o a.way ∧ ∀ x, q.loc ≠ .var x
  /-- and it breaks none of those that are not to be broken -/
  safe : ∀ (a : Base.At) tw, Way g ρ q false a.o a.way → turns g.S.D tw = es → ∀ r, g.safe r → RefT g.S g.T r ∧ Safe g.S g.T tw a r
  /-- nobody else leads to the variables of this call -/
  own : ∀ x k, g.mine x = true → From g ρ (.var x) k → ∀ l k', From g ρ l k' → k'.o = k.o → l = .var x
  /-- what is written by another name is none of the variables that lie outside of a closure -/
  vars : ∀ x k, From g ρ (.var x) k → ∀ k', From g ρ q.loc k' → k'.o = k.o → q.loc = .var x
  /-- and nobody who is asked for here leads into such a variable by another name while it is written -/
  alone : ∀ x k, q.loc = .var x → From g ρ (.var x) k → ∀ l k', g.hot l ∨ Still l → From g ρ l k' → k'.o = k.o → l = .var x
  one : ∀ x d k k', c.exact (.out x d) = true → g.outs x d k → g.outs x d k' → k = k' ∧ d < 2
  noin : ∀ x d l m, g.firm x d l → (.out x d, m) ∉ g.inner
  /-- what lies before where a parameter leads is no other variant then -/
  base : mineOf g q.loc = false → ∀ a : Base.At, Way g ρ q false a.o a.way → ∀ x d k0, g.hot (.out x d) → g.outs x d k0 → k0.o = a.o → ¬(q.loc = .out x d ∧ c.exact q.loc = true) →
    ∀ e k1 rb tw, (e = [] ∨ k0.s.isSome = true ∧ ∃ i, e = [.idx i]) → Und a.way (k0.way ++ e) rb → k0.way ++ e = k1 ++ rb → tyAt g.S.D (g.T k0.o).ty k1 = some tw → ∀ m ∈ marksOf g.S.D tw rb, m ∉ es
  /-- by another name nobody here has a reference to something in it that may be something else then (`Sum.inner`) -/
  other : mineOf g q.loc = false → ∀ a : Base.At, Way g ρ q false a.o a.way → ∀ l k, l.loc ≠ q.loc → mineOf g l.loc = false → g.hot l.loc → Tells g ρ l k → k.o = a.o →
    ∀ e r, Ext k e → Und a.way (k.way ++ e) r → ∀ m ∈ insides l.way, m ∉ es
/-- **What is still good for something behind a write leads to what is there behind it.** `hh`: the judge saw no hit. -/
theorem tells_safe {c : Cx} {q l : Loan} (hA : Apart c g ρ q (turns g.S.D tw)) (ht : Tells g ρ l k) (hq : Way g ρ q false a.o a.way)
    (hhot : g.hot l.loc ∨ Firm g k) (hh : l.loc = q.loc → ¬ Still l.loc → l.loc ≠ .raw → NoHit c l q (turns g.S.D tw)) : Safe g.S g.T tw a k := by
  obtain ⟨⟨k0, t, r0, h1, h2, h3, h4, h5, h6⟩, i1, i2⟩ := ht
  have hfull : Tells g ρ l k := ⟨⟨k0, t, r0, h1, h2, h3, h4, h5, h6⟩, i1, i2⟩
  -- Where nobody follows.
  rcases hhot.symm with hf | hhot
  · exact safe_plain hf.2
  by_cases hs : Still l.loc
  · exact safe_plain (plain_from h3 h4 h5 h6 (i1 hs) (by rw [← h2]; exact (still_plain h1 hs).2))
  have strict : (∃ x, l.loc = .var x) ∨ (∃ x d, l.loc = .out x d ∧ g.outs x d k0) ∨ Safe g.S g.T tw a k := by
    cases e : l.loc <;> rw [e] at hs h1 <;> simp only [Still, not_true_eq_false] at hs
    · exact .inl ⟨_, rfl⟩
    · rcases h1 with h1 | ⟨_, h1, _, _, h7⟩
      · exact .inr (.inl ⟨_, _, rfl, h1⟩)
      · refine .inr (.inr (safe_plain (plain_from h3 h4 h5 h6 ?_ (by rw [← h2]; exact h7.2))))
        apply List.eq_nil_iff_forall_not_mem.mpr; intro m hm
        have := i2 (by rw [e]; rfl) m hm; rw [e] at this
        exact hA.noin _ _ _ m h1.firm this
    · exact h1.elim
  have h1' := h1
  obtain ⟨k0', t', ra, q1, q2, q3, q4, q5, q6⟩ := hq
  have hq : Way g ρ q false a.o a.way := ⟨k0', t', ra, q1, q2, q3, q4, q5, q6⟩
  by_cases heq : l.loc = q.loc
  · have hh := hh heq
    intro eo e he k1 r hu hk1 htw m hm hin
    have hb : e = [] ∨ k.s.isSome = true ∧ ∃ i, e = [.idx i] := he.imp id fun ⟨i, n, j, h1, _, h2⟩ => ⟨by rw [h1]; rfl, _, h2⟩
    have ht1 : l.loc ≠ .text := by intro e; rw [e] at hs; exact hs trivial
    have ht2 : l.loc ≠ .raw := by intro e; rw [e] at h1; exact h1
    have hno := hh hs ht2 m hin
    cases hx : c.exact l.loc with
    | true =>
      -- Both begin at the same place.
      have same : k0'.way = k0.way ∧ k0'.s = k0.s := by
        rcases strict with ⟨x, e⟩ | ⟨x, d, e, h7⟩ | h7
        · rw [e] at h1; rw [← heq, e] at q1; exact ⟨q1.2.1.trans h1.2.1.symm, q1.2.2.trans h1.2.2.symm⟩
        · rw [← heq, e] at q1; rw [e] at hx
          rcases q1 with q1 | ⟨_, _, q1, _⟩
          · have := hA.one _ _ _ _ hx q1 h7; rw [this.1]; exact ⟨rfl, rfl⟩
          · have := (hA.one _ _ _ _ hx h7 h7).2; omega
        · exact absurd hin (h7 eo e he k1 r hu hk1 htw m hm)
      rw [same.1] at q3
      have hsee : t' = t := by
        obtain ⟨v, g1, g2⟩ := q5; rw [same.1, ← eo] at g1; rw [same.2] at g2
        exact sees_uniq ⟨v, g1, g2⟩ h5
      subst hsee
      rw [h3, List.append_assoc] at hu hk1; rw [q3] at hu
      have hu' := und_app hu
      have hk2 : ∃ k2, k1 = k0.way ++ k2 ∧ r0 ++ e = k2 ++ r := by
        rcases app_or hk1.symm with h | ⟨x, h7, h8⟩
        · exact h
        · have := und_len hu hk1; have h9 := congrArg List.length h7; simp only [List.length_append] at this h9
          have hx' : x = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hx'; exact ⟨[], by simpa using h7.symm, by simpa using h8.symm⟩
      obtain ⟨k2, h7, h8⟩ := hk2
      have hlen := und_len hu' h8
      have htw' : tyAt g.S.D t' k2 = some tw := by
        refine sees_at h5 (by rw [← h7]; exact htw) fun hss => ?_
        have hra : ra ≠ [] := by
          intro e; have := q4 (by rw [same.2]; exact hss) e; simp at this
        cases k2 with
        | nil => simp at hlen; exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hra
        | cons z k2 =>
          have harr : ∃ u, t' = .arr 0 u := by obtain ⟨v, _, g2⟩ := h5; rw [hss] at g2; obtain ⟨u, _, g2⟩ := g2; exact ⟨u, g2⟩
          obtain ⟨u, rfl⟩ := harr
          cases r0 with
          | nil =>
            rcases hb with rfl | ⟨_, i, rfl⟩
            · simp at h8
            · simp at h8; exact ⟨i, k2, by rw [h8.1]⟩
          | cons z' r0 => simp at h8; obtain ⟨i, hi⟩ := along_idx h6; exact ⟨i, k2, by rw [← h8.1, hi]⟩
      have := exact_marks h6 q6 hb hu' h8 htw' hm
      exact hno.1 hx this.1 this.2
    | false =>
      rcases way_split h3 h4 h5 h6 hb hk1 htw hm with h7 | ⟨e1, rb, h7, h8, h9⟩
      · exact hno.2 hx h7
      · rcases strict with ⟨x, e⟩ | ⟨x, d, e, h10⟩ | h10
        · rw [e] at hx; simp [Cx.exact] at hx
        · refine hA.base (by rw [← heq, e]; rfl) a hq x d k0 (by rw [← e]; exact hhot) h10 (h2.trans eo) (by rw [← heq, hx]; simp) e1 k1 rb tw h7 ?_ h8 (by rw [h2]; exact htw) m h9 hin
          rw [h8]; exact und_cut (hk1 ▸ hu) (und_len hu hk1)
        · exact h10 eo e he k1 r hu hk1 htw m hm hin
  · intro eo e he k1 r hu hk1 htw m hm hin
    have hb : e = [] ∨ k.s.isSome = true ∧ ∃ i, e = [.idx i] := he.imp id fun ⟨i, n, j, h1, _, h2⟩ => ⟨by rw [h1]; rfl, _, h2⟩
    have mq : mineOf g q.loc = false := by
      cases e : q.loc <;> try rfl
      rename_i x
      rw [e] at q1
      cases hm : g.mine x with
      | false => simp [mineOf, hm]
      | true => exact absurd ((hA.own x k0' hm q1 l.loc k0 h1 (by rw [h2, q2, eo])).trans e.symm) heq
    have ml : mineOf g l.loc = false := by
      cases e : l.loc <;> try rfl
      rename_i x
      rw [e] at h1
      cases hm : g.mine x with
      | false => simp [mineOf, hm]
      | true => exact absurd (e.trans (hA.own x k0 hm h1 q.loc k0' q1 (by rw [h2, q2, eo])).symm) heq
    rcases way_split h3 h4 h5 h6 hb hk1 htw hm with h7 | ⟨e1, rb, h7, h8, h9⟩
    · exact hA.other mq a hq l k heq ml hhot hfull eo e r he hu m h7 hin
    · rcases strict with ⟨x, e⟩ | ⟨x, d, e, h10⟩ | h10
      · rw [e] at h1
        rcases h7 with rfl | ⟨h7, _⟩
        · rw [h1.2.1] at h8; have := (List.append_eq_nil_iff.mp h8.symm).2; rw [this] at h9; simp [marksOf] at h9
        · rw [h1.2.2] at h7; simp at h7
      · refine hA.base mq a hq x d k0 (by rw [← e]; exact hhot) h10 (h2.trans eo) (fun h => heq (e.trans h.1.symm)) e1 k1 rb tw h7 ?_ h8 (by rw [h2]; exact htw) m h9 hin
        rw [h8]; exact und_cut (hk1 ▸ hu) (und_len hu hk1)
      · exact h10 eo e he k1 r hu hk1 htw m hm hin
end Ku.Cover
