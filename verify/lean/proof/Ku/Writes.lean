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
    (hx : ∀ r y, Und w k r → Fit_ S T y tw → Has y r → tyAt S.D tw r = some tk → Has x r) : Has v' k := by
  -- Where the ways part, all is as it was; else it is the same part, of the same type.
  by_cases hu : ∃ r y, Und w k r ∧ Fit_ S T y tw ∧ Has y r ∧ tyAt S.D tw r = some tk
  · obtain ⟨r, y, h1, h2, h3, h4⟩ := hu
    refine set_has hs hk fun r' h5 => ?_
    have : r' = r := by
      clear h2 h3 h4 hx hs hw ht hk
      induction h1 with
      | nil => cases h5; rfl
      | cons _ _ ih => cases h5 with | cons _ h => exact ih h
    subst this; exact hx _ y h1 h2 h3 h4
  · clear hx
    induction w generalizing v v' k t with
    | nil => cases hs; simp only [tyAt, Option.some.injEq] at hw; subst hw; exact absurd ⟨k, v, .nil, hv, hk, ht⟩ hu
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
          exact ih g3 g2 h2 h4 h6 fun ⟨r, z, q1, q2, q3, q4⟩ => hu ⟨r, z, .cons g5 q1, q2, q3, q4⟩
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
end Ku.Cover
