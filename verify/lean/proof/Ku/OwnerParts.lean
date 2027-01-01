import Ku.OwnerVars
/-! # Parts, and names for them -/
namespace Ku.Owner
set_option autoImplicit true
open Ku.Base Ku.Judge Ku.Cover
variable {S : World} {T U : Objs} {st st' : St} {ρ ρ' : Env} {pr : Prog} {k s0 : Nat} {A B : Tab}
/-- What was given away out of something with an owner is not there again. -/
def Holes (S : World) (T : Objs) (st st' : St) : Prop := ∀ (o : Nat) (b : Obj) s, own S (T o).ty = true → st.objs[o]? = some b → b.val.sel s = .ok .none → ∃ c : Obj, st'.objs[o]? = some c ∧ c.val.sel s = .ok .none
theorem Holes.same (h : Same st st') : Holes S T st st' := fun _ b _ _ h1 h2 => ⟨b, by rw [h.objs]; exact h1, h2⟩
theorem Holes.trans (h : Holes S T st s1) (k : Holes S T s1 st') : Holes S T st st' := fun o b s ho h1 h2 => by
  obtain ⟨c, h3, h4⟩ := h o b s ho h1 h2; exact k o c s ho h3 h4
theorem Holes.push (h : st'.objs = st.objs ++ [b]) : Holes S T st st' := fun o c _ _ hc h2 => ⟨c, by rw [h, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]; exact hc, h2⟩
theorem Holes.le (hl : Objs.le T U) (hm : st.objs.length = T.n) (h : Holes S U st st') : Holes S T st st' := fun o b s ho h1 => h o b s (by rw [hl.2 _ (by rw [← hm]; exact (List.getElem?_eq_some_iff.mp h1).1)]; exact ho) h1
theorem nth_none {l : List Val} (h : nth l n w = .ok v) : l[n]? = some v := nth_ok h
theorem nth_of {l : List Val} (h : l[n]? = some v) : nth l n w = .ok v := by unfold nth; rw [h]
theorem set_none {v : Val} (h : v.set (s :: r) .none = .ok v') (hs : v.sel q = .ok .none) : v'.sel q = .ok .none := by
  have put : ∀ {l : List Val} {n m : Nat} {y : Val}, l[m]? = some .none → (∀ z, l[n]? = some z → z.set r .none = .ok y) → (l.set n y)[m]? = some .none := by
    intro l n m y h1 h2
    rw [List.getElem?_set]; split
    · rename_i e; subst e
      have := h2 _ h1
      cases r with
      | nil => cases this; rw [ite_eq_left (List.getElem?_eq_some_iff.mp h1).1]
      | cons a b => have := (set_some this).1; simp at this
    · exact h1
  have two : ∀ {l : List Val} {n : Nat} {w : Why} {g : Val → Val}, ((nth l n w).bind fun y => (y.set r .none).bind fun y => .ok (g y)) = .ok v' → ∃ y, v' = g y ∧ ∀ z, l[n]? = some z → z.set r .none = .ok y := by
    intro l n w g h; obtain ⟨z, h1, h⟩ := Got.bind_ok h; obtain ⟨y, h2, h⟩ := Got.bind_ok h; cases h
    exact ⟨y, rfl, fun z' h3 => by rw [nth_ok h1] at h3; cases h3; exact h2⟩
  have spoil : ∀ {l : List Val} {m : Nat}, l[m]? = some .none → (spoiltL l)[m]? = some .none := by
    intro l; induction l with
    | nil => intro m h; simp at h
    | cons a l ih => intro m h; cases m with
      | zero => simp at h; subst h; rfl
      | succ m => simp at h; simp only [spoiltL, List.getElem?_cons_succ]; exact ih h
  unfold Val.set at h
  split at h
  · obtain ⟨y, rfl, h2⟩ := two h
    cases q <;> simp only [Val.sel] at hs ⊢ <;> first | exact nth_of (put (nth_ok hs) h2) | simp at hs
  · obtain ⟨y, rfl, h2⟩ := two h
    cases q <;> simp only [Val.sel] at hs ⊢ <;> first | exact nth_of (put (nth_ok hs) h2) | simp at hs
  · obtain ⟨y, rfl, h2⟩ := two h
    cases q <;> simp only [Val.sel] at hs ⊢ <;> first | exact nth_of (put (nth_ok hs) h2) | simp at hs
  · obtain ⟨y, rfl, h2⟩ := two h
    cases q <;> simp only [Val.sel] at hs ⊢ <;> first | exact nth_of (put (nth_ok hs) h2) | simp at hs
  · obtain ⟨y, rfl, h2⟩ := two h
    cases q <;> simp only [Val.sel] at hs ⊢ <;> try (simp at hs; done)
    · exact nth_of (put (nth_ok hs) h2)
    · split at hs
      · rename_i e; rw [ite_eq_left e]; exact nth_of (put (nth_ok hs) h2)
      · rename_i e; rw [ite_eq_right e]; exact hs
  · split at h
    · rename_i e; subst e
      simp only [Val.sel, ite_true] at h
      obtain ⟨y, rfl, h2⟩ := two h
      cases q <;> simp only [Val.sel] at hs ⊢ <;> try (simp at hs; done)
      · exact nth_of (put (nth_ok hs) h2)
      · split at hs
        · rename_i e; rw [ite_eq_left e]; exact nth_of (put (nth_ok hs) h2)
        · rename_i e; rw [ite_eq_right e]; exact hs
    · split at h
      · cases h
        cases q <;> simp only [Val.sel] at hs ⊢ <;> try (simp at hs; done)
        · exact nth_of (spoil (nth_ok hs))
        · split at hs
          · rename_i e; rw [ite_eq_left e]; exact nth_of (spoil (nth_ok hs))
          · rename_i e; rw [ite_eq_right e]; exact hs
      · simp at h
  · simp at h
  · simp at h
theorem Holes.take (h : st.write a .none = .ok st') (hw : a.way = [] → own S (T a.o).ty = false) : Holes S T st st' := fun o b s ho h1 h2 => by
  obtain ⟨_, b0, v', h3, _, h4, h5⟩ := write_each h
  obtain ⟨c, h6, _, h7⟩ := h5 o b h1
  refine ⟨c, h6, ?_⟩
  rw [h7]; split
  · rename_i e; subst e; rw [h3] at h1; cases h1
    cases hq : a.way with
    | nil => rw [hw hq] at ho; simp at ho
    | cons r w => rw [hq] at h4; exact set_none h4 h2
  · exact h2
/-- The type of what lies at a place that is free. -/
theorem free_ty (h : free S k p = true) : ∃ q, Shape.place S k p = some q ∧ own S q.1 = false := by
  unfold free at h; split at h
  · rename_i u b m e; exact ⟨_, e, by simpa using h⟩
  · simp at h
theorem AdrM.top (ha : AdrM S T a (u, false, m)) (h : a.way = []) : (T a.o).ty = u := by have := ha.at_; rw [h] at this; simpa [tyAt] using this
/-- What a part does that takes nothing with an owner. -/
def Light (S : World) (T : Objs) (st : St) (q : Val × St) : Prop := q.2.lost = st.lost ∧ (∀ {P : Nat → Prop}, Rel S T P st q.2) ∧ Holes S T st q.2 ∧ q.1 ≠ .none
theorem Light.same (h : Same st s1) (hl : s1.lost = st.lost) (hv : v ≠ .none) : Light S T st (v, s1) := ⟨hl, .same h, .same h, hv⟩
theorem ref_some {a b c d e f} : Val.ref a b c d e f ≠ .none := by simp
theorem part_light {p : Part} (hf : Fine S T k ρ st) (hk : AskT S T k known) (hs : Shape.part S k t p = true) (hp : light S k p = true) : Calm (p.make st ρ known) (Light S T st) := by
  cases p with
  | num e =>
    unfold Part.make; split <;> rename_i e1 <;> try (injection e1; done)
    all_goals first | (cases e1; done) | (injection e1 with e2; subst e2)
    · exact Calm.bind calm_find fun (a, s1) h1 h2 => calm_read.bind fun _ _ _ => calm_num.bind fun (n, s2) h3 h4 =>
        .same (((find_same h1).trans (num_same h3)).trans same_saw) ((lost_saw.trans h4).trans h2) (by simp)
    · exact Calm.bind calm_eval fun (n, s1) h1 h2 => .same (eval_same h1) h2 (by simp)
  | take p mv =>
    obtain ⟨⟨u, b, m⟩, h1, h2⟩ := free_ty hp
    simp only [Shape.part, h1] at hs; split at hs
    · rename_i u' m' e; cases e
      refine Calm.bind calm_find fun (a, s1) h3 h4 => Calm.bind calm_read fun v h5 _ => ?_
      have ha := find_adr hf.mem hf.env hf.glob hk h1 h3
      have hsm := find_same h3
      split
      · bad
      · rename_i hn
        split
        · refine calm_write.bind fun s2 h6 h7 => ⟨h7.trans h4, ?_, ?_, fun e => hn e⟩
          · exact .trans (.same hsm) (.write h6 fun hw ho => by rw [AdrM.top ha hw, h2] at ho; simp at ho)
          · exact .trans (.same hsm) (.take h6 fun hw => by rw [AdrM.top ha hw]; exact h2)
        · have := free_owned (mem_read (hsm.mem hf.mem) h5 ha.at_) h2
          simp only [this, List.isEmpty_nil, ite_true]
          exact .same (hsm.trans same_saw) (lost_saw.trans h4) fun e => hn e
    · simp at hs
  | lend p w as =>
    refine Calm.bind calm_find fun (a, s1) h3 h4 => Calm.bind calm_read fun v h5 _ => ?_
    have hsm := find_same h3
    have around : Calm (match a.way.getLast? with
      | some (.idx _) => (s1.read { o := a.o, way := a.way.dropLast }).bind fun v => (count v).bind fun n => .ok (some (a.way.dropLast, n))
      | _ => .ok none) (Any : Option (List Sel × Nat) → Prop) := by
      split; exact calm_read.bind fun _ _ _ => calm_count.bind fun _ _ _ => trivial; trivial
    have two : Calm (match a.s with | some s => .ok s | _ => (count v).bind fun n => .ok (0, n)) (Any : Nat × Nat → Prop) := by
      split; trivial; exact calm_count.bind fun _ _ _ => trivial
    have c1 := (hsm.trans (same_coin (st := s1)))
    have l1 : s1.coin.2.lost = st.lost := lost_coin.trans h4
    have c2 := c1.trans (same_coin (st := s1.coin.2))
    have l2 : s1.coin.2.coin.2.lost = st.lost := lost_coin.trans l1
    cases as with
    | one => exact .same hsm h4 ref_some
    | all => exact two.bind fun _ _ _ => .same hsm h4 ref_some
    | cut => exact two.bind fun _ _ _ => .same c2 l2 ref_some
    | some_ =>
      refine two.bind ?_
      intro q _ _
      obtain ⟨i,n⟩ := q
      dsimp only
      split
      · trivial
      · exact Light.same c1 l1 ref_some
    | other =>
      refine around.bind ?_
      intro q _ _
      cases q with
      | none => exact Light.same c1 l1 ref_some
      | some q =>
        obtain ⟨u,n⟩ := q
        dsimp only
        split
        · exact Light.same c1 l1 ref_some
        · exact Light.same c1 l1 ref_some
    | rest => exact around.bind fun _ _ _ => .same c2 l2 (by split <;> exact ref_some)
  | text n => exact ⟨rfl, .push rfl, .push rfl, by simp⟩
  | new => exact ⟨rfl, .push rfl, .push rfl, by simp⟩
  | fn j => exact .same Same.rfl_ rfl (by simp)
#print axioms part_light
end Ku.Owner
