import Ku.Runs
/-! # Parts, and what is built of them -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
variable {S : World} {T U : Objs} {st st' : St} {ρ : Env}
theorem gives_fits (h : Fit_ S T v a) (hg : Shape.gives a b = true) : Fit_ S T v b := by
  simp only [Shape.gives, Bool.or_eq_true] at hg
  rcases hg with hg | hg
  · rw [← same_eq _ _ hg]; exact h
  · split at hg
    · rw [← same_eq _ _ hg]
      cases h with
      | none h => exact .none h
      | int h => simp [Ty.int] at h
      | junk h => simp [Ty.int] at h
      | slice h1 h2 h3 h4 => exact .slice h1 h2 (by simp) h4
      | zero => exact .zero
      | code h => simp at h
    · rw [← same_eq _ _ hg]
      cases h with
      | none h => exact .none h
      | int h => simp [Ty.int] at h
      | junk h => simp [Ty.int] at h
      | lent h1 h2 h3 h4 => exact .lent h1 h2 (by simp) h4
      | code h => simp at h
    · simp at hg
theorem isNum_fits (h : isNum t = true) : Fit_ S T (.int n) t := .int (num_or h)
theorem write_asked (h : st.write a v = .ok st') : st'.asked = st.asked := by
  simp only [St.write, bind] at h
  obtain ⟨b, _, h⟩ := Got.bind_ok h; obtain ⟨v', _, h⟩ := Got.bind_ok h
  simp only [Got.ok.injEq] at h; rw [← h]
/-- An address leads somewhere by the types. -/
theorem AdrM.some_ (h : AdrM S T a (t, b, m)) : ∃ u, tyAt S.D (T a.o).ty a.way = some u := by
  have h := h.1.2
  cases b <;> cases hs : a.s <;> simp only [hs] at h
  · exact ⟨_, h⟩
  · obtain ⟨n, h | h | h⟩ := h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
    · rw [h.2.1]; exact ⟨_, rfl⟩
/-- Memory went on: maybe with more objects, all as they are typed. -/
def Grows (S : World) (T : Objs) (st st' : St) (P : Objs → Prop) : Prop := ∃ U, Objs.le T U ∧ Mem S U st' ∧ st'.asked = st.asked ∧ P U
theorem Grows.same (h : Same st st') (hm : Mem S T st) (hp : P T) : Grows S T st st' P := ⟨T, .refl, h.mem hm, h.asked, hp⟩
theorem Grows.then (h : Grows S T st s1 P) (k : ∀ U, Objs.le T U → Mem S U s1 → s1.asked = st.asked → P U → Grows S U s1 st' Q) : Grows S T st st' Q := by
  obtain ⟨U, h1, h2, h3, h4⟩ := h; obtain ⟨V, k1, k2, k3, k4⟩ := k U h1 h2 h3 h4
  exact ⟨V, h1.trans k1, k2, k3.trans h3, k4⟩
theorem Grows.imp (h : Grows S T st st' P) (k : ∀ U, Objs.le T U → P U → Q U) : Grows S T st st' Q := by
  obtain ⟨U, h1, h2, h3, h4⟩ := h; exact ⟨U, h1, h2, h3, k U h1 h4⟩
theorem Grows.on (h : Same st s1) (k : Grows S T s1 st' P) : Grows S T st st' P := by
  obtain ⟨U, h1, h2, h3, h4⟩ := k; exact ⟨U, h1, h2, h3.trans h.asked, h4⟩
theorem Grows.off (k : Grows S T st s1 P) (h : Same s1 st') : Grows S T st st' P := by
  obtain ⟨U, h1, h2, h3, h4⟩ := k; exact ⟨U, h1, h.mem h2, h.asked.trans h3, h4⟩
theorem grows_push (hm : Mem S T st) (i : Is_) (h1 : Fit_ S (T.push i) b.val i.ty) (h2 : i.node = true ↔ b.arena.isSome = true) (h3 : i.text = true → (∃ n, i.ty = .arr n .u8) ∧ i.node = false) (h4 : st'.objs = st.objs ++ [b]) (h5 : st'.asked = st.asked) (nb : S.bare = true → i.node = false)
    (hp : ∀ U, U.n = T.n + 1 → U T.n = i → P U) : Grows S T st st' P := ⟨T.push i, Objs.le_push, mem_push hm h1 h2 h3 h4 nb, h5, hp _ rfl (by show (if T.n = T.n then i else T T.n) = i; rw [ite_eq_left rfl])⟩
/-- What is lent from there. -/
theorem lent_fits (ha : AdrM S T a (u, b, m)) (hw : (m || !w) = true) (hb : b = false) : Fit_ S T (.ref a.o a.way w a.s born false) (.lent u w) := by
  subst hb
  have h := ha.1.2
  cases hs : a.s <;> simp only [hs] at h
  exact .lent ha.1.1 h id fun e => by
    have := ha.2 e; dsimp only at this; refine ⟨?_, this.2 rfl⟩; simpa [this.1] using hw
theorem text_w (ha : AdrM S T a (u, b, m)) (hw : (m || !w) = true) (e : (T a.o).text = true) : w = false := by
  have := ha.2 e; dsimp only at this; simpa [this.1] using hw
theorem slice_fits (ha : AdrM S T a (u, b, m)) (hw : (m || !w) = true) (hs : (b = true ∧ u = t ∨ b = false ∧ ∃ n, u = .arr n t ∨ u = .list n t)) (hz : a.s = some (0, 0) → s = (0, 0)) :
    Fit_ S T (.ref a.o a.way w (some s) born false) (.slice t w) := by
  have h := ha.1.2
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, n, hs⟩
  · cases hq : a.s <;> simp only [hq] at h
    obtain ⟨n, h | h | h⟩ := h
    · exact .slice ha.1.1 (.inl h) id (text_w ha hw)
    · exact .slice ha.1.1 (.inr h) id (text_w ha hw)
    · rw [hz h.2.2, h.1, h.2.1]; exact .zero
  · cases hq : a.s <;> simp only [hq] at h
    rcases hs with rfl | rfl
    · exact .slice ha.1.1 (.inl h) id (text_w ha hw)
    · exact .slice ha.1.1 (.inr h) id (text_w ha hw)
theorem part_keeps {p : Part} (hm : Mem S T st) (he : EnvT S T k ρ) (hg : GlobT S T) (hk : AskT S T k known) (h : Shape.part S k t p = true) (ok : p.make st ρ known = .ok (v, st')) :
    Grows S T st st' fun U => Fit_ S U v t := by
  cases p with
  | num e =>
    simp only [Shape.part, Bool.and_eq_true] at h
    unfold Part.make at ok; split at ok
    · simp only [bind] at ok
      obtain ⟨⟨a, s1⟩, h1, ok⟩ := Got.bind_ok ok; obtain ⟨w, _, ok⟩ := Got.bind_ok ok; obtain ⟨⟨n, s2⟩, h2, ok⟩ := Got.bind_ok ok
      simp only [Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
      exact .same (((find_same h1).trans (num_same h2)).trans same_saw) hm (isNum_fits h.1)
    all_goals first
      | (rename_i e; cases e; done)
      | (rename_i e; injection e with e; subst e; simp only [bind] at ok
         obtain ⟨⟨n, s1⟩, h1, ok⟩ := Got.bind_ok ok; simp only [Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
         exact .same (eval_same h1) hm (isNum_fits h.1))
  | take p mv =>
    simp only [Shape.part] at h; split at h
    · rename_i u m hq
      simp only [Part.make, bind] at ok
      obtain ⟨⟨a, s1⟩, h1, ok⟩ := Got.bind_ok ok; obtain ⟨w, h2, ok⟩ := Got.bind_ok ok
      have ha := find_adr hm he hg hk hq h1
      have hs := find_same h1
      have ht : tyAt S.D (T a.o).ty a.way = some u := by
        have := ha.1.2; cases e : a.s <;> simp only [e] at this; exact this
      have hf := gives_fits (mem_read (hs.mem hm) h2 ht) h
      dsimp only at ok
      split at ok
      · simp at ok
      · split at ok
        · obtain ⟨s2, h3, ok⟩ := Got.bind_ok ok; simp only [Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
          exact .on hs ⟨T, .refl, mem_write (hs.mem hm) (fun _ => ht) (.none rfl) h3, write_asked h3, hf⟩
        · split at ok
          · simp only [Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
            exact .same (hs.trans same_saw) hm hf
          · simp at ok
    · simp at h
  | lend p w as =>
    simp only [Shape.part] at h; split at h
    · simp at h
    · rename_i u b m hq
      simp only [Bool.and_eq_true] at h; obtain ⟨hw, h⟩ := h
      simp only [Part.make, bind] at ok
      obtain ⟨⟨a, s1⟩, h1, ok⟩ := Got.bind_ok ok; obtain ⟨x, h2, ok⟩ := Got.bind_ok ok
      have ha := find_adr hm he hg hk hq h1
      have hs := find_same h1
      dsimp only at ok
      have key : ∀ {t'}, Shape.gives (.slice t' w) t = true → (b = true ∧ u = t' ∨ b = false ∧ ∃ n, u = .arr n t' ∨ u = .list n t') → (as = .all ∨ as = .cut) → Grows S T st st' fun U => Fit_ S U v t := by
        intro t' h3 h4 h5
        rcases h5 with rfl | rfl <;> dsimp only at ok
        · obtain ⟨s, h6, ok⟩ := Got.bind_ok ok
          simp only [Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
          exact .same hs hm (gives_fits (slice_fits ha hw h4 fun e => by rw [e] at h6; cases h6; rfl) h3)
        · obtain ⟨⟨i, n⟩, h6, ok⟩ := Got.bind_ok ok
          simp only [Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
          exact .same ((hs.trans same_coin).trans same_coin) hm (gives_fits (slice_fits ha hw h4 fun e => by rw [e] at h6; cases h6; simp [Nat.mod_one]) h3)
      cases as with
      | one =>
        dsimp only at ok
        simp only [Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
        cases b with
        | false => exact .same hs hm (gives_fits (lent_fits ha hw rfl) h)
        | true =>
          refine .same hs hm (gives_fits ?_ h)
          have := ha.1.2
          cases e : a.s <;> simp only [e] at this
          exact slice_fits ha hw (.inl ⟨rfl, rfl⟩) (fun e2 => by rw [e] at e2; cases e2; rfl)
      | all =>
        cases b with
        | true => exact key h (.inl ⟨rfl, rfl⟩) (.inl rfl)
        | false => cases u <;> simp at h <;> exact key h (.inr ⟨rfl, _, by first | exact .inl rfl | exact .inr rfl⟩) (.inl rfl)
      | cut =>
        cases b with
        | true => exact key h (.inl ⟨rfl, rfl⟩) (.inr rfl)
        | false => cases u <;> simp at h <;> exact key h (.inr ⟨rfl, _, by first | exact .inl rfl | exact .inr rfl⟩) (.inr rfl)
      | some_ => simp at h
      | other => simp at h
      | rest => simp at h
  | text n =>
    simp only [Part.make, Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
    refine grows_push hm ⟨.arr n .u8, false, true⟩ (.arr List.length_replicate fun v hv => ?_) (by simp) (by simp) rfl rfl (fun _ => rfl) fun U h1 h2 => ?_
    · rw [(List.mem_replicate.mp hv).2]; exact .junk (.inl rfl)
    · rw [hm.size]
      refine gives_fits ?_ h
      exact .slice (by omega) (n := n) (.inl (by rw [h2]; rfl)) (by simp) (by simp)
  | new =>
    simp only [Shape.part, Bool.and_eq_true, Bool.not_eq_true'] at h; obtain ⟨nb, h⟩ := h; split at h
    · rename_i t
      simp only [Part.make, Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
      refine grows_push hm ⟨t, true, false⟩ (.none rfl) (by simp) (by simp) rfl rfl (fun e => by rw [nb] at e; cases e) fun U h1 h2 => ?_
      rw [hm.size]; exact .shared (by omega) (by rw [h2]) (by rw [h2]) nb
    · simp at h
  | fn j =>
    simp only [Part.make, Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
    simp only [Shape.part, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
    obtain ⟨nb, h⟩ := h
    refine .same .rfl_ hm (.code (p := S.params j) (r := S.ret j) ?_ rfl rfl (by simp) (fun _ _ _ => rfl) nb)
    rcases h with h | h
    · exact .inl (same_eq _ _ h)
    · exact .inr (same_eq _ _ h)
/-! ## All parts, and how they are put together -/
/-- Each of these is of the type that stands there. -/
def FitL (S : World) (T : Objs) (l : List Val) (ts : List Ty) : Prop := l.length = ts.length ∧ ∀ (n : Nat) v t, l[n]? = some v → ts[n]? = some t → Fit_ S T v t
theorem FitL.nil : FitL S T [] [] := ⟨rfl, by simp⟩
theorem FitL.cons (h : Fit_ S T v t) (k : FitL S T l ts) : FitL S T (v :: l) (t :: ts) := ⟨by simp [k.1], fun n v t h1 h2 => by
  cases n with
  | zero => simp at h1 h2; subst h1 h2; exact h
  | succ n => simp at h1 h2; exact k.2 n v t h1 h2⟩
theorem FitL.head (h : FitL S T (v :: l) (t :: ts)) : Fit_ S T v t := h.2 0 v t rfl rfl
theorem FitL.tail (h : FitL S T (v :: l) (t :: ts)) : FitL S T l ts := ⟨by simpa using h.1, fun n v t h1 h2 => h.2 (n + 1) v t (by simpa using h1) (by simpa using h2)⟩
theorem FitL.le (hl : Objs.le T U) (h : FitL S T l ts) : FitL S U l ts := ⟨h.1, fun n v t h1 h2 => fits_le hl (h.2 n v t h1 h2)⟩
theorem makes_keeps {l : List Part} (hm : Mem S T st) (he : EnvT S T k ρ) (hg : GlobT S T) (h : Shape.parts S k ts l = true) (ok : makes st ρ l = .ok (vs, st')) :
    Grows S T st st' fun U => FitL S U vs ts := by
  induction l generalizing T st ts vs st' with
  | nil =>
    cases ts <;> simp [Shape.parts] at h
    simp only [makes, Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
    exact .same .rfl_ hm .nil
  | cons p l ih =>
    cases ts <;> simp only [Shape.parts, Bool.and_eq_true] at h
    · simp at h
    simp only [makes, bind] at ok
    obtain ⟨⟨v, s1⟩, h1, ok⟩ := Got.bind_ok ok; obtain ⟨⟨r, s2⟩, h2, ok⟩ := Got.bind_ok ok
    simp only [Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
    exact (part_keeps hm he hg .none h.1 h1).then fun U hl hm hf hv => (ih hm (he.le hl) (hg.le hl) h.2 h2).imp fun V hl2 hr => .cons (fits_le hl2 hv) hr
theorem all_parts {l : List Part} (h : l.all (Shape.part S k u) = true) : Shape.parts S k (List.replicate l.length u) l = true := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.all_cons, Bool.and_eq_true] at h; simp only [List.length_cons, List.replicate, Shape.parts, h.1, ih h.2, Bool.and_self]
theorem all_get {l : List α} {P : α → Bool} (h : l.all P = true) (hx : x ∈ l) : P x = true := List.all_eq_true.mp h x hx
theorem make_keeps {l : List Part} (hm : Mem S T st) (he : EnvT S T k ρ) (hg : GlobT S T) (h : Shape.make S k t how l = true) (ok : makes st ρ l = .ok (vs, s1)) (hb : built s1 ρ how vs = .ok v) :
    Grows S T st s1 fun U => Fit_ S U v t := by
  have go : ∀ ts, Shape.parts S k ts l = true → (∀ U, Objs.le T U → FitL S U vs ts → Fit_ S U v t) → Grows S T st s1 fun U => Fit_ S U v t :=
    fun ts h1 h2 => (makes_keeps hm he hg h1 ok).imp h2
  cases how with
  | same =>
    simp only [Shape.make] at h; split at h
    · refine go [t] (by simp [Shape.parts, h]) fun U _ hf => ?_
      cases vs with
      | nil => simp [FitL] at hf
      | cons w r =>
        have := hf.1; simp at this; subst this
        cases hb; exact hf.head
    · simp at h
  | tup =>
    cases hb
    simp only [Shape.make] at h; split at h
    · rename_i ts e; cases t <;> simp [Shape.fields] at e; subst e
      exact go _ h fun U _ hf => .tup hf.1 hf.2
    · rename_i n u _ e; cases t <;> simp [Shape.element] at e; obtain ⟨rfl, rfl⟩ := e; simp only [Bool.and_eq_true, beq_iff_eq] at h
      refine go _ (all_parts h.2) fun U _ hf => .arr (by rw [hf.1, List.length_replicate]; exact h.1) fun v hv => ?_
      obtain ⟨n, hn⟩ := List.getElem?_of_mem hv
      have hlt := (List.getElem?_eq_some_iff.mp hn).1
      exact hf.2 n v _ hn (by rw [List.getElem?_replicate, ite_eq_left (by rw [← List.length_replicate (n := l.length), ← hf.1]; exact hlt)])
    · simp at h
  | empty room slot =>
    cases hb
    simp only [Shape.make] at h; split at h
    · rename_i n u e; cases t <;> simp [Shape.listed] at e; obtain ⟨rfl, rfl⟩ := e
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      refine go _ (all_parts h.1.2) fun U _ hf => .list (by rw [List.length_replicate]; exact h.1.1) (Nat.zero_le _) fun i v _ hv => ?_
      rw [(List.mem_replicate.mp (List.mem_of_getElem? hv)).2]
      split
      · rename_i he
        have h0 : vs = [] := by simpa using he
        subst h0
        have h1 := hf.1; simp at h1
        have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this; simp at h
        obtain ⟨hn, hz⟩ := h.2
        rw [hz]
        exact numerical_shape_fits Defs.deep _ hn
      · exact .none rfl
    · simp at h
  | alt n =>
    cases hb
    simp only [Shape.make] at h; split at h
    · rename_i ts e; cases t <;> simp [Shape.variant] at e
      exact go _ h fun U _ hf => .alt e hf.1 hf.2
    · simp at h
  | wrap n =>
    simp only [Shape.make] at h; split at h
    · rename_i u p e1 e2; cases t <;> simp [Shape.variant] at e1 e2
      refine go [u] (by simp [Shape.parts, h]) fun U _ hf => ?_
      cases vs with
      | nil => simp [FitL] at hf
      | cons w r =>
        have := hf.1; simp at this; subst this
        simp only [built] at hb; split at hb <;> cases hb
        · exact .alt e2 rfl (by simp)
        · exact .alt e1 hf.1 hf.2
    · simp at h
  | own j =>
    cases hb
    simp only [Shape.make, Bool.and_eq_true] at h; obtain ⟨h1, h⟩ := h; split at h
    · rename_i ts e; cases t <;> simp [Shape.fields] at e; subst e
      exact go _ h fun U _ hf => .own ⟨sameL_eq _ _ h1.1, h1.2⟩ hf.1 hf.2
    · simp at h
  | mark j n =>
    simp only [Shape.make, Bool.and_eq_true, Bool.not_eq_true'] at h; obtain ⟨⟨nb, h1⟩, h⟩ := h; split at h
    · have : ∃ x s, v = .mark j x s := by
        unfold built at hb; split at hb <;> simp_all
        all_goals first | exact ⟨_, _, hb.symm⟩ | exact ⟨_, hb.symm⟩ | (obtain ⟨rfl, _⟩ := ‹_ ∧ _›; exact ⟨_, _, hb.symm⟩)
      obtain ⟨x, s, rfl⟩ := this
      refine go _ h fun U _ _ => ?_
      cases t <;> simp [Mean.isMark] at h1
      exact .mark (by simpa [Mean.isMark] using h1) nb
    · simp at h
  | clo j xs =>
    cases hb
    simp only [Shape.make, Bool.and_eq_true, Bool.not_eq_true'] at h; obtain ⟨⟨⟨nb, h1⟩, h2⟩, h3⟩ := h
    refine go _ (all_parts h3) fun U hl _ => .code (.inr (same_eq _ _ h1)) rfl rfl (fun x o hx => ?_) (fun _ _ e => by rw [same_eq _ _ h1] at e; cases e) nb
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.mp hx
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e; obtain ⟨o', e, rfl, rfl⟩ := e
    obtain ⟨k1, k2, k3⟩ := (he.le hl) y o' e
    exact ⟨k1, by rw [k2]; exact same_eq _ _ (all_get (P := fun x => same (S.ty k x) (S.ty j x)) h2 hy), k3⟩
  | bare => simp [Shape.make] at h
end Ku.Cover
