import Ku.OwnerParts
/-! # All parts of a value, and taking one apart -/
namespace Ku.Owner
set_option autoImplicit true
open Ku.Base Ku.Judge Ku.Cover
variable {S : World} {T U : Objs} {st st' : St} {ρ ρ' : Env} {pr : Prog} {k s0 : Nat} {A B : Tab}
theorem Fr.light (h : Fr pr k ρ s0 A st) (ha : Agree S pr k) (hf : Fine S T k ρ st) (hl : Light S T st (v, s1)) : Fr pr k ρ s0 A s1 := h.rel ha hf hl.2.1 (hl.1.trans h.lost)
theorem lt_of (h : Fr pr k ρ s0 A st) (hf : Fine S T k ρ st) : ∀ o, o < s0 → o < T.n := fun o ho => by have := h.le; rw [hf.mem.size] at this; omega
theorem take_whole (h : Fr pr k ρ s0 A st) (hm : y ∈ mine pr k) : Calm ((Part.take ⟨.var y, []⟩ true).make st ρ) fun (v, st') => Fr pr k ρ s0 (A.put y .gone) st' ∧ Rel S T (· < s0) st st' ∧ v ≠ .none := by
  refine Calm.bind (P := fun q => q.2 = st ∧ ∃ o, ρ.lookup y = some o ∧ q.1 = { o := o }) ?_ fun (a, s1) _ ⟨h1, o, h2, h3⟩ => Calm.bind calm_read fun v _ _ => ?_
  · exact calm_env.bind fun o h1 _ => ⟨rfl, o, env_ok h1, rfl⟩
  · dsimp only at h1 h3; subst h1 h3
    split
    · bad
    · rename_i hn
      exact calm_write.bind fun s2 h4 _ => by obtain ⟨k1, k2⟩ := h.write (T := T) (S := S) (b := .gone) hm h2 h4 rfl; exact ⟨k1, k2, fun e => hn e⟩
theorem part_own {p : Part} (h : Fr pr k ρ s0 A st) (ha : Agree S pr k) (hf : Fine S T k ρ st) (hs : Shape.part S k t p = true) (hp : part S pr k A p = some B) :
    Calm (p.make st ρ) fun (v, st') => Fr pr k ρ s0 B st' ∧ Rel S T (· < s0) st st' ∧ v ≠ .none := by
  have light : B = A → light S k p = true → Calm (p.make st ρ) fun (v, st') => Fr pr k ρ s0 B st' ∧ Rel S T (· < s0) st st' ∧ v ≠ .none :=
    fun e hq => (part_light hf .none hs hq).imp fun (v, s1) _ hl => by subst e; exact ⟨h.light ha hf hl, hl.2.1, hl.2.2.2⟩
  cases p with
  | take p mv =>
    simp only [part] at hp; split at hp
    · rename_i hq; cases hp; exact light rfl hq
    · split at hp
      · rename_i y; split at hp
        · rename_i hc; simp only [Bool.and_eq_true] at hc; cases hp; obtain ⟨⟨rfl, _⟩, h1⟩ := hc
          exact take_whole h (owner_of h1)
        · simp at hp
      · simp at hp
  | _ => simp only [part, Option.some.injEq] at hp; exact light hp.symm rfl
theorem makes_own {l : List Part} (h : Fr pr k ρ s0 A st) (ha : Agree S pr k) (hf : Fine S T k ρ st) (hs : ∀ p ∈ l, ∃ t, Shape.part S k t p = true) (hp : parts S pr k A l = some B) :
    Calm (makes st ρ l) fun (vs, st') => Fr pr k ρ s0 B st' ∧ Rel S T (· < s0) st st' ∧ ∀ v ∈ vs, v ≠ .none := by
  induction l generalizing A st T with
  | nil => simp only [parts, Option.some.injEq] at hp; subst hp; exact ⟨h, .refl, by simp⟩
  | cons p l ih =>
    simp only [parts, Option.bind_eq_some_iff] at hp; obtain ⟨A1, h1, h2⟩ := hp
    obtain ⟨t, ht⟩ := hs p (List.mem_cons_self ..)
    refine (part_own h ha hf ht h1).bind fun (v, s1) h3 ⟨k1, k2, k3⟩ => ?_
    obtain ⟨U, hl, hf1, _⟩ := hf.grows (part_keeps hf.mem hf.env hf.glob .none ht h3)
    refine (ih k1 hf1 (fun p hp => hs p (List.mem_cons_of_mem _ hp)) h2).bind fun (vs, s2) h4 ⟨k4, k5, k6⟩ => ?_
    exact ⟨k4, k2.trans (k5.le hl (lt_of h hf)), fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact k3; exact k6 w hw⟩
theorem parts_typed {l : List Part} (h : Shape.parts S k ts l = true) : ∀ p ∈ l, ∃ t, Shape.part S k t p = true := by
  induction l generalizing ts with
  | nil => simp
  | cons p l ih => cases ts <;> simp only [Shape.parts, Bool.and_eq_true] at h
                   · simp at h
                   · intro q hq; rcases List.mem_cons.mp hq with rfl | hq; exact ⟨_, h.1⟩; exact ih h.2 q hq
theorem make_typed {l : List Part} (h : Shape.make S k t how l = true) : ∀ p ∈ l, ∃ t, Shape.part S k t p = true := by
  have all : ∀ {u}, l.all (Shape.part S k u) = true → ∀ p ∈ l, ∃ t, Shape.part S k t p = true := fun h p hp => ⟨_, List.all_eq_true.mp h p hp⟩
  cases how <;> simp only [Shape.make] at h <;> repeat' split at h
  all_goals first
    | (simp at h; done)
    | exact parts_typed h
    | exact all h
    | (simp only [Bool.and_eq_true] at h; first | exact parts_typed h.2 | exact all h.2 | exact all h.1 | exact all h.1.2)
    | (intro p hp; rcases List.mem_singleton.mp hp with rfl; first | exact ⟨_, h⟩ | (simp only [Bool.and_eq_true] at h; exact ⟨_, h.2⟩))
theorem calm_built {vs : List Val} (hs : Shape.make S k t how l = true) (h : ∀ v ∈ vs, v ≠ .none) : Calm (built st ρ how vs) fun v => v ≠ .none := by
  unfold built; repeat' split
  all_goals first
    | bad
    | (exact Calm.ok (h _ (List.mem_cons_self ..)))
    | (simp [Shape.make] at hs; done)
    | (refine Calm.ok ?_; simp; done)
/-! ## Names -/
theorem names_own {l : List (Nat × Part)} (h : Fr pr k ρ s0 A st) (ha : Agree S pr k) (hf : Fine S T k ρ st) (hk : AskT S T k (some (p, a))) (hs : l.all (fun (x, q) => Shape.part S k (S.ty k x) q) = true)
    (hp : names S pr k A l = some B) : Calm (l.foldlM (openE p a) (st, ρ)) fun (st', ρ') => Fr pr k ρ' s0 B st' ∧ Rel S T (· < s0) st st' := by
  induction l generalizing A st T ρ with
  | nil => simp only [names, Option.some.injEq] at hp; subst hp; exact ⟨h, .refl⟩
  | cons x l ih =>
    obtain ⟨x, q⟩ := x
    simp only [List.all_cons, Bool.and_eq_true] at hs
    simp only [names] at hp; split at hp
    · rename_i hq; simp only [Option.bind_eq_some_iff] at hp; obtain ⟨A1, h1, h2⟩ := hp
      refine Calm.bind (P := fun (s2, ρ2) => ∃ U, Objs.le T U ∧ Fine S U k ρ2 s2 ∧ Fr pr k ρ2 s0 A1 s2 ∧ Rel S T (· < s0) st s2) ?_ fun (s2, ρ2) _ ⟨U, k1, k2, k3, k4⟩ => ?_
      · refine (part_light hf hk hs.1 hq).bind fun (v, s1) h3 hl => ?_
        obtain ⟨U, k1, k2, k3⟩ := hf.grows (part_keeps hf.mem hf.env hf.glob hk hs.1 h3)
        refine (set_own (h.light ha hf hl) ha k2 h1 hl.2.2.2).imp fun (s2, ρ2) h4 ⟨k4, k5⟩ => ?_
        obtain ⟨V, k6, k7⟩ := set_keeps k2 k3 h4
        exact ⟨V, k1.trans k6, k7, k4, hl.2.1.trans (k5.le k1 (lt_of h hf))⟩
      · exact (ih k3 k2 (hk.le k1) hs.2 h2).imp fun _ _ ⟨k5, k6⟩ => ⟨k5, k4.trans (k6.le k1 (lt_of h hf))⟩
    · simp at hp
def Slot (st : St) (o : Nat) (s : Sel) : Prop := ∃ b : Obj, st.objs[o]? = some b ∧ b.val.sel s = .ok .none
def selOf (n : Option Nat) (m : Nat) : Sel := match n with | none => .part m | some t => .in_ t m none
theorem set_other (ok : Base.set st ρ x v = .ok (st', ρ')) (h : ρ.lookup x ≠ some o) (hs : Slot st o s) : Slot st' o s := by
  obtain ⟨b, h1, h2⟩ := hs
  unfold Base.set at ok; split at ok
  · rename_i q e
    simp only [bind] at ok; obtain ⟨w, _, ok⟩ := Got.bind_ok ok; obtain ⟨s2, h3, ok⟩ := Got.bind_ok ok; cases ok
    obtain ⟨_, _, v', _, _, _, h4⟩ := write_each h3
    obtain ⟨c, h5, _, h6⟩ := h4 o b (by rw [same_loses.objs]; exact h1)
    exact ⟨c, h5, by rw [h6, ite_eq_right (fun e2 => h (by rw [e]; exact congrArg some e2.symm))]; exact h2⟩
  · cases ok; exact ⟨b, by simp only [Base.new]; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]; exact h1, h2⟩
theorem set_keeps_look (ok : Base.set st ρ x v = .ok (st', ρ')) (hx : y ≠ x) : ρ'.lookup y = ρ.lookup y := by
  unfold Base.set at ok; split at ok
  · simp only [bind] at ok; obtain ⟨w, _, ok⟩ := Got.bind_ok ok; obtain ⟨s2, h3, ok⟩ := Got.bind_ok ok; cases ok; rfl
  · cases ok; simp only [Base.new, List.lookup_cons]; rw [show (y == x) = false by simpa using hx]
theorem set_sel {v : Val} (h : v.set [selOf n m] x = .ok v') (hr : v.sel (selOf n m) = .ok w) : v'.sel (selOf n m) = .ok x := by
  have key : ∀ {l : List Val} {m : Nat} {w' : Why}, nth l m w' = .ok w → nth (l.set m x) m w' = .ok x := fun h => nth_of (List.getElem?_set_self (List.getElem?_eq_some_iff.mp (nth_ok h)).1)
  cases n with
  | none =>
    cases v <;> simp only [selOf, Val.sel] at hr <;> try (simp at hr; done)
    all_goals (simp only [selOf, Val.set, Val.sel, hr, bind, Got.bind, Got.ok.injEq] at h; subst h; exact key hr)
  | some t =>
    cases v <;> simp only [selOf, Val.sel] at hr <;> try (simp at hr; done)
    split at hr
    · rename_i e; subst e
      simp only [selOf, Val.set, Val.sel, ite_true, hr, bind, Got.bind, Got.ok.injEq] at h; subst h
      simp only [selOf, Val.sel, ite_true]; exact key hr
    · simp at hr
theorem isPart_eq (h : isPart y n m q = true) : q = .take ⟨.var y, [stepOf n m]⟩ true := by
  unfold isPart at h; split at h
  · rename_i p; rw [show p = (⟨.var y, [stepOf n m]⟩ : Place) from by simpa using h]
  · simp at h
theorem take_slot (hb : ρ.lookup y = some a.o) (hw : a.way = []) : Calm ((Part.take ⟨.var y, [stepOf n m]⟩ true).make st ρ (some (⟨.var y, []⟩, a))) fun q => Light S T st q ∧ Slot q.2 a.o (selOf n m) := by
  have hfd : st.find ρ (some (⟨.var y, []⟩, a)) ⟨.var y, [stepOf n m]⟩ = .ok ({ a with way := [selOf n m], s := none }, st) := by
    simp only [St.find, List.isPrefixOf, and_self, ite_true, List.length_nil, List.drop_zero]
    cases n <;> simp only [stepOf, St.at_, hw, List.nil_append, selOf]
  simp only [Part.make, bind, hfd, Got.bind]
  refine Calm.bind calm_read fun v h1 _ => ?_
  split
  · bad
  · rename_i hn
    refine calm_write.bind fun s2 h2 h3 => ⟨⟨h3, .write h2 (by simp), .take h2 (by simp), fun e => hn e⟩, ?_⟩
    obtain ⟨_, b, v', h4, _, h5, h6⟩ := write_each h2
    obtain ⟨c, h7, _, h8⟩ := h6 a.o b h4
    refine ⟨c, h7, ?_⟩
    dsimp only at h8; rw [ite_eq_left rfl] at h8; rw [h8]
    obtain ⟨b', h9, _, h10⟩ := read_get h1
    dsimp only at h9 h10; rw [h4] at h9; cases h9
    simp only [Val.get] at h10; obtain ⟨z, h11, _⟩ := Got.bind_ok h10
    exact set_sel h5 h11
theorem namesOf_own {l : List (Nat × Part)} (h : Fr pr k ρ s0 A st) (ha : Agree S pr k) (hf : Fine S T k ρ st) (hb : ρ.lookup y = some a.o) (hw : a.way = []) (hy : own S (S.ty k y) = true) (hk : AskT S T k (some (⟨.var y, []⟩, a)))
    (hs : l.all (fun (x, q) => Shape.part S k (S.ty k x) q) = true) (hp : namesOf S pr k y n ts A l = some B) :
    Calm (l.foldlM (openE ⟨.var y, []⟩ a) (st, ρ)) fun (st', ρ') => Fr pr k ρ' s0 B st' ∧ Rel S T (· < s0) st st' ∧ ρ'.lookup y = some a.o ∧ (∀ s, Slot st a.o s → Slot st' a.o s) ∧ ∀ x q m, (x, q) ∈ l → isPart y n m q = true → Slot st' a.o (selOf n m) := by
  induction l generalizing A st T ρ with
  | nil => simp only [namesOf, Option.some.injEq] at hp; subst hp; exact ⟨h, .refl, hb, fun _ h => h, by simp⟩
  | cons x l ih =>
    obtain ⟨x, q⟩ := x
    simp only [List.all_cons, Bool.and_eq_true] at hs
    simp only [namesOf] at hp; split at hp
    · simp at hp
    rename_i hxy; have hxy : x ≠ y := fun e => hxy (by simp [e])
    split at hp
    · rename_i hq; simp only [Option.bind_eq_some_iff] at hp; obtain ⟨A1, h1, h2⟩ := hp
      have one : Calm (q.make st ρ (some (⟨.var y, []⟩, a))) fun r => Light S T st r ∧ ∀ m, isPart y n m q = true → Slot r.2 a.o (selOf n m) := by
        by_cases hi : ∃ m, isPart y n m q = true
        · obtain ⟨m, hm⟩ := hi; have hm := isPart_eq hm; subst hm
          refine (take_slot hb hw).imp fun r _ ⟨h3, h4⟩ => ⟨h3, fun m' hm' => ?_⟩
          have := isPart_eq hm'; simp only [Part.take.injEq, Place.mk.injEq, List.cons.injEq, and_true, true_and] at this
          have : m = m' := by cases n <;> simp [stepOf] at this <;> exact this
          subst this; exact h4
        · have hq' : light S k q = true := by
            rcases Bool.or_eq_true _ _ ▸ hq with hq | hq
            · exact hq
            · obtain ⟨m, _, hm⟩ := List.any_eq_true.mp hq; exact absurd ⟨m, hm⟩ hi
          exact (part_light hf hk hs.1 hq').imp fun r _ h3 => ⟨h3, fun m hm => absurd ⟨m, hm⟩ hi⟩
      refine Calm.bind (P := fun (s2, ρ2) => ∃ U, Objs.le T U ∧ Fine S U k ρ2 s2 ∧ Fr pr k ρ2 s0 A1 s2 ∧ Rel S T (· < s0) st s2 ∧ ρ2.lookup y = some a.o ∧ (∀ s, Slot st a.o s → Slot s2 a.o s) ∧ ∀ m, isPart y n m q = true → Slot s2 a.o (selOf n m)) ?_ fun (s2, ρ2) _ ⟨U, k1, k2, k3, k4, k5, k6, k7⟩ => ?_
      · refine one.bind fun (v, s1) h3 ⟨hl, hsl⟩ => ?_
        obtain ⟨U, k1, k2, k3⟩ := hf.grows (part_keeps hf.mem hf.env hf.glob hk hs.1 h3)
        refine (set_own (h.light ha hf hl) ha k2 h1 hl.2.2.2).imp fun (s2, ρ2) h4 ⟨k4, k5⟩ => ?_
        obtain ⟨V, k6, k7⟩ := set_keeps k2 k3 h4
        have no : ρ.lookup x ≠ some a.o := fun e => hxy (h.inj x y _ ((h.out x _ e).mp (gets_split h1).1) e hb)
        refine ⟨V, k1.trans k6, k7, k4, hl.2.1.trans (k5.le k1 (lt_of h hf)), by rw [set_keeps_look h4 hxy.symm]; exact hb, fun s ⟨b, e1, e2⟩ => set_other h4 no ?_, fun m hm => set_other h4 no (hsl m hm)⟩
        exact hl.2.2.1 a.o b s (by rw [(hf.env y _ hb).2.1]; exact hy) e1 e2
      · refine (ih k3 k2 k5 (hk.le k1) hs.2 h2).imp fun (s3, ρ3) _ ⟨k8, k9, k10, k11, k12⟩ => ⟨k8, k4.trans (k9.le k1 (lt_of h hf)), k10, fun s hs => k11 s (k6 s hs), fun x' q' m hm hi => ?_⟩
        rcases List.mem_cons.mp hm with e | hm
        · cases e; exact k11 _ (k7 m hi)
        · exact k12 x' q' m hm hi
    · simp at hp
/-- What is left of it has nothing to clean up. -/
theorem left_free {l : List (Nat × Part)} (hv : Fit_ S T v (S.ty k y)) (hk : kind S k y l = some (n, ts)) (h1 : ∀ m u, ts[m]? = some u → own S u = true → v.sel (selOf n m) = .ok .none)
    (h2 : ∀ x q m, (x, q) ∈ l → isPart y n m q = true → v.sel (selOf n m) = .ok .none) : ∀ w ∈ v.left, w.owned = [] := by
  have each : ∀ {l : List Val}, l.length = ts.length → (∀ (m : Nat) w u, l[m]? = some w → ts[m]? = some u → Fit_ S T w u) → (∀ m, own S (ts.getD m .void) = true → m < ts.length → l[m]? = some .none) → ∀ w ∈ l, w.owned = [] := by
    intro l e1 e2 e3 w hw
    obtain ⟨m, hm⟩ := List.getElem?_of_mem hw
    have hlt := (List.getElem?_eq_some_iff.mp hm).1
    have ht := List.getElem?_eq_getElem (l := ts) (i := m) (by omega)
    by_cases ho : own S ts[m] = true
    · have := e3 m (by simp only [List.getD, ht, Option.getD]; exact ho) (by omega); rw [hm] at this; cases this; rfl
    · exact free_owned (e2 m w _ hm ht) (by simpa using ho)
  have get : ∀ {m}, own S (ts.getD m .void) = true → m < ts.length → v.sel (selOf n m) = .ok .none := fun {m} ho hlt => h1 m _ (List.getElem?_eq_getElem hlt) (by simpa only [List.getD, List.getElem?_eq_getElem hlt, Option.getD] using ho)
  unfold kind at hk; split at hk
  · rename_i i a e; rw [e] at hv
    split at hk
    · simp at hk
    cases hk
    cases hv with
    | none => intro w hw; simp [Val.left] at hw; subst hw; rfl
    | int h => simp [Ty.int] at h
    | junk h => simp [Ty.int] at h
    | code h => simp at h
    | mark => intro w hw; simp [Val.left] at hw
    | tup hl h => intro w hw; simp [Val.left] at hw; subst hw; exact ownedL_nil (each hl h fun m ho hlt => nth_ok (get ho hlt))
    | own h0 hl h => exact each hl h fun m ho hlt => nth_ok (get ho hlt)
  · rename_i i a e; rw [e] at hv
    obtain ⟨⟨x, q⟩, hm, hq⟩ := List.exists_of_findSome?_eq_some hk
    dsimp only at hq; split at hq
    · rename_i z t m; split at hq
      · rename_i hz; subst hz
        simp only [Option.map_eq_some_iff] at hq; obtain ⟨ts', h3, h4⟩ := hq; cases h4
        have h5 := h2 _ _ m hm (by simp [isPart, stepOf])
        cases hv with
        | none => simp [selOf, Val.sel] at h5
        | int h => simp [Ty.int] at h
        | junk h => simp [Ty.int] at h
        | code h => simp at h
        | alt ht hl h =>
          simp only [selOf, Val.sel] at h5; split at h5
          · rename_i e; subst e; rw [h3] at ht; cases ht
            intro w hw; simp [Val.left] at hw; subst hw
            exact ownedL_nil (each hl h fun m ho hlt => by have := get ho hlt; simp only [selOf, Val.sel, ite_true] at this; exact nth_ok this)
          · simp at h5
      · simp at hq
    · simp at hq
  · simp at hk
theorem spend_own (h : Fr pr k ρ s0 A st) (hf : Fine S T k ρ st) (hm : y ∈ mine pr k) (hb : ρ.lookup y = some a.o) (hw : a.way = []) (hl : ∀ b, st.objs[a.o]? = some b → ∀ w ∈ b.val.left, w.owned = []) :
    Calm (st.spend a) fun st' => Fr pr k ρ s0 (A.put y .gone) st' ∧ Rel S T (· < s0) st st' := by
  refine calm_read.bind fun v h1 _ => ?_
  obtain ⟨b, h2, _, h3⟩ := read_get h1; rw [hw] at h3; cases h3
  have : ∀ l : List Val, (∀ w ∈ l, w.owned = []) → l.foldl St.loses st = st := by
    intro l hl; induction l with
    | nil => rfl
    | cons w l ih => rw [List.foldl_cons, loses_free (hl w (List.mem_cons_self ..))]; exact ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
  rw [this _ (hl b h2)]
  refine calm_write.imp fun s1 h4 _ => ?_
  exact h.write (o := a.o) hm hb (by have : a.way = [] := hw; simpa only [St.write, this] using h4) rfl
end Ku.Owner
