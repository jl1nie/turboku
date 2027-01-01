import Ku.OwnerProof
/-! # Calls, what is cleaned up, and the whole run -/
namespace Ku.Owner
set_option autoImplicit true
open Ku.Base Ku.Judge Ku.Cover
variable {S : World} {T U : Objs} {st st' s1 : St} {ρ ρ' : Env} {pr : Prog} {k s0 : Nat} {A B : Tab} {rest : Rest} {seen : Nat → Nat → Bool} {t : Tables}
/-! ## What the check says -/
structure Taken (S : World) (pr : Prog) (t : Tables) (k : Nat) (f : Fun) : Prop where
  agree : Agree S pr k
  first : ∃ A, t.get k 0 = some A ∧ le pr k (f.params.map (·, .held)) A = true
  ev : ∀ {i e A}, f.evs[i]? = some e → t.get k i = some A → ∃ B, Owner.ev S pr k A e = some B ∧ ∀ j ∈ e.to, ∃ C, t.get k j = some C ∧ le pr k B C = true
theorem mine_of {f : Fun} (hf : pr.funs[k]? = some f) : mine pr k = f.mine := by simp [mine, hf]
theorem taken (h : takes S pr t = true) (hf : pr.funs[k]? = some f) (hp : f.prim = .no) : Taken S pr t k f := by
  have h1 := List.all_eq_true.mp h (f, k) (List.mem_zipIdx_iff_getElem?.mpr hf)
  simp only [takesFun, hp, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨h1, _⟩, h2⟩, h3⟩ := h1
  refine ⟨fun x hx => agree_of (List.all_eq_true.mp h1 x hx), ?_, fun {i e A} he ha => ?_⟩
  · split at h2
    · rename_i A e; exact ⟨A, e, h2⟩
    · simp at h2
  · have h4 := List.all_eq_true.mp h3 (e, i) (List.mem_zipIdx_iff_getElem?.mpr he)
    simp only [ha] at h4; split at h4
    · simp at h4
    · rename_i B e1; refine ⟨B, e1, fun j hj => ?_⟩
      have h5 := List.all_eq_true.mp h4 j hj; split at h5
      · rename_i C e2; exact ⟨C, e2, h5⟩
      · simp at h5
/-! ## What is cleaned up -/
theorem vars_step (hr : Keeps S pr seen rest) (hh : Holds S pr seen t rest) (hf : Fine S T k ρ st) (hx : ρ.lookup x = some o) (hv : st.var ρ x = .ok v)
    (hs : st.write { o := o } .none = .ok s1) (hl : s1.lost = false) :
    Calm (rest (.clean v.owned) s1) fun (_, s2) => s2.lost = false ∧ Rel S T (· < s1.objs.length) s1 s2 ∧ ∃ U, Objs.le T U ∧ Fine S U k ρ s2 := by
  have k1 := hf.write (a := { o := o }) (hf.var_ty hx) (.none rfl) hs
  have hd : ∀ w ∈ v.owned, ∃ t, Fit_ S T w t := fun w hw => owned_fits (hf.var_fits hv) hw
  refine (hh.clean k1.mem k1.glob hd hl).imp fun (_, s2) h1 ⟨h2, h3⟩ => ⟨h2, h3, ?_⟩
  obtain ⟨U, k2, k3, k4, _⟩ := hr (.clean v.owned) s1 T _ _ k1.mem k1.glob hd h1
  exact ⟨U, k2, k3, k1.env.le k2, k1.glob.le k2, by rw [k4 rfl]; exact k1.ask.le k2⟩
theorem step_vars (hr : Keeps S pr seen rest) (hh : Holds S pr seen t rest) (ha : Agree S pr k) (hf : Fine S T k ρ st) (h : Fr pr k ρ s0 A st) (hc : clean pr k A l = some B) :
    Calm (step pr rest n (.vars l ρ) st) fun (_, st') => Fr pr k ρ s0 B st' ∧ Rel S T (· < s0) st st' := by
  cases l with
  | nil => simp only [clean, Option.some.injEq] at hc; subst hc; exact ⟨h, .refl⟩
  | cons q l =>
    obtain ⟨x, m⟩ := q
    simp only [clean] at hc; split at hc
    rotate_left; · simp at hc
    rename_i h0; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h0
    obtain ⟨⟨hs, hm⟩, h0⟩ := h0; have hm := owner_of hm
    simp only [step, bind]
    refine calm_var.bind fun v h1 _ => ?_
    obtain ⟨o, b, e1, e2, e3, e4⟩ := var_ok h1
    split
    · refine hh.vars ha hf ⟨h.lost, h.out, h.inj, h.le, fun y hy hsy q c g1 g2 g3 => ?_⟩ hc
      rw [has_put]; split
      · rename_i e; subst e; rw [e1] at g1; cases g1; rw [e2] at g2; cases g2; exact e4
      · exact h.sees y hy hsy q c g1 g2 g3
    · rcases h0 with h0 | h0
      · simp at h0
      · have := h.sees x hm hs o b e1 e2 e3; rw [h0] at this; exact absurd e4 this
    · refine calm_env.bind fun o' h2 _ => calm_write.bind fun s1 h3 _ => ?_
      have h2 := env_ok h2; rw [e1] at h2; cases h2
      obtain ⟨k1, k2⟩ := h.write (S := S) (T := T) (b := .gone) hm e1 h3 rfl
      have k3 := hf.write (a := { o := o }) (hf.var_ty e1) (.none rfl) h3
      refine (vars_step hr hh hf e1 h1 h3 k1.lost).bind fun (_, s2) _ ⟨k4, k5, U, k6, k7⟩ => ?_
      refine (hh.vars ha k7 (k1.rel ha k3 k5 k4) hc).imp fun (_, s3) _ ⟨k8, k9⟩ => ⟨k8, k2.trans (.trans (k5.imp fun o ho => Nat.lt_of_lt_of_le ho k1.le) (k9.le k6 (lt_of h hf)))⟩
theorem step_out (hr : Keeps S pr seen rest) (hh : Holds S pr seen t rest) (ha : Agree S pr k) (hf : Fine S T k ρ st) (h : Fr pr k ρ s0 A st) (e1 : ρ.lookup y = some o) (hm : y ∉ mine pr k)
    (hv : ∀ b, st.objs[o]? = some b → b.val ≠ .none) (ho : own S (S.ty k y) = true) :
    Calm (step pr rest n (.vars [(y, b)] ρ) st) fun (_, st') => Fr pr k ρ s0 A st' ∧ Rel S T (fun q => q < s0 ∧ q ≠ o) st st' ∧ ∀ c, st'.objs[o]? = some c → c.live = true → c.val = .none := by
  have hlo : o < s0 := by have := h.out y o e1; have := mt this.mpr hm; omega
  simp only [step, bind]
  refine calm_var.bind fun v h1 _ => ?_
  obtain ⟨o', b0, e1', e2, e3, e4⟩ := var_ok h1; rw [e1] at e1'; cases e1'
  have hn := hv b0 e2; rw [e4] at hn
  split
  · exact absurd rfl hn
  · exact absurd rfl hn
  · refine calm_env.bind fun o' h2 _ => calm_write.bind fun s1 h3 _ => ?_
    have h2 := env_ok h2; rw [e1] at h2; cases h2
    have k1 := h.other hlo h3
    have k3 := hf.write (a := { o := o }) (hf.var_ty e1) (.none rfl) h3
    refine (vars_step hr hh hf e1 h1 h3 k1.lost).bind fun (_, s2) _ ⟨k4, k5, U, k6, k7⟩ => ?_
    have k10 := k1.rel ha k3 k5 k4
    refine (hh.vars ha k7 k10 (l := []) rfl).imp fun (_, s3) _ ⟨k8, k9⟩ => ⟨k8, ?_, fun c hc hl => ?_⟩
    · exact .trans (.var h3 fun q hq => hq.2) (.trans (k5.imp fun q hq => Nat.lt_of_lt_of_le hq.1 k1.le) ((k9.le k6 (lt_of h hf)).imp fun q hq => hq.1))
    · obtain ⟨_, _, v', _, _, w3, w4⟩ := write_each h3; cases w3
      obtain ⟨c1, w5, _, w6⟩ := w4 o b0 e2
      obtain ⟨c2, w7, w8⟩ := k5 o c1 (Nat.lt_of_lt_of_le hlo k1.le) w5
      obtain ⟨c3, w9, w10⟩ := (k9.le k6 (lt_of h hf)) o c2 hlo w7
      rw [hc] at w9; cases w9
      have hty : own S (T o).ty = true := by rw [(hf.env y o e1).2.1]; exact ho
      obtain ⟨l2, i2⟩ := w10 hty hl; obtain ⟨_, i1⟩ := w8 hty l2
      exact i2.mp (i1.mp (by rw [w6, ite_eq_left rfl]))
theorem step_clean (hr : Keeps S pr seen rest) (hh : Holds S pr seen t rest) (hm : Mem S T st) (hg : GlobT S T) (hd : ∀ v ∈ l, ∃ t, Fit_ S T v t) (hl : st.lost = false) :
    Calm (step pr rest n (.clean l) st) fun (_, st') => st'.lost = false ∧ Rel S T (· < st.objs.length) st st' := by
  cases l with
  | nil => exact ⟨hl, .refl⟩
  | cons w l =>
    have key : ∀ {s1 : St} {U : Objs}, Objs.le T U → Mem S U s1 → s1.lost = false → Rel S T (· < st.objs.length) st s1 → Calm (rest (.clean l) s1) fun (_, st') => st'.lost = false ∧ Rel S T (· < st.objs.length) st st' := by
      intro s1 U h1 h2 h3 h4
      refine (hh.clean h2 (hg.le h1) (fun u hu => by obtain ⟨t, h⟩ := hd u (List.mem_cons_of_mem _ hu); exact ⟨t, fits_le h1 h⟩) h3).imp fun (_, s2) _ ⟨h5, h6⟩ => ⟨h5, h4.trans (.le h1 (fun o ho => by rw [← hm.size]; exact ho) (h6.imp fun o ho => Nat.lt_of_lt_of_le ho h4.len))⟩
    simp only [step, bind]; split
    · exact key .refl (back_mem hm) hl .kill
    · rename_i j vs
      obtain ⟨t, ht⟩ := hd _ (List.mem_cons_self ..)
      have hf : FitL S T [Val.own j vs] (S.params j) := by
        cases ht with
        | own h0 h1 h2 => rw [h0.1]; exact .cons (.own h0 h1 h2) .nil
      refine (hh.call hm hg hf (fun _ _ e => by simp at e) hl (by simp)).bind fun (u, s1) h1 ⟨k1, k2, _⟩ => ?_
      obtain ⟨U, k3, k4, _⟩ := hr (.call j [Val.own j vs] []) st T _ _ hm hg ⟨hf, fun _ _ e => by simp at e⟩ h1
      exact key k3 k4 k1 k2
    · exact key .refl hm hl .refl
/-! ## A call -/
theorem params_own {l : List Nat} {vs : List Val} (h : Fr pr k ρ s0 A st) (old : ∀ {y o}, ρ.lookup y = some o → o < st.objs.length) (hl : l.length = vs.length) (hm : ∀ x ∈ l, x ∈ mine pr k) (hv : ∀ v ∈ vs, v ≠ .none) :
    ∃ B, Fr pr k ((l.zip vs).foldl (fun (st, ρ) (x, v) => new st ρ x v) (st, ρ)).2 s0 B ((l.zip vs).foldl (fun (st, ρ) (x, v) => new st ρ x v) (st, ρ)).1 ∧
      (∀ {P : Nat → Prop}, Rel S T P st ((l.zip vs).foldl (fun (st, ρ) (x, v) => new st ρ x v) (st, ρ)).1) ∧ ∀ x, B.has x = if x ∈ l then .held else A.has x := by
  induction l generalizing st ρ A vs with
  | nil => exact ⟨A, h, .refl, by simp⟩
  | cons x l ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      have h1 : Fr pr k (new st ρ x v).2 s0 (A.put x .held) (new st ρ x v).1 := h.new old (hm x (List.mem_cons_self ..)) (fun _ => by rw [has_put, ite_eq_left rfl]; exact hv v (List.mem_cons_self ..)) fun y hy => by rw [has_put, ite_eq_right hy]
      obtain ⟨B, h2, h3, h4⟩ := ih h1 (fun {y o} e => by
        simp only [new, List.lookup_cons] at e; simp only [new, List.length_append, List.length_singleton]
        split at e
        · cases e; omega
        · have := old e; omega) (by simpa using hl) (fun y hy => hm y (List.mem_cons_of_mem _ hy)) fun w hw => hv w (List.mem_cons_of_mem _ hw)
      refine ⟨B, h2, .trans (.push (st' := (new st ρ x v).1) rfl) h3, fun y => ?_⟩
      rw [h4 y, has_put]; by_cases e1 : y ∈ l <;> by_cases e2 : y = x <;> simp [e1, e2]
theorem held_all {l : List Nat} : Tab.has (l.map (·, .held)) x = if x ∈ l then .held else .gone := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have : Tab.has ((y :: l).map (·, .held)) x = if x = y then .held else Tab.has (l.map (·, .held)) x := has_put
    rw [this, ih]; by_cases e1 : x ∈ l <;> by_cases e2 : x = y <;> simp [e1, e2]
theorem step_call {args : List Val} {vars : Env} (hp : Fit S pr seen) (hq : Promised S pr) (ht : takes S pr t = true) (hh : Holds S pr seen t rest) (hm : Mem S T st) (hg : GlobT S T) (h1 : FitL S T args (S.params k)) (h2 : EnvT S T k vars) (hl : st.lost = false) (hv : ∀ v ∈ args, v ≠ .none) :
    Aim S st.objs.length T st (step pr rest n (.call k args vars) st) := by
  simp only [step]; split
  · bad
  · rename_i f hf
    split
    · rename_i hx; split
      · rename_i g hd
        exact (hq.does hf hx hd hm hg h1 hv).imp fun (v, s1) _ ⟨h3, h4, h5⟩ => ⟨h3.trans hl, h4.imp fun _ _ => trivial, h5⟩
      · rename_i hd; exact ⟨hl, .refl, hq.zero hf hx hd⟩
    · exact ⟨hl, .objs rfl, by simp⟩
    · exact ⟨hl, .kill, by simp⟩
    · exact ⟨hl, .objs rfl, by simp⟩
    · bad
    · rename_i hx
      split
      · bad
      rename_i hno
      have tk := taken ht hf hx
      have hmi := mine_of hf
      have old : ∀ {y o}, vars.lookup y = some o → o < st.objs.length := fun e => by rw [hm.size]; exact (h2 _ _ e).1
      have not : ∀ {y o}, vars.lookup y = some o → y ∉ mine pr k := fun {y o} e hy => hno (List.any_eq_true.mpr ⟨y, by rw [← hmi]; exact hy, List.any_eq_true.mpr ⟨(y, o), lookup_mem e, by simp⟩⟩)
      have h0 : Fr pr k vars st.objs.length [] st := ⟨hl, fun x o e => ⟨fun h => absurd h (not e), fun h => by have := old e; omega⟩, fun x y o h e _ => by have := old e; omega, Nat.le_refl _, fun x hx _ o b e => absurd hx (not e)⟩
      have hlen := h1.1.symm; rw [hp.params hf, List.length_map] at hlen
      obtain ⟨B, k1, k2, k3⟩ := params_own (S := S) (T := T) h0 old hlen (fun x hx => by rw [hmi]; exact List.mem_append_left _ hx) hv
      obtain ⟨A0, k4, k5⟩ := tk.first
      have k6 := k1.weak (B := A0) (List.all_eq_true.mpr fun x hx => by
        have := List.all_eq_true.mp k5 x hx
        rw [held_all] at this; rw [k3 x]; exact this)
      obtain ⟨U, g1, g2, g3, g4, _⟩ := params_env hm hg h2 (by rw [← hp.params hf]; exact h1)
      dsimp only [bind]
      refine Calm.bind (hh.ev (k := k) (i := 0) (s0 := st.objs.length) (T := U) ⟨⟨g2.size, g2.first, g2.plain, g2.fits, g2.node, g2.text, g2.bare⟩, g4, g3, .none⟩ (hp.first hf hx) ⟨f, hf, hx⟩ k4 ⟨k6.lost, k6.out, k6.inj, k6.le, k6.sees⟩) fun (v, s1) _ ⟨k7, k8, k9⟩ => ?_
      exact ⟨k7, k2.trans (.trans (.objs rfl) ((k8.le g1 fun o ho => by rw [← hm.size]; exact ho).trans (.objs rfl))), k9⟩
theorem step_holds (hp : Fit S pr seen) (hq : Promised S pr) (ht : takes S pr t = true) (hr : Keeps S pr seen rest) (hh : Holds S pr seen t rest) : Holds S pr seen t (step pr rest n) where
  ev := fun {k i ρ st T s0 A} hf hs ⟨f, h1, h2⟩ ha h => by
    cases he : f.evs[i]? with
    | none => simp only [step, h1, Option.bind, he]; bad
    | some e =>
      rw [step_ev h1 he]
      have tk := taken ht h1 h2
      obtain ⟨B, h3, h4⟩ := tk.ev he ha
      obtain ⟨h5, h6⟩ := hp.ev h1 h2 hs he
      exact ev_own ⟨hr, hh, ⟨⟨f, h1, h2⟩, h6⟩, tk.agree, h4⟩ h5 hf h h3
  call := fun hm hg h1 h2 hl hv => step_call hp hq ht hh hm hg h1 h2 hl hv
  clean := fun hm hg hd hl => step_clean hr hh hm hg hd hl
  vars := fun ha hf h hc => step_vars hr hh ha hf h hc
  out := fun ha hf h e1 hm hv ho => step_out hr hh ha hf h e1 hm hv ho
theorem run_holds (hp : Fit S pr seen) (hq : Promised S pr) (ht : takes S pr t = true) : ∀ n, Holds S pr seen t (run pr n) := by
  intro n; induction n with
  | zero => exact ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩
  | succ n ih => exact step_holds hp hq ht (run_keeps hp n) ih
/-- **Nothing that has to be cleaned up is lost, and nothing is cleaned up twice.** -/
theorem owned : Says := by
  intro S pr seen t k hp hq ⟨hb1, hb2⟩ ht n orc
  obtain ⟨T, hm, hg⟩ := hb2 orc
  have := (run_holds hp hq ht n).call (k := k) (args := []) (vars := []) hm hg (by rw [hb1]; exact .nil) (fun _ _ e => by simp at e) rfl (by simp)
  have this : Aim S _ T _ (pr.go n k orc) := this
  refine ⟨fun v st e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at this
  · exact this.1
  · exact this.1 rfl
  · exact this.2 rfl
#print axioms owned
end Ku.Owner
