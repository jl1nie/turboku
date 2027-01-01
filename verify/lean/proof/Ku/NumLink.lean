import Ku.Moves
/-! # Numbers: what the machine works out is what the judge reasons about

The judge asks each place in a number (`num`); the machine works the number out (`NumE.eval`). `Num.Ev ν e n`: `n` is what `e` gives with the names `ν` in
place of memory, which is all that NumRight.lean speaks of. Proven with `tri_there` (Moves.lean) and nothing else about the judge.

Two things had to be said more than at first (each has an example at the end where it goes wrong without):
- a number that is in a variable is known (`Settled`): one that nobody knows is another one each time that it is asked for;
- a name for how many there are stands for an array or a list in a variable, too (`Counts`), and not only for a slice. -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
/-- No variable has a number that nobody knows: that is asked for once, when the variable gets it. -/
def Settled (g : Call) (ρ : Env) (st : St) : Prop :=
  ∀ x o, ρ.lookup x = some o → ((g.T o).ty.int = true ∨ (g.T o).ty = .bool) → st.var ρ x ≠ .ok .junk

theorem Settled.same (h : Settled g ρ st) (hs : Same st s) : Settled g ρ s := by
  intro x o ho ht
  rw [hs.var]
  exact h x o ho ht
/-- `.len x` is how many are in the array or the list that is in `x`. -/
def Counts (ρ : Env) (st : St) (ν : Num.Key → Int) : Prop := ∀ x v k, st.var ρ x = .ok v → count v = .ok k → ν (.len x) = (k : Int)
/-- The places in it are numbers, or, for `len`, slices, arrays and lists. -/
def NumTy (c : Cx) (g : Call) (ρ : Env) : NumE → Prop
  | .any | .lit _ => True
  | .at_ p => Rooted g ρ p.root ∧ (∀ i, .elem i ∈ p.way → okIdx c i) ∧ ∃ t, wayTy g.S.D (rootTy c p.root, false) p.way = some (t, false) ∧ (t.int = true ∨ t = .bool)
  | .len p => Rooted g ρ p.root ∧ (∀ i, .elem i ∈ p.way → okIdx c i) ∧ ∃ t, wayTy g.S.D (rootTy c p.root, false) p.way = some (t, false) ∧ ((∃ u m, t = .slice u m) ∨ ∃ n u, t = .arr n u ∨ t = .list n u)
  | .bin _ a b => NumTy c g ρ a ∧ NumTy c g ρ b
  | .cut _ _ a => NumTy c g ρ a
/-- What comes out: nothing, for the program stops; or a number, and it is the one that is reasoned about. -/
def Out (ρ : Env) (st : St) (e : NumE) : Prop :=
  e.eval st ρ = .stop ∨ ∃ n st', Same st st' ∧ e.eval st ρ = .ok (n, st') ∧ ∀ ν, numOf ρ st ν → Counts ρ st ν → Num.Ev ν e n
theorem Same.symm (h : Same st st') : Same st' st := ⟨h.objs.symm, h.now.symm, h.last.symm, h.asked.symm, h.small.symm⟩
theorem place_var {st : St} {ρ : Env} : st.place ρ ⟨.var x, []⟩ = (ρ.obj x).bind fun o => .ok ({ o := o }, st) := by
  simp only [St.place, St.at_, bind]
theorem and_le {a : Int} (k : Nat) (h : 0 ≤ a) : (0 : Int) ≤ (a.toNat &&& k : Nat) ∧ ((a.toNat &&& k : Nat) : Int) ≤ a := by
  have := Nat.and_le_left (n := a.toNat) (m := k); omega
/-- An operation gives what is said of it. -/
theorem ops_right (h8 : op ≠ 8) (h9 : op ≠ 9) : Same st (ops st op a b).2 ∧ Num.Op op a b (ops st op a b).1 := by
  match op with
  | 0 | 1 | 2 => exact ⟨.rfl_, rfl⟩
  | 3 =>
    simp only [ops]; split
    · exact ⟨same_any, fun h => absurd ‹_› h⟩
    · exact ⟨.rfl_, fun _ => rfl⟩
  | 4 => simp only [ops]; split <;> refine ⟨.rfl_, ?_⟩ <;> simp only [Num.Op] <;> simp_all
  | 5 | 6 | 7 => exact ⟨.rfl_, rfl⟩
  | 8 => exact absurd rfl h8
  | 9 => exact absurd rfl h9
  | 10 =>
    simp only [ops]
    split
    · rename_i h
      refine ⟨.rfl_, fun _ => and_le _ h.1, fun _ => ?_⟩
      rw [Nat.and_comm]; exact and_le _ h.2
    · split
      · rename_i h1 h
        exact ⟨same_coin, fun _ => and_le _ h, fun h2 => absurd (And.intro h h2) h1⟩
      · split
        · rename_i h1 h
          exact ⟨same_coin, fun h2 => absurd h2 h1, fun _ => and_le _ h⟩
        · exact ⟨same_any, fun h => absurd h ‹_›, fun h => absurd h ‹_›⟩
  | 11 =>
    simp only [ops]; split
    · exact ⟨.rfl_, fun _ _ => rfl⟩
    · exact ⟨same_any, fun h1 h2 => absurd (And.intro h1 h2) ‹_›⟩
  | 12 =>
    simp only [ops]; split
    · exact ⟨.rfl_, fun _ _ _ => rfl⟩
    · exact ⟨same_any, fun h1 h2 h3 => absurd (And.intro h1 (And.intro h2 h3)) ‹_›⟩
  | n + 13 => exact ⟨same_any, trivial⟩
/-- `Out` of the second one, asked for behind the first one, is the same in what was there before. -/
theorem Out.back (h : Same st st1) (ho : Out ρ st1 e) : e.eval st1 ρ = .stop ∨ ∃ n st', Same st st' ∧ e.eval st1 ρ = .ok (n, st') ∧ ∀ ν, numOf ρ st ν → Counts ρ st ν → Num.Ev ν e n := by
  rcases ho with e1 | ⟨n, st', h1, h2, h3⟩
  · exact .inl e1
  · refine .inr ⟨n, st', h.trans h1, h2, fun ν hν hk => h3 ν ?_ ?_⟩
    · simp only [numOf, h.var] at hν ⊢; exact hν
    · simp only [Counts, h.var] at hk ⊢; exact hk
/-- **One place.** What is there is a number: read it. -/
theorem at_out (hj : Settled g ρ st) (hf : Finds g ρ st p r t false) (ht : t.int = true ∨ t = .bool) : Out ρ st (.at_ p) := by
  rcases hf with e | ⟨a, st', h1, h2, h3⟩
  · exact .inl (by simp only [NumE.eval, e, bind, Got.bind])
  · obtain ⟨v, hv, _, hw⟩ := (h3.resolve_right (by simp)).here
    have hn : v = .junk ∨ ∃ n, v = .int n := by
      cases hs : a.s with
      | some s => rw [hs] at hw; exact hw.elim
      | none =>
        rw [hs] at hw
        rcases ht with ht | ht
        · exact int_fits hw.2 ht
        · subst ht
          cases hw.2 with
          | int => exact .inr ⟨_, rfl⟩
          | none h => simp at h
          | junk h => exact .inl rfl
          | code h => rcases h with h | h <;> cases h
    -- What the place is if it is a variable as a whole.
    have hx : ∀ x, p = ⟨.var x, []⟩ → st.var ρ x = .ok v := by
      rintro x rfl
      rw [place_var] at h2
      simp only [St.var, bind]
      cases ho : ρ.obj x with
      | ok o => simp only [ho, Got.bind, Got.ok.injEq, Prod.mk.injEq] at h2 ⊢; obtain ⟨rfl, rfl⟩ := h2; exact hv
      | _ => simp [ho, Got.bind] at h2
    have ev : ∀ n, (∀ x, p = ⟨.var x, []⟩ → ∀ ν, numOf ρ st ν → n = ν (.var x)) → ∀ ν, numOf ρ st ν → Counts ρ st ν → Num.Ev ν (.at_ p) n := by
      intro n h ν hν _
      obtain ⟨root, way⟩ := p
      cases root with
      | glob => trivial
      | var x => cases way with
        | nil => exact h x rfl ν hν
        | cons => trivial
    rcases hn with rfl | ⟨n, rfl⟩
    · refine .inr ⟨_, _, h1.trans (same_any.trans same_saw), by simp only [NumE.eval, h2, hv, bind, Got.bind, St.num]; rfl, ev _ fun x e => ?_⟩
      have read := hx x e
      subst p
      rw [place_var] at h2
      cases he : ρ.lookup x with
      | none => simp [Env.obj,he,bind,Got.bind] at h2
      | some o =>
        simp only [Env.obj,he,bind,Got.bind,Got.ok.injEq,Prod.mk.injEq] at h2
        obtain ⟨rfl,rfl⟩ := h2
        have et : (g.T o).ty = t := by simpa [tyAt] using hw.1
        exact absurd read (hj x o he (by rw [et]; exact ht))
    · refine .inr ⟨n, _, h1.trans same_saw, by simp only [NumE.eval, h2, hv, bind, Got.bind, St.num]; rfl, ev _ fun x e ν hν => ?_⟩
      exact (hν.1 x n (hx x e)).symm
/-- **How many.** -/
theorem len_out (hf : Finds g ρ st p r t false) (ht : (∃ u m, t = .slice u m) ∨ ∃ n u, t = .arr n u ∨ t = .list n u) : Out ρ st (.len p) := by
  rcases hf with e | ⟨a, st', h1, h2, h3⟩
  · exact .inl (by simp only [NumE.eval, e, bind, Got.bind])
  · obtain ⟨v, hv, _, hw⟩ := (h3.resolve_right (by simp)).here
    have hx : ∀ x, p = ⟨.var x, []⟩ → st.var ρ x = .ok v := by
      rintro x rfl
      rw [place_var] at h2
      simp only [St.var, bind]
      cases ho : ρ.obj x with
      | ok o => simp only [ho, Got.bind, Got.ok.injEq, Prod.mk.injEq] at h2 ⊢; obtain ⟨rfl, rfl⟩ := h2; exact hv
      | _ => simp [ho, Got.bind] at h2
    have ev : ∀ n, (∀ x, p = ⟨.var x, []⟩ → ∀ ν, numOf ρ st ν → Counts ρ st ν → n = ν (.len x)) → ∀ ν, numOf ρ st ν → Counts ρ st ν → Num.Ev ν (.len p) n := by
      intro n h ν hν hk
      obtain ⟨root, way⟩ := p
      cases root with
      | glob => trivial
      | var x => cases way with
        | nil => exact h x rfl ν hν hk
        | cons => trivial
    -- It is a slice, or something that is counted.
    have hn : (∃ o w wr s b n, v = .ref o w wr (some s) b n) ∨ ∃ k, count v = .ok k := by
      have arr : ∀ {n u}, Fits g.S false g.T v (.arr n u) ∨ Fits g.S false g.T v (.list n u) → ∃ k, count v = .ok k := by
        intro n u h
        rcases h with h | h
        · cases h with
          | arr => exact ⟨_, rfl⟩
          | none h => simp at h
          | int h => simp [Ty.int] at h
          | junk h => simp [Ty.int] at h
          | code h => rcases h with h | h <;> cases h
        · cases h with
          | list => exact ⟨_, rfl⟩
          | none h => simp at h
          | int h => simp [Ty.int] at h
          | junk h => simp [Ty.int] at h
          | code h => rcases h with h | h <;> cases h
      cases hs : a.s with
      | some s => rw [hs] at hw; exact hw.elim
      | none =>
        rw [hs] at hw
        rcases ht with ⟨u, m, rfl⟩ | ⟨n, u, rfl | rfl⟩
        · cases hw.2 with
          | slice => exact .inl ⟨_, _, _, _, _, _, rfl⟩
          | zero => exact .inl ⟨_, _, _, _, _, _, rfl⟩
          | none h => simp at h
          | int h => simp [Ty.int] at h
          | junk h => simp [Ty.int] at h
          | code h => rcases h with h | h <;> cases h
        · exact .inr (arr (.inl hw.2))
        · exact .inr (arr (.inr hw.2))
    rcases hn with ⟨o, w, wr, ⟨i, n⟩, b, nd, rfl⟩ | ⟨k, hk⟩
    · exact .inr ⟨n, st', h1, by simp only [NumE.eval, h2, hv, bind, Got.bind], ev _ fun x e ν hν _ => (hν.2 x _ _ _ _ _ _ _ (hx x e)).symm⟩
    · refine .inr ⟨k, st', h1, ?_, ev _ fun x e ν _ hc => (hc x v k (hx x e) hk).symm⟩
      cases v <;> simp [count] at hk <;> simp only [NumE.eval, h2, hv, bind, Got.bind, count, hk]
/-- What is asked of `there`, as Moves.lean has it. -/
def There' (c : Cx) (g : Call) (ρ : Env) : Prop := ∀ {st : St} {p : Place} {t : Ty} {b : Bool}, Tab c g ρ st → Typ c g ρ st → Rooted g ρ p.root →
  wayTy g.S.D (rootTy c p.root, false) p.way = some (t, b) → (∀ i, .elem i ∈ p.way → okIdx c i) →
  Tri c (fun w => Cov g ρ st w.f) (there p) fun r w => Cov g ρ st w.f ∧ Finds g ρ st p r t b
theorem tri_num_of (hT : There' c g ρ) (hb : Tab c g ρ st) (ht : Typ c g ρ st) (hj : Settled g ρ st) (hn : NumTy c g ρ e) :
    Tri c (fun w => Cov g ρ st w.f) (num e) fun _ w => Cov g ρ st w.f ∧ Out ρ st e := by
  induction e generalizing st with
  | any => exact tri_pure fun _ h => ⟨h, .inr ⟨_, _, same_any, rfl, fun _ _ _ => trivial⟩⟩
  | lit n => exact tri_pure fun _ h => ⟨h, .inr ⟨n, st, .rfl_, rfl, fun _ _ _ => rfl⟩⟩
  | at_ p =>
    obtain ⟨h1, h2, t, h3, h4⟩ := hn
    exact tri_bind (hT hb ht h1 h3 h2) fun r => tri_pure fun w hw => ⟨hw.1, at_out hj hw.2 h4⟩
  | len p =>
    obtain ⟨h1, h2, t, h3, h4⟩ := hn
    exact tri_bind (hT hb ht h1 h3 h2) fun r => tri_pure fun w hw => ⟨hw.1, len_out hw.2 h4⟩
  | cut lo hi a ih =>
    refine (ih hb ht hj hn).post fun _ w hw => ⟨hw.1, ?_⟩
    rcases hw.2 with e | ⟨x, st', h1, h2, h3⟩
    · exact .inl (by simp only [NumE.eval, e, bind, Got.bind])
    · exact .inr ⟨_, st', h1, by simp only [NumE.eval, h2, bind, Got.bind], fun ν hν hk => ⟨x, h3 ν hν hk, rfl⟩⟩
  | bin op a b iha ihb =>
    refine tri_bind (iha hb ht hj hn.1) fun _ => tri_pull (Q0 := fun _ w => Cov g ρ st w.f ∧ Out ρ st b) (ihb hb ht hj hn.2) fun ha => ?_
    rcases ha with e | ⟨x, st1, h1, h2, h3⟩
    · refine (ihb hb ht hj hn.2).post fun _ w hw => ⟨hw.1, .inl ?_⟩
      unfold NumE.eval; split <;> simp_all [bind, Got.bind]
    · have hj1 : Settled g ρ st1 := by simp only [Settled, h1.var]; exact hj
      refine ((ihb (h1.tab hb) (h1.typ ht) hj1 hn.2).pre fun w hw => h1.cov hw).post fun _ w hw => ⟨h1.symm.cov hw.1, ?_⟩
      have hb2 := hw.2.back h1
      by_cases h8 : op = 8
      · subst h8
        by_cases hx : x = 0
        · refine .inr ⟨0, st1, h1, by simp only [NumE.eval, h2, bind, Got.bind, hx, ite_true], fun ν hν hk => ⟨x, h3 ν hν hk, ?_⟩⟩
          simp [hx]
        · rcases hb2 with e | ⟨y, st', k1, k2, k3⟩
          · exact .inl (by simp only [NumE.eval, h2, bind, Got.bind, hx, ite_false, e])
          · refine .inr ⟨_, st', k1, by simp only [NumE.eval, h2, bind, Got.bind, hx, ite_false, k2]; rfl, fun ν hν hk => ⟨x, h3 ν hν hk, ?_⟩⟩
            simp only [ite_true]; exact .inr ⟨hx, y, k3 ν hν hk, rfl⟩
      by_cases h9 : op = 9
      · subst h9
        by_cases hx : x = 0
        · rcases hb2 with e | ⟨y, st', k1, k2, k3⟩
          · exact .inl (by simp [NumE.eval, h2, bind, Got.bind, hx, e])
          · refine .inr ⟨if y = 0 then 0 else 1, st', k1, by simp [NumE.eval, h2, bind, Got.bind, hx, k2], fun ν hν hk => ⟨x, h3 ν hν hk, ?_⟩⟩
            simp only [h8, ite_false, ite_true]; exact .inr ⟨hx, y, k3 ν hν hk, rfl⟩
        · refine .inr ⟨1, st1, h1, by simp [NumE.eval, h2, bind, Got.bind, hx], fun ν hν hk => ⟨x, h3 ν hν hk, ?_⟩⟩
          simp only [h8, ite_false, ite_true]; exact .inl ⟨hx, trivial⟩
      by_cases h13 : op = 13
      · subst h13
        by_cases hx : x = 0
        · exact .inl (by simp only [NumE.eval, h2, bind, Got.bind, hx, ite_true])
        · rcases hb2 with e | ⟨y, st', k1, k2, k3⟩
          · exact .inl (by simp only [NumE.eval, h2, bind, Got.bind, hx, ite_false, e])
          · refine .inr ⟨y, st', k1, by simp only [NumE.eval, h2, bind, Got.bind, hx, ite_false, k2], fun ν hν hk => ⟨x, h3 ν hν hk, ?_⟩⟩
            simp only [h8, h9, ite_false, ite_true]; exact ⟨hx, k3 ν hν hk⟩
      · have he : (NumE.bin op a b).eval st ρ = ((a.eval st ρ).bind fun (x, st) => (b.eval st ρ).bind fun (y, st) => .ok (ops st op x y)) := by
          rw [NumE.eval]
          · rfl
          all_goals assumption
        rcases hb2 with e | ⟨y, st', k1, k2, k3⟩
        · exact .inl (by simp only [he, h2, Got.bind, e])
        · obtain ⟨o1, o2⟩ := ops_right (st := st') (a := x) (b := y) h8 h9
          refine .inr ⟨_, _, k1.trans o1, by simp only [he, h2, Got.bind, k2]; rfl, fun ν hν hk => ⟨x, h3 ν hν hk, ?_⟩⟩
          simp only [h8, h9, h13, ite_false]; exact ⟨y, k3 ν hν hk, o2⟩
/-- **The judge lets it pass, so the machine gets a number, or the program stops; and it is the number that is reasoned about.** -/
theorem tri_num (hb : Tab c g ρ st) (ht : Typ c g ρ st) (hj : Settled g ρ st) (hn : NumTy c g ρ e) :
    Tri c (fun w => Cov g ρ st w.f) (num e) fun _ w => Cov g ρ st w.f ∧ Out ρ st e := tri_num_of tri_there hb ht hj hn
/-- So it is in the range that the judge has for it. -/
theorem num_span (h : Num.Holds s ν) (hf : Num.fine e = true) (hr : Num.span s e = some r) (hν : numOf ρ st ν) (hk : Counts ρ st ν) (ho : Out ρ st e) :
    e.eval st ρ = .stop ∨ ∃ n st', Same st st' ∧ e.eval st ρ = .ok (n, st') ∧ r.1 ≤ n ∧ n ≤ r.2 := by
  rcases ho with e1 | ⟨n, st', h1, h2, h3⟩
  · exact .inl e1
  · exact .inr ⟨n, st', h1, h2, Num.span_right h hf hr (h3 ν hν hk)⟩
/-! ## Why `Settled` and `Counts`
Without them there are names for numbers that are not what the machine gets. -/
/-- A number that nobody knows, asked for twice: 0 and then 1. -/
example : let st : St := { objs := [{ val := .junk }], orc := [0, 2] }; let e : NumE := .at_ ⟨.var 0, []⟩
    (match e.eval st [(0, 0)] with | .ok (n, st) => (match e.eval st [(0, 0)] with | .ok (m, _) => (n, m) | _ => (0, 0)) | _ => (0, 0)) = (0, 1) := by decide
/-- `numOf` says nothing of the list in 0, so its length may be 99. -/
example : let st : St := { objs := [{ val := .list [.int 1, .int 2] 1 }], orc := [] }; numOf [(0, 0)] st fun _ => 99 := by
  constructor <;> intro x <;> intros <;> rename_i h <;> cases x <;> simp [St.var, St.read, St.obj, Env.obj, List.lookup, bind, Got.bind, Val.get] at h
#print axioms tri_num_of
#print axioms num_span
#print axioms tri_num
end Ku.Cover
