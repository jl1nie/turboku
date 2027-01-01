import Ku.Ways
/-! # What lies in memory stays of its type

`Fits S true`: as `Fits S false`, but something may have been taken out of it. No step of the machine that comes out right puts anything where it does not
fit, whatever leads where: this asks nothing of the judge but that each event fits its types (`EvTy`). -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
variable {S : World} {T : Objs} {st : St}
abbrev Fit_ (S : World) (T : Objs) := Fits S true T
theorem sel_weak (h : Fit_ S T v t) (hs : tySel S.D t s = some u) (he : v.sel s = .ok x) : Fit_ S T x u := by
  rcases sel_fits h hs he with ⟨rfl, _⟩ | h
  · exact .none rfl
  · exact h
theorem get_weak (h : Fit_ S T v t) (hs : tyAt S.D t w = some u) (he : v.get w = .ok x) : Fit_ S T x u := by
  by_cases hx : x = .none
  · subst hx; exact .none rfl
  · exact get_fits h hs he hx
theorem spoiltL_get {l : List Val} {n : Nat} (h : (spoiltL l)[n]? = some v) : ∃ w : Val, l[n]? = some w ∧ v = w.spoilt := by
  induction l generalizing n with
  | nil => simp [spoiltL] at h
  | cons a l ih => cases n <;> simp_all [spoiltL]
theorem spoiltL_len {l : List Val} : (spoiltL l).length = l.length := by induction l <;> simp_all [spoiltL]
/-- Only the numbers are others. -/
theorem spoilt_weak (h : Fit_ S T v t) : Fit_ S T v.spoilt t := by
  induction h with
  | int h => exact .junk h
  | tup hl h ih =>
    refine .tup (by rw [spoiltL_len]; exact hl) fun n v t h1 h2 => ?_
    obtain ⟨w, h3, rfl⟩ := spoiltL_get h1; exact ih n w t h3 h2
  | arr hn h ih =>
    refine .arr (by rw [spoiltL_len]; exact hn) fun v hv => ?_
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hv
    obtain ⟨w, h3, rfl⟩ := spoiltL_get hn; exact ih w (List.mem_of_getElem? h3)
  | none h => exact .none h
  | junk h => exact .junk h
  | own hk hl h ih => exact .own hk hl h
  | mark h nb => exact .mark h nb
  | list hn hk h ih => exact .list hn hk h
  | alt h1 h2 h3 ih => exact .alt h1 h2 h3
  | lent h0 h1 h2 h3 => exact .lent h0 h1 h2 h3
  | shared h0 h1 h2 nb => exact .shared h0 h1 h2 nb
  | slice h0 h1 h2 h3 => exact .slice h0 h1 h2 h3
  | zero => exact .zero
  | raw h1 h2 nb => exact .raw h1 h2 nb
  | code h1 h2 h3 h4 h5 nb => exact .code h1 h2 h3 h4 h5 nb
theorem set_get {l : List α} (h : (l.set i x)[n]? = some v) : n = i ∧ v = x ∨ l[n]? = some v := by
  rw [List.getElem?_set] at h; split at h
  · split at h
    · simp only [Option.some.injEq] at h; exact .inl ⟨by simp_all, h.symm⟩
    · simp at h
  · exact .inr h
/-- What is put in it fits. -/
theorem set_weak (h : Fit_ S T v t) (hs : tyAt S.D t w = some u) (hx : Fit_ S T x u) (he : v.set w x = .ok v') : Fit_ S T v' t := by
  induction w generalizing v t v' with
  | nil => simp only [tyAt, Val.set, Option.some.injEq, Got.ok.injEq] at hs he; subst hs; subst he; exact hx
  | cons s w ih =>
    simp only [tyAt] at hs
    cases h1 : tySel S.D t s with
    | none => rw [h1] at hs; simp at hs
    | some t1 =>
      rw [h1] at hs
      have one : ∀ {y : Got Val} {k : Val → Val}, v.sel s = y → (y.bind fun y => (y.set w x).bind fun y => .ok (k y)) = .ok v' → ∃ y', Fit_ S T y' t1 ∧ v' = k y' := by
        intro y k h2 h3
        cases y with
        | bad => simp [Got.bind] at h3
        | stop => simp [Got.bind] at h3
        | ok y =>
          simp only [Got.bind] at h3
          cases h4 : y.set w x with
          | bad => rw [h4] at h3; simp at h3
          | stop => rw [h4] at h3; simp at h3
          | ok y' => rw [h4] at h3; simp only [Got.ok.injEq] at h3; exact ⟨y', ih (sel_weak h h1 h2) hs h4, h3.symm⟩
      cases h with
      | none => simp [Val.set] at he
      | int => cases s <;> simp [Val.set] at he
      | junk => cases s <;> simp [Val.set] at he
      | mark => cases s <;> simp [Val.set] at he
      | lent => cases s <;> simp [Val.set] at he
      | shared => cases s <;> simp [Val.set] at he
      | slice => cases s <;> simp [Val.set] at he
      | zero => cases s <;> simp [Val.set] at he
      | raw => cases s <;> simp [Val.set] at he
      | code => cases s <;> simp [Val.set] at he
      | tup hl h =>
        cases s with
        | part n =>
          obtain ⟨y, hy, rfl⟩ := one rfl he
          simp only [tySel] at h1; split at h1
          · simp at h1
          refine .tup (by rw [List.length_set]; exact hl) fun m v t h2 h3 => ?_
          rcases set_get h2 with ⟨rfl, rfl⟩ | h2
          · rw [h1] at h3; cases h3; exact hy
          · exact h m v t h2 h3
        | idx n => simp [tySel] at h1
        | in_ => simp [tySel] at h1
      | own hk hl h =>
        cases s with
        | part n =>
          obtain ⟨y, hy, rfl⟩ := one rfl he
          simp only [tySel] at h1; split at h1
          · simp at h1
          refine .own hk (by rw [List.length_set]; exact hl) fun m v t h2 h3 => ?_
          rcases set_get h2 with ⟨rfl, rfl⟩ | h2
          · rw [h1] at h3; cases h3; exact hy
          · exact h m v t h2 h3
        | idx n => simp [tySel] at h1
        | in_ => simp [tySel] at h1
      | arr hn h =>
        cases s with
        | part n => simp [tySel] at h1
        | idx n =>
          obtain ⟨y, hy, rfl⟩ := one rfl he
          simp only [tySel, Option.some.injEq] at h1; subst h1
          refine .arr (by rw [List.length_set]; exact hn) fun v hv => ?_
          rcases List.mem_or_eq_of_mem_set hv with h2 | rfl
          · exact h v h2
          · exact hy
        | in_ => simp [tySel] at h1
      | list hn hk h =>
        cases s with
        | part n => simp [tySel] at h1
        | idx n =>
          obtain ⟨y, hy, rfl⟩ := one rfl he
          simp only [tySel, Option.some.injEq] at h1; subst h1
          refine .list (by rw [List.length_set]; exact hn) (by rw [List.length_set]; exact hk) fun m v h2 h3 => ?_
          rcases set_get h3 with ⟨rfl, rfl⟩ | h3
          · exact hy
          · exact h m v h2 h3
        | in_ => simp [tySel] at h1
      | alt ht hl h =>
        have put : ∀ n y, (∀ c, _ = some c → c = t1) → Fit_ S T y t1 → Fit_ S T (.alt _ (List.set _ n y)) (.enum _ _) := fun n y hn hy =>
          .alt ht (by rw [List.length_set]; exact hl) (fun m v t h2 h3 => by
            rcases set_get h2 with ⟨rfl, rfl⟩ | h2
            · rw [hn t h3]; exact hy
            · exact h m v t h2 h3)
        cases s with
        | idx n => simp [tySel] at h1
        | part n =>
          obtain ⟨y, hy, rfl⟩ := one rfl he
          exact put n y (fun c h2 => by rw [part_all h1 (List.mem_of_getElem? ht)] at h2; cases h2; rfl) hy
        | in_ i n raw =>
          simp only [Val.set] at he
          split at he
          · rename_i e; subst e
            obtain ⟨y, hy, rfl⟩ := one rfl he
            simp only [tySel, ht, Option.bind] at h1
            refine put n y (fun c h2 => ?_) hy
            rw [h2] at h1; dsimp only at h1; split at h1
            · cases h1; rfl
            · simp at h1
          · split at he
            · simp only [Got.ok.injEq] at he; subst he
              refine .alt ht (by rw [spoiltL_len]; exact hl) (fun m v t h2 h3 => ?_)
              obtain ⟨w', h4, rfl⟩ := spoiltL_get h2; exact spoilt_weak (h m w' t h4 h3)
            · simp at he
/-- Memory, and how many objects there are. -/
structure Mem (S : World) (T : Objs) (st : St) : Prop where
  size : st.objs.length = T.n
  first : 0 < T.n
  plain : (T 0).text = false
  fits : ∀ o b, st.objs[o]? = some b → Fit_ S T b.val (T o).ty
  node : ∀ o b, st.objs[o]? = some b → ((T o).node = true ↔ b.arena.isSome = true)
  text : ∀ o b, st.objs[o]? = some b → (T o).text = true → (∃ n, (T o).ty = .arr n .u8) ∧ (T o).node = false
  bare : S.bare = true → ∀ o, o < T.n → (T o).node = false
/-- The address of something of this type. -/
def Adr (S : World) (T : Objs) (a : Base.At) (t : Ty) (bare : Bool) : Prop := a.o < T.n ∧ match bare, a.s with
  | false, none => tyAt S.D (T a.o).ty a.way = some t
  | true, some _ => ∃ n, tyAt S.D (T a.o).ty a.way = some (.arr n t) ∨ tyAt S.D (T a.o).ty a.way = some (.list n t) ∨ Zero a
  | _, _ => False
theorem mem_read (h : Mem S T st) (hr : st.read a = .ok v) (ht : tyAt S.D (T a.o).ty a.way = some t) : Fit_ S T v t := by
  obtain ⟨b, h1, _, h3⟩ := read_get hr
  exact get_weak (h.fits _ _ h1) ht h3
theorem coin_ok {f m : Nat} {a : Base.At} (h : (if m = 0 then .stop else st.coin.2.at_ ρ more { a with way := a.way ++ [.idx (f + st.coin.1 % m)], s := .none } r) = .ok x) :
    m ≠ 0 ∧ ∃ k st1, Same st st1 ∧ st1.at_ ρ more { a with way := a.way ++ [.idx k], s := .none } r = .ok x := by
  split at h
  · simp at h
  · rename_i hm; exact ⟨hm, _, _, same_coin, h⟩
theorem ask_ok {f m : Nat} {a : Base.At} {k : Int} {s : Bool} (hst : Same st st1) (h : (if 0 ≤ k ∧ k < m then st1.at_ ρ more { a with way := a.way ++ [.idx (f + k.toNat)], s := .none } r else if s = true then .bad .outside else .stop) = .ok x) :
    m ≠ 0 ∧ ∃ k st1, Same st st1 ∧ st1.at_ ρ more { a with way := a.way ++ [.idx k], s := .none } r = .ok x := by
  split at h
  · rename_i hk; exact ⟨by omega, _, _, hst, h⟩
  · split at h <;> simp at h
/-- One element further. -/
theorem elem_ok (hi : i ≠ .near) (h : st.at_ ρ more a (.elem i :: r) = .ok x) (hl : i = .last → a.s = none) : a.s ≠ some (0, 0) ∧ ∃ k st1, Same st st1 ∧ st1.at_ ρ more { a with way := a.way ++ [.idx k], s := .none } r = .ok x := by
  cases i with
  | near => exact absurd rfl hi
  | last =>
    simp only [St.at_, bind] at h
    obtain ⟨v, _, h⟩ := Got.bind_ok h
    cases hs : a.s <;> simp only [hs] at h
    · obtain ⟨c, _, h⟩ := Got.bind_ok h; simp only [Got.bind] at h
      split at h
      · split at h
        · exact ⟨by simp, _, st, Same.rfl_, h⟩
        · simp at h
      · simp at h
    · rw [hl rfl] at hs; simp at hs
  | any =>
    simp only [St.at_, bind] at h
    obtain ⟨v, _, h⟩ := Got.bind_ok h
    cases hs : a.s <;> simp only [hs] at h
    · obtain ⟨c, _, h⟩ := Got.bind_ok h; simp only [Got.bind] at h; exact ⟨by simp, (coin_ok h).2⟩
    · simp only [Got.bind] at h; exact ⟨by intro e; cases e; exact (coin_ok h).1 rfl, (coin_ok h).2⟩
  | lit k s =>
    simp only [St.at_, bind] at h
    obtain ⟨v, _, h⟩ := Got.bind_ok h
    cases hs : a.s <;> simp only [hs] at h
    · obtain ⟨c, _, h⟩ := Got.bind_ok h; simp only [Got.bind] at h; exact ⟨by simp, (ask_ok Same.rfl_ h).2⟩
    · simp only [Got.bind] at h; exact ⟨by intro e; cases e; exact (ask_ok Same.rfl_ h).1 rfl, (ask_ok Same.rfl_ h).2⟩
  | var y s =>
    simp only [St.at_, bind] at h
    obtain ⟨v, _, h⟩ := Got.bind_ok h
    have num : ∀ {w : Val} {k st1}, st.num w = .ok (k, st1) → Same st st1 := by
      intro w k st1 hk
      cases w <;> simp only [St.num, Got.ok.injEq] at hk <;> try simp at hk
      · have := congrArg Prod.snd hk; dsimp only at this; rw [← this]; exact same_any
      · rw [← hk.2]; exact Same.rfl_
    cases hs : a.s <;> simp only [hs] at h
    · obtain ⟨c, _, h⟩ := Got.bind_ok h
      obtain ⟨q, h1, h⟩ := Got.bind_ok h; cases h1
      obtain ⟨w, _, h⟩ := Got.bind_ok h; obtain ⟨⟨k, st1⟩, hk, h⟩ := Got.bind_ok h; exact ⟨by simp, (ask_ok (num hk) h).2⟩
    · obtain ⟨q, h1, h⟩ := Got.bind_ok h; cases h1
      obtain ⟨w, _, h⟩ := Got.bind_ok h; obtain ⟨⟨k, st1⟩, hk, h⟩ := Got.bind_ok h; exact ⟨by intro e; cases e; exact (ask_ok (num hk) h).1 rfl, (ask_ok (num hk) h).2⟩
theorem node_text (hm : Mem S T st) (h : o < T.n) (hn : (T o).node = true) : (T o).text = false := by
  cases ht : (T o).text with
  | false => rfl
  | true =>
    rw [← hm.size] at h
    have := (hm.text o _ (List.getElem?_eq_getElem h) ht).2
    rw [hn] at this; simp at this
/-- Whether one may write there. -/
def mutTo : Ty → Bool | .slice _ m | .lent _ m => m | _ => true
def mutOn (t : Ty) (m : Bool) : Step → Bool | .to => mutTo t | _ => m
def wayM (D : Defs) : Ty × Bool × Bool → List Step → Option (Ty × Bool × Bool)
  | q, [] => some q
  | (t, b, m), s :: l => (stepTy D (t, b) s).bind fun (u, c) => wayM D (u, c, mutOn t m s) l
/-- A text is only read, and only as a slice or one byte of it. -/
def Tx (T : Objs) (o : Nat) (t : Ty) (b m : Bool) : Prop := (T o).text = true → m = false ∧ (b = false → t = .u8)
theorem Tx.of (h : (T o).text = false) : Tx T o t b m := fun e => by rw [h] at e; simp at e
set_option maxHeartbeats 600000 in
theorem at_typed (hm : Mem S T st) (h : Adr S T a t b) (hu : Tx T a.o t b m) (hw : wayM S.D (t, b, m) l = some (u, b', m')) (ok : st.at_ ρ more a l = .ok (a', st')) :
    Same st st' ∧ Adr S T a' u b' ∧ Tx T a'.o u b' m' := by
  induction l generalizing st a t b m with
  | nil =>
    simp only [wayM, Option.some.injEq, Prod.mk.injEq] at hw; obtain ⟨rfl, rfl, rfl⟩ := hw
    simp only [St.at_, Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
    exact ⟨Same.rfl_, h, hu⟩
  | cons s l ih =>
    simp only [wayM, Option.bind_eq_some_iff] at hw
    obtain ⟨⟨t1, b1⟩, h1, h2⟩ := hw
    dsimp only at h2
    have further : ∀ y st1, Same st st1 → tySel S.D t y = some t1 → b = false → b1 = false → mutOn t m s = m → Tx T a.o t1 false m → st1.at_ ρ more { a with way := a.way ++ [y], s := .none } l = .ok (a', st') → Same st st' ∧ Adr S T a' u b' ∧ Tx T a'.o u b' m' := by
      intro y st1 hst hy hb hb1 hmu hu2 hok
      rw [hmu] at h2
      subst hb hb1
      have hm1 : Mem S T st1 := ⟨by rw [hst.objs]; exact hm.size, hm.first, hm.plain, by rw [hst.objs]; exact hm.fits, by rw [hst.objs]; exact hm.node, by rw [hst.objs]; exact hm.text, hm.bare⟩
      have : Adr S T { a with way := a.way ++ [y], s := .none } t1 false := by
        refine ⟨h.1, ?_⟩
        have h3 := h.2
        cases e : a.s <;> rw [e] at h3
        · dsimp only at h3 ⊢; rw [tyAt_app, h3]; simp [tyAt, hy]
        · exact h3.elim
      have := ih hm1 this hu2 h2 hok
      exact ⟨hst.trans this.1, this.2⟩
    have plain : b = false → a.s = none ∧ tyAt S.D (T a.o).ty a.way = some t := by
      rintro rfl
      have h3 := h.2
      cases e : a.s <;> rw [e] at h3
      · exact ⟨rfl, h3⟩
      · exact h3.elim
    cases s with
    | part n =>
      have hb : b = false := by cases b <;> simp [stepTy] at h1 ⊢
      subst hb
      simp only [stepTy, Option.map_eq_some_iff, Prod.mk.injEq] at h1; obtain ⟨u1, h1, rfl, rfl⟩ := h1
      exact further _ st Same.rfl_ h1 rfl rfl rfl (fun e => by rw [(hu e).2 rfl] at h1; simp [tySel] at h1) ok
    | in_ i n raw =>
      have hb : b = false := by cases b <;> simp [stepTy] at h1 ⊢
      subst hb
      simp only [stepTy, Option.map_eq_some_iff, Prod.mk.injEq] at h1; obtain ⟨u1, h1, rfl, rfl⟩ := h1
      exact further _ st Same.rfl_ h1 rfl rfl rfl (fun e => by rw [(hu e).2 rfl] at h1; simp [tySel] at h1) ok
    | elem i =>
      have hn : i ≠ .near := by rintro rfl; cases b <;> simp [stepTy] at h1
      obtain ⟨hz, k, st1, hst, ok⟩ := elem_ok hn ok (by
        rintro rfl; cases b with
        | false => exact (plain rfl).1
        | true => simp [stepTy] at h1)
      have hm1 : Mem S T st1 := ⟨by rw [hst.objs]; exact hm.size, hm.first, hm.plain, by rw [hst.objs]; exact hm.fits, by rw [hst.objs]; exact hm.node, by rw [hst.objs]; exact hm.text, hm.bare⟩
      have : b1 = false ∧ ∃ n, tyAt S.D (T a.o).ty a.way = some (.arr n t1) ∨ tyAt S.D (T a.o).ty a.way = some (.list n t1) := by
        cases b with
        | false =>
          have h3 := (plain rfl).2
          have : b1 = false ∧ ∃ n, t = .arr n t1 ∨ t = .list n t1 := by cases t <;> cases i <;> simp_all [stepTy]
          obtain ⟨h4, n, rfl | rfl⟩ := this
          · exact ⟨h4, n, .inl h3⟩
          · exact ⟨h4, n, .inr h3⟩
        | true =>
          have h3 := h.2
          have h4 : t = t1 ∧ b1 = false := by cases i <;> simp_all [stepTy]
          obtain ⟨rfl, rfl⟩ := h4
          cases e : a.s <;> rw [e] at h3
          · exact h3.elim
          · obtain ⟨n, h3 | h3 | h3⟩ := h3
            · exact ⟨rfl, n, .inl h3⟩
            · exact ⟨rfl, n, .inr h3⟩
            · exact absurd h3.2.2 hz
      obtain ⟨rfl, n, h3⟩ := this
      have h4 : Adr S T { a with way := a.way ++ [.idx k], s := .none } t1 false := by
        refine ⟨h.1, ?_⟩
        dsimp only
        rw [tyAt_app]
        rcases h3 with h3 | h3 <;> rw [h3] <;> rfl
      have hu1 : Tx T a.o t1 false m := fun e => ⟨(hu e).1, fun _ => by
        obtain ⟨_, h5⟩ := (hm.text _ _ (List.getElem?_eq_getElem (by rw [hm.size]; exact h.1)) e).1
        rw [h5] at h3
        cases hw : a.way with
        | nil => rw [hw] at h3; rcases h3 with h3 | h3 <;> simp [tyAt] at h3; exact h3.2.symm
        | cons y w =>
          rw [hw] at h3
          cases y <;> simp [tyAt, tySel] at h3
          cases w with
          | nil => simp [tyAt] at h3
          | cons y w => cases y <;> simp [tyAt, tySel] at h3⟩
      have := ih hm1 h4 hu1 h2 ok
      exact ⟨hst.trans this.1, this.2⟩
    | to =>
      have hb : b = false := by cases b <;> simp [stepTy] at h1 ⊢
      subst hb
      simp only [St.at_, bind] at ok
      obtain ⟨v, hv, ok⟩ := Got.bind_ok ok
      have hf := mem_read hm hv (plain rfl).2
      split at ok
      · cases hf with
        | lent h3 h4 h5 h6 =>
          simp only [stepTy, Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
          exact ih hm ⟨h3, h4⟩ (fun e => ⟨by have := (h6 e).1; cases hm : mutOn _ m .to; rfl; rw [h5 hm] at this; exact this, fun _ => (h6 e).2⟩) h2 ok
        | shared h3 h4 h5 =>
          simp only [stepTy, Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
          exact ih hm ⟨h3, congrArg some h4⟩ (.of (node_text hm h3 h5)) h2 ok
        | zero =>
          simp only [stepTy, Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
          exact ih hm (a := ⟨_, _, some _, _⟩) (b := true) ⟨hm.first, ⟨0, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩⟩ (.of hm.plain) h2 ok
        | raw => simp [stepTy] at h1
        | slice h3 h4 h5 h6 =>
          simp only [stepTy, Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
          exact ih hm (a := ⟨_, _, some _, _⟩) (b := true) ⟨h3, ⟨_, by rcases h4 with h4 | h4; exact .inl h4; exact .inr (.inl h4)⟩⟩ (fun e => ⟨by have := h6 e; cases hm : mutOn _ m .to; rfl; rw [h5 hm] at this; exact this, by simp⟩) h2 ok
      · simp at ok
      · simp at ok
theorem ownsOf_mem {l : List α} {f : α → β} {n : Nat} {b : β} (h : (l.map f)[n]? = some b) : ∃ c, l[n]? = some c ∧ b = f c := by
  rw [List.getElem?_map] at h; cases e : l[n]? <;> rw [e] at h <;> simp at h; exact ⟨_, rfl, h.symm⟩
/-- What is written there fits: memory stays as it is typed. -/
theorem mem_write (hm : Mem S T st) (ha : a.o < T.n → tyAt S.D (T a.o).ty a.way = some t) (hx : Fit_ S T x t) (ok : st.write a x = .ok st') : Mem S T st' := by
  simp only [St.write, bind] at ok
  obtain ⟨b, hb, ok⟩ := Got.bind_ok ok
  obtain ⟨v', hv', ok⟩ := Got.bind_ok ok
  have hb1 : st.objs[a.o]? = some b := by
    unfold St.obj at hb; split at hb
    · split at hb
      · rename_i e _; cases hb; exact e
      · simp at hb
    · simp at hb
  have hlt : a.o < st.objs.length := (List.getElem?_eq_some_iff.mp hb1).1
  -- Each object of before, with another value or gone.
  have each : ∀ o c, st'.objs[o]? = some c → ∃ d, st.objs[o]? = some d ∧ c.arena = d.arena ∧ (c.val = d.val ∨ o = a.o ∧ c.val = v') := by
    intro o c hc
    have one : ∀ c, (st.objs.set a.o { b with val := v', log := (a.way, st.now + 1) :: b.log })[o]? = some c → ∃ d, st.objs[o]? = some d ∧ c.arena = d.arena ∧ (c.val = d.val ∨ o = a.o ∧ c.val = v') := by
      intro c hc
      rcases set_get hc with ⟨rfl, rfl⟩ | h
      · exact ⟨b, hb1, rfl, .inr ⟨rfl, rfl⟩⟩
      · exact ⟨c, h, rfl, .inl rfl⟩
    simp only [Got.ok.injEq] at ok; subst ok; dsimp only at hc
    split at hc
    · obtain ⟨c1, h1, rfl⟩ := ownsOf_mem hc
      obtain ⟨d, h2, h3, h4⟩ := one c1 h1
      refine ⟨d, h2, ?_, ?_⟩ <;> (split <;> assumption)
    · exact one c hc
  have hf : Fit_ S T v' (T a.o).ty := set_weak (hm.fits _ _ hb1) (ha (by rw [← hm.size]; exact hlt)) hx hv'
  refine ⟨?_, hm.first, hm.plain, fun o c hc => ?_, fun o c hc => ?_, fun o c hc => ?_, hm.bare⟩
  · simp only [Got.ok.injEq] at ok; subst ok; dsimp only; split <;> simp [hm.size]
  · obtain ⟨d, h1, h2, h3 | ⟨rfl, h3⟩⟩ := each o c hc <;> rw [h3]
    · exact hm.fits o d h1
    · exact hf
  · obtain ⟨d, h1, h2, h3⟩ := each o c hc; rw [h2]; exact hm.node o d h1
  · obtain ⟨d, h1, h2, h3⟩ := each o c hc; exact hm.text o d h1
/-! ## More objects -/
/-- These, and one more. -/
def Objs.push (T : Objs) (i : Is_) : Objs := ⟨T.n + 1, fun o => if o = T.n then i else T o⟩
/-- As it was before, for all that were there. -/
def Objs.le (T U : Objs) : Prop := T.n ≤ U.n ∧ ∀ o, o < T.n → U o = T o
theorem Objs.le_refl : Objs.le T T := ⟨Nat.le_refl _, fun _ _ => rfl⟩
theorem Objs.le_trans (h : Objs.le T U) (k : Objs.le U V) : Objs.le T V := ⟨Nat.le_trans h.1 k.1, fun o ho => by rw [k.2 o (by have := h.1; omega), h.2 o ho]⟩
theorem Objs.le.refl : Objs.le T T := Objs.le_refl
theorem Objs.le.trans (h : Objs.le T U) (k : Objs.le U V) : Objs.le T V := Objs.le_trans h k
theorem Objs.le_push : Objs.le T (T.push i) := ⟨Nat.le_succ _, fun o ho => by show (if o = T.n then i else T o) = T o; rw [ite_eq_right (by omega)]⟩
theorem fits_le (hl : Objs.le T U) (h : Fits S H T v t) : Fits S H U v t := by
  induction h with
  | none h => exact .none h
  | int h => exact .int h
  | junk h => exact .junk h
  | tup h1 h2 ih => exact .tup h1 ih
  | own h0 h1 h2 ih => exact .own h0 h1 ih
  | mark h nb => exact .mark h nb
  | arr hn h ih => exact .arr hn ih
  | list hn h1 h2 ih => exact .list hn h1 ih
  | alt h1 h2 h3 ih => exact .alt h1 h2 ih
  | lent h0 h1 h2 h3 => exact .lent (Nat.lt_of_lt_of_le h0 hl.1) (by rw [hl.2 _ h0]; exact h1) h2 (by rw [hl.2 _ h0]; exact h3)
  | shared h0 h1 h2 nb => exact .shared (Nat.lt_of_lt_of_le h0 hl.1) (by rw [hl.2 _ h0]; exact h1) (by rw [hl.2 _ h0]; exact h2) nb
  | raw h0 h1 nb => exact .raw (Nat.lt_of_lt_of_le h0 hl.1) (by rw [hl.2 _ h0]; exact h1) nb
  | slice h0 h1 h2 h3 => exact .slice (Nat.lt_of_lt_of_le h0 hl.1) (by rw [hl.2 _ h0]; exact h1) h2 (by rw [hl.2 _ h0]; exact h3)
  | zero => exact .zero
  | code h1 h2 h3 h4 h5 nb => exact .code h1 h2 h3 (fun x o ho => ⟨Nat.lt_of_lt_of_le (h4 x o ho).1 hl.1, by rw [hl.2 _ (h4 x o ho).1]; exact (h4 x o ho).2.1, by rw [hl.2 _ (h4 x o ho).1]; exact (h4 x o ho).2.2⟩) h5 nb
/-- One more object, with something that fits. -/
theorem mem_push (hm : Mem S T st) (h1 : Fit_ S (T.push i) b.val i.ty) (h2 : i.node = true ↔ b.arena.isSome = true) (h3 : i.text = true → (∃ n, i.ty = .arr n .u8) ∧ i.node = false) (h4 : st'.objs = st.objs ++ [b]) (h5 : S.bare = true → i.node = false) : Mem S (T.push i) st' := by
  have here : (T.push i) T.n = i := by show (if T.n = T.n then i else T T.n) = i; rw [ite_eq_left rfl]
  have old : ∀ {o c}, st'.objs[o]? = some c → o < T.n ∧ st.objs[o]? = some c ∧ (T.push i) o = T o ∨ o = T.n ∧ c = b := by
    intro o c hc
    rw [h4, List.getElem?_append] at hc; split at hc
    · rename_i hlt; exact .inl ⟨by rw [← hm.size]; exact hlt, hc, Objs.le_push.2 o (by rw [← hm.size]; exact hlt)⟩
    · rename_i hlt
      have : o - st.objs.length = 0 := by
        rcases Nat.eq_zero_or_pos (o - st.objs.length) with h | h
        · exact h
        · rw [List.getElem?_eq_none (by simp; omega)] at hc; simp at hc
      rw [this] at hc; simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      exact .inr ⟨by rw [← hm.size]; omega, hc.symm⟩
  refine ⟨by rw [h4]; simp [Objs.push, hm.size], Nat.succ_pos _, by rw [Objs.le_push.2 0 hm.first]; exact hm.plain, fun o c hc => ?_, fun o c hc => ?_, fun o c hc => ?_, fun nb o ho => ?_⟩
  rotate_right
  · by_cases e : o = T.n
    · rw [e, here]; exact h5 nb
    · have lt : o < T.n := by have ho : o < T.n + 1 := ho; omega
      rw [Objs.le_push.2 o lt]; exact hm.bare nb o lt
  · rcases old hc with ⟨_, h5, h6⟩ | ⟨rfl, rfl⟩
    · rw [h6]; exact fits_le Objs.le_push (hm.fits o c h5)
    · rw [here]; exact h1
  · rcases old hc with ⟨_, h5, h6⟩ | ⟨rfl, rfl⟩
    · rw [h6]; exact hm.node o c h5
    · rw [here]; exact h2
  · rcases old hc with ⟨_, h5, h6⟩ | ⟨rfl, rfl⟩
    · rw [h6]; exact hm.text o c h5
    · rw [here]; exact h3
end Ku.Cover
