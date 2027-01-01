import Ku.Logic
/-! # Values and places have their types

`Fits`: a value is one of this type. A reference fits if the way that it has leads, in the type of its object, to what it is a reference
of (`TyAt`); whether something is there is not said here (`There`). -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
/-- `T`: the type of each object. -/
-- `H`: something may have been taken out of it.
inductive Fits (S : World) (H : Bool) (T : Objs) : Val → Ty → Prop
  | none {t : Ty} : H = true → Fits S H T .none t
  | int {t : Ty} {n : Int} : (t.int = true ∨ t = .bool ∨ t = .void) → Fits S H T (.int n) t
  | junk {t : Ty} : (t.int = true ∨ t = .bool ∨ t = .void) → Fits S H T .junk t
  | tup {l : List Val} {i : Nat} {a : List Ty} : l.length = (S.D.fields i a).length → (∀ (n : Nat) v t, l[n]? = some v → (S.D.fields i a)[n]? = some t → Fits S H T v t) → Fits S H T (.tup l) (.struct i a)
  -- what cleans it up takes one of these
  | own {l : List Val} {i k : Nat} {a : List Ty} : S.params k = [.struct i a] ∧ S.D.isOwn (.struct i a) = true → l.length = (S.D.fields i a).length → (∀ (n : Nat) v t, l[n]? = some v → (S.D.fields i a)[n]? = some t → Fits S H T v t) → Fits S H T (.own k l) (.struct i a)
  | mark {i k x s : Nat} {a : List Ty} : (Mean.isMark S.D (.struct i a)).isSome = true → S.bare = false → Fits S H T (.mark k x s) (.struct i a)
  -- all places are there, as many as the type says
  | arr {l : List Val} {t : Ty} {n : Nat} : l.length = n → (∀ v ∈ l, Fits S H T v t) → Fits S H T (.tup l) (.arr n t)
  -- places that do not count may be empty, but not where numbers are
  | list {l : List Val} {t : Ty} {n k : Nat} : l.length = n → k ≤ l.length → (∀ (i : Nat) v, v ≠ .none ∨ i < k ∨ S.D.numbers Defs.deep t = true → l[i]? = some v → Fits S H T v t) → Fits S H T (.list l k) (.list n t)
  | alt {l : List Val} {i tag : Nat} {a ts : List Ty} : (S.D.variants i a)[tag]? = some ts → l.length = ts.length → (∀ (n : Nat) v t, l[n]? = some v → ts[n]? = some t → Fits S H T v t) → Fits S H T (.alt tag l) (.enum i a)
  | lent : o < T.n → tyAt S.D (T o).ty w = some t → (m = true → wr = true) → ((T o).text = true → wr = false ∧ t = .u8) → Fits S H T (.ref o w wr none b false) (.lent t m)
  | shared : o < T.n → (T o).ty = t → (T o).node = true → S.bare = false → Fits S H T (.ref o [] wr none b true) (.ref t)
  | slice : o < T.n → (tyAt S.D (T o).ty w = some (.arr n t) ∨ tyAt S.D (T o).ty w = some (.list n t)) → (m = true → wr = true) → ((T o).text = true → wr = false) → Fits S H T (.ref o w wr (some s) b false) (.slice t m)
  | zero : Fits S H T (.ref 0 [] wr (some (0, 0)) b false) (.slice t m)
  -- A pointer of the source is the address of some place. Nothing is said of what lies there: neither that it is a `t`, nor that it may be written.
  | raw {t u : Ty} : o < T.n → tyAt S.D (T o).ty w = some u → S.bare = false → Fits S H T (.ref o w wr none b false) (.ptr t)
  | code {t r : Ty} {p : List Ty} : (t = .fn p r ∨ t = .clo p r) → S.params k = p → S.ret k = r → (∀ x o, (x, o) ∈ l → o < T.n ∧ (T o).ty = S.ty k x ∧ (T o).text = false) → (∀ p r, t = .fn p r → l = []) → S.bare = false → Fits S H T (.code k l) t
variable {S : World} {H : Bool} {T : Objs} {st : St}
theorem nth_ok (h : nth l n w = .ok v) : l[n]? = some v := by
  unfold nth at h; split at h <;> simp_all
/-- A field that is there without a word of which variant is there in all. -/
theorem part_all {D : Defs} (h : tySel D (.enum i a) (.part n) = some u) (ht : ts ∈ D.variants i a) : ts[n]? = some u := by
  simp only [tySel] at h
  split at h
  · split at h
    · rename_i h1; cases h
      have := List.all_eq_true.mp h1 ts ht
      split at this
      · rename_i e; rw [e, same_eq _ _ this]
      · simp at this
    · simp at h
  · simp at h
theorem num_or (h : isNum t = true) : t.int = true ∨ t = .bool ∨ t = .void := by
  unfold isNum at h; cases t <;> simp_all [Ty.int]
theorem zip_get {l : List α} {k : List β} {n : Nat} (h : l[n]? = some a) (h' : k[n]? = some b) : (a, b) ∈ l.zip k := by
  apply List.mem_of_getElem? (i := n); rw [List.getElem?_zip_eq_some]; exact ⟨h, h'⟩
theorem value_fits {H K : Bool} (h : value S.D H d v t = true) (hk : H = true → K = true) : Fits S K T v t := by
  induction d generalizing v t with
  | zero => simp [value] at h
  | succ d ih =>
    cases v with
    | none => simp only [value] at h; exact .none (hk h)
    | int => simp only [value] at h; exact .int (num_or h)
    | junk => simp only [value] at h; exact .junk (num_or h)
    | tup l =>
      cases t <;> simp only [value] at h <;> try simp at h
      · exact .arr h.1 fun v hv => ih (by simpa using h.2 v hv)
      · exact .tup h.1 fun n v t h1 h2 => ih (h.2 _ _ (zip_get h1 h2))
    | list l n =>
      cases t <;> simp only [value] at h <;> try simp at h
      exact .list h.1.1 h.1.2 fun i v _ h2 => ih (h.2 v (List.mem_of_getElem? h2))
    | alt n l =>
      cases t <;> simp only [value] at h <;> try simp at h
      split at h
      · rename_i e; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        exact .alt e h.1 fun n v t h1 h2 => ih (h.2 _ (zip_get h1 h2))
      · simp at h
    | ref o w wr sl b nd =>
      unfold value at h; split at h <;> simp_all
      exact .zero
    | _ => simp [value] at h
/-- What lies in a value that fits fits, or is a place of a list where nothing is yet. -/
theorem sel_fits {H : Bool} (h : Fits S H T v t) (hs : tySel S.D t s = some u) (he : v.sel s = .ok x) :
    x = .none ∧ (∃ i l k, s = .idx i ∧ v = .list l k ∧ k ≤ i) ∨ Fits S H T x u := by
  cases h with
  | none => simp [Val.sel] at he
  | int => cases t <;> cases s <;> simp_all [Val.sel]
  | junk => simp [Val.sel] at he
  | tup hl h =>
    cases s <;> simp only [tySel, Val.sel] at hs he <;> try simp at hs
    exact .inr (h _ _ _ (nth_ok he) hs.2)
  | own _ hl h =>
    cases s <;> simp only [tySel, Val.sel] at hs he <;> try simp at hs
    exact .inr (h _ _ _ (nth_ok he) hs.2)
  | mark => simp [Val.sel] at he
  | arr _ h =>
    cases s <;> simp only [tySel, Val.sel] at hs he <;> try simp at hs
    subst hs; exact .inr (h _ (List.mem_of_getElem? (nth_ok he)))
  | @list l _ _ c _ hk h =>
    cases s <;> simp only [tySel, Val.sel] at hs he <;> try simp at hs
    subst hs
    rename_i i
    by_cases hx : x ≠ .none ∨ i < c
    · exact .inr (h _ _ (hx.imp id .inl) (nth_ok he))
    · simp only [not_or, Classical.not_not] at hx; exact .inl ⟨hx.1, _, _, _, rfl, rfl, by omega⟩
  | alt ht hl h =>
    cases s with
    | idx => simp [tySel] at hs
    | part n =>
      simp only [tySel, Val.sel] at hs he
      exact .inr (h _ _ _ (nth_ok he) (part_all hs (List.mem_of_getElem? ht)))
    | in_ i n raw =>
      simp only [tySel, Val.sel] at hs he
      cases h1 : ((S.D.variants _ _)[i]?).bind (·[n]?) with
      | none => rw [h1] at hs; simp at hs
      | some u1 =>
        rw [h1] at hs; dsimp only at hs
        split at hs
        · rename_i hr; injection hs with hs; subst hs
          split at he
          · rename_i e; subst e; rw [ht] at h1; exact .inr (h _ _ _ (nth_ok he) h1)
          · cases raw with
            | none => simp at he
            | some z => simp only [Got.ok.injEq] at he; subst he; exact .inr (value_fits (by simp only [Bool.and_eq_true] at hr; exact hr.1) fun e => by simp at e)
        · simp at hs
  | lent => simp [Val.sel] at he
  | shared => simp [Val.sel] at he
  | slice => simp [Val.sel] at he
  | zero => simp [Val.sel] at he
  | raw => simp [Val.sel] at he
  | code => simp [Val.sel] at he
/-- What is there, all the way in, fits. -/
theorem get_fits {H : Bool} (h : Fits S H T v t) (hs : tyAt S.D t w = some u) (he : v.get w = .ok x) (hx : x ≠ .none) : Fits S H T x u := by
  induction w generalizing v t with
  | nil => simp only [tyAt, Val.get, Option.some.injEq, Got.ok.injEq] at hs he; subst hs; subst he; exact h
  | cons s w ih =>
    simp only [tyAt, Val.get] at hs he
    cases h1 : tySel S.D t s with
    | none => rw [h1] at hs; simp at hs
    | some t1 =>
      rw [h1] at hs
      cases h2 : v.sel s with
      | ok y =>
        rw [h2] at he
        rcases sel_fits h h1 h2 with ⟨rfl, _⟩ | h3
        · cases w with
          | nil => simp only [Got.bind, Val.get, Got.ok.injEq] at he; exact absurd he.symm hx
          | cons => simp [Got.bind, Val.get, Val.sel] at he
        · exact ih h3 hs he
      | bad => rw [h2] at he; simp [Got.bind] at he
      | stop => rw [h2] at he; simp [Got.bind] at he
theorem Fits.some (h : Fits S false T v t) : v ≠ .none := by intro e; subst e; cases h; contradiction
theorem nth_in {l : List Val} (h : n < l.length) (w : Why) : ∃ x, nth l n w = .ok x := ⟨l[n], by unfold nth; rw [List.getElem?_eq_getElem h]⟩
/-! ## The memory -/
/-- Each object has the type that it was made with, and what is there of it says so. -/
structure Typed (S : World) (T : Objs) (st : St) : Prop where
  fits : ∀ o b, st.objs[o]? = some b → b.val = .none ∨ Fits S false T b.val (T o).ty
  node : ∀ o b, st.objs[o]? = some b → ((T o).node = true ↔ b.arena.isSome = true)
  text : ∀ o b, st.objs[o]? = some b → (T o).text = true → ∃ n, (T o).ty = .arr n .u8
/-- Nothing in memory is another one now; what nobody knows was asked for, and who saw what. -/
structure Same (st st' : St) : Prop where
  objs : st'.objs = st.objs
  now : st'.now = st.now
  last : st'.last = st.last
  asked : st'.asked = st.asked
  small : st'.small = st.small
theorem Same.rfl_ : Same st st := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem Same.trans (h : Same s1 s2) (k : Same s2 s3) : Same s1 s3 := ⟨k.objs.trans h.objs, k.now.trans h.now, k.last.trans h.last, k.asked.trans h.asked, k.small.trans h.small⟩
theorem same_coin : Same st st.coin.2 := by unfold St.coin; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem same_any : Same st st.any.2 := by unfold St.any; exact same_coin
theorem same_saw : Same st (st.saw a) := by unfold St.saw; repeat' split
                                            all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem Same.read (h : Same st st') : st'.read a = st.read a := by simp only [St.read, St.obj, h.objs]
theorem Same.var (h : Same st st') : st'.var ρ x = st.var ρ x := by simp only [St.var, h.read]
theorem Same.typed (h : Same st st') (ht : Typed S T st) : Typed S T st' := ⟨by rw [h.objs]; exact ht.fits, by rw [h.objs]; exact ht.node, by rw [h.objs]; exact ht.text⟩
theorem Same.lies (h : Same st st') : Lies g ρ st' l v ↔ Lies g ρ st l v := by cases l <;> simp only [Lies, Is, h.objs]
theorem Same.lies' (h : Same st st') : Lies' g ρ st' l v ↔ Lies' g ρ st l v := by simp only [Lies', h.lies]
theorem Same.is (h : Same st st') : Is g ρ st' l o ↔ Is g ρ st l o := by cases l <;> simp only [Is, h.objs]
theorem Same.reach {s1 s2 : St} (e : s2.objs = s1.objs) (hk : Reach s1 r k) : Reach s2 r k := by
  induction hk with
  | here => exact .here
  | on _ h1 h2 h3 ih => exact .on ih (by rw [e]; exact h1) h2 h3
theorem Same.there (h : Same st st') : There st' r ↔ There st r := by
  have hl : ∀ k, Leads st' k ↔ Leads st k := by intro k; simp only [Leads, h.read]
  exact ⟨fun x k hk => (hl k).mp (x k (Same.reach h.objs hk)), fun x k hk => (hl k).mpr (x k (Same.reach h.objs.symm hk))⟩
/-- What the judge knows is so whatever is asked. -/
theorem Same.cov (h : Same st st') (hc : Cov g ρ st f) : Cov g ρ st' f := by
  have hi : ∀ l o, Is g ρ st' l o ↔ Is g ρ st l o := fun l o => h.is
  have hl : ∀ l v, Lies g ρ st' l v ↔ Lies g ρ st l v := fun l v => h.lies
  have hr : ∀ r, There st' r ↔ There st r := fun r => h.there
  have ho : ∀ a s r, Of st' a s r ↔ Of st a s r := by intro a s r; simp only [Of, h.objs]
  have hn : ∀ r, OfNode st' r ↔ OfNode st r := by intro r; simp only [OfNode, h.objs]
  have hv : ∀ v a, Val' g ρ st v a → Val' g ρ st' v a := by
    intro v a hv
    exact ⟨hv.empty, hv.full, hv.loans, by simp only [hi]; exact hv.codes, by simp only [hr]; exact hv.good⟩
  have hm : ∀ m a s, Mark' g ρ st m a s → Mark' g ρ st' m a s := by
    intro m a s hm
    exact ⟨by simp only [hi]; exact hm.arena, by simp only [hl, ho]; exact hm.young, by simp only [hl, hn]; exact hm.sure⟩
  refine ⟨hc.size, by simp only [h.objs]; exact hc.there, fun x o b hx hb hli => hv _ _ (hc.vars x o b hx (by rw [← h.objs]; exact hb) hli), by simp only [hl, hr, hn]; exact hc.outs, ?_, by simp only [hl, hn]; exact hc.made, by simp only [hl, ho, hi]; exact hc.classes, ?_, by simp only [hl, hr, hn]; exact hc.stale, ?_, by simp only [hi, h.last]; exact hc.last, ?_,
    hc.since.keep (fun o b _ _ h1 h2 => ⟨b, by rw [h.objs]; exact h2, h1, rfl, rfl⟩) (fun _ u hu => ⟨u, hu, fun _ h => h, fun w hw => ⟨w, hw⟩⟩) fun r _ _ => by simp only [Leads, h.read]; exact id⟩
  · intro l n v k a s e hv hk
    obtain ⟨m, h1, h2, h3⟩ := hc.marks l n v k a s e ((hl _ _).mp hv) hk
    exact ⟨m, h1, h2, hm _ _ _ h3⟩
  · intro x l hx
    have := hc.flags x l hx
    cases l <;> simp only [Flag, h.var] at this ⊢ <;> exact this
  · obtain ⟨ν, h1, h2⟩ := hc.nums
    exact ⟨ν, by simp only [numOf, h.var] at h1 ⊢; exact h1, h2⟩
  · have := hc.asked
    cases e : f.asked with
    | none => trivial
    | some q => obtain ⟨p, t, l⟩ := q; rw [e] at this; simp only [Asked, h.asked, h.read] at this ⊢; exact this
/-! ## Finding a place, step by step -/
/-- How the type goes on. `bare`: it is what a slice leads to, so an element comes next. -/
def stepTy (D : Defs) : Ty × Bool → Step → Option (Ty × Bool)
  | (t, false), .part n => (tySel D t (.part n)).map (·, false)
  -- only by a pointer of the source
  | _, .elem .near => none
  | (_, true), .elem .last => none
  | (t, true), .elem _ => some (t, false)
  | (.arr _ _, false), .elem .last => none
  | (.arr _ t, false), .elem _ | (.list _ t, false), .elem _ => some (t, false)
  | (t, false), .in_ i n raw => (tySel D t (.in_ i n raw)).map (·, false)
  | (.lent t _, false), .to | (.ref t, false), .to => some (t, false)
  | (.slice t _, false), .to => some (t, true)
  | _, _ => none
/-- There is something of this type. -/
def Here (S : World) (T : Objs) (st : St) (a : Base.At) (t : Ty) (bare : Bool) : Prop :=
  ∃ v, st.read a = .ok v ∧ v ≠ .none ∧ match bare, a.s with
    | false, none => tyAt S.D (T a.o).ty a.way = some t ∧ Fits S false T v t
    | true, some (i, k) => ∃ n, (tyAt S.D (T a.o).ty a.way = some (.arr n t) ∧ Fits S false T v (.arr n t) ∨ tyAt S.D (T a.o).ty a.way = some (.list n t) ∧ Fits S false T v (.list n t)) ∧ ∀ j, j < k → ∃ y, v.sel (.idx (i + j)) = .ok y ∧ y ≠ .none
    | _, _ => False
theorem tyAt_app : tyAt S.D t (l ++ k) = (tyAt S.D t l).bind (tyAt S.D · k) := by
  induction l generalizing t with
  | nil => rfl
  | cons s l ih =>
    simp only [List.cons_append, tyAt]
    cases tySel S.D t s with
    | none => rfl
    | some u => exact ih
theorem get_app {v : Val} : v.get (l ++ k) = (v.get l).bind (·.get k) := by
  induction l generalizing v with
  | nil => rfl
  | cons s l ih =>
    simp only [List.cons_append, Val.get]
    cases v.sel s with
    | ok u => exact ih
    | bad w => rfl
    | stop => rfl
theorem read_app {st : St} {a : Base.At} (h : st.read { a with way := w } = .ok v) (hv : v.get k = .ok u) : st.read { a with way := w ++ k, s := s } = .ok u := by
  simp only [St.read, bind, Got.bind] at h ⊢
  cases ho : st.obj a.o with
  | bad => rw [ho] at h; simp at h
  | stop => rw [ho] at h; simp at h
  | ok b =>
    rw [ho] at h; dsimp only at h ⊢
    rw [get_app, h]; exact hv
theorem read_get {st : St} {a : Base.At} (h : st.read a = .ok v) : ∃ b, st.objs[a.o]? = some b ∧ b.live = true ∧ b.val.get a.way = .ok v := by
  simp only [St.read, St.obj, bind, Got.bind] at h
  cases hb : st.objs[a.o]? with
  | none => rw [hb] at h; simp at h
  | some b =>
    rw [hb] at h; dsimp only at h
    by_cases hl : b.live = true
    · rw [ite_eq_left hl] at h; exact ⟨b, rfl, hl, h⟩
    · rw [ite_eq_right hl] at h; simp at h
/-- After some steps: the program stopped, or it is at a place where `Q` holds, with what is left to do. -/
def Goes (st : St) (ρ : Env) (more : Bool) (a : Base.At) (l r : List Step) (Q : Base.At → St → Prop) : Prop :=
  st.at_ ρ more a l = .stop ∨ ∃ a' st', Same st st' ∧ st.at_ ρ more a l = st'.at_ ρ more a' r ∧ Q a' st'
theorem goes_part (h : Here S T st a t false) (hs : stepTy S.D (t, false) (.part n) = some (u, b)) :
    Goes st ρ more a (.part n :: r) r fun a' st' => a' = { a with way := a.way ++ [.part n], s := .none } ∧ Here S T st' a' u b := by
  obtain ⟨v, hr, h0, h1⟩ := h
  have hs' : a.s = none := by cases e : a.s <;> simp_all
  rw [hs'] at h1; dsimp only at h1
  simp only [stepTy, Option.map_eq_some_iff, Prod.mk.injEq] at hs
  obtain ⟨u', hu, rfl, rfl⟩ := hs
  refine .inr ⟨_, st, Same.rfl_, rfl, rfl, ?_⟩
  -- There is such a field.
  have hx : ∃ x, v.sel (.part n) = .ok x := by
    cases h1.2 with
    | tup hl h | own _ hl h =>
      simp only [tySel] at hu; split at hu
      · simp at hu
      · exact nth_in (by rw [hl]; exact (List.getElem?_eq_some_iff.mp hu).1) _
    | mark h => simp only [tySel] at hu; rw [ite_eq_left h] at hu; simp at hu
    | alt ht hl h =>
      simp only [tySel] at hu
      exact nth_in (by rw [hl]; exact (List.getElem?_eq_some_iff.mp (part_all hu (List.mem_of_getElem? ht))).1) _
    | int h => rcases h with h | h | h <;> cases t <;> simp_all [tySel, Ty.int]
    | junk h => rcases h with h | h | h <;> cases t <;> simp_all [tySel, Ty.int]
    | code h => rcases h with h | h <;> subst h <;> simp [tySel] at hu
    | none e => simp at e
    | _ => simp [tySel] at hu
  obtain ⟨x, hx⟩ := hx
  have hf : Fits S false T x u' := by
    rcases sel_fits h1.2 hu hx with ⟨_, _, _, _, e, _⟩ | h
    · cases e
    · exact h
  exact ⟨x, read_app (a := a) hr (by simp only [Val.get, hx]; rfl), hf.some, by rw [tyAt_app, h1.1]; simp only [Option.bind, tyAt, hu], hf⟩
/-- An index that may be asked for, and that is a number. -/
def IdxOk (st : St) (ρ : Env) : Idx → Prop
  | .lit _ s => s = false
  | .var x s => s = false ∧ ∃ v, st.var ρ x = .ok v ∧ (v = .junk ∨ ∃ n, v = .int n)
  | .last => False
  | _ => True
theorem goes_elem (h : Here S T st a t bare) (hs : stepTy S.D (t, bare) (.elem i) = some (u, b)) (hi : IdxOk st ρ i) (hnear : i ≠ .near) :
    Goes st ρ false a (.elem i :: r) r fun a' st' => (∃ k, a' = { a with way := a.way ++ [.idx k], s := .none }) ∧ Here S T st' a' u b := by
  obtain ⟨v, hr, h0, h1⟩ := h
  -- From where, and how many: all those are there.
  obtain ⟨f, n, hfrom, hin⟩ : ∃ f n, (match a.s with | some s => (.ok s : Got (Nat × Nat)) | _ => do .ok (0, ← count v)) = .ok (f, n) ∧ b = false ∧
      (∀ k, k < n → ∃ x, v.sel (.idx (f + k)) = .ok x ∧ Fits S false T x u ∧ tyAt S.D (T a.o).ty (a.way ++ [.idx (f + k)]) = some u) := by
    have arr : ∀ (l : List Val) m w, tyAt S.D (T a.o).ty a.way = some (.arr m w) → Fits S false T (.tup l) (.arr m w) → ∀ k, k < l.length → ∃ x, (Val.tup l).sel (.idx k) = .ok x ∧ Fits S false T x w ∧ tyAt S.D (T a.o).ty (a.way ++ [.idx k]) = some w := by
      intro l m w ht hf k hk
      obtain ⟨x, hx⟩ := nth_in hk .outside
      refine ⟨x, hx, ?_, by rw [tyAt_app, ht]; rfl⟩
      cases hf with | arr _ h => exact h _ (List.mem_of_getElem? (nth_ok hx))
    have lst : ∀ (l : List Val) c m w, tyAt S.D (T a.o).ty a.way = some (.list m w) → Fits S false T (.list l c) (.list m w) → ∀ k, k < c → ∃ x, (Val.list l c).sel (.idx k) = .ok x ∧ Fits S false T x w ∧ tyAt S.D (T a.o).ty (a.way ++ [.idx k]) = some w := by
      intro l c m w ht hf k hk
      cases hf with
      | list _ hc h =>
        obtain ⟨x, hx⟩ := nth_in (l := l) (n := k) (by omega) .outside
        exact ⟨x, hx, h _ _ (.inr (.inl hk)) (nth_ok hx), by rw [tyAt_app, ht]; rfl⟩
    cases bare with
    | true =>
      have hu : u = t ∧ b = false := by cases i <;> simp_all [stepTy]
      obtain ⟨rfl, rfl⟩ := hu
      cases hs' : a.s with
      | none => rw [hs'] at h1; exact h1.elim
      | some s =>
        obtain ⟨f, n⟩ := s
        rw [hs'] at h1
        obtain ⟨m, h2, hc⟩ := h1
        refine ⟨f, n, rfl, rfl, fun k hk => ?_⟩
        obtain ⟨x, hx, hn⟩ := hc k hk
        rcases h2 with ⟨ht, hf⟩ | ⟨ht, hf⟩
        · cases hf with
        | none e => simp at e
          | arr _ h => exact ⟨x, hx, h _ (List.mem_of_getElem? (nth_ok hx)), by rw [tyAt_app, ht]; rfl⟩
          | int h => rcases h with h | h | h <;> simp [Ty.int] at h
          | junk h => rcases h with h | h | h <;> simp [Ty.int] at h
          | code h => rcases h with h | h <;> cases h
        · cases hf with
        | none e => simp at e
          | list _ _ h => exact ⟨x, hx, h _ _ (.inl hn) (nth_ok hx), by rw [tyAt_app, ht]; rfl⟩
          | int h => rcases h with h | h | h <;> simp [Ty.int] at h
          | junk h => rcases h with h | h | h <;> simp [Ty.int] at h
          | code h => rcases h with h | h <;> cases h
    | false =>
      cases hs' : a.s with
      | some s => rw [hs'] at h1; exact h1.elim
      | none =>
        rw [hs'] at h1; dsimp only at h1
        have hu : b = false ∧ ∃ m, t = .arr m u ∨ t = .list m u := by cases t <;> cases i <;> simp_all [stepTy]
        obtain ⟨rfl, m, rfl | rfl⟩ := hu
        · cases h1.2 with
        | none e => simp at e
          | arr hn h => exact ⟨0, _, rfl, rfl, fun k hk => by rw [Nat.zero_add]; exact arr _ _ _ h1.1 (.arr hn h) _ hk⟩
          | int h => rcases h with h | h | h <;> simp [Ty.int] at h
          | junk h => rcases h with h | h | h <;> simp [Ty.int] at h
          | code h => rcases h with h | h <;> cases h
        · cases h1.2 with
        | none e => simp at e
          | list hn hc h => exact ⟨0, _, rfl, rfl, fun k hk => by rw [Nat.zero_add]; exact lst _ _ _ _ h1.1 (.list hn hc h) _ hk⟩
          | int h => rcases h with h | h | h <;> simp [Ty.int] at h
          | junk h => rcases h with h | h | h <;> simp [Ty.int] at h
          | code h => rcases h with h | h <;> cases h
  obtain ⟨rfl, hin⟩ := hin
  -- One of them.
  have go : ∀ k st', Same st st' → k < n → ∃ a' st'', Same st st'' ∧ st'.at_ ρ false { a with way := a.way ++ [.idx (f + k)], s := .none } r = st''.at_ ρ false a' r ∧
      (∃ k, a' = { a with way := a.way ++ [.idx k], s := .none }) ∧ Here S T st'' a' u false := by
    intro k st' hst hk
    obtain ⟨x, hx, hf, ht⟩ := hin k hk
    exact ⟨_, st', hst, rfl, ⟨_, rfl⟩, x, by rw [hst.read]; exact read_app (a := a) hr (by simp only [Val.get, hx]; rfl), hf.some, ht, hf⟩
  -- A number that is one of them, or the program stops.
  have ask : ∀ (k : Int) st', Same st st' → (if 0 ≤ k ∧ k < n then st'.at_ ρ false { a with way := a.way ++ [.idx (f + k.toNat)], s := .none } r else if false = true then .bad .outside else .stop) = .stop ∨
      ∃ a' st'', Same st st'' ∧ (if 0 ≤ k ∧ k < n then st'.at_ ρ false { a with way := a.way ++ [.idx (f + k.toNat)], s := .none } r else if false = true then .bad .outside else .stop) = st''.at_ ρ false a' r ∧
      (∃ k, a' = { a with way := a.way ++ [.idx k], s := .none }) ∧ Here S T st'' a' u false := by
    intro k st' hst
    by_cases hk : 0 ≤ k ∧ k < n
    · rw [ite_eq_left hk]; exact .inr (go _ st' hst (by omega))
    · rw [ite_eq_right hk]; exact .inl rfl
  have hfrom : a.s = some (f, n) ∨ a.s = none ∧ count v = .ok n ∧ f = 0 := by
    cases e : a.s with
    | some s => rw [e] at hfrom; simp only [Got.ok.injEq] at hfrom; left; rw [hfrom]
    | none =>
      rw [e] at hfrom; simp only [bind, Got.bind] at hfrom
      cases hc : count v <;> rw [hc] at hfrom <;> simp at hfrom
      exact .inr ⟨rfl, by rw [hfrom.2], hfrom.1.symm⟩
  unfold Goes
  cases i with
  | near => exact absurd rfl hnear
  | last => exact hi.elim
  | any =>
    have key : n ≠ 0 → _ := fun hz => go (st.coin.1 % n) st.coin.2 same_coin (Nat.mod_lt _ (by omega))
    rcases hfrom with e | ⟨e, hc, rfl⟩
    · simp only [St.at_, hr, bind, Got.bind, e]
      by_cases hz : n = 0
      · left; simp [hz]
      · right; simpa [hz, e] using key hz
    · simp only [St.at_, hr, bind, Got.bind, e, hc]
      by_cases hz : n = 0
      · left; cases v <;> simp [hz]
      · right; cases v <;> simpa [hz, e] using key hz
  | lit k s =>
    cases hi
    have key := ask k st Same.rfl_
    rcases hfrom with e | ⟨e, hc, rfl⟩
    · simp only [St.at_, hr, bind, Got.bind, e]; simpa [e] using key
    · simp only [St.at_, hr, bind, Got.bind, e, hc]; cases v <;> simpa [e] using key
  | var x s =>
    obtain ⟨rfl, w, hw, hn⟩ := hi
    have key : ∃ m st', Same st st' ∧ st.num w = .ok (m, st') := by
      rcases hn with rfl | ⟨m, rfl⟩
      · exact ⟨_, _, same_any, rfl⟩
      · exact ⟨_, _, Same.rfl_, rfl⟩
    obtain ⟨m, st', hst, hm⟩ := key
    have key := ask m st' hst
    rcases hfrom with e | ⟨e, hc, rfl⟩
    · simp only [St.at_, hr, hw, hm, bind, Got.bind, e]; simpa [e] using key
    · simp only [St.at_, hr, hw, hm, bind, Got.bind, e, hc]; cases v <;> simpa [e] using key
/-- Where a slice leads that was never given a value: there is nothing. -/
def Zero (a : Base.At) : Prop := a.o = 0 ∧ a.way = [] ∧ a.s = some (0, 0)
theorem refs_ref (h : ¬(o = 0 ∧ w = [] ∧ s = some (0, 0))) : refs (.ref o w wr s b n) = [⟨o, w, wr, s, b, n⟩] := by
  unfold refs; split
  · rename_i e; injection e with e1 e2 e3 e4 e5 e6; exact absurd ⟨e1, e2, e4⟩ h
  · rename_i e; injection e with e1 e2 e3 e4 e5 e6; subst e1 e2 e3 e4 e5 e6; rfl
  all_goals (rename_i e; cases e)
/-- What a reference fits to is there: one thing, or some of an array or a list. -/
theorem goes_to (ht : Typed S T st) (h : Here S T st a t false) (hs : stepTy S.D (t, false) .to = some (u, b)) :
    ∃ v, st.read a = .ok v ∧ ((∃ since, (∀ ρ more l, st.at_ ρ more a (.to :: l) = st.at_ ρ more ⟨0, [], some (0, 0), since⟩ l) ∧ b = true) ∨ ∃ r, refs v = [r] ∧ ((∃ t', t = .ref t') → (T r.o).node = true ∧ r.way = [] ∧ r.s = none) ∧ (Leads st r → ∃ since, (∀ ρ more l, st.at_ ρ more a (.to :: l) = st.at_ ρ more ⟨r.o, r.way, r.s, since⟩ l) ∧ Here S T st ⟨r.o, r.way, r.s, since⟩ u b ∧
      r.s.isSome = b ∧ ((T r.o).node = true ∧ r.way = [] ∧ (∃ t', t = .ref t') ∨ (∀ t', t ≠ .ref t') ∧ ((T r.o).text = true → u = .u8 ∧ Judge.Ty.mut_ t = false)))) := by
  obtain ⟨v, hr, h0, h1⟩ := h
  have hs' : a.s = none := by cases e : a.s <;> simp_all
  rw [hs'] at h1; dsimp only at h1
  have key : ∀ s (o : Nat) w since u x, st.read ⟨o, w, s, since⟩ = .ok x → x ≠ .none → tyAt S.D (T o).ty w = some u → Fits S false T x u := by
    intro s o w since u x hx hn hu
    obtain ⟨c, hc, hl, hg⟩ := read_get hx
    rcases ht.fits o c hc with e | e
    · rw [e] at hg; cases w with
      | nil => simp only [Val.get, Got.ok.injEq] at hg; exact absurd hg.symm hn
      | cons => simp [Got.bind, Val.get, Val.sel] at hg
    · exact get_fits e hu hg hn
  cases h1.2 with
  | @lent _ _ _ m' _ _ _ h2 h3 h4 =>
    simp only [stepTy, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    refine ⟨_, hr, .inr ⟨_, refs_ref (by simp), by simp, fun hh => ⟨_, fun ρ more l => by simp only [St.at_, hr, bind, Got.bind]; rfl, ?_⟩⟩⟩
    obtain ⟨x, hx, hn, _⟩ := hh
    exact ⟨⟨x, hx, hn, h2, key _ _ _ _ _ _ hx hn h2⟩, rfl, .inr ⟨by simp, fun e => ⟨(h4 e).2, by cases m' <;> simp_all [Judge.Ty.mut_]⟩⟩⟩
  | shared _ h2 h3 =>
    simp only [stepTy, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    refine ⟨_, hr, .inr ⟨_, refs_ref (by simp), fun _ => ⟨h3, rfl, rfl⟩, fun hh => ⟨_, fun ρ more l => by simp only [St.at_, hr, bind, Got.bind]; rfl, ?_⟩⟩⟩
    obtain ⟨x, hx, hn, _⟩ := hh
    have h4 : tyAt S.D (T _).ty [] = some _ := congrArg some h2
    exact ⟨⟨x, hx, hn, h4, key _ _ _ _ _ _ hx hn h4⟩, rfl, .inl ⟨h3, rfl, _, rfl⟩⟩
  | @slice o1 w' _ t1 m' _ s1 _ _ h2 h3 h4 =>
    simp only [stepTy, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    by_cases hz : o1 = 0 ∧ w' = [] ∧ some s1 = some (0, 0)
    · obtain ⟨rfl, rfl, e⟩ := hz; cases e
      exact ⟨_, hr, .inl ⟨_, fun ρ more l => by simp only [St.at_, hr, bind, Got.bind]; rfl, rfl⟩⟩
    refine ⟨_, hr, .inr ⟨_, refs_ref hz, by simp, fun hh => ⟨_, fun ρ more l => by simp only [St.at_, hr, bind, Got.bind]; rfl, ?_⟩⟩⟩
    obtain ⟨x, hx, hn, hk⟩ := hh
    have htx : (T o1).text = true → t1 = Ty.u8 ∧ Judge.Ty.mut_ (.slice t1 m') = false := by
      intro e
      refine ⟨?_, by cases m' <;> simp_all [Judge.Ty.mut_]⟩
      obtain ⟨c, hc, _, _⟩ := read_get hx
      obtain ⟨_, this⟩ := ht.text _ c hc e
      rw [this] at h2
      cases w' with
      | nil => rcases h2 with h2 | h2 <;> simp [tyAt] at h2; exact h2.2.symm
      | cons s w =>
        cases s <;> simp only [tyAt, tySel] at h2 <;> try simp at h2
        cases w with
        | nil => simp [tyAt] at h2
        | cons s w => cases s <;> simp [tyAt, tySel] at h2
    refine ⟨?_, rfl, .inr ⟨by simp, htx⟩⟩
    rcases h2 with h2 | h2
    · exact ⟨x, hx, hn, _, .inl ⟨h2, key _ _ _ _ _ _ hx hn h2⟩, hk _ _ rfl⟩
    · exact ⟨x, hx, hn, _, .inr ⟨h2, key _ _ _ _ _ _ hx hn h2⟩, hk _ _ rfl⟩
  | zero =>
    simp only [stepTy, Option.some.injEq, Prod.mk.injEq] at hs
    exact ⟨_, hr, .inl ⟨_, fun ρ more l => by simp only [St.at_, hr, bind, Got.bind]; rfl, hs.2.symm⟩⟩
  | int h => rcases h with h | h | h <;> cases t <;> simp_all [stepTy, Ty.int]
  | junk h => rcases h with h | h | h <;> cases t <;> simp_all [stepTy, Ty.int]
  | code h => rcases h with h | h <;> subst h <;> simp [stepTy] at hs
  | none e => simp at e
  | _ => simp [stepTy] at hs
/-- Into a variant: it is that one, or only numbers are asked for. -/
theorem goes_in (h : Here S T st a t false) (hs : stepTy S.D (t, false) (.in_ i n raw) = some (u, b)) (hr : raw = none → ∃ l, st.read a = .ok (.alt i l)) :
    Goes st ρ more a (.in_ i n raw :: r) r fun a' st' => a' = { a with way := a.way ++ [.in_ i n raw], s := .none } ∧ Here S T st' a' u b := by
  obtain ⟨v, hv, h0, h1⟩ := h
  have hs' : a.s = none := by cases e : a.s <;> simp_all
  rw [hs'] at h1; dsimp only at h1
  simp only [stepTy, Option.map_eq_some_iff, Prod.mk.injEq] at hs
  obtain ⟨u', hu, rfl, rfl⟩ := hs
  refine .inr ⟨_, st, Same.rfl_, rfl, rfl, ?_⟩
  have hx : ∃ x, v.sel (.in_ i n raw) = .ok x := by
    cases h1.2 with
    | alt ht hl h =>
      simp only [tySel] at hu
      split at hu
      · rename_i e
        simp only [Val.sel]
        split
        · rename_i e1; subst e1; rw [ht] at e
          exact nth_in (by rw [hl]; exact (List.getElem?_eq_some_iff.mp e).1) _
        · rename_i e1
          cases raw with
          | none => obtain ⟨l, h2⟩ := hr rfl; rw [hv] at h2; injection h2 with h2; injection h2 with h2; exact absurd h2 e1
          | some z => exact ⟨_, rfl⟩
      · simp at hu
    | int h => rcases h with h | h | h <;> cases t <;> simp_all [tySel, Ty.int]
    | junk h => rcases h with h | h | h <;> cases t <;> simp_all [tySel, Ty.int]
    | code h => rcases h with h | h <;> subst h <;> simp [tySel] at hu
    | none e => simp at e
    | _ => simp [tySel] at hu
  obtain ⟨x, hx⟩ := hx
  have hf : Fits S false T x u' := by
    rcases sel_fits h1.2 hu hx with ⟨_, _, _, _, e, _⟩ | h
    · cases e
    · exact h
  exact ⟨x, read_app (a := a) hv (by simp only [Val.get, hx]; rfl), hf.some, by rw [tyAt_app, h1.1]; simp only [Option.bind, tyAt, hu], hf⟩
/-- The type of a place, one step after the other. -/
def wayTy (D : Defs) : Ty × Bool → List Step → Option (Ty × Bool)
  | q, [] => some q
  | q, s :: l => (stepTy D q s).bind (wayTy D · l)
end Ku.Cover
