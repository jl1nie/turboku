import Ku.FirstParts
import Ku.Runs

/-! # A value goes into a variable, in an accepted program: `def_`

`defFit` is what is computed for the event; `def_sites` (FirstDefSites.lean) gives everything that the site asks for. The number that is stored comes from the one part
that there is: `source` says from which expression, `reach` between which bounds. -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

/-! ## Only numbers, copies and loans: nothing in memory changes -/

def still : Part → Bool | .num _ => true | .take _ false => true | .lend .. => true | _ => false

theorem make_still {st s : St} {ρ : Env} {q : Part} {v : Val} (h : still q = true) (hm : q.make st ρ .none = .ok (v,s)) : Same st s := by
  cases q with
  | num e =>
    rw [part_num_machine] at hm
    obtain ⟨⟨n,s1⟩,h1,hm⟩ := Got.bind_ok hm
    cases hm; exact eval_same h1
  | take q mv =>
    cases mv with
    | true => cases h
    | false =>
      simp only [Part.make,St.find,bind] at hm
      obtain ⟨⟨a,s1⟩,h1,hm⟩ := Got.bind_ok hm
      obtain ⟨u,_,hm⟩ := Got.bind_ok hm
      refine (place_same h1).trans ?_
      dsimp only at hm
      split at hm
      · cases hm
      · simp only [Bool.false_eq_true,ite_false] at hm
        split at hm
        · cases hm; exact same_saw
        · cases hm
  | lend q wr as =>
    simp only [Part.make,St.find,bind] at hm
    obtain ⟨⟨a,s1⟩,h1,hm⟩ := Got.bind_ok hm
    obtain ⟨u,_,hm⟩ := Got.bind_ok hm
    refine (place_same h1).trans ?_
    dsimp only at hm
    cases as <;> dsimp only at hm
    case one => cases hm; exact Same.rfl_
    case all => obtain ⟨_,_,hm⟩ := Got.bind_ok hm; cases hm; exact Same.rfl_
    case cut => obtain ⟨_,_,hm⟩ := Got.bind_ok hm; cases hm; exact same_coin.trans same_coin
    case rest => obtain ⟨_,_,hm⟩ := Got.bind_ok hm; cases hm; exact same_coin.trans same_coin
    case some_ =>
      obtain ⟨_,_,hm⟩ := Got.bind_ok hm
      split at hm
      · cases hm
      · cases hm; exact same_coin
    case other =>
      obtain ⟨_,_,hm⟩ := Got.bind_ok hm
      repeat' split at hm
      all_goals cases hm; exact same_coin
  | _ => cases h

theorem makes_still {st s : St} {ρ : Env} {ps : List Part} {vs : List Val} (h : ps.all still = true) (hm : makes st ρ ps = .ok (vs,s)) : Same st s := by
  induction ps generalizing st vs with
  | nil => cases hm; exact Same.rfl_
  | cons q ps ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    simp only [makes,bind] at hm
    obtain ⟨⟨v,s1⟩,h1,hm⟩ := Got.bind_ok hm
    obtain ⟨⟨l,s2⟩,h2,hm⟩ := Got.bind_ok hm
    cases hm
    exact (make_still h.1 h1).trans (ih h.2 h2)

/-! ## The number that is stored -/

/-- The name of the number that is known of a variable, by its type. -/
def keyOf (c : Cx) (x : Nat) : Option Num.Key := match c.f.types.getD x .void with
  | .slice .. => some (.len x)
  | t => if numTy t then some (.var x) else none

def source (c : Cx) (x : Nat) (how : Make) (ps : List Part) : Option NumE := match how, ps with
  | .same, [.num e] => if isVoid (c.f.types.getD x .void) then none else some e
  | .same, [.take ⟨.var y,[]⟩ false] => match c.f.types.getD x .void with
    | .slice .. => some (.len ⟨.var y,[]⟩)
    | .void => none
    | _ => some (.at_ ⟨.var y,[]⟩)
  | .same, [.lend ⟨.var y,[.to]⟩ _ .all] => match c.f.types.getD y .void with | .slice .. => some (.len ⟨.var y,[]⟩) | _ => none
  | _, _ => none

def spanOf (s : Num.State) (K : Num.Key) : Option (Int × Int) := (s.span.find? (·.1 == K)).map (·.2)

/-- How many lie in a place of this type. -/
def sizeTy : Ty → Option Nat | .arr n _ => some n | .list n _ => some n | _ => none

def reach (c : Cx) (was : Num.State) (x : Nat) (how : Make) (ps : List Part) : Option (Int × Int) := if isVoid (c.f.types.getD x .void) then none else match how, ps with
  | .same, [.num (.cut lo hi _)] => if lo ≤ hi then some (lo,hi) else none
  | .same, [.num (.lit n)] => some (n,n)
  | .same, [.take ⟨.var y,[]⟩ false] => match c.f.types.getD x .void with
    | .slice .. => spanOf was (.len y)
    | _ => spanOf was (.var y)
  | .same, [.lend ⟨.var y,[.to]⟩ _ as] => match c.f.types.getD y .void, as with
    | .slice .., .all => spanOf was (.len y)
    | .slice .., .cut => (spanOf was (.len y)).map fun q => (0,q.2)
    | _, _ => none
  | _, _ => none

def free (K : Num.Key) (s : Num.State) : Bool := s.span.all (fun p => p.1 != K) && s.gap.all fun p => p.1.1 != K && p.1.2 != K

def numsFit (c : Cx) (was : Num.State) (x : Nat) (how : Make) (ps : List Part) (s : Num.State) : Bool := match keyOf c x with
  | none => s.has was
  | some K =>
    (match reach c was x how ps with | some q => carriesKey K q.1 q.2 was s | none => free K s && carriesKey K 0 0 was s) ||
    match source c x how ps, reach c was x how ps with
    | some e, some q => Num.fine e && (match fullOf c.f.types K with | some f => decide (f.1 ≤ q.1 ∧ q.2 ≤ f.2) | none => true) && s.has (Num.give (fullOf c.f.types) was K e)
    | _, _ => false

/-- What is known of `z`, the number that is stored. -/
structure Stored (c : Cx) (ν : Num.Key → Int) (was : Num.State) (x : Nat) (how : Make) (ps : List Part) (z : Int) : Prop where
  reach : ∀ q, reach c was x how ps = some q → q.1 ≤ z ∧ z ≤ q.2
  source : ∀ e, source c x how ps = some e → Num.Ev ν e z

theorem upd_self (ν : Num.Key → Int) (K : Num.Key) : Num.upd ν K (ν K) = ν := by
  funext k; unfold Num.upd; split <;> simp_all

theorem carries_free {K : Num.Key} {f f' : Num.State} {ν : Num.Key → Int} (h : Num.Holds f ν) (z : Int) (fr : free K f' = true) (check : carriesKey K 0 0 f f' = true) :
    Num.Holds f' (Num.upd ν K z) := by
  have h0 := carries_key (z := 0) h ⟨Int.le_refl _,Int.le_refl _⟩ check
  simp only [free,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,ne_eq] at fr
  have e : ∀ k, k ≠ K → Num.upd ν K z k = Num.upd ν K 0 k := fun k hk => by simp [Num.upd,hk]
  exact ⟨fun p hp => by rw [e _ (fr.1 p hp)]; exact h0.1 p hp,fun p hp => by rw [e _ (fr.2 p hp).1,e _ (fr.2 p hp).2]; exact h0.2 p hp⟩

section
variable {g g' : Call} {ρ ρ' : Env} {st s s' : St} {x : Nat} {v0 : Val} {c : Cx} {was now : Num.State} {ν : Num.Key → Int} {how : Make} {ps : List Part}

theorem nums_set (h : ValSet g g' ρ ρ' s s' x v0) (old : numOf ρ s ν) (holds : Num.Holds was ν)
    (ready : ScalarReady (c.f.types.getD x .void) v0) {T : Objs} {S : World} (fit : Fits S false T v0 (c.f.types.getD x .void))
    (stored : ∀ K z, Counted x v0 K z → Stored c ν was x how ps z) (check : numsFit c was x how ps now = true) :
    ∃ ν', numOf ρ' s' ν' ∧ Num.Holds now ν' := by
  unfold numsFit at check
  have counted : ∀ K z, Counted x v0 K z → (match reach c was x how ps with | some q => carriesKey K q.1 q.2 was now | none => free K now && carriesKey K 0 0 was now) = true ∨
      (match source c x how ps, reach c was x how ps with
        | some e, some q => Num.fine e && (match fullOf c.f.types K with | some f => decide (f.1 ≤ q.1 ∧ q.2 ≤ f.2) | none => true) && now.has (Num.give (fullOf c.f.types) was K e)
        | _, _ => false) = true → ∃ ν', numOf ρ' s' ν' ∧ Num.Holds now ν' := by
    intro K z hc hh
    have st := stored K z hc
    refine ⟨_,h.counted hc old,?_⟩
    rcases hh with hh | hh
    · split at hh
      · rename_i q e
        exact carries_key holds (st.reach q e) hh
      · simp only [Bool.and_eq_true] at hh
        exact carries_free holds z hh.1 hh.2
    · split at hh
      · rename_i e q e1 e2
        simp only [Bool.and_eq_true] at hh
        refine Num.has_right hh.2 (Num.give_right holds hh.1.1 (st.source e e1) fun f hf => ?_)
        have b := st.reach q e2
        have hh := hh.1.2
        rw [hf] at hh; have := of_decide_eq_true hh; omega
      · cases hh
  generalize ht : c.f.types.getD x .void = t at ready fit
  have num : (t.int = true ∨ t = .bool ∨ t = .void) → keyOf c x = some (.var x) := by
    intro h
    unfold keyOf; rw [ht]
    rcases h with h | rfl | rfl
    · cases t <;> first | (cases h; done) | rfl
    · rfl
    · rfl
  have none_ : Uncounted v0 → keyOf c x = none → ∃ ν', numOf ρ' s' ν' ∧ Num.Holds now ν' := by
    intro hu hk
    rw [hk] at check
    exact ⟨ν,h.uncounted hu old,Num.has_right check holds⟩
  have other : ∀ {u : Ty}, t = u → (match u with | .slice .. => false | u => !numTy u) = true → keyOf c x = none := by
    intro u e h
    unfold keyOf; rw [ht,e]
    cases u <;> first | (cases h; done) | (simp only [Bool.not_eq_true'] at h; simp [h])
  cases fit with
  | none e => cases e
  | int hn =>
    rw [num hn] at check
    exact counted (.var x) _ (.inl ⟨rfl,rfl⟩) (by simpa only [Bool.or_eq_true] using check)
  | junk hn =>
    have v : t = .void := by
      rcases hn with h | h | h
      · exact absurd rfl (ready (.inl h))
      · exact absurd rfl (ready (.inr h))
      · exact h
    rw [num hn] at check
    subst v
    have r : reach c was x how ps = none := by unfold reach; rw [ht]; rfl
    simp only [r,Bool.or_eq_true,Bool.and_eq_true] at check
    have e : free (.var x) now = true ∧ carriesKey (.var x) 0 0 was now = true := by
      rcases check with h | h
      · exact h
      · split at h
        · rename_i e; cases e
        · cases h
    refine ⟨ν,h.uncounted ⟨by simp,by simp⟩ old,?_⟩
    have := carries_free holds (ν (.var x)) e.1 e.2
    rwa [upd_self] at this
  | slice h1 h2 h3 h4 =>
    have k : keyOf c x = some (.len x) := by unfold keyOf; rw [ht]
    rw [k] at check
    exact counted (.len x) _ (.inr ⟨_,_,_,_,_,_,_,rfl,rfl,rfl⟩) (by simpa only [Bool.or_eq_true] using check)
  | zero =>
    have k : keyOf c x = some (.len x) := by unfold keyOf; rw [ht]
    rw [k] at check
    exact counted (.len x) _ (.inr ⟨_,_,_,_,_,_,0,rfl,rfl,rfl⟩) (by simpa only [Bool.or_eq_true] using check)
  | code h => exact none_ ⟨by simp,by simp⟩ (by rcases h with h | h <;> exact other h rfl)
  | _ => exact none_ ⟨by simp,by simp⟩ (other rfl rfl)

theorem span_use {K : Num.Key} {q : Int × Int} (h : Num.Holds was ν) (e : spanOf was K = some q) : q.1 ≤ ν K ∧ ν K ≤ q.2 := by
  simp only [spanOf,Option.map_eq_some_iff] at e
  obtain ⟨p,hp,rfl⟩ := e
  have := h.1 p (List.mem_of_find?_eq_some hp)
  have k : p.1 = K := by simpa using List.find?_some hp
  rwa [k] at this

/-- The one part of a value that is that part. -/
theorem same_part {q : Part} {vs : List Val} {v : Val} (hm : makes st ρ [q] = .ok (vs,s)) (hb : built s ρ .same vs = .ok v) : q.make st ρ .none = .ok (v,s) := by
  simp only [makes,bind] at hm
  obtain ⟨⟨u,s1⟩,h1,hm⟩ := Got.bind_ok hm
  cases hm; cases hb; exact h1

theorem take_value {y : Nat} {v : Val} (hm : Part.make st ρ .none (.take ⟨.var y,[]⟩ false) = .ok (v,s)) : st.var ρ y = .ok v := by
  simp only [Part.make,St.find,bind,place_var] at hm
  obtain ⟨⟨a,s1⟩,h1,hm⟩ := Got.bind_ok hm
  obtain ⟨o,ho,h1⟩ := Got.bind_ok h1
  cases h1
  obtain ⟨u,hu,hm⟩ := Got.bind_ok hm
  have e : st.var ρ y = .ok u := by simp only [St.var,bind,ho,Got.bind]; exact hu
  dsimp only at hm
  split at hm
  · cases hm
  · simp only [Bool.false_eq_true,ite_false] at hm
    split at hm <;> cases hm
    exact e

/-- What is lent of a slice that is in a variable. -/
theorem lend_value {y : Nat} {wr : Bool} {as : View} {v : Val} {o : Nat} {w : List Sel} {wr0 nd : Bool} {b0 : Nat} {i n : Nat} (kind : as = .all ∨ as = .cut)
    (hv : st.var ρ y = .ok (.ref o w wr0 (some (i,n)) b0 nd)) (hm : Part.make st ρ .none (.lend ⟨.var y,[.to]⟩ wr as) = .ok (v,s)) :
    ∃ i' n' b', v = .ref o w wr (some (i',n')) b' false ∧ n' ≤ n ∧ (as = .all → n' = n) := by
  simp only [Part.make,St.find,bind,St.place] at hm
  obtain ⟨⟨a,s1⟩,h1,hm⟩ := Got.bind_ok hm
  obtain ⟨q,ho,h1⟩ := Got.bind_ok h1
  simp only [St.var,bind] at hv
  obtain ⟨q',ho',hv⟩ := Got.bind_ok hv
  rw [show ρ.obj y = .ok q from ho] at ho'; cases ho'
  simp only [St.at_,bind,hv,Got.bind] at h1
  cases h1
  obtain ⟨u,_,hm⟩ := Got.bind_ok hm
  rcases kind with rfl | rfl
  · simp only [Got.bind] at hm
    cases hm; exact ⟨_,_,_,rfl,Nat.le_refl _,fun _ => rfl⟩
  · simp only [Got.bind] at hm
    cases hm
    exact ⟨_,_,_,rfl,Nat.le_trans (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))) (Nat.sub_le _ _),fun h => by cases h⟩

theorem stored_of {T T' : Objs} {S S' : World} {vs : List Val} {v : Val} {K : Num.Key} {z : Int}
    (hm : makes st ρ ps = .ok (vs,s)) (hb : built s ρ how vs = .ok v) (fit : Fits S false T v (c.f.types.getD x .void))
    (typed : ∀ y o b, ρ.lookup y = some o → st.objs[o]? = some b → b.live = true → b.val = .none ∨ Fits S' false T' b.val (c.f.types.getD y .void))
    (old : numOf ρ st ν) (holds : Num.Holds was ν) (num : ∀ e, ps = [.num e] → how = .same → ∀ n s', e.eval st ρ = .ok (n,s') → Num.Ev ν e n)
    (hc : Counted x v K z) : Stored c ν was x how ps z := by
  have numE : ∀ e, ps = [.num e] → how = .same → Num.Ev ν e z := by
    rintro e rfl rfl
    have h1 := same_part hm hb
    rw [part_num_machine] at h1
    obtain ⟨⟨n,s2⟩,h2,h1⟩ := Got.bind_ok h1
    cases h1
    rcases hc with ⟨h,_⟩ | ⟨_,_,_,_,_,_,_,h,_⟩ <;> cases h
    exact num e rfl rfl _ _ h2
  have copy : ∀ y, ps = [.take ⟨.var y,[]⟩ false] → how = .same →
      (match c.f.types.getD x .void with | .slice .. => z = ν (.len y) | .void => True | _ => z = ν (.var y)) := by
    rintro y rfl rfl
    have hv := take_value (same_part hm hb)
    rcases hc with ⟨h,_⟩ | ⟨_,_,_,_,_,_,_,h,rfl,_⟩
    · subst h
      have := old.1 y z hv
      cases fit with
      | int hn => generalize c.f.types.getD x .void = t at hn; cases t <;> first | trivial | exact this.symm | simp_all [Ty.int]
    · subst h
      have := old.2 y _ _ _ _ _ _ _ hv
      generalize c.f.types.getD x .void = t at fit
      cases fit <;> exact this.symm
  have lent : ∀ y wr as, ps = [.lend ⟨.var y,[.to]⟩ wr as] → how = .same → as = .all ∨ as = .cut → (∃ t m, c.f.types.getD y .void = .slice t m) →
      0 ≤ z ∧ z ≤ ν (.len y) ∧ (as = .all → z = ν (.len y)) := by
    rintro y wr as rfl rfl kind ⟨t,m,ht⟩
    have h1 := same_part hm hb
    have h2 := h1
    simp only [Part.make,St.find,bind,St.place] at h2
    obtain ⟨⟨a,s1⟩,h3,_⟩ := Got.bind_ok h2
    obtain ⟨o,ho,h3⟩ := Got.bind_ok h3
    simp only [St.at_,bind] at h3
    obtain ⟨u,hu,h3⟩ := Got.bind_ok h3
    have hv : st.var ρ y = .ok u := by simp only [St.var,bind,show ρ.obj y = .ok o from ho,Got.bind]; exact hu
    obtain ⟨o',b,h4,h5,h6,rfl⟩ := Ku.Cover.var_ok ρ st hv
    rcases typed y o' b h4 h5 h6 with e | f
    · rw [e] at h3; cases h3
    · rw [ht] at f
      have form : ∃ o w wr0 i b0 nd, ∃ n : Nat, b.val = .ref o w wr0 (some (i,n)) b0 nd := by
        generalize b.val = u at f
        cases f with
        | none h => cases h
        | int h | junk h => rcases h with h | h | h <;> cases h
        | code h => rcases h with h | h <;> cases h
        | _ => exact ⟨_,_,_,_,_,_,_,rfl⟩
      obtain ⟨_,_,_,_,_,_,n,e⟩ := form
      rw [e] at hv
      obtain ⟨_,n',_,rfl,l1,l2⟩ := lend_value kind hv h1
      have := old.2 y _ _ _ _ _ _ _ hv
      rcases hc with ⟨h,_⟩ | ⟨_,_,_,_,_,_,_,h,rfl,_⟩ <;> cases h
      exact ⟨by omega,by omega,fun e => by rw [this,l2 e]⟩
  refine ⟨fun q h => ?_,fun e h => ?_⟩
  · unfold reach at h
    split at h
    · cases h
    · rename_i nv
      split at h
      · split at h
        · rename_i hl; cases h
          obtain ⟨y,_,rfl⟩ := numE _ rfl rfl
          exact cut_range hl
        · cases h
      · cases h
        have := numE _ rfl rfl; simp only [Num.Ev] at this; subst this; exact ⟨Int.le_refl _,Int.le_refl _⟩
      · have := copy _ rfl rfl
        split at h
        · rename_i ht; rw [ht] at this; dsimp only at this; rw [this]; exact span_use holds h
        · rename_i hn
          generalize c.f.types.getD x .void = t at this hn nv
          cases t <;> first | (exact absurd rfl (hn _ _)) | (exact absurd rfl nv) | (dsimp only at this; rw [this]; exact span_use holds h)
      · split at h
        · rename_i ht; have := lent _ _ _ rfl rfl (.inl rfl) ⟨_,_,ht⟩; rw [this.2.2 rfl]; exact span_use holds h
        · rename_i ht
          have := lent _ _ _ rfl rfl (.inr rfl) ⟨_,_,ht⟩
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨q,h,rfl⟩ := h
          have := span_use holds h
          dsimp only; omega
        · cases h
      · cases h
  · unfold source at h
    split at h
    · split at h
      · cases h
      · cases h; exact numE _ rfl rfl
    · have := copy _ rfl rfl
      generalize c.f.types.getD x .void = t at this h
      cases t <;> first | (cases h; done) | (cases h; exact this)
    · split at h
      · rename_i ht; cases h
        exact (lent _ _ _ rfl rfl (.inl rfl) ⟨_,_,ht⟩).2.2 rfl
      · cases h
    · cases h

end

/-! ## The site -/

def ordinary : Make → Bool | .mark .. | .clo .. => false | _ => true

/-- Nobody minds after one of the parts. -/
def partsOkB (c : Cx) (extra ptr : Bool) : List Part → W → Bool
  | [], _ => true
  | q :: ps, w => decide (Ok c (defPartJ extra ptr q c w).2) && partsOkB c extra ptr ps (defPartJ extra ptr q c w).2

theorem partsOkB_use {c : Cx} {extra ptr : Bool} {ps : List Part} {w : W} (h : partsOkB c extra ptr ps w = true) : PartsOk c extra ptr ps w := by
  induction ps generalizing w with
  | nil => trivial
  | cons q ps ih => simp only [partsOkB,Bool.and_eq_true,decide_eq_true_eq] at h; exact ⟨h.1,ih h.2⟩

/-- A number in a variable is never one that nobody has set. -/
def scalarFit (c : Cx) (x : Nat) (how : Make) (ps : List Part) : Bool :=
  let num (t : Ty) := t.int || isBool t
  !num (c.f.types.getD x .void) || match how, ps with
    | .same, [.num _] => true
    | .same, [.take ⟨.var y,[]⟩ false] => num (c.f.types.getD y .void)
    | .same, _ => false
    | _, _ => true

theorem scalarFit_use {c : Cx} {g : Call} {ρ : Env} {st : St} {x : Nat} {how : Make} {ps : List Part} (typ : TypCore c g ρ st) (h : scalarFit c x how ps = true) :
    ScalarDefSource g ρ (c.f.types.getD x .void) how ps := by
  have num : ∀ t : Ty, (t.int || isBool t) = true ↔ (t.int = true ∨ t = .bool) := by intro t; cases t <;> simp [isBool,Ty.int]
  intro ht same
  subst same
  simp only [scalarFit,(num _).mpr ht,Bool.not_true,Bool.false_or] at h
  split at h
  · exact .inl ⟨_,rfl⟩
  · refine .inr ⟨_,rfl,fun o ho => ?_⟩
    rw [(typ.vars _ o ho).1]; exact (num _).mp h
  all_goals first | (cases h; done) | simp_all

section
variable (p : Loaded) (C : Cert) (k i x : Nat) (how : Make) (ps : List Part)

def defExtra : Bool := ((cx p C k).f.evs.getD i default).extra
def defParts : List Judge.Got × W := defPartsJ (defExtra p C k i) (defPtr (cx p C k) x) ps (cx p C k) (start C k i)
def defPre : Judge.Got × W := defPrepare (cx p C k) x (defExtra p C k i) ps (cx p C k) (start C k i)
def defGot : W := (gets x (defPre p C k i x ps).1 (cx p C k) (defPre p C k i x ps).2).2
def defEnd : W := (defTail (cx p C k) x how ps (fact C k i).nums (cx p C k) (defGot p C k i x ps)).2

/-- The conditions one by one, with a name for whoever looks for the reason. -/
def defConds : List (String × Bool) :=
  let c := cx p C k
  let t := c.f.types.getD x .void
  let ts := makeTypes (S p) t how ps
  let pre := defPre p C k i x ps
  let got := defGot p C k i x ps
  [("make", ordinary how), ("address", !metadataRaw c x ps (defParts p C k i x ps).2), ("shape", makeShapeExtended (S p) k t how ps),
   ("parts", partsFit (S p) c k (bound C k i) (defExtra p C k i) (defPtr c x) ps ts (start C k i)), ("still", ps.all still),
   ("complaint", partsOkB c (defExtra p C k i) (defPtr c x) ps (start C k i) && decide (Ok c pre.2) && decide (Ok c got)),
   ("scalar", scalarFit c x how ps), ("arena", !arenaTy c.D t), ("mark", !marky c.D t), ("loans", blandLoans pre.1.v),
   ("slot", assignSiteCheck c.f (mfun p C k) (mev p C k i) (dead C k i) pre.2.f && arenaNamesCheck pre.2.f),
   ("marks", plainMarks pre.2.f && decide (got.f.marks = pre.2.f.marks) && got.f.last.isEmpty),
   ("lens", lensFit c (fact C k i).nums),
   ("numbers", numsFit c (fact C k i).nums x how ps got.f.nums), ("numbers after", numsFit c (fact C k i).nums x how ps (defEnd p C k i x how ps).f.nums),
   ("clean", decide (Ok c ((cleanJ (mev p C k i).gone c) (defEnd p C k i x how ps)).2))]

def defFit : Bool := (defConds p C k i x how ps).all (·.2)

end

end Ku.First
