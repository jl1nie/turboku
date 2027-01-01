import Ku.EventOutOff
import Ku.FBegin

/-! # Not used yet by `f_scoped_right`: what G, H and I need to give it what it asks for -/

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem noVar_join {a b : VF} (ha : NoVarVF a) (hb : NoVarVF b) :
    NoVarVF (a.join b) := by
  intro l hl
  rcases mem_un.mp hl with h | h
  · exact ha _ h
  · exact hb _ h

theorem noVar_joinKey {a b : List (Loc × VF)}
    (ha : ∀ p ∈ a, NoVarVF p.2) (hb : ∀ p ∈ b, NoVarVF p.2) :
    ∀ p ∈ joinKey VF.join a b, NoVarVF p.2 := by
  unfold joinKey
  induction b generalizing a with
  | nil => exact ha
  | cons p ps ih =>
    obtain ⟨k,x⟩ := p
    simp only [List.foldl_cons]
    apply ih
    · split
      · intro p hp
        obtain ⟨⟨l,v⟩,hv,he⟩ := List.mem_map.mp hp
        dsimp only at he
        by_cases h : l = k
        · simp [h] at he; rw [← he]
          exact noVar_join (ha _ hv) (hb (k,x) (by simp))
        · simp [h] at he; rw [← he]
          exact ha _ hv
      · intro p hp
        rcases List.mem_append.mp hp with hm | hm
        · exact ha _ hm
        · cases List.mem_singleton.mp hm
          exact hb (k,x) (by simp)
    · intro p hp
      exact hb _ (by simp [hp])

theorem leftOut_noVar {c : Cx} {now : Nat} {a : Loan} {how : Hit} {v : VF}
    (h : NoVarVF v) : NoVarVF (c.leftOut now a how v) := by
  intro l hl
  exact h _ (by rwa [← (less_leftOut (c := c) (now := now) (a := a) (how := how) (v := v)).1])

/-- The actual rule R6 in intoOut rejects every .var loan, even if the
value will become bad later or will be overwritten after the loop. -/
theorem out_check {c : Cx} {v : VF} {P : W → Prop} :
    Tri c P (v.loans.forM fun m => do if let .var x := m.loc then err s!"R6 what the caller has would keep a view of {x}")
      fun _ w => P w ∧ NoVarVF v := by
  apply tri_forM (Z := NoVarLoan)
  intro a ha
  cases h : a.loc
  · exact tri_err
  all_goals
    exact tri_pure fun w hp => ⟨hp,fun x he => by rw [h] at he; cases he⟩

/-- The only operation that introduces an entry to Fact.outs preserves
the stronger no-variable-loan invariant in any accepted transition. -/
theorem intoOut_noVar {c : Cx} {l : Loc} {v : VF} {only : Bool} :
    Tri c (fun w => NoVarOuts w.f) (intoOut l v only)
      fun _ w => NoVarOuts w.f ∧ NoVarVF v := by
  unfold intoOut
  refine tri_bind out_check fun _ => ?_
  refine tri_bind ((tri_toldIn (F := fun f => NoVarOuts f ∧ NoVarVF v)).post fun _ _ h => h.1) fun _ => ?_
  cases only
  · simp only [Bool.false_eq_true,ite_false]
    refine tri_upd fun w h => ⟨?_,h.2⟩
    intro l0 u hu
    exact noVar_joinKey (a := w.f.outs) (b := [(l,{v with has := .full})])
      (fun p hp => h.1 p.1 p.2 (by simpa using hp)) (fun p hp => by cases List.mem_singleton.mp hp; exact h.2) (l0,u) hu
  · simp only [ite_true]
    refine tri_bind (Q := fun _ w => NoVarOuts w.f ∧ NoVarVF v) (tri_upd (fun w h => h)) fun _ => tri_upd fun w h => ⟨?_,h.2⟩
    intro l0 u hu
    exact noVar_joinKey (a := w.f.outs.filter (·.1 != l)) (b := [(l,{v with has := .full})])
      (fun p hp => h.1 p.1 p.2 (by simpa using (List.mem_filter.mp hp).1))
      (fun p hp => by cases List.mem_singleton.mp hp; exact h.2) (l0,u) hu

theorem join_outs_noVar {a b : Fact} (ha : NoVarOuts a) (hb : NoVarOuts b) :
    NoVarOuts (a.join b) := by
  intro l v hv
  exact noVar_joinKey (fun p hp => ha p.1 p.2 (by simpa using hp)) (fun p hp => hb p.1 p.2 (by simpa using hp)) (l,v) hv

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem actOn_outs_noVar {c : Cx} {now : Nat} {a : Loan} {how : Hit} {by_ : List Nat} {busy : Bool} {f : Fact}
    (h : NoVarOuts f) : NoVarOuts (c.actOn now a how by_ busy f) := by
  unfold Cx.actOn
  by_cases hr : (how == .read) = true
  · simp only [hr,ite_true]
    cases busy <;> exact h
  · simp only [hr,Bool.false_eq_true,ite_false]
    cases busy
    · intro l v hv
      apply h l v
      simpa [other_outs_eq] using hv
    · intro l v hv
      have hm : (l,v) ∈ f.outs.map (fun (k,v) => (k,c.leftOut now a how v)) := by
        simpa [other_outs_eq] using hv
      obtain ⟨⟨l0,v0⟩,h0,ee⟩ := List.mem_map.mp hm
      cases ee
      exact leftOut_noVar (h _ v0 h0)

end Ku.Event.Revised
namespace Ku.Cover
open Ku.Base
set_option autoImplicit true

/-- The ordinary numerical proof already supplies zeroReady at the same fuel. -/
theorem numbers_zeroReady {D : Defs} (d : Nat) (t : Ty)
    (h : D.numbers d t = true) : zeroReady D d t = true := by
  induction d generalizing t with
  | zero => simp [Defs.numbers] at h
  | succ d ih =>
    cases t <;> simp [Defs.numbers, Ty.int] at h
    all_goals try (simp [zeroReady,isNum,Ty.int]; done)
    case arr n t => simp [zeroReady,ih t h]
    case struct i a =>
      simpa [zeroReady, List.all_eq_true] using (fun t ht => ih t (h t ht))

theorem numerical_zero_fits {S : World} {H : Bool} {T : Objs} (d : Nat) (t : Ty)
    (h : S.D.numbers d t = true) : Fits S H T (Mean.zero S.D d t) t :=
  zero_fits d t (numbers_zeroReady d t h)

end Ku.Cover
namespace Ku.Cover
open Ku.Base
set_option autoImplicit true

/-- A validator for a dumped global, before globalSlots restores its
backing storage. The active prefix must already have its declared type;
a truncated array tail and inactive numeric list slots are zeroed.
Unchecked/mismatched compound data do not acquire a type here. -/
def globalInputOk (D : Defs) : Nat → Ty → Val → Bool
  | 0, t, v => value D false Defs.deep v t
  | d+1, .arr n t, .tup l =>
    l.length ≤ n && l.all (globalInputOk D d t) &&
    (l.length == n || zeroReady D d t)
  | d+1, .list r t, .list l n =>
    l.length ≤ r && n ≤ l.length &&
    (l.zipIdx.all fun (v,i) => if i < n then globalInputOk D d t v else true) &&
    (n == r || !D.numbers Defs.deep t || zeroReady D d t)
  | d+1, .struct i a, .tup l =>
    let ts := D.fields i a
    l.length == ts.length && (l.zip ts).all (fun (v,t) => globalInputOk D d t v)
  | d+1, .enum i a, .alt tag l =>
    match (D.variants i a)[tag]? with
    | none => false
    | some ts => l.length == ts.length && (l.zip ts).all (fun (v,t) => globalInputOk D d t v)
  | _, t, v => value D false Defs.deep v t

/-- The actual normalization, including appended backing slots, yields a
strictly typed global under globalInputOk. The padding uses zero_fits. -/
theorem globalSlots_fits {S : World} {H : Bool} {T : Objs} (d : Nat) (t : Ty) (v : Val)
    (hv : globalInputOk S.D d t v = true) :
    Fits S H T (Mean.globalSlots S.D d t v) t := by
  induction d generalizing t v with
  | zero =>
    change Fits S H T v t
    exact value_fits (by simpa [globalInputOk] using hv) (by simp)
  | succ d ih =>
    cases t <;> cases v <;> simp only [globalInputOk,Mean.globalSlots] at hv ⊢
    all_goals try (exact value_fits hv (by simp); done)
    case arr.tup n t l =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,beq_iff_eq] at hv
      obtain ⟨⟨hl,hp⟩,hblank⟩ := hv
      refine .arr (by simp; omega) ?_
      intro v hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
        exact ih t w (hp w hw)
      · obtain ⟨hn,rfl⟩ := List.mem_replicate.mp hm
        exact zero_fits d t (hblank.resolve_left (by omega))
    case list.list r t l n =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at hv
      obtain ⟨⟨⟨hl,hn⟩,hp⟩,hb⟩ := hv
      let blank := if S.D.numbers Defs.deep t then Mean.zero S.D d t else .none
      let ls := l.zipIdx.map fun (v,i) => if i < n then Mean.globalSlots S.D d t v else blank
      have hlen : ls.length = l.length := by simp [ls]
      refine .list (by simp; omega) (by simp; omega) ?_
      intro i v hneed hget
      change (ls ++ List.replicate (r-l.length) blank)[i]? = some v at hget
      have hblank : n ≤ i → v = blank → Fits S H T v t := by
        intro hii hval
        by_cases hnum : S.D.numbers Defs.deep t = true
        · have hb' : zeroReady S.D d t = true := by
            rcases hb with (he | he) | he
            · have hlt := (List.getElem?_eq_some_iff.mp hget).1
              simp [hlen] at hlt
              omega
            · simp_all
            · exact he
          rw [hval,show blank = Mean.zero S.D d t from by simp [blank,hnum]]
          exact zero_fits d t hb'
        · have he : v = .none := by simp [hval,blank,hnum]
          simp [he,hnum,show ¬ i < n from by omega] at hneed
      by_cases hi : i < l.length
      · rw [List.getElem?_append_left (by omega)] at hget
        simp only [ls,List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add] at hget
        cases hx : l[i]? with
        | none => simp [hx] at hget
        | some x =>
          rw [hx] at hget
          simp only [Option.map_some, Option.some.injEq] at hget
          by_cases hai : i < n
          · rw [ite_eq_left hai] at hget
            have hmem : (x,i) ∈ l.zipIdx := by
              apply List.mem_of_getElem? (i := i)
              simp [List.getElem?_zipIdx,hx]
            have hok := hp (x,i) hmem
            simp [hai] at hok
            rw [← hget]
            exact ih t x hok
          · rw [ite_eq_right hai] at hget
            exact hblank (by omega) hget.symm
      · rw [List.getElem?_append_right (by omega)] at hget
        rw [List.getElem?_replicate] at hget
        split at hget
        · simp at hget
          exact hblank (by omega) hget.symm
        · simp at hget
    case struct.tup i a l =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hv
      obtain ⟨hl,hp⟩ := hv
      simp only [hl, bne_self_eq_false, Bool.false_eq_true, ite_false]
      refine .tup (by simp [hl]) ?_
      intro n v t hget ht
      rw [List.getElem?_map] at hget
      cases hx : l[n]? with
      | none =>
        have h0 := List.getElem?_eq_none_iff.mp hx
        have h1 := (List.getElem?_eq_some_iff.mp ht).1
        omega
      | some x =>
        have hh : (l.zip (S.D.fields i a))[n]? = some (x,t) :=
          List.getElem?_zip_eq_some.mpr ⟨hx,ht⟩
        rw [hh,Option.map_some,Option.some.injEq] at hget
        rw [← hget]
        exact ih t x (hp _ (List.mem_of_getElem? hh))
    case enum.alt i a tag l =>
      cases he : (S.D.variants i a)[tag]? with
      | none => simp [he] at hv
      | some ts =>
        simp only [he,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hv
        obtain ⟨hl,hp⟩ := hv
        simp only [List.getD_eq_getElem?_getD,he,Option.getD_some,hl,bne_self_eq_false,Bool.false_eq_true,ite_false]
        refine .alt he (by simp [hl]) ?_
        intro n v t hget ht
        rw [List.getElem?_map] at hget
        cases hx : l[n]? with
        | none =>
          have h0 := List.getElem?_eq_none_iff.mp hx
          have h1 := (List.getElem?_eq_some_iff.mp ht).1
          omega
        | some x =>
          have hh : (l.zip ts)[n]? = some (x,t) :=
            List.getElem?_zip_eq_some.mpr ⟨hx,ht⟩
          rw [hh,Option.map_some,Option.some.injEq] at hget
          rw [← hget]
          exact ih t x (hp _ (List.mem_of_getElem? hh))

end Ku.Cover
namespace Ku.Cover
open Ku.Base
set_option autoImplicit true

theorem begin_value (c : Mean.Cfg) (s : Mean.St) (x : Nat) :
    Mean.begin_ x c s =
      Mean.does (.begin_ x (beginValue c.D (s.types.getD x .void))) c
        {s with begun := s.begun.push x} := by
  rfl

theorem begin_value_owned_none {D : Defs} {t : Ty} (h : Mean.unmade D Defs.deep t = true) :
    beginValue D t = .none := by simp [beginValue,h]

end Ku.Cover
namespace Ku.Cover
open Ku.Base
set_option autoImplicit true

/-- The global table transformation in Loaded.runs. Object zero is the
machine sentinel, never a declared global; actual globals use i-1. -/
theorem load_global_fits {S : World} {H : Bool} {T : Objs}
    {raw : List Val} {i : Nat} {v : Val}
    (hi : i ≠ 0)
    (hc : ∀ w, raw[i]? = some w →
      globalInputOk S.D Defs.deep ((S.D.globals.getD (i-1) default).ty) w = true)
    (hv : (raw.zipIdx.map fun (w,j) => if j = 0 then w else
      Mean.globalSlots S.D Defs.deep ((S.D.globals.getD (j-1) default).ty) w)[i]? = some v) :
    Fits S H T v ((S.D.globals.getD (i-1) default).ty) := by
  simp only [List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add] at hv
  cases h : raw[i]? with
  | none => simp [h] at hv
  | some w =>
    simp [h,hi] at hv
    rw [← hv]
    simpa [Array.getD_eq_getD_getElem?] using (globalSlots_fits (S := S) (H := H) (T := T) Defs.deep _ _ (hc w h))

end Ku.Cover
