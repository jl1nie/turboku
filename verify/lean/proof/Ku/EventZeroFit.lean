import Ku.Fits

namespace Ku.Cover
open Ku.Base
set_option autoImplicit true

/-- An executable condition on the type and the same fuel used by Mean.zero.
Only storage that is actually initialized needs an inhabitable zero. An empty
non-numeric list deliberately retains .none in its inactive slots. -/
def zeroReady (D : Defs) : Nat → Ty → Bool
  | 0, _ => false
  | d+1, .arr n t => n == 0 || zeroReady D d t
  | d+1, .list n t => n == 0 || !D.numbers Defs.deep t || zeroReady D d t
  | d+1, .struct i a => (D.fields i a).all (zeroReady D d)
  | d+1, .enum i a =>
    match (D.variants i a).head? with
    | some ts => ts.all (zeroReady D d)
    | none => false
  | _, .slice .. => true
  | _, t => isNum t

/-- All actually present slots of an initialized value have the declared
type. This includes the inactive slots of numeric lists, but not vacant
slots of non-numeric lists. The property is independent of the object table. -/
theorem zero_fits {S : World} {H : Bool} {T : Objs} (d : Nat) (t : Ty)
    (h : zeroReady S.D d t = true) :
    Fits S H T (Mean.zero S.D d t) t := by
  induction d generalizing t with
  | zero => simp [zeroReady] at h
  | succ d ih =>
    cases t <;> simp [zeroReady, isNum, Ty.int] at h
    all_goals try (first | exact .junk (by simp [Ty.int]) | exact .int (by simp [Ty.int]) | exact .zero)
    case arr n t =>
      rw [Mean.zero]
      refine .arr (by simp) ?_
      intro v hv
      obtain ⟨hn,rfl⟩ := List.mem_replicate.mp hv
      exact ih t (h.resolve_left (by omega))
    case list n t =>
      rw [Mean.zero]
      refine .list (by simp) (by simp) ?_
      intro i v hv hi
      have hm := List.mem_replicate.mp (List.mem_of_getElem? hi)
      by_cases hn : S.D.numbers Defs.deep t = true
      · rw [ite_eq_left hn] at hm
        rw [hm.2]
        exact ih t (by rcases h with (e|e)|e <;> simp_all)
      · rw [ite_eq_right hn] at hm
        rw [hm.2] at hv
        simp [hn] at hv
    case struct i a =>
      rw [Mean.zero]
      refine .tup (by simp) ?_
      intro n v t hv ht
      rw [List.getElem?_map, ht] at hv
      simp at hv
      subst v
      exact ih t (h t (List.mem_of_getElem? ht))
    case enum i a =>
      cases he : (S.D.variants i a).head? with
      | none => simp [he] at h
      | some ts =>
        simp [he] at h
        have ht0 : (S.D.variants i a)[0]? = some ts := by simpa only [List.head?_eq_getElem?] using he
        have hd : (S.D.variants i a).headD [] = ts := by
          cases hl : S.D.variants i a with
          | nil => simp [hl] at he
          | cons t l => simp [hl] at he; subst t; simp
        rw [Mean.zero,hd]
        refine .alt ht0 (by simp) ?_
        intro n v t hv ht
        rw [List.getElem?_map, ht] at hv
        simp at hv
        subst v
        exact ih t (h t (List.mem_of_getElem? ht))

#print axioms zero_fits
end Ku.Cover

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

theorem zero_fits_deep {S : World} {H : Bool} {T : Objs} {t : Ty}
    (h : zeroReady S.D Defs.deep t = true) :
    Fits S H T (Mean.zero S.D Defs.deep t) t :=
  zero_fits Defs.deep t h

theorem numerical_zero_fits {S : World} {H : Bool} {T : Objs} (d : Nat) (t : Ty)
    (h : S.D.numbers d t = true) : Fits S H T (Mean.zero S.D d t) t :=
  zero_fits d t (numbers_zeroReady d t h)

/-- Zero never invents a reference or a closure. The special empty slice
does not count as a reference. This holds even if the type is not zeroReady. -/
theorem zero_refs_codes (D : Defs) (d : Nat) (t : Ty) :
    refs (Mean.zero D d t) = [] ∧ codesOf (Mean.zero D d t) = [] := by
  have listEmpty : ∀ l : List Val, (∀ v ∈ l, refs v = [] ∧ codesOf v = []) →
      refsL l = [] ∧ codesL l = [] := by
    intro l
    induction l with
    | nil => simp [refsL,codesL]
    | cons v l ih =>
      intro h
      have hh := h v (by simp)
      have ht := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
      simp [refsL,codesL,hh.1,hh.2,ht.1,ht.2]
  induction d generalizing t with
  | zero => simp [Mean.zero,refs,codesOf]
  | succ d ih =>
    cases t <;> simp only [Mean.zero,refs,codesOf]
    all_goals try (exact ⟨True.intro,True.intro⟩)
    case arr n t =>
      apply listEmpty
      intro v hv
      rw [(List.mem_replicate.mp hv).2]
      exact ih t
    case list n t =>
      apply listEmpty
      intro v hv
      rw [(List.mem_replicate.mp hv).2]
      split
      · exact ih t
      · exact ⟨rfl,rfl⟩
    case struct i a =>
      apply listEmpty
      intro v hv
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
      exact ih t
    case enum i a =>
      apply listEmpty
      intro v hv
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
      exact ih t

#print axioms numbers_zeroReady
#print axioms zero_fits_deep
#print axioms numerical_zero_fits
#print axioms zero_refs_codes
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

#print axioms globalSlots_fits
end Ku.Cover

namespace Ku.Cover
open Ku.Base
set_option autoImplicit true

/-- The exact initial value emitted by Mean.begin_. -/
def beginValue (D : Defs) (t : Ty) : Val :=
  if Mean.hasArray D t && !Mean.unmade D Defs.deep t then Mean.zero D Defs.deep t else .none

theorem begin_value (c : Mean.Cfg) (s : Mean.St) (x : Nat) :
    Mean.begin_ x c s =
      Mean.does (.begin_ x (beginValue c.D (s.types.getD x .void))) c
        {s with begun := s.begun.push x} := by
  rfl

theorem begin_value_fits {S : World} {T : Objs} {t : Ty}
    (h : (Mean.hasArray S.D t && !Mean.unmade S.D Defs.deep t) = true → zeroReady S.D Defs.deep t = true) :
    Fits S true T (beginValue S.D t) t ∧
    (beginValue S.D t ≠ .none → Fits S false T (beginValue S.D t) t) := by
  unfold beginValue
  by_cases ha : (Mean.hasArray S.D t && !Mean.unmade S.D Defs.deep t) = true
  · rw [ite_eq_left ha]
    exact ⟨zero_fits_deep (h ha), fun _ => zero_fits_deep (h ha)⟩
  · rw [ite_eq_right ha]
    exact ⟨.none rfl, fun e => False.elim (e rfl)⟩

theorem begin_value_refs_codes (D : Defs) (t : Ty) :
    refs (beginValue D t) = [] ∧ codesOf (beginValue D t) = [] := by
  unfold beginValue
  split
  · exact zero_refs_codes D Defs.deep t
  · exact ⟨rfl,rfl⟩

theorem begin_value_scalar (D : Defs) (t : Ty) :
    (t.int = true ∨ t = .bool) → beginValue D t ≠ .junk := by
  cases t <;> intro ht <;> try (rcases ht with ht | ht <;> contradiction)
  all_goals intro he; cases he

theorem begin_value_owned_none {D : Defs} {t : Ty} (h : Mean.unmade D Defs.deep t = true) :
    beginValue D t = .none := by simp [beginValue,h]

#print axioms begin_value_owned_none
#print axioms begin_value
#print axioms begin_value_fits
#print axioms begin_value_refs_codes
#print axioms begin_value_scalar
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

#print axioms load_global_fits
end Ku.Cover
