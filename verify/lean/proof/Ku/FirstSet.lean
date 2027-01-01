import Ku.FirstChange

/-! # A value goes into a variable: what is known of marks and numbers afterwards

As EventPlain.lean has it for a whole number, for any value that has no mark in it and leads to no node that was made in this call (`Bland`). -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit true

mutual
/-- No mark is anywhere in it. -/
def noMark : Val → Bool
  | .mark .. => false
  | .tup l | .own _ l | .alt _ l | .list l _ => noMarks l
  | _ => true
def noMarks : List Val → Bool
  | [] => true
  | v :: l => noMark v && noMarks l
end

theorem noMarks_all {l : List Val} : noMarks l = true ↔ ∀ v ∈ l, noMark v = true := by
  induction l with
  | nil => simp [noMarks]
  | cons v l ih => simp [noMarks,ih]

theorem junk_noMark (z : Shp) : noMark z.junk = true := by
  induction z with
  | num => rfl
  | nil => rfl
  | cons a r ha hr =>
    simp only [Shp.junk]
    split
    · rename_i l e; rw [e] at hr; simp only [noMark,noMarks,ha,Bool.true_and] at hr ⊢; exact hr
    · simp [noMark,noMarks,ha]

theorem nth_noMark {l : List Val} {n : Nat} {why : Why} {u : Val} (h : noMarks l = true) (hu : nth l n why = .ok u) : noMark u = true :=
  noMarks_all.mp h u (List.mem_of_getElem? (nth_ok hu))

theorem get_noMark {v u : Val} {w : List Sel} (h : noMark v = true) (hu : v.get w = .ok u) : noMark u = true := by
  induction w generalizing v with
  | nil => cases hu; exact h
  | cons s w ih =>
    simp only [Val.get] at hu
    obtain ⟨x,hx,hu⟩ := Got.bind_ok hu
    refine ih ?_ hu
    unfold Val.sel at hx
    split at hx
    all_goals first
      | (exact nth_noMark (by simpa only [noMark] using h) hx)
      | (split at hx
         · exact nth_noMark (by simpa only [noMark] using h) hx
         · split at hx
           · cases hx; exact junk_noMark _
           · cases hx)
      | cases hx

theorem owned_noMark {v : Val} (h : noMark v = true) : ∀ k a s, .mark k a s ∉ v.owned := by
  intro k a s hm
  have all : ∀ n (v : Val), sizeOf v ≤ n → noMark v = true → .mark k a s ∈ v.owned → False := by
    intro n
    induction n with
    | zero => intro v hs; cases v <;> simp at hs
    | succ n ih =>
      intro v hs h hm
      have list : ∀ l : List Val, sizeOf l ≤ n → noMarks l = true → .mark k a s ∈ ownedL l → False := by
        intro l hs h hm
        obtain ⟨u,hu,hm⟩ := owned_all hm
        exact ih u (Nat.le_trans (Nat.le_of_lt (List.sizeOf_lt_of_mem hu)) hs) (noMarks_all.mp h u hu) hm
      cases v <;> simp only [Val.owned,List.not_mem_nil,List.mem_singleton,reduceCtorEq] at hm <;> simp only [noMark] at h
      all_goals first
        | (refine list _ ?_ h hm; simp at hs; omega)
        | cases h
  exact all _ v (Nat.le_refl _) h hm

/-- What a type without a mark says of a value. -/
theorem fits_noMark {S : World} {H : Bool} {T : Objs} {v : Val} {t : Ty} (h : Fits S H T v t) : ∀ d, S.D.some_ (fun t => (Mean.isMark S.D t).isSome) d t = false → noMark v = true := by
  induction h with
  | mark hm => intro d hd; have := (some_false hd).1; rw [hm] at this; cases this
  | tup h1 _ ih =>
    intro d hd; simp only [noMark]; refine noMarks_all.mpr fun v hv => ?_
    obtain ⟨n,h5⟩ := List.getElem?_of_mem hv
    have hlt := (List.getElem?_eq_some_iff.mp h5).1
    have e := List.getElem?_eq_getElem (by rw [← h1]; exact hlt)
    exact ih n v _ h5 e _ ((some_false hd).2 _ (List.mem_of_getElem? e))
  | own _ h1 _ ih =>
    intro d hd; simp only [noMark]; refine noMarks_all.mpr fun v hv => ?_
    obtain ⟨n,h5⟩ := List.getElem?_of_mem hv
    have hlt := (List.getElem?_eq_some_iff.mp h5).1
    have e := List.getElem?_eq_getElem (by rw [← h1]; exact hlt)
    exact ih n v _ h5 e _ ((some_false hd).2 _ (List.mem_of_getElem? e))
  | alt h0 h1 _ ih =>
    intro d hd; simp only [noMark]; refine noMarks_all.mpr fun v hv => ?_
    obtain ⟨n,h5⟩ := List.getElem?_of_mem hv
    have hlt := (List.getElem?_eq_some_iff.mp h5).1
    have e := List.getElem?_eq_getElem (by rw [← h1]; exact hlt)
    exact ih n v _ h5 e _ ((some_false hd).2 _ (in_variant h0 (List.mem_of_getElem? e)))
  | arr _ _ ih =>
    intro d hd; simp only [noMark]; exact noMarks_all.mpr fun v hv => ih v hv _ ((some_false hd).2 _ (by simp [Defs.inside]))
  | list _ _ _ ih =>
    intro d hd; simp only [noMark]; refine noMarks_all.mpr fun v hv => ?_
    obtain ⟨n,h5⟩ := List.getElem?_of_mem hv
    by_cases e : v = .none
    · rw [e]; rfl
    · exact ih n v (.inl e) h5 _ ((some_false hd).2 _ (by simp [Defs.inside]))
  | _ => intros; rfl

/-- No mark is in it, and it leads to no node that was made since the function began. -/
def Bland (g : Call) (st : St) (v : Val) : Prop := (∀ r ∈ refs v, OfNode st r → r.o < g.start) ∧ noMark v = true

theorem Bland.get {g : Call} {st : St} {v u : Val} {w : List Sel} (h : Bland g st v) (hu : v.get w = .ok u) : Bland g st u :=
  ⟨fun r hr => h.1 r (get_refs hu hr),get_noMark h.2 hu⟩

/-- From `st` to `s` nothing happened but that `x` is `v0` now. -/
structure ValSet (g g' : Call) (ρ ρ' : Env) (st s : St) (x : Nat) (v0 : Val) : Prop where
  start : g'.start = g.start
  back : ∀ l v, l ≠ .text → Lies g' ρ' s l v → (Bland g st v ∧ ∀ y, nameOf l = some y → y = x ∧ v = v0) ∨ (l ≠ .var x ∧ Lies g ρ st l v)
  arena : ∀ (i : Nat) (b : Obj) (a : Nat), s.objs[i]? = some b → b.arena = some a →
    ∃ b0 : Obj, st.objs[i]? = some b0 ∧ b0.arena = some a
  is_ : ∀ l o, l ≠ .text → Is g ρ st l o → Is g' ρ' s l o
  last : s.last = st.last
  self : s.var ρ' x = .ok v0
  var : ∀ y v, y ≠ x → s.var ρ' y = .ok v → st.var ρ y = .ok v

/-- No reference in it leads to a node. -/
def Pure (st : St) (v : Val) : Prop := ∀ r ∈ refs v, ¬ OfNode st r

/-- What of it the marks ask for: nothing lies where it did not lie, but what is bland; `X` is the variable that has another value, `pu` says that none
of it leads to a node. -/
structure Calmer (g g' : Call) (ρ ρ' : Env) (st s : St) (X : Option Nat) (pu : Bool) : Prop where
  start : g'.start = g.start
  back : ∀ l v, l ≠ .text → Lies g' ρ' s l v → (Bland g st v ∧ ∀ y, nameOf l = some y → X = some y ∧ (pu = true → Pure st v)) ∨ (Lies g ρ st l v ∧ ∀ y, X = some y → l ≠ .var y)
  arena : ∀ (i : Nat) (b : Obj) (a : Nat), s.objs[i]? = some b → b.arena = some a →
    ∃ b0 : Obj, st.objs[i]? = some b0 ∧ b0.arena = some a

theorem ValSet.calmer {pu : Bool} (h : ValSet g g' ρ ρ' st s x v0) (p : pu = true → Pure st v0) : Calmer g g' ρ ρ' st s (some x) pu := by
  refine ⟨h.start,fun l v ht hl => ?_,h.arena⟩
  rcases h.back l v ht hl with ⟨e1,e2⟩ | ⟨e1,e2⟩
  · exact .inl ⟨e1,fun y hy => ⟨by rw [(e2 y hy).1],fun e => (e2 y hy).2 ▸ p e⟩⟩
  · exact .inr ⟨e2,fun y e => by injection e with e; exact e ▸ e1⟩

theorem Calmer.ofNode (h : Calmer g g' ρ ρ' st s X pu) (r : Ref) (ho : OfNode s r) : OfNode st r := by
  obtain ⟨b,hb,ha⟩ := ho
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨b0,h1,h2⟩ := h.arena _ b a hb ha
  exact ⟨b0,h1,by rw [h2]; rfl⟩

theorem Calmer.of (h : Calmer g g' ρ ρ' st s X pu) (r : Ref) (ho : Of s a since r) : Of st a since r := by
  obtain ⟨h0,b,hb,ha⟩ := ho
  obtain ⟨b0,h1,h2⟩ := h.arena _ b a hb ha
  exact ⟨h0,b0,h1,h2⟩

/-- In a program of the scope the only mark is that the function has begun. -/
def plainMarks (f : Fact) : Bool := f.marks.all (fun m => m.var == START) && f.last.isEmpty && decide (f.vs.size ≤ START)

/-- What is known of it is so afterwards: who may lead to something new still may, and who leads to nothing old is the one that got something that leads to no node,
or was it before. -/
def marksFit (X : Option Nat) (pu : Bool) (f f' : Fact) : Bool := plainMarks f && f'.last.isEmpty && X.all (· < START) &&
  f.marks.all fun m => f'.marks.any fun m' => m'.var == START && (m.young.all fun l => m'.young.contains l || X.any fun x => l == .var x) &&
    m'.sure.all fun y => if X == some y then pu else m.sure.contains y

theorem marksFit_same {f : Fact} (h : plainMarks f = true) : marksFit none false f f = true := by
  have h0 := h
  simp only [plainMarks,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  simp only [marksFit,h0,h.1.2,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,Option.all_none,and_true,true_and]
  intro m hm
  exact ⟨m,hm,⟨by simp [h.1.1 m hm],fun l hl => by simp [hl]⟩,fun y hy => by simp [hy]⟩

theorem marks_calmer {f f' : Fact} (h : Calmer g g' ρ ρ' st s X pu) (cov : Cov g ρ st f) (fit : marksFit X pu f f' = true) : MarksOk g' ρ' s f' := by
  simp only [marksFit,plainMarks,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq,List.isEmpty_iff] at fit
  obtain ⟨⟨⟨⟨⟨marks,_⟩,size⟩,last⟩,small⟩,next⟩ := fit
  have none_ : ∀ l k v j a since, l.mark = some k → Lies g ρ st l v → .mark j a since ∈ v.owned → False := by
    intro l k v j a since hm hl ho
    obtain ⟨m,hmem,hv,_⟩ := cov.marks l k v j a since hm hl ho
    have e := marks m hmem
    cases l with
    | var y =>
      obtain ⟨o,_,hy,_⟩ := hl
      have hy : ρ.lookup y = some o := hy
      have := cov.size y o hy
      simp only [Loc.mark,Option.some.injEq] at hm; omega
    | out y d =>
      have : k = BEHIND y := by simp only [Loc.mark] at hm; split at hm <;> simp_all
      simp only [BEHIND,START] at this e; omega
    | _ => cases hm
  refine ⟨?_,?_,?_,.inl last⟩
  · intro l k v j a since hm hl ho
    have ht : l ≠ .text := by rintro rfl; cases hm
    rcases h.back l v ht hl with ⟨e,_⟩ | ⟨hl0,_⟩
    · exact absurd ho (owned_noMark e.2 _ _ _)
    · exact (none_ l k v j a since hm hl0 ho).elim
  · obtain ⟨m,hmem,hv,hy,hs⟩ := cov.made
    have nx := next m hmem
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at nx
    obtain ⟨m',hmem',⟨hv',young⟩,sure⟩ := nx
    refine ⟨m',hmem',hv',?_,?_⟩
    · intro l v hr ht hl r hm ho hb
      rcases h.back l v ht hl with ⟨e,_⟩ | ⟨hl,hx⟩
      · have := e.1 r hm (h.ofNode r ho); rw [h.start] at hb; omega
      · have := young l (hy l v hr ht hl r hm (h.ofNode r ho) (h.start ▸ hb))
        simp only [Bool.or_eq_true,List.contains_iff_mem] at this
        rcases this with this | this
        · exact this
        · cases X with
          | none => cases this
          | some x => exact absurd (by simpa using this) (hx x rfl)
    · intro l y v hn hl hys r hm ho
      have ht : l ≠ .text := by rintro rfl; cases hn
      have su := sure y hys
      rcases h.back l v ht hl with ⟨e,e2⟩ | ⟨hl,hx⟩
      · obtain ⟨e3,e4⟩ := e2 y hn
        rw [e3] at su; simp only [beq_self_eq_true,ite_true] at su
        exact absurd (h.ofNode r ho) (e4 su r hm)
      · have ne : X ≠ some y := by
          intro e
          rw [e] at small
          have sm : y < START := by simpa using small
          cases l with
          | var z => cases hn; exact hx y e rfl
          | glob n => simp only [nameOf,Option.some.injEq,GLOB] at hn; unfold START at sm; omega
          | _ => cases hn
        rw [ite_eq_right (by simpa using ne)] at su
        rw [h.start]; exact hs l y v hn hl (by simpa using su) r hm (h.ofNode r ho)
  · intro l v a hr ht hl r hm ho
    rcases h.back l v ht hl with ⟨e,_⟩ | ⟨hl,_⟩
    · have := e.1 r hm (h.ofNode r ⟨_,ho.2.choose_spec.1,by rw [ho.2.choose_spec.2]; rfl⟩)
      have := ho.1; rw [h.start] at this; omega
    · obtain ⟨m,hmem,hcl,_⟩ := cov.classes l v a hr ht hl r hm (h.start ▸ h.of r ho)
      rw [marks m hmem] at hcl; cases hcl

theorem marks_val {f f' : Fact} {pu : Bool} (h : ValSet g g' ρ ρ' st s x v0) (cov : Cov g ρ st f) (p : pu = true → Pure st v0)
    (fit : marksFit (some x) pu f f' = true) : MarksOk g' ρ' s f' := marks_calmer (h.calmer p) cov fit

/-- Writing a whole number over what `x` stood for. -/
theorem val_write (vb : Bland g st v0) {u : St} (high : g.globs ≤ o) (noA : NoArenaAt st o) (inj : ∀ x y o, ρ.lookup x = some o → ρ.lookup y = some o → x = y) (same : Same st u)
    (ho : ρ.lookup x = some o) (hw : u.write {o := o} v0 = .ok s) : ValSet g g ρ ρ st s x v0 := by
  have noA : NoArenaAt u o := fun i b hb => noA i b (same.objs ▸ hb)
  have lasts := whole_write_lasts hw noA
  obtain ⟨len,keep⟩ := write_objs hw
  rw [same.objs] at len keep
  have back : ∀ (i : Nat) (b : Obj), s.objs[i]? = some b → ∃ b0 : Obj, st.objs[i]? = some b0 ∧ b.arena = b0.arena ∧ b.live = b0.live ∧
      (i ≠ o ∧ b.val = b0.val ∨ i = o ∧ b.val = v0) := by
    intro i b hb
    have hi : i < st.objs.length := by rw [← len]; exact (List.getElem?_eq_some_iff.mp hb).1
    have h0 : st.objs[i]? = some st.objs[i] := List.getElem?_eq_getElem hi
    obtain ⟨b',h1,h2,h3⟩ := keep i _ h0
    rw [hb] at h1; cases h1
    refine ⟨_,h0,h2,lasts i _ _ (by rw [same.objs]; exact h0) hb,?_⟩
    rcases h3 with h3 | ⟨h3,_,h4⟩
    · exact .inl h3
    · exact .inr ⟨h3,by simpa [Val.set] using h4.symm⟩
  have at_ : ∃ b0 : Obj, st.objs[o]? = some b0 ∧ b0.live = true := by
    simp only [St.write,bind] at hw
    obtain ⟨c,hc,_⟩ := Got.bind_ok hw
    unfold St.obj at hc; split at hc
    · split at hc
      · rename_i e hl; exact ⟨_,same.objs ▸ e,hl⟩
      · cases hc
    · cases hc
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · intro l v _ hl
    have main : ∀ (i : Nat) (b : Obj), s.objs[i]? = some b → b.live = true → (i = o ∧ b.val = v0) ∨
        (i ≠ o ∧ ∃ b0 : Obj, st.objs[i]? = some b0 ∧ b0.live = true ∧ b.val = b0.val) := by
      intro i b hb hli
      obtain ⟨b0,h0,_,hl0,h1⟩ := back i b hb
      rcases h1 with ⟨hne,h1⟩ | h1
      · exact .inr ⟨hne,b0,h0,hl0 ▸ hli,h1⟩
      · exact .inl h1
    cases l with
    | out y e =>
      obtain ⟨j,b,hj,hb,hli,hg⟩ := hl
      obtain ⟨b0,h0,_,hl0,h1⟩ := back j.o b hb
      rcases h1 with ⟨_,h1⟩ | ⟨_,h1⟩
      · exact .inr ⟨by simp,j,b0,hj,h0,hl0 ▸ hli,h1 ▸ hg⟩
      · rw [h1] at hg; exact .inl ⟨vb.get hg,fun _ e => by cases e⟩
    | node =>
      obtain ⟨i,b,⟨b1,hb1,ha⟩,hb,hli,rfl⟩ := hl
      rw [hb] at hb1; cases hb1
      obtain ⟨b0,h0,ha0,hl0,h1⟩ := back i b hb
      rcases h1 with ⟨_,h1⟩ | ⟨_,h1⟩
      · exact .inr ⟨by simp,i,b0,⟨b0,h0,ha0 ▸ ha⟩,h0,hl0 ▸ hli,h1⟩
      · exact .inl ⟨by rw [h1]; exact vb,fun _ e => by cases e⟩
    | var y =>
      obtain ⟨i,b,hi,hb,hli,rfl⟩ := hl
      rcases main i b hb hli with ⟨rfl,h⟩ | ⟨hne,b0,h0,hl0,hv⟩
      · exact .inl ⟨by rw [h]; exact vb,fun z e => by cases e; exact ⟨inj y x i hi ho,h⟩⟩
      · refine .inr ⟨?_,i,b0,hi,h0,hl0,hv⟩
        rintro ⟨rfl⟩
        have hi : ρ.lookup x = some i := hi
        rw [ho] at hi; cases hi; exact hne rfl
    | glob n =>
      obtain ⟨i,b,⟨rfl,hi⟩,hb,hli,rfl⟩ := hl
      rcases main i b hb hli with ⟨rfl,_⟩ | ⟨hne,b0,h0,hl0,hv⟩
      · omega
      · exact .inr ⟨by simp,i,b0,⟨rfl,hi⟩,h0,hl0,hv⟩
    | _ =>
      obtain ⟨i,b,hi,hb,hli,rfl⟩ := hl
      rcases main i b hb hli with ⟨_,h⟩ | ⟨hne,b0,h0,hl0,hv⟩
      · exact .inl ⟨by rw [h]; exact vb,fun _ e => by cases e⟩
      · exact .inr ⟨by simp,i,b0,hi,h0,hl0,hv⟩
  · intro i b a hb ha
    obtain ⟨b0,h0,ha0,_⟩ := back i b hb
    exact ⟨b0,h0,ha0 ▸ ha⟩
  · intro l i _ hi
    cases l with
    | node =>
      obtain ⟨b,hb,ha⟩ := hi
      obtain ⟨b',h1,h2,_⟩ := keep i b hb
      exact ⟨b',h1,h2 ▸ ha⟩
    | _ => exact hi
  · simp only [St.write,bind] at hw
    obtain ⟨_,_,hw⟩ := Got.bind_ok hw
    obtain ⟨_,_,hw⟩ := Got.bind_ok hw
    cases hw; exact same.last
  · obtain ⟨b0,h0,hl0⟩ := at_
    obtain ⟨b',h1,_,h3⟩ := keep o b0 h0
    obtain ⟨b1,h4,_,h5,h6⟩ := back o b' h1
    rw [h0] at h4; cases h4
    rcases h6 with ⟨h6,_⟩ | ⟨_,h6⟩
    · exact absurd rfl h6
    · rw [var_of ho h1 (h5 ▸ hl0),h6]
  · intro y v hne hv
    obtain ⟨i,b,hi,hb,hli,rfl⟩ := Ku.Cover.var_ok ρ s hv
    obtain ⟨b0,h0,_,hl0,h1⟩ := back i b hb
    rcases h1 with ⟨_,h1⟩ | ⟨rfl,_⟩
    · rw [h1]; exact var_of hi h0 (hl0 ▸ hli)
    · exact absurd (inj y x i hi ho) hne

/-- A whole number in a variable that had no slot yet. -/
theorem val_fresh (vb : Bland g st v0) (base : g.globs ≤ st.objs.length) (bound : ∀ y i, ρ.lookup y = some i → i < st.objs.length) (ho : ρ.lookup x = none) :
    ValSet g (newVarG g k x) ρ (newEnv ρ st x) st (newSt st v0) x v0 := by
  have back : ∀ (i : Nat) (b : Obj), (newSt st v0).objs[i]? = some b →
      st.objs[i]? = some b ∨ (i = st.objs.length ∧ b = {val := v0}) := by
    intro i b hb
    rw [List.getElem?_append] at hb
    split at hb
    · exact .inl hb
    · rename_i h
      cases e : i - st.objs.length with
      | zero => rw [e] at hb; exact .inr ⟨by omega,by simpa using hb.symm⟩
      | succ m => rw [e] at hb; simp at hb
  have fwd : ∀ (i : Nat) (b : Obj), st.objs[i]? = some b → (newSt st v0).objs[i]? = some b := by
    intro i b hb
    rw [List.getElem?_append,ite_eq_left (List.getElem?_eq_some_iff.mp hb).1]; exact hb
  have look : ∀ y, y ≠ x → (newEnv ρ st x).lookup y = ρ.lookup y := by
    intro y hy
    have : (y == x) = false := by simpa using hy
    simp [newEnv,List.lookup,this]
  have here : (newEnv ρ st x).lookup x = some st.objs.length := by simp [newEnv,List.lookup]
  refine ⟨rfl,?_,?_,?_,rfl,?_,?_⟩
  · intro l v ht hl
    cases l with
    | out y e =>
      obtain ⟨j,b,hj,hb,hli,hg⟩ := hl
      rcases back _ b hb with h | ⟨_,rfl⟩
      · exact .inr ⟨by simp,j,b,hj,h,hli,hg⟩
      · exact .inl ⟨vb.get hg,fun _ e => by cases e⟩
    | node =>
      obtain ⟨i,b,⟨b1,hb1,ha⟩,hb,hli,rfl⟩ := hl
      rw [hb] at hb1; cases hb1
      rcases back _ b hb with h | ⟨_,rfl⟩
      · exact .inr ⟨by simp,i,b,⟨b,h,ha⟩,h,hli,rfl⟩
      · cases ha
    | text => exact absurd rfl ht
    | var y =>
      obtain ⟨i,b,hi,hb,hli,rfl⟩ := hl
      rcases back _ b hb with h | ⟨e0,rfl⟩
      · by_cases e : y = x
        · subst e
          have hi : (newEnv ρ st y).lookup y = some i := hi
          rw [here] at hi; cases hi; simp at h
        · exact .inr ⟨by simpa using e,i,b,(look y e).symm.trans hi,h,hli,rfl⟩
      · refine .inl ⟨vb,fun z ez => ?_⟩
        cases ez
        refine ⟨?_,rfl⟩
        by_cases e : y = x
        · exact e
        · have := bound y i ((look y e).symm.trans hi); omega
    | glob n =>
      obtain ⟨i,b,⟨rfl,hi⟩,hb,hli,rfl⟩ := hl
      rcases back _ b hb with h | ⟨e0,_⟩
      · exact .inr ⟨by simp,i,b,⟨rfl,hi⟩,h,hli,rfl⟩
      · have hi : i < g.globs := hi; omega
    | _ =>
      obtain ⟨i,b,hi,hb,hli,rfl⟩ := hl
      rcases back _ b hb with h | ⟨_,rfl⟩
      · exact .inr ⟨by simp,i,b,hi,h,hli,rfl⟩
      · exact .inl ⟨vb,fun _ e => by cases e⟩
  · intro i b a hb ha
    rcases back _ b hb with h | ⟨_,rfl⟩
    · exact ⟨b,h,ha⟩
    · cases ha
  · intro l i ht hi
    cases l with
    | node => obtain ⟨b,hb,ha⟩ := hi; exact ⟨b,fwd i b hb,ha⟩
    | text => exact absurd rfl ht
    | var y =>
      have hi : ρ.lookup y = some i := hi
      have e : y ≠ x := by rintro rfl; rw [ho] at hi; cases hi
      exact (look y e).trans hi
    | _ => exact hi
  · rw [var_of (b := {val := v0}) here (by simp) rfl]
  · intro y v hne hv
    obtain ⟨i,b,hi,hb,hli,rfl⟩ := Ku.Cover.var_ok _ _ hv
    rw [look y hne] at hi
    rcases back _ b hb with h | ⟨e,_⟩
    · exact var_of hi h hli
    · subst e
      have := bound y _ hi
      omega


/-! ## Numbers -/

/-- The number that is known of a variable that has `v`, and by which name. -/
def Counted (x : Nat) (v : Val) (K : Num.Key) (z : Int) : Prop :=
  v = .int z ∧ K = .var x ∨ ∃ o w wr i b nd, ∃ n : Nat, v = .ref o w wr (some (i,n)) b nd ∧ z = (n : Int) ∧ K = .len x

def Uncounted (v : Val) : Prop := (∀ z, v ≠ .int z) ∧ ∀ o w wr q b nd, v ≠ .ref o w wr (some q) b nd

theorem ValSet.counted (h : ValSet g g' ρ ρ' st s x v0) (c : Counted x v0 K z) (old : numOf ρ st ν) : numOf ρ' s (Num.upd ν K z) := by
  refine ⟨fun y m hv => ?_,fun y o w wr i m b node hv => ?_⟩
  · by_cases e : y = x
    · subst e; rw [h.self] at hv; cases hv
      rcases c with ⟨e,rfl⟩ | ⟨_,_,_,_,_,_,_,e,_⟩ <;> cases e
      simp [Num.upd]
    · have e1 : Num.Key.var y ≠ K := by rcases c with ⟨_,rfl⟩ | ⟨_,_,_,_,_,_,_,_,_,rfl⟩ <;> simp [e]
      simp only [Num.upd,e1,ite_false]; exact old.1 y m (h.var y _ e hv)
  · by_cases e : y = x
    · subst e; rw [h.self] at hv; cases hv
      rcases c with ⟨e,_⟩ | ⟨_,_,_,_,_,_,_,e,rfl,rfl⟩ <;> cases e
      simp [Num.upd]
    · have e1 : Num.Key.len y ≠ K := by rcases c with ⟨_,rfl⟩ | ⟨_,_,_,_,_,_,_,_,_,rfl⟩ <;> simp [e]
      simp only [Num.upd,e1,ite_false]; exact old.2 y o w wr i m b node (h.var y _ e hv)

theorem ValSet.uncounted (h : ValSet g g' ρ ρ' st s x v0) (c : Uncounted v0) (old : numOf ρ st ν) : numOf ρ' s ν := by
  refine ⟨fun y m hv => ?_,fun y o w wr i m b node hv => ?_⟩
  · by_cases e : y = x
    · subst e; rw [h.self] at hv; exact absurd (Got.ok.inj hv) (c.1 m)
    · exact old.1 y m (h.var y _ e hv)
  · by_cases e : y = x
    · subst e; rw [h.self] at hv; exact absurd (Got.ok.inj hv) (c.2 _ _ _ _ _ _)
    · exact old.2 y o w wr i m b node (h.var y _ e hv)

/-- The bounds of the names other than `K` were known before; `K` stands for a number between `lo` and `hi`. -/
def carriesKey (K : Num.Key) (lo hi : Int) (f f' : Num.State) : Bool :=
  f'.span.all (fun p => if p.1 = K then decide (p.2.1 ≤ lo ∧ hi ≤ p.2.2) else f.span.any fun q => q.1 == p.1 && decide (p.2.1 ≤ q.2.1 ∧ q.2.2 ≤ p.2.2)) &&
  f'.gap.all fun p =>
    if p.1.1 = K then
      if p.1.2 = K then decide (p.2 ≤ 0) else f.span.any fun q => q.1 == p.1.2 && decide (hi + p.2 ≤ q.2.1)
    else if p.1.2 = K then f.span.any fun q => q.1 == p.1.1 && decide (q.2.2 + p.2 ≤ lo)
    else (p.1.1 == p.1.2 && decide (p.2 ≤ 0)) || f.gap.any fun q => q.1 == p.1 && decide (p.2 ≤ q.2)

theorem carries_key {f f' : Num.State} (h : Num.Holds f ν) (hz : lo ≤ z ∧ z ≤ hi) (check : carriesKey K lo hi f f' = true) : Num.Holds f' (Num.upd ν K z) := by
  simp only [carriesKey,Bool.and_eq_true,List.all_eq_true] at check
  obtain ⟨c1,c2⟩ := check
  have K0 : Num.upd ν K z K = z := by simp [Num.upd]
  have Kn : ∀ k, k ≠ K → Num.upd ν K z k = ν k := fun k hk => by simp [Num.upd,hk]
  refine ⟨fun p hp => ?_,fun p hp => ?_⟩
  · have hc := c1 p hp
    by_cases e : p.1 = K
    · rw [ite_eq_left e] at hc; rw [e,K0]; have := of_decide_eq_true hc; omega
    · rw [ite_eq_right e] at hc; rw [Kn _ e]
      simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
      obtain ⟨q,hq,e1,e2⟩ := hc
      have := h.1 q hq; rw [e1] at this; omega
  · have hc := c2 p hp
    by_cases e1 : p.1.1 = K
    · rw [ite_eq_left e1] at hc
      by_cases e2 : p.1.2 = K
      · rw [ite_eq_left e2] at hc; rw [e1,e2]; have := of_decide_eq_true hc; omega
      · rw [ite_eq_right e2] at hc; rw [e1,K0,Kn _ e2]
        simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
        obtain ⟨q,hq,e3,e4⟩ := hc
        have := h.1 q hq; rw [e3] at this; omega
    · rw [ite_eq_right e1] at hc
      by_cases e2 : p.1.2 = K
      · rw [ite_eq_left e2] at hc; rw [e2,K0,Kn _ e1]
        simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
        obtain ⟨q,hq,e3,e4⟩ := hc
        have := h.1 q hq; rw [e3] at this; omega
      · rw [ite_eq_right e2] at hc; rw [Kn _ e1,Kn _ e2]
        simp only [Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
        rcases hc with ⟨e,hc⟩ | ⟨q,hq,e3,e4⟩
        · rw [e]; omega
        · have := h.2 q hq; rw [e3] at this; omega

/-! ## Both of them -/

theorem set_aside {f f' : Fact} {pu : Bool} (h : ValSet g g' ρ ρ' st s x v0) (cov : Cov g ρ st f) (p : pu = true → Pure st v0) (fit : marksFit (some x) pu f f' = true)
    (nums : (Uncounted v0 ∧ f'.nums.has f.nums = true) ∨ ∃ K z lo hi, Counted x v0 K z ∧ lo ≤ z ∧ z ≤ hi ∧ carriesKey K lo hi f.nums f'.nums = true) :
    Aside g' ρ' s f' := by
  obtain ⟨ν,h1,h2⟩ := cov.nums
  refine ⟨marks_val h cov p fit,?_⟩
  rcases nums with ⟨c,n⟩ | ⟨K,z,lo,hi,c,l,u,n⟩
  · exact ⟨ν,h.uncounted c h1,Num.has_right n h2⟩
  · exact ⟨_,h.counted c h1,carries_key h2 ⟨l,u⟩ n⟩

theorem val_old {S : World} (live : Live S g k ρ st d) (vb : Bland g st v0) (plain : arenaTy g.S.D (g.T o).ty = false)
    (ho : ρ.lookup x = some o) (hs : Base.set st ρ x v0 = .ok (s,ρ)) : ValSet g g ρ ρ st s x v0 := by
  simp only [Base.set,ho,bind] at hs
  obtain ⟨old,_,hs⟩ := Got.bind_ok hs
  obtain ⟨s',hw,e⟩ := Got.bind_ok hs
  cases e
  exact val_write vb (live.local_bound ho) (live.no_arena ho plain) live.injective same_loses ho hw

theorem val_new {S : World} (live : Live S g k ρ st d) (vb : Bland g st v0) (ho : ρ.lookup x = none) :
    ValSet g (newVarG g k x) ρ (newEnv ρ st x) st (newSt st v0) x v0   := val_fresh vb live.glob_bound (fun _ _ => live.var_bound) ho

/-! ## When a value is bland -/

/-- Nothing of it leads to a node, or to where a pointer of the source leads. -/
def blandLoans (A : VF) : Bool := A.loans.all fun l => match l.loc with | .var _ | .glob _ | .out .. | .text => true | _ => false

/-- Nothing of it leads to where the caller's references lead either. -/
def pureLoans (A : VF) : Bool := A.loans.all fun l => match l.loc with | .var _ | .glob _ | .text => true | _ => false

theorem pure_of {c : Cx} {A : VF} (typ : TypCore c g ρ st) (said : Said g ρ st v t A) (full : A.has = .full) (loans : pureLoans A = true) : Pure st v := by
  intro r hr node
  obtain ⟨l,hl,⟨⟨k,_,_,from_,ho,_⟩,_⟩⟩ := said.val.loans (by simp [full]) r hr
  have nn : (g.T r.o).node = false → False := by
    intro h
    obtain ⟨b,hb,ha⟩ := node
    rw [(typ.typed.node r.o b hb).mpr ha] at h; cases h
  have hl := List.all_eq_true.mp loans l hl
  cases e : l.loc with
  | var y => rw [e] at from_; exact nn (ho ▸ (typ.vars y k.o from_.1).2)
  | glob n => rw [e] at from_; exact nn (by rw [← ho,from_.1]; exact typ.globs n from_.2.1)
  | text => rw [e] at from_; exact nn (ho ▸ typ.text k.o from_.1)
  | _ => rw [e] at hl; cases hl

theorem bland_of {S : World} {c : Cx} {A : VF} (typ : TypCore c g ρ st) (live : LiveBase S g k ρ st) (fit : Fits g.S false g.T v t) (said : Said g ρ st v t A) (full : A.has = .full) (far : ∀ x d, ¬ g.firm x d .node)
    (marks : marky c.D t = false) (loans : blandLoans A = true) : Bland g st v := by
  refine ⟨fun r hr node => ?_,fits_noMark fit Defs.deep (by rw [typ.D]; exact marks)⟩
  obtain ⟨l,hl,⟨⟨k,_,_,from_,ho,_⟩,_⟩⟩ := said.val.loans (by simp [full]) r hr
  have nn : (g.T r.o).node = false → False := by
    intro h
    obtain ⟨b,hb,ha⟩ := node
    rw [(typ.typed.node r.o b hb).mpr ha] at h; cases h
  have hl := List.all_eq_true.mp loans l hl
  cases e : l.loc with
  | var y => rw [e] at from_; exact (nn (ho ▸ (typ.vars y k.o from_.1).2)).elim
  | glob n => rw [e] at from_; exact (nn (by rw [← ho,from_.1]; exact typ.globs n from_.2.1)).elim
  | out x d => 
    rw [e] at from_
    rcases from_ with h | ⟨l,hb,_,spot,_⟩
    · rw [← ho]; exact live.outs_before x d k h
    · rcases here_cases spot with ⟨_,h⟩ | ⟨_,h⟩ | ⟨rfl,_⟩
      · exact (nn (ho ▸ typ.globs k.o h)).elim
      · exact (nn (ho ▸ typ.text k.o h)).elim
      · exact (far x d hb.firm).elim
  | text => rw [e] at from_; exact (nn (ho ▸ typ.text k.o from_.1)).elim
  | _ => rw [e] at hl; cases hl

end Ku.First
