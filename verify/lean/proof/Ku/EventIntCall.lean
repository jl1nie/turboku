import Ku.EventIntRun
import Ku.FCall
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-! # A call of a function of whole numbers

What G has to show of a call, where the caller's variables and what goes to and fro are whole numbers. That the callee leaves the
caller's variables alone comes from `ScopedBoundary.also`. -/

/-- The judge keeps no global or node that leads anywhere. -/
abbrev NoLoans (c : Cx) : Prop := (∀ v ∈ c.t.globs.toList, v.loans = []) ∧ c.t.nodes.loans = []

theorem NoLoans.glob {c : Cx} (h : NoLoans c) (n : Nat) : (c.t.globs.getD n {}).loans = [] := by
  rw [Array.getD_eq_getD_getElem?]
  cases e : c.t.globs[n]? with
  | none => rfl
  | some v => exact h.1 v (by simpa using Array.mem_of_getElem? e)

theorem int_slot {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} (ha : AtCore c g ρ st f) (ints : IntFun c) {x o : Nat} {b : Obj}
    (ho : ρ.lookup x = some o) (hb : st.objs[o]? = some b) : Simple b.val := by
  rcases ha.typ.typed.fits o b hb with e | fit
  · exact .inl e
  · rw [(ha.typ.vars x o ho).1,Array.getD_eq_getD_getElem?] at fit
    cases e : c.f.types[x]? with
    | none =>
      rw [e] at fit
      have fit : Fits g.S false g.T b.val .void := fit
      generalize b.val = u at fit ⊢
      cases fit with
      | code h => rcases h with h | h <;> cases h
      | int => exact .inr (.inr ⟨_,rfl⟩)
      | junk => exact .inr (.inl rfl)
      | none h => cases h
    | some t =>
      rw [e] at fit
      have fit : Fits g.S false g.T b.val t := fit
      exact .inr (numeric_val fit (SameNum.num ⟨rfl,ints t (by simpa using Array.mem_of_getElem? e)⟩))

/-- Nothing that this call can see leads anywhere. -/
theorem int_seen {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} (ha : AtCore c g ρ st f) (ints : IntFun c) (none_ : NoLoans c)
    (outs : ∀ x d r, ¬ g.outs x d r) {l : Loc} {v : Val} (ht : l ≠ .text) (h : Lies g ρ st l v) :
    refs v = [] ∧ (l.mark ≠ none → v.owned = []) := by
  cases l with
  | out x d => obtain ⟨_,_,h,_⟩ := h; exact (outs _ _ _ h).elim
  | text => exact absurd rfl ht
  | raw => obtain ⟨_,_,h,_⟩ := h; exact h.elim
  | var x =>
    obtain ⟨o,b,ho,hb,_,rfl⟩ := h
    have := (int_slot ha ints ho hb).plain
    exact ⟨this.1,fun _ => this.2.2⟩
  | glob n =>
    refine ⟨?_,fun h => absurd rfl h⟩
    cases e : refs v with
    | nil => rfl
    | cons r l =>
      obtain ⟨a,ha',_⟩ := ha.tab.globs n v h r (by rw [e]; exact List.mem_cons_self ..)
      rw [none_.glob n] at ha'; cases ha'
  | node =>
    refine ⟨?_,fun h => absurd rfl h⟩
    cases e : refs v with
    | nil => rfl
    | cons r l =>
      obtain ⟨a,ha',_⟩ := ha.tab.nodes v h r (by rw [e]; exact List.mem_cons_self ..)
      rw [none_.2] at ha'; cases ha'

/-- What the callee needs to begin, the caller has. -/
theorem good_of {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {f : Fact} {d : List Nat} (ha : AtCore c g ρ st f)
    (live : Live S g k ρ st d) (ints : IntFun c) (none_ : NoLoans c) (outs : ∀ x d r, ¬ g.outs x d r) : GoodMem S g.T st := by
  have seen := fun {l v} => int_seen ha ints none_ outs (l := l) (v := v)
  have w := live.world
  obtain ⟨b,h1,h2,h3⟩ := ha.typ.full 0 live.globals_pos
  refine ⟨w ▸ live.fine.mem,w ▸ ha.typ.typed,w ▸ live.arenas,w ▸ live.fine.glob,
    ⟨b,h1,h2,h3,(seen (l := .glob 0) (by simp) ⟨0,b,⟨rfl,live.globals_pos⟩,h1,h2,rfl⟩).1⟩,?_,ha.typ.text,ha.typ.globs 0 live.globals_pos,live.real⟩
  intro i b hb hl hn
  exact (seen (l := .node) (by simp) ⟨i,b,⟨b,hb,hn⟩,hb,hl,rfl⟩).1

/-- What a call does to the caller's fact, if its parts are whole numbers: nothing that matters. -/
abbrev CallFact (f f' : Fact) : Prop :=
  f'.vs = f.vs ∧ f'.marks = f.marks ∧ f'.flags = f.flags ∧ keepsNums f.nums f'.nums = true ∧ f'.last = [] ∧ f'.more = none ∧ f'.asked = none

def extend (T : Objs) (n : Nat) : Objs := {n,of := fun o => if o < T.n then T o else ⟨.i32,false,false⟩}

/-- Back in the caller. -/
theorem call_back {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st s : St} {f f' : Fact} {d : List Nat}
    (ha : AtCore c g ρ st f) (live : Live S g k ρ st d) (calm : Calm st.objs.length st s) (cf : CallFact f f')
    (ints : IntFun c) (none_ : NoLoans c) (outs : ∀ x d r, ¬ g.outs x d r) :
    ∃ g', Grown g g' ∧ AtCore c g' ρ s f' ∧ Live S g' k ρ s d := by
  obtain ⟨vs,marks,flags,nums,last,more,asked⟩ := cf
  have size := live.fine.mem.size
  have grow := calm.grow
  rw [size] at grow
  have low : ∀ {o : Nat}, o < g.T.n → s.objs[o]? = st.objs[o]? := fun ho => calm.low _ (size ▸ ho)
  have high : ∀ {o : Nat} {b : Obj}, ¬ o < g.T.n → s.objs[o]? = some b → Simple b.val ∧ b.arena = none :=
    fun ho hb => calm.mem.obj _ _ (by omega) hb
  have le : Objs.le g.T (extend g.T s.objs.length) := ⟨grow,fun o ho => by
    show (if o < g.T.n then g.T o else _) = _
    rw [ite_eq_left ho]⟩
  have hi : ∀ {o : Nat}, ¬ o < g.T.n → (extend g.T s.objs.length) o = ⟨.i32,false,false⟩ := by
    intro o ho
    show (if o < g.T.n then g.T o else _) = _
    rw [ite_eq_right ho]
  have varLow : ∀ {x o : Nat}, ρ.lookup x = some o → o < g.T.n := fun h => size ▸ live.var_bound h
  have globLow : ∀ {n : Nat}, n < g.globs → n < g.T.n := fun h => Nat.lt_of_lt_of_le h (Nat.le_trans live.globals_le live.base_le)
  have obj : ∀ {o : Nat} {b : Obj}, s.objs[o]? = some b → (o < g.T.n ∧ st.objs[o]? = some b) ∨
      (¬ o < g.T.n ∧ Simple b.val ∧ b.arena = none) := by
    intro o b hb
    by_cases ho : o < g.T.n
    · exact .inl ⟨ho,low ho ▸ hb⟩
    · exact .inr ⟨ho,high ho hb⟩
  have sim : ∀ {H : Bool} {v : Val}, Simple v → v = .none ∨ Fits g.S H (extend g.T s.objs.length) v .i32 := by
    intro H v h
    rcases h with rfl | rfl | ⟨n,rfl⟩
    · exact .inl rfl
    · exact .inr (.junk (.inl rfl))
    · exact .inr (.int (.inl rfl))
  have var : ∀ x, s.var ρ x = st.var ρ x := by
    intro x
    cases ho : ρ.lookup x with
    | none => simp [St.var,Env.obj,ho,bind,Got.bind]
    | some o => simp [St.var,Env.obj,ho,St.read,St.obj,low (varLow ho),bind,Got.bind]
  have typed : Typed g.S (extend g.T s.objs.length) s := by
    refine ⟨?_,?_,?_⟩
    · intro o b hb
      rcases obj hb with ⟨ho,hb⟩ | ⟨ho,hs,_⟩
      · rw [le.2 o ho]; exact (ha.typ.typed.fits o b hb).imp id (fits_le le)
      · rw [hi ho]; exact sim hs
    · intro o b hb
      rcases obj hb with ⟨ho,hb⟩ | ⟨ho,_,hn⟩
      · rw [le.2 o ho]; exact ha.typ.typed.node o b hb
      · rw [hi ho,hn]; simp
    · intro o b hb ht
      rcases obj hb with ⟨ho,hb⟩ | ⟨ho,_,_⟩
      · rw [le.2 o ho] at ht ⊢; exact ha.typ.typed.text o b hb ht
      · rw [hi ho] at ht; cases ht
  have back : ∀ {l : Loc} {v : Val}, l ≠ .text → Lies {g with T := extend g.T s.objs.length} ρ s l v → Lies g ρ st l v := by
    intro l v ht h
    cases l with
    | out x d => obtain ⟨_,_,h,_⟩ := h; exact (outs _ _ _ h).elim
    | text => exact absurd rfl ht
    | raw => obtain ⟨_,_,h,_⟩ := h; exact h.elim
    | var x =>
      obtain ⟨o,b,ho,hb,hl,rfl⟩ := h
      exact ⟨o,b,ho,low (varLow ho) ▸ hb,hl,rfl⟩
    | glob n =>
      obtain ⟨o,b,⟨h1,h2⟩,hb,hl,rfl⟩ := h
      exact ⟨o,b,⟨h1,h2⟩,(low (h1 ▸ globLow h2)).symm.trans hb,hl,rfl⟩
    | node =>
      obtain ⟨o,b,⟨b0,h1,h2⟩,hb,hl,rfl⟩ := h
      rw [hb] at h1; cases h1
      rcases obj hb with ⟨_,hb⟩ | ⟨_,_,hn⟩
      · exact ⟨o,b,⟨b,hb,h2⟩,hb,hl,rfl⟩
      · rw [hn] at h2; cases h2
  have seen : ∀ {l : Loc} {v : Val}, l ≠ .text → Lies {g with T := extend g.T s.objs.length} ρ s l v →
      refs v = [] ∧ (l.mark ≠ none → v.owned = []) := fun ht h => int_seen ha ints none_ outs ht (back ht h)
  have numS : ∀ ν, numOf ρ st ν → numOf ρ s ν := fun ν h =>
    ⟨fun x n hv => h.1 x n (var x ▸ hv),fun x o w wr i n b node hv => h.2 x o w wr i n b node (var x ▸ hv)⟩
  refine ⟨{g with T := extend g.T s.objs.length},⟨_,rfl,le⟩,⟨?_,?_,?_,?_⟩,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,.inl last,by rw [asked]; trivial,?_⟩
    rotate_right
    · have h := grown_since le live.fine.mem ha.cov.since
      have lead : ∀ {r : Ref}, r.o < g.start → Ku.Cover.Leads st r → Ku.Cover.Leads s r := fun h1 ⟨v,h2,h3⟩ => ⟨v,by
        simp only [St.read,St.obj] at h2 ⊢; rw [low (Nat.lt_of_lt_of_le h1 live.base_le)]; exact h2,h3⟩
      have fast : ∀ {r : Ref}, Fast {g with T := extend g.T s.objs.length} st r → Fast {g with T := extend g.T s.objs.length} s r := fun h => h.imp id fun ⟨h1,h2⟩ => ⟨h1,by
        have bound : _ < st.objs.length := (List.getElem?_eq_some_iff.mp (leads_iff.mp h2).choose_spec.1).1
        obtain ⟨v,h2,h3⟩ := h2
        exact ⟨v,by simp only [St.read,St.obj] at h2 ⊢; rw [low (live.fine.mem.size ▸ bound)]; exact h2,h3⟩⟩
      refine ⟨fun o b0 h0 h1 h2 => ?_,fun r hr => have ⟨h1,h2,h3,h4⟩ := h.safe r hr; ⟨h1,h2,h3,lead h1 h4⟩,h.size⟩
      obtain ⟨b,h3,h4,h5,h6,h7,h8⟩ := h.old o b0 h0 h1 h2
      have lt : o < g.start := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h0).1 h.size
      refine ⟨b,(low (Nat.lt_of_lt_of_le lt live.base_le)).trans h3,h4,h5,h6,h7,fun p r hr => (h8 p r hr).imp id (.imp (.imp id fast) ?_)⟩
      rintro ⟨l,m,_,e,_⟩
      cases l with
      | out x d => obtain ⟨⟨k,e,_⟩,_⟩ := e; exact (outs _ _ _ e).elim
      | _ => exact e.elim
    · rw [vs]; exact ha.cov.size
    · rw [vs]; intro x h
      obtain ⟨o,b,h1,h2,h3⟩ := ha.cov.there x h
      exact ⟨o,b,h1,(low (varLow h1)).trans h2,h3⟩
    · rw [vs]; intro x o b ho hb hl
      have hb := low (varLow ho) ▸ hb
      have hv := ha.cov.vars x o b ho hb hl
      obtain ⟨h1,h2,_⟩ := (int_slot ha ints ho hb).plain
      refine ⟨hv.empty,hv.full,?_,?_,?_⟩
      · intro _ r hr; rw [h1] at hr; cases hr
      · intro r hr; rw [h2] at hr; cases hr
      · intro _ r hr; rw [h1] at hr; cases hr
    · intro x d v _ h; obtain ⟨_,_,h,_⟩ := h; exact (outs _ _ _ h).elim
    · intro l n v k' a s' hm h ho
      have ht : l ≠ .text := by rintro rfl; cases hm
      rw [(seen ht h).2 (by rw [hm]; simp)] at ho; cases ho
    · obtain ⟨m,hm,e,_⟩ := ha.cov.made
      rw [marks]
      refine ⟨m,hm,e,fun l v _ ht h r hr => by (rw [(seen ht h).1] at hr; cases hr),fun l x v hn h _ r hr => ?_⟩
      have ht : l ≠ .text := by rintro rfl; cases hn
      rw [(seen ht h).1] at hr; cases hr
    · intro l v a _ ht h r hr; rw [(seen ht h).1] at hr; cases hr
    · rw [flags]; intro x l h
      have := ha.cov.flags x l h
      cases l with
      | none => intro v hv; exact this v (var x ▸ hv)
      | some l => intro n hv hn y hy; obtain ⟨v,h1,h2⟩ := this n (var x ▸ hv) hn y hy; exact ⟨v,(var y).trans h1,h2⟩
    · intro l v n _ h _ _ r hr; rw [(seen (by simp) h).1] at hr; cases hr
    · obtain ⟨ν,h1,h2⟩ := nums_keep ha.cov.nums nums; exact ⟨ν,numS ν h1,h2⟩
  · have ht := ha.typ
    refine ⟨ht.mine,ht.inner,ht.hot,ht.asks,ht.D,typed,?_,?_,?_,?_,ht.rooms,?_,?_,?_⟩
    · intro x o h
      show ((extend g.T s.objs.length) o).ty = _ ∧ ((extend g.T s.objs.length) o).node = false
      rw [le.2 o (varLow h)]; exact ht.vars x o h
    · intro n hn; rw [low (globLow hn)]; exact ht.full n hn
    · rw [low (globLow live.globals_pos)]; exact ht.first
    · intro n h0 hn
      show ((extend g.T s.objs.length) n).ty = _
      rw [le.2 n (globLow hn)]; exact ht.globTy n h0 hn
    · intro o h
      have h : ((extend g.T s.objs.length) o).text = true := h
      show ((extend g.T s.objs.length) o).node = false
      by_cases ho : o < g.T.n
      · rw [le.2 o ho] at h ⊢; exact ht.text o h
      · rw [hi ho]
    · intro n hn
      show ((extend g.T s.objs.length) n).node = false
      rw [le.2 n (globLow hn)]; exact ht.globs n hn
    · intro _ _ _ _ h; exact (outs _ _ _ h).elim
  · refine ⟨fun n v h r hr => by (rw [(seen (by simp) h).1] at hr; cases hr),fun v h r hr => by (rw [(seen (by simp) h).1] at hr; cases hr),?_,?_,ha.tab.far⟩
    · intro n l h; rw [none_.glob n] at h; cases h
    · intro l h; rw [none_.2] at h; cases h
  · intro p h; rw [more] at h; cases h
  · have hm := live.fine.mem
    refine ⟨⟨⟨⟨rfl,Nat.lt_of_lt_of_le hm.first le.1,?_,?_,typed.node,?_,fun nb o _ => if ho : o < g.T.n then by show ((extend g.T s.objs.length) o).node = false; rw [le.2 o ho]; exact hm.bare nb o ho else by show ((extend g.T s.objs.length) o).node = false; rw [hi ho]⟩,live.fine.env.le le,live.fine.glob.le le,?_⟩,
      Nat.le_trans live.base_le le.1,live.globals_le,live.globals_pos,live.outs_before,live.locals,?_,calm.small.trans live.real,?_,live.world,?_⟩,
      live.injective,?_⟩
    · show ((extend g.T s.objs.length) 0).text = false
      rw [le.2 0 hm.first]; exact hm.plain
    · intro o b hb
      show Fit_ g.S (extend g.T s.objs.length) b.val ((extend g.T s.objs.length) o).ty
      rcases obj hb with ⟨ho,hb⟩ | ⟨ho,hs,_⟩
      · rw [le.2 o ho]; exact fits_le le (hm.fits o b hb)
      · rw [hi ho]
        rcases sim (H := true) hs with e | h
        · rw [e]; exact .none rfl
        · exact h
    · intro o b hb ht
      have ht : ((extend g.T s.objs.length) o).text = true := ht
      show (∃ n, ((extend g.T s.objs.length) o).ty = _) ∧ ((extend g.T s.objs.length) o).node = false
      rcases obj hb with ⟨ho,hb⟩ | ⟨ho,_,_⟩
      · rw [le.2 o ho] at ht ⊢; exact hm.text o b hb ht
      · rw [hi ho] at ht; cases ht
    · rw [calm.asked]; exact live.fine.ask.le le
    · intro p a h; exact live.asked_shape p a (calm.asked ▸ h)
    · intro x o ho ht
      have ht : ((extend g.T s.objs.length) o).ty.int = true ∨ ((extend g.T s.objs.length) o).ty = .bool := ht
      rw [le.2 o (varLow ho)] at ht
      rw [var]; exact live.settled x o ho ht
    · refine ⟨?_,?_⟩
      · intro i b a hb hn
        rcases obj hb with ⟨ho,hb⟩ | ⟨_,_,hn'⟩
        · exact (live.arenas.nodes i b a hb hn).grow le
        · rw [hn'] at hn; cases hn
      · rw [calm.last]; exact live.arenas.last.grow le
    · intro x o mine hx ho
      obtain ⟨b,h1,h2⟩ := live.alive x o mine hx ho
      exact ⟨b,(low (varLow ho)).trans h1,h2⟩

/-! ## The site -/

theorem hand_all {own : Nat → Bool} {ρ : Env} {st : St} : ∀ (args : List Nat) {l vs : List Val} {s : St},
    (∀ x ∈ args, own x = false ∧ ∀ v, st.var ρ x = .ok v → v.owned = []) →
    args.foldlM (argE own ρ) (l,st) = .ok (vs,s) →
    s = st ∧ ∃ us, vs = l ++ us ∧ us.length = args.length ∧ ∀ (j x : Nat), args[j]? = some x → ∃ v, us[j]? = some v ∧ st.var ρ x = .ok v
  | [],l,vs,s,_,h => by
    cases h; exact ⟨rfl,[],by simp,rfl,fun j x h => by simp at h⟩
  | x::r,l,vs,s,ho,h => by
    rw [List.foldlM_cons] at h
    obtain ⟨⟨l1,s1⟩,h1,h3⟩ := Got.bind_ok h
    clear h
    simp only [argE,bind] at h1
    obtain ⟨⟨v,s2⟩,h2,h1⟩ := Got.bind_ok h1
    cases h1
    obtain ⟨hx,hv⟩ := ho x (List.mem_cons_self ..)
    rw [hx] at h2
    have : ∃ u, st.var ρ x = .ok u := by
      simp only [St.hand,bind] at h2
      obtain ⟨u,hu,_⟩ := Got.bind_ok h2; exact ⟨u,hu⟩
    obtain ⟨u,hu⟩ := this
    have e : v = u := by
      simp only [St.hand,hu,bind,Got.bind] at h2
      split at h2
      · cases h2
      · split at h2
        · cases h2; rfl
        · rename_i hno; simp [hv u hu] at hno
    subst e
    obtain ⟨_,e2⟩ := hand_num h2 (hv v hu)
    clear h1 h2
    subst e2
    have h : r.foldlM (argE own ρ) (l ++ [v],s2) = .ok (vs,s) := h3
    obtain ⟨e1,us,rfl,len,all⟩ := hand_all r (fun y hy => ho y (List.mem_cons_of_mem _ hy)) h
    refine ⟨e1,v::us,by simp,by simp [len],fun j y hj => ?_⟩
    cases j with
    | zero => simp at hj; subst hj; exact ⟨v,rfl,hu⟩
    | succ j => simpa using all j y (by simpa using hj)

/-- `r := f(args)`, all whole numbers. -/
abbrev CallInt (B : ScopedBoundary) (pr : Prog) (fn : Fun) (k i : Nat) (e : Base.Ev) (w : W) (r j : Nat) (args : List Nat) : Prop :=
  let c := B.M.cx k
  let w0 := reset w i
  let u := callCleared c w0 (.fn j) args
  let w2 := callStored c w0 (.fn j) args r
  B.M.pending k i = none ∧ c.f.gone.map (·.getD i []) = some [] ∧ j ∈ B.scope ∧ IntFun c ∧ NoLoans c ∧
  SameNum (B.M.S.ty k r) (handTy c r) ∧ (handTy c r).int = true ∧ arenaTy c.D (handTy c r) = false ∧
  (∀ x ∈ args, pr.solo k x = false ∧ c.D.own (handTy c x) = false ∧ (w.f.vs.getD x {}).has = .full ∧ SameNum (handTy c x) (handTy c x)) ∧
  Ok c (argsRun c args w0).2 ∧ (argsRun c args w0).2.f = w.f ∧ CallFact w.f (callW c w0 (.fn j) args).f ∧
  (callG c w0 (.fn j) args).v.has = .full ∧ callComes c w0 (.fn j) args = true ∧
  (assignSiteCheck c.f fn e (B.M.dead k i) u.f = true ∧ arenaNamesCheck u.f = true) ∧
  Ok c w2 ∧ Ok c (cleanJ [] c w2).2 ∧
  carriesMarks r u.f w2.f = true ∧ carriesNums r (.range (handTy c r).range.1 (handTy c r).range.2) u.f.nums w2.f.nums = true

/-- What the call stands on, apart from the judge's own facts: that the callee can begin, what it gives, and that it leaves what
is below its own variables alone. -/
structure CallLinks (B : ScopedBoundary) (k i j : Nat) (r : Ty) (args : List Nat) : Prop where
  outs : ∀ g ρ, B.entry k g ρ → ApartEntry (B.M.cx k) g ∧ ∀ x d q, ¬ g.outs x d q
  start : ∀ {g ρ st vs}, AtCore (B.M.cx k) g ρ st (B.M.F k i) → GoodMem B.M.S g.T st →
    vs.length = args.length → (∀ (n x : Nat), args[n]? = some x → ∃ m, vs[n]? = some (.int m) ∧ st.var ρ x = .ok (.int m)) →
    B.other.Pre (.call j vs []) st
  gives : ∀ {vs st v s}, B.other.Post (.call j vs []) st v s → IsNum r v
  calm : ∀ {rest vs st v s}, B.also rest → vs.length = args.length → (∀ u ∈ vs, Simple u) → Above st.objs.length st →
    rest (.call j vs []) st = .ok (v,s) → Calm st.objs.length st s

theorem int_said {g : Call} {ρ : Env} {st : St} {n : Int} {t : Ty} {A : VF} (h : A.has = .full) : Said g ρ st (.int n) t A :=
  ⟨⟨(fun e => by rw [h] at e; cases e),(fun _ e => by cases e),(fun _ r hr => by cases hr),(fun r hr => by cases hr),
    (fun _ r hr => by cases hr)⟩,fun _ _ h => absurd rfl h⟩

theorem call_int_site {B : ScopedBoundary} {pr : Prog} {k i : Nat} {fn : Fun} {e : Base.Ev} {w : W} {r j : Nat} {args : List Nat}
    (q : Quiet B) (links : CallLinks B k i j (handTy (B.M.cx k) r) args)
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e) (hw : e.what = .call r (.fn j) args)
    (hj : ((B.M.cx k).f.evs.getD i default).what = .call r (.fn j) args)
    (fact : w.f = B.M.F k i) (next : Leads B k i e w) (h : CallInt B pr fn k i e w r j args) :
    ∀ rest, B.inv.does rest → B.also rest → ∀ ρ st g,
      LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i) → B.entry k g ρ →
      Nonempty (CallSite B pr rest k i ρ st g w) := by
  intro rest ih also ρ st g live ent
  obtain ⟨pend,gone,scope,ints,none_,world0,int,plain,own,okArgs,same,cf,full,comes,check,okGets,okClean,marks,nums⟩ := h
  have world := world0.eq
  have hg : e.gone = [] := next.gone
  have ha0 : AtCore (B.M.cx k) g ρ st (B.M.F k i) := by have := live.1; rw [pend] at this; exact this
  have ha : AtCore (B.M.cx k) g ρ st w.f := fact ▸ ha0
  have outs := (links.outs g ρ ent).2
  have settled := live.2.1.settled
  have num : ∀ x ∈ args, ∀ v, st.var ρ x = .ok v → ∃ m, v = .int m := by
    intro x hx v hv
    obtain ⟨_,_,hfull,hn⟩ := own x hx
    obtain ⟨o,b,ho,hb,hl,rfl⟩ := Ku.Cover.var_ok ρ st hv
    have ty := (ha.typ.vars x o ho).1
    have nn := (ha.cov.vars x o b ho hb hl).full hfull
    have fit := (ha.typ.typed.fits o b hb).resolve_left nn
    rw [ty] at fit
    rcases numeric_val fit hn.num with e | h
    · refine absurd (e ▸ hv) (settled x o ho ?_)
      rw [ty]; exact hn.num
    · exact h
  have free : ∀ x ∈ args, pr.solo k x = false ∧ ∀ v, st.var ρ x = .ok v → v.owned = [] := fun x hx =>
    ⟨(own x hx).1,fun v hv => by obtain ⟨m,rfl⟩ := num x hx v hv; rfl⟩
  -- what the arguments are
  have given : ∀ {vs s}, args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s) → s = st ∧ vs.length = args.length ∧
      (∀ u ∈ vs, Simple u) ∧ ∀ (n x : Nat), args[n]? = some x → ∃ m, vs[n]? = some (.int m) ∧ st.var ρ x = .ok (.int m) := by
    intro vs s h
    obtain ⟨rfl,us,e,len,all⟩ := hand_all args free h
    rw [List.nil_append] at e; subst e
    have all' : ∀ (n x : Nat), args[n]? = some x → ∃ m, vs[n]? = some (.int m) ∧ s.var ρ x = .ok (.int m) := by
      intro n x hx
      obtain ⟨v,h1,h2⟩ := all n x hx
      obtain ⟨m,rfl⟩ := num x (List.mem_of_getElem? hx) v h2
      exact ⟨m,h1,h2⟩
    refine ⟨rfl,len,?_,all'⟩
    intro u hu
    obtain ⟨n,hn⟩ := List.getElem?_of_mem hu
    have lt := (List.getElem?_eq_some_iff.mp hn).1
    obtain ⟨m,h1,_⟩ := all' n _ (List.getElem?_eq_getElem (len ▸ lt))
    rw [hn] at h1; cases h1; exact .inr (.inr ⟨m,rfl⟩)
  have good := good_of ha live.2.1 ints none_ outs
  have above : Above st.objs.length st := by
    refine ⟨fun i d hi hd => by have := (List.getElem?_eq_some_iff.mp hd).1; omega,fun i d a hd hn => ?_⟩
    have size := live.2.1.fine.mem.size
    rcases live.2.1.arenas.nodes i d a hd hn with h | h
    · rw [h,size]; exact live.2.1.fine.mem.first
    · rw [size]; exact h.1
  have calm := fun {vs v s} (hl : vs.length = args.length) (hs : ∀ u ∈ vs, Simple u) (hr : rest (.call j vs []) st = .ok (v,s)) =>
    links.calm also hl hs above hr
  have who : ∀ {s : St} {j' : Nat} {vars : Env}, whoE s ρ (.fn j) = .ok (j',vars) → j' = j ∧ vars = [] := fun h => by cases h; exact ⟨rfl,rfl⟩
  refine ⟨{
    fn, e, r, f := .fn j, args, fact, pending := pend, hf, he, hw, hj, gone := by rw [hg]; exact gone
    world := by rw [live.2.1.world]; exact world, okArgs, argRules := ?_, whoType := trivial, callRule := ?_
    scopeCheck := by simpa [whoScopeCheck] using scope
    frame := ?_, assign := ?_, check, ready := ?_, okGets := fun _ => okGets, okClean := fun _ => by rw [hg]; exact okClean
    clean := fun g' s ρ' _ _ => by rw [hg]; exact clean_none q ih
    dead := next.dead, guard := next.guard, selected := next.selected, facts := next.facts, next := next.next }⟩
  · have : ∀ (l : List Nat), (∀ x ∈ l, pr.solo k x = false ∧ (B.M.cx k).D.own (handTy (B.M.cx k) x) = false) → ∀ st w ps,
        ArgsLiveRules (B.M.cx k) g ρ (pr.solo k) l st w ps := by
      intro l
      induction l with
      | nil => intro _ _ _ _; trivial
      | cons x l ih =>
        intro h st w ps
        obtain ⟨h1,h2⟩ := h x (List.mem_cons_self ..)
        exact ⟨⟨h1.trans h2.symm,(fun e => by rw [h1] at e; cases e),(fun e => by rw [h1] at e; cases e)⟩,
          fun v s _ => ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _ _ _⟩
    exact this args (fun x hx => ⟨(own x hx).1,(own x hx).2.1⟩) _ _ _
  · intro vs s j' vars ps hv _ _ _ _ _ _ hwho _ _
    obtain ⟨rfl,rfl⟩ := who hwho
    obtain ⟨rfl,len,simple,all⟩ := given hv
    have hh := ih (.call j' vs []) s (links.start ha0 good len all)
    cases hr : rest (.call j' vs []) s with
    | bad why => rw [hr] at hh; exact hh.elim
    | stop => trivial
    | ok p =>
      obtain ⟨v,s'⟩ := p
      rw [hr] at hh
      obtain ⟨_,n,rfl,_⟩ := links.gives hh
      have c := calm len simple hr
      obtain ⟨g',grown,ha',live'⟩ := call_back ha live.2.1 c cf ints none_ outs
      exact ⟨g',grown,⟨ha'.cov,int_said full,.int (.inl int),full,comes⟩,ha'.typ,ha'.tab,live'.fine,c.asked,c.small,live'.settled,
        live'.arenas,ha'.more⟩
  · intro vs s j' vars hv hwho v s' hr x o b _ ho hb hl
    obtain ⟨rfl,rfl⟩ := who hwho
    obtain ⟨rfl,len,simple,_⟩ := given hv
    exact ⟨b,((calm len simple hr).low o (live.2.1.var_bound ho)).trans hb,hl⟩
  · intro g' vs s0 j' vars v s grown hv hwho hr ha' live' _
    obtain ⟨rfl,rfl⟩ := who hwho
    obtain ⟨rfl,len,_,all⟩ := given hv
    have hh := ih (.call j' vs []) s0 (links.start ha0 good len all)
    rw [hr] at hh
    obtain ⟨_,n,rfl,hn⟩ := links.gives hh
    exact assign_int ha' live' plain (links.outs g' ρ (B.grow grown ent)).1 (.range _ _) hn marks nums
  · intro g' vs s0 j' vars v s grown hv hwho hr _ _ _ _
    obtain ⟨rfl,rfl⟩ := who hwho
    obtain ⟨rfl,len,_,all⟩ := given hv
    have hh := ih (.call j' vs []) s0 (links.start ha0 good len all)
    rw [hr] at hh
    obtain ⟨_,n,rfl,_⟩ := links.gives hh
    simp

end Ku.Event.Revised
