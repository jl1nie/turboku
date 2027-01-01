import Ku.EventIntEntry
import Ku.EventIntSite
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-! # What a call leaves alone, for functions of whole numbers

`ScopedBoundary.also` for programs whose events only make numbers, put them into variables and call functions of the same kind:
of every run, what was there before a call is there after it, unchanged. Of the machine alone; the judge has no part in it. -/

/-- Above object `b` memory holds numbers only, and what has an arena is of one below. -/
structure Above (b : Nat) (st : St) : Prop where
  obj : ∀ (i : Nat) (d : Obj), b ≤ i → st.objs[i]? = some d → Simple d.val ∧ d.arena = none
  arena : ∀ (i : Nat) (d : Obj) (a : Nat), st.objs[i]? = some d → d.arena = some a → a / 256 < b

/-- From `st` to `s` nothing below object `b` changed, and above there are still numbers only. -/
structure Calm (b : Nat) (st s : St) : Prop where
  mem : Above b s
  grow : st.objs.length ≤ s.objs.length
  low : ∀ o, o < b → s.objs[o]? = st.objs[o]?
  asked : s.asked = st.asked
  last : s.last = st.last
  small : s.small = st.small

theorem Calm.refl (h : Above b st) : Calm b st st := ⟨h,Nat.le_refl _,fun _ _ => rfl,rfl,rfl,rfl⟩

theorem Calm.trans (h : Calm b st s) (j : Calm b s u) : Calm b st u :=
  ⟨j.mem,Nat.le_trans h.grow j.grow,fun o ho => (j.low o ho).trans (h.low o ho),j.asked.trans h.asked,j.last.trans h.last,
    j.small.trans h.small⟩

theorem Above.same (h : Above b st) (hs : Same st s) : Above b s := ⟨hs.objs ▸ h.obj,hs.objs ▸ h.arena⟩

theorem Calm.same (h : Above b st) (hs : Same st s) : Calm b st s :=
  ⟨h.same hs,by rw [hs.objs]; exact Nat.le_refl _,fun _ _ => by rw [hs.objs],hs.asked,hs.last,hs.small⟩

/-- What a call leaves alone below its own objects, its caller finds as it was. -/
theorem Calm.down (h : Above b st) (hb : b ≤ st.objs.length) (c : Calm st.objs.length st s) : Calm b st s := by
  refine ⟨⟨?_,?_⟩,c.grow,fun o ho => c.low o (Nat.lt_of_lt_of_le ho hb),c.asked,c.last,c.small⟩
  · intro i d hi hd
    by_cases hl : i < st.objs.length
    · exact h.obj i d hi (c.low i hl ▸ hd)
    · exact c.mem.obj i d (by omega) hd
  · intro i d a hd ha
    by_cases hl : i < st.objs.length
    · exact h.arena i d a (c.low i hl ▸ hd) ha
    · rw [(c.mem.obj i d (by omega) hd).2] at ha; cases ha

/-- The names of this call stand for objects from `b` on. -/
def High (b : Nat) (ρ : Env) : Prop := ∀ x o, ρ.lookup x = some o → b ≤ o

theorem Above.var (h : Above b st) (high : High b ρ) (hv : st.var ρ x = .ok v) : Simple v := by
  obtain ⟨o,c,ho,hc,_,rfl⟩ := Ku.Cover.var_ok ρ st hv
  exact (h.obj o c (high x o ho) hc).1

theorem hand_calm (h : Above b st) (high : High b ρ) (hh : st.hand ρ x false = .ok (v,s)) : Simple v ∧ s = st := by
  have hu : ∃ u, st.var ρ x = .ok u := by
    simp only [St.hand,bind] at hh
    obtain ⟨u,hu,_⟩ := Got.bind_ok hh; exact ⟨u,hu⟩
  obtain ⟨u,hu⟩ := hu
  have hs := h.var high hu
  have hn := hs.plain.2.2
  simp only [St.hand,hu,bind,Got.bind,hn] at hh
  split at hh
  · cases hh
  · cases hh; exact ⟨hs,rfl⟩

theorem write_calm (h : Above b st) (ho : b ≤ o) (hv : Simple v) (hw : st.write {o := o} v = .ok s) : Calm b st s := by
  simp only [St.write,bind] at hw
  obtain ⟨c,hc,hw⟩ := Got.bind_ok hw
  obtain ⟨u,hu,hw⟩ := Got.bind_ok hw
  have hu : u = v := by simpa [Val.set] using hu.symm
  subst hu
  have hc : st.objs[o]? = some c := by
    unfold St.obj at hc; split at hc
    · split at hc
      · rename_i e _; cases hc; exact e
      · cases hc
    · cases hc
  have cn : c.arena = none := (h.obj o c ho hc).2
  have at_ : ∀ {i : Nat} {d : Obj}, (st.objs.set o {c with val := u,log := ([],st.now + 1) :: c.log})[i]? = some d →
      (i ≠ o ∧ st.objs[i]? = some d ∨ i = o ∧ d.val = u ∧ d.arena = none) := by
    intro i d hd
    rw [List.getElem?_set] at hd
    split at hd
    · rename_i e; subst e
      split at hd
      · cases hd; exact .inr ⟨rfl,rfl,cn⟩
      · cases hd
    · rename_i e; exact .inl ⟨fun h => e h.symm,hd⟩
  have same : (st.objs.set o {c with val := u,log := ([],st.now + 1) :: c.log}).map
      (fun b => if b.arena.any (· / 256 == o) then { b with live := false } else b) =
      st.objs.set o {c with val := u,log := ([],st.now + 1) :: c.log} := by
    conv => rhs; rw [← List.map_id (st.objs.set o _)]
    apply List.map_congr_left
    intro d hd
    obtain ⟨i,hi⟩ := List.getElem?_of_mem hd
    have : (d.arena.any (· / 256 == o)) = false := by
      cases ha : d.arena with
      | none => rfl
      | some a =>
        rcases at_ hi with ⟨_,h1⟩ | ⟨_,_,h1⟩
        · have := h.arena i d a h1 ha
          simp; omega
        · rw [h1] at ha; cases ha
    rw [this]; rfl
  have e : s.objs = st.objs.set o {c with val := u,log := ([],st.now + 1) :: c.log} ∧ s.last = st.last ∧ s.small = st.small ∧
      s.asked = st.asked := by
    cases hw; exact ⟨same,rfl,rfl,rfl⟩
  have low : ∀ i, i < b → s.objs[i]? = st.objs[i]? := by
    intro i hi; rw [e.1,List.getElem?_set,ite_eq_right (by omega)]
  refine ⟨⟨?_,?_⟩,by rw [e.1,List.length_set]; exact Nat.le_refl _,low,e.2.2.2,e.2.1,e.2.2.1⟩
  · intro i d hi hd
    rw [e.1] at hd
    rcases at_ hd with ⟨_,h2⟩ | ⟨_,h2,h3⟩
    · exact h.obj i d hi h2
    · exact ⟨h2 ▸ hv,h3⟩
  · intro i d a hd ha
    rw [e.1] at hd
    rcases at_ hd with ⟨_,h2⟩ | ⟨_,_,h3⟩
    · exact h.arena i d a h2 ha
    · rw [h3] at ha; cases ha

theorem new_calm (h : Above b st) (hb : b ≤ st.objs.length) (high : High b ρ) (hv : Simple v) :
    Calm b st (Base.new st ρ x v).1 ∧ High b (Base.new st ρ x v).2 := by
  have at_ : ∀ {i : Nat} {d : Obj}, (Base.new st ρ x v).1.objs[i]? = some d → st.objs[i]? = some d ∨ d = {val := v} := by
    intro i d hd
    simp only [Base.new,List.getElem?_append] at hd
    split at hd
    · exact .inl hd
    · cases e : i - st.objs.length with
      | zero => rw [e] at hd; simp at hd; exact .inr hd.symm
      | succ m => rw [e] at hd; simp at hd
  refine ⟨⟨⟨?_,?_⟩,by simp [Base.new],?_,rfl,rfl,rfl⟩,?_⟩
  · intro i d hi hd
    rcases at_ hd with h1 | rfl
    · exact h.obj i d hi h1
    · exact ⟨hv,rfl⟩
  · intro i d a hd ha
    rcases at_ hd with h1 | rfl
    · exact h.arena i d a h1 ha
    · cases ha
  · intro i hi; simp only [Base.new]; exact List.getElem?_append_left (by omega)
  · intro y o ho
    simp only [Base.new,List.lookup] at ho
    split at ho
    · cases ho; exact hb
    · exact high y o ho

theorem set_calm (h : Above b st) (hb : b ≤ st.objs.length) (high : High b ρ) (hv : Simple v)
    (hs : Base.set st ρ x v = .ok (s,ρ')) : Calm b st s ∧ High b ρ' := by
  unfold Base.set at hs
  split at hs
  · rename_i o ho
    obtain ⟨old,_,hs⟩ := Got.bind_ok hs
    obtain ⟨s1,hw,hs⟩ := Got.bind_ok hs
    cases hs
    have hl : Same st (st.loses old) := same_loses
    exact ⟨(Calm.same h hl).trans (write_calm (h.same hl) (high x o ho) hv hw),high⟩
  · have := new_calm (x := x) h hb high hv
    cases hs; exact this

/-! ## Expressions -/

def plainNum : NumE → Bool
  | .any | .lit _ => true
  | .at_ ⟨.var _,[]⟩ => true
  | .at_ _ | .len _ => false
  | .bin _ a b => plainNum a && plainNum b
  | .cut _ _ a => plainNum a

theorem num_same {st : St} {x v : _} (h : st.num v = .ok (x,s)) : Same st s := by
  unfold St.num at h
  split at h <;> cases h
  · exact Same.rfl_
  · exact same_any

theorem eval_same : ∀ (e : NumE) {st s : St} {n : Int}, plainNum e = true → e.eval st ρ = .ok (n,s) → Same st s
  | .any,_,_,_,_,h => by cases h; exact same_any
  | .lit _,_,_,_,_,h => by cases h; exact Same.rfl_
  | .at_ ⟨.var x,[]⟩,st,s,n,_,h => by
    rw [NumE.eval,place_var] at h
    obtain ⟨⟨a,s1⟩,h1,h⟩ := Got.bind_ok h
    obtain ⟨o,_,h1⟩ := Got.bind_ok h1
    cases h1
    obtain ⟨u,_,h⟩ := Got.bind_ok h
    obtain ⟨⟨m,s2⟩,h2,h⟩ := Got.bind_ok h
    cases h
    exact num_same h2
  | .at_ ⟨.var _,_::_⟩,_,_,_,h,_ => by cases h
  | .at_ ⟨.glob _,_⟩,_,_,_,h,_ => by cases h
  | .len _,_,_,_,h,_ => by cases h
  | .cut _ _ a,_,_,_,hp,h => by
    rw [NumE.eval] at h
    obtain ⟨⟨m,s2⟩,h2,h⟩ := Got.bind_ok h
    cases h; exact eval_same a hp h2
  | .bin op a b,st,s,n,hp,h => by
    simp only [plainNum,Bool.and_eq_true] at hp
    unfold NumE.eval at h
    split at h
    all_goals try (rename_i hh; cases hh)
    all_goals
      obtain ⟨⟨m,s2⟩,h2,h⟩ := Got.bind_ok h
      have e2 := eval_same _ hp.1 h2
    · dsimp only at h; split at h
      · cases h; exact e2
      · obtain ⟨⟨m',s3⟩,h3,h⟩ := Got.bind_ok h
        cases h; exact e2.trans (eval_same _ hp.2 h3)
    · dsimp only at h; split at h
      · cases h; exact e2
      · obtain ⟨⟨m',s3⟩,h3,h⟩ := Got.bind_ok h
        cases h; exact e2.trans (eval_same _ hp.2 h3)
    · dsimp only at h; split at h
      · cases h
      · exact e2.trans (eval_same _ hp.2 h)
    · obtain ⟨⟨m',s3⟩,h3,h⟩ := Got.bind_ok h
      exact (e2.trans (eval_same _ hp.2 h3)).trans (ops_same (Got.ok.inj h))

/-! ## Events -/

/-- What an event of these programs may be. `arity j`: how many numbers function `j` takes, if there is one. -/
def intDo (arity : Nat → Option Nat) : Do → Bool
  | .join | .either | .head | .out | .point => true
  | .def_ _ .same [.num e] => plainNum e
  | .put ⟨.var _,[]⟩ _ => true
  | .swap _ ⟨.var _,[]⟩ _ => true
  | .call _ (.fn j) args => arity j == some args.length
  | .end_ [] | .turn [] | .fail [] => true
  | .ret _ => true
  | _ => false

def intBy : Pick → Bool
  | .any => true
  | .when [] _ n => plainNum n
  | _ => false

def intEv (arity : Nat → Option Nat) (e : Base.Ev) : Bool := intDo arity e.what && e.gone.isEmpty && intBy e.by_ && !e.anew

structure IntPr (pr : Prog) : Prop where
  solo : ∀ k x, pr.solo k x = false
  ku : ∀ (k : Nat) (f : Fun), pr.funs[k]? = some f → f.prim = .no ∧ ∀ e ∈ f.evs, intEv (fun j => (pr.funs[j]?).map (·.params.length)) e = true

/-- What is true of every run. -/
structure Keeps (pr : Prog) (r : Rest) : Prop where
  none : ∀ {ρ st v s}, r (.vars [] ρ) st = .ok (v,s) → s = st
  call : ∀ {j vs st v s f}, pr.funs[j]? = some f → vs.length = f.params.length → (∀ u ∈ vs, Simple u) → Above st.objs.length st →
    r (.call j vs []) st = .ok (v,s) → Calm st.objs.length st s ∧ Simple v
  ev : ∀ {k i ρ st v s b}, Above b st → b ≤ st.objs.length → High b ρ → r (.ev k i ρ) st = .ok (v,s) → Calm b st s ∧ Simple v

theorem pick_same {e : Base.Ev} {ρ : Env} {st s : St} {j : Nat} (h : intBy e.by_ = true) (hp : Ku.Event.Revised.pick e ρ st = .ok (j,s)) :
    Same st s := by
  unfold Ku.Event.Revised.pick at hp
  split at hp
  · rename_i l all n hb
    rw [hb] at h
    cases l with
    | cons => cases h
    | nil =>
      simp only [intBy] at h
      dsimp only [List.all_nil] at hp
      simp only [ite_true] at hp
      split at hp
      · cases hp; exact Same.rfl_
      · split at hp
        · cases hp; exact same_coin
        · obtain ⟨⟨m,s1⟩,h1,hp⟩ := Got.bind_ok hp
          cases hp; exact eval_same _ h h1
  · have := pickAny_safe e st
    rw [hp] at this; exact this

theorem on_calm {pr : Prog} {r : Rest} (kr : Keeps pr r) {e : Base.Ev} (hb : intBy e.by_ = true) (notTag : ∀ p, e.what ≠ .tag p)
    (h : Above b st) (hl : b ≤ st.objs.length) (high : High b ρ) (ho : onE r k e st ρ = .ok (v,s)) :
    Calm b st s ∧ Simple v := by
  rw [on_pick notTag] at ho
  obtain ⟨⟨j,s1⟩,h1,ho⟩ := Got.bind_ok ho
  have same := pick_same hb h1
  dsimp only at ho
  unfold goE at ho
  split at ho
  · obtain ⟨c,hv⟩ := kr.ev (h.same same) (by rw [same.objs]; exact hl) high ho
    exact ⟨(Calm.same h same).trans c,hv⟩
  · cases ho

theorem done_calm {pr : Prog} {r : Rest} (kr : Keeps pr r) {e : Base.Ev} (hg : e.gone = []) (hb : intBy e.by_ = true)
    (notTag : ∀ p, e.what ≠ .tag p) (h : Above b st) (hl : b ≤ st.objs.length) (high : High b ρ)
    (ho : doneE r k e st ρ = .ok (v,s)) : Calm b st s ∧ Simple v := by
  unfold doneE at ho
  rw [hg] at ho
  obtain ⟨⟨u,s1⟩,h1,ho⟩ := Got.bind_ok ho
  cases kr.none h1
  exact on_calm kr hb notTag h hl high ho

theorem args_calm {own : Nat → Bool} (ho : ∀ x, own x = false) : ∀ (args : List Nat) {l l' : List Val} {st s : St}, Above b st →
    High b ρ → (∀ u ∈ l, Simple u) → args.foldlM (argE own ρ) (l,st) = .ok (l',s) →
    s = st ∧ (∀ u ∈ l', Simple u) ∧ l'.length = l.length + args.length
  | [],_,_,_,_,_,_,hs,h => by cases h; exact ⟨rfl,hs,rfl⟩
  | x::args,l,l',st,s,hm,high,hs,h => by
    rw [List.foldlM_cons] at h
    obtain ⟨⟨l1,s1⟩,h1,h6⟩ := Got.bind_ok h
    obtain ⟨⟨u,s2⟩,h2,h3⟩ := Got.bind_ok h1
    rw [ho x] at h2
    obtain ⟨hu,rfl⟩ := hand_calm hm high h2
    cases h3
    obtain ⟨a,b,c⟩ := args_calm ho args hm high (by
      intro u' hu'; rcases List.mem_append.mp hu' with h | h
      · exact hs u' h
      · rw [List.mem_singleton.mp h]; exact hu) h6
    exact ⟨a,b,by rw [c]; simp; omega⟩

/-- Variables end: that is marked, nothing goes. -/
theorem ends_calm (h : Above b st) (high : High b ρ) : Calm b st (ρ.ends st l) := by
  have fold : ∀ (os : List Nat) (st1 : St), Same st st1 → Same st (os.foldl (fun st o => match st.objs[o]? with
      | some b => if b.live then st.loses b.val else st | none => st) st1) := by
    intro os
    induction os with
    | nil => exact fun _ h => h
    | cons o os ih =>
      intro st1 h1
      rw [List.foldl_cons]
      apply ih
      split
      · split
        · exact h1.trans same_loses
        · exact h1
      · exact h1
  have same := fold (l.filterMap fun x => ρ.lookup x) st Same.rfl_
  have obj : ∀ i, (ρ.ends st l).objs[i]? = (st.objs[i]?).map fun b =>
      if (l.filterMap fun x => ρ.lookup x).contains i then {b with live := false} else b := by
    intro i; simp only [Env.ends,St.kill,List.getElem?_mapIdx]; exact congrArg (Option.map _) (congrArg (·[i]?) same.objs)
  have out : ∀ i, i < b → (l.filterMap fun x => ρ.lookup x).contains i = false := by
    intro i hi
    apply Bool.eq_false_iff.mpr; intro hc
    obtain ⟨x,_,hx⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp hc)
    have := high x i hx; omega
  have low : ∀ i, i < b → (ρ.ends st l).objs[i]? = st.objs[i]? := by
    intro i hi; rw [obj,out i hi]; simp
  have back : ∀ {i : Nat} {d : Obj}, (ρ.ends st l).objs[i]? = some d → ∃ d0, st.objs[i]? = some d0 ∧ d.val = d0.val ∧ d.arena = d0.arena := by
    intro i d hd
    rw [obj] at hd
    obtain ⟨d0,h1,h2⟩ := Option.map_eq_some_iff.mp hd
    subst h2
    refine ⟨d0,h1,?_⟩
    split <;> exact ⟨rfl,rfl⟩
  refine ⟨⟨?_,?_⟩,?_,low,same.asked,same.last,same.small⟩
  · intro i d hi hd
    obtain ⟨d0,h1,h2,h3⟩ := back hd
    rw [h2,h3]; exact h.obj i d0 hi h1
  · intro i d a hd ha
    obtain ⟨d0,h1,_,h3⟩ := back hd
    exact h.arena i d0 a h1 (h3 ▸ ha)
  · simp only [Env.ends,St.kill,List.length_mapIdx]; exact Nat.le_of_eq (congrArg List.length same.objs).symm

theorem params_calm : ∀ (l : List Nat) (vs : List Val) {st : St} {ρ : Env}, (∀ u ∈ vs, Simple u) → Above b st → b ≤ st.objs.length →
    High b ρ → Calm b st (params l vs st ρ).1 ∧ High b (params l vs st ρ).2
  | [],_,_,_,_,h,_,high => by simp only [params,List.zip_nil_left,List.foldl_nil]; exact ⟨.refl h,high⟩
  | _::_,[],_,_,_,h,_,high => by simp only [params,List.zip_nil_right,List.foldl_nil]; exact ⟨.refl h,high⟩
  | x::l,v::vs,st,ρ,hv,h,hb,high => by
    obtain ⟨c,high1⟩ := new_calm (x := x) h hb high (hv v (List.mem_cons_self ..))
    obtain ⟨c2,high2⟩ := params_calm l vs (fun u hu => hv u (List.mem_cons_of_mem _ hu)) c.mem (Nat.le_trans hb c.grow) high1
    exact ⟨c.trans c2,high2⟩

theorem step_ev_calm {pr : Prog} {r : Rest} (ip : IntPr pr) (kr : Keeps pr r) (h : Above b st) (hl : b ≤ st.objs.length)
    (high : High b ρ) (hs : step pr r n (.ev k i ρ) st = .ok (v,s)) : Calm b st s ∧ Simple v := by
  cases hf : pr.funs[k]? with
  | none => simp [step,hf] at hs
  | some f =>
  cases he : f.evs[i]? with
  | none => simp [step,hf,he] at hs
  | some e =>
  have hok := (ip.ku k f hf).2 e (List.mem_of_getElem? he)
  simp only [intEv,Bool.and_eq_true,List.isEmpty_iff] at hok
  obtain ⟨⟨⟨hd,hg⟩,hb⟩,_⟩ := hok
  rw [step_ev hf he] at hs
  have tag : ∀ p, e.what ≠ .tag p := by intro p hp; rw [hp] at hd; cases hd
  have solo := ip.solo k
  have after : ∀ {st1 ρ1}, Calm b st st1 → High b ρ1 → doneE r k e st1 ρ1 = .ok (v,s) → Calm b st s ∧ Simple v := by
    intro st1 ρ1 c high1 hd
    obtain ⟨c2,hv⟩ := done_calm kr hg hb tag c.mem (Nat.le_trans hl c.grow) high1 hd
    exact ⟨c.trans c2,hv⟩
  unfold evE at hs
  cases hw : e.what <;> rw [hw] at hd hs <;> try (cases hd; done)
  case join | either | head | out | point => exact after (.refl h) high hs
  case def_ x how l =>
    match how,l,hd with
    | .same,[.num a],hd =>
      obtain ⟨⟨vs,s1⟩,h1,hs⟩ := Got.bind_ok hs
      obtain ⟨m,h7,rfl⟩ := make_num h1
      have same := eval_same a hd h7
      obtain ⟨u,hu,hs⟩ := Got.bind_ok hs
      cases hu
      obtain ⟨⟨s2,ρ2⟩,h2,hs⟩ := Got.bind_ok hs
      obtain ⟨c,high2⟩ := set_calm (h.same same) (by rw [same.objs]; exact hl) high (.inr (.inr ⟨m,rfl⟩)) h2
      exact after ((Calm.same h same).trans c) high2 hs
  case put p x =>
    match p,hd with
    | ⟨.var y,[]⟩,_ =>
      obtain ⟨⟨u,s1⟩,h1,ha⟩ := Got.bind_ok hs
      rw [solo] at h1
      obtain ⟨hu,rfl⟩ := hand_calm h high h1
      obtain ⟨_,_,hb'⟩ := Got.bind_ok ha
      rw [hg] at hb'
      obtain ⟨⟨_,s2⟩,h2,hc⟩ := Got.bind_ok hb'
      cases kr.none h2
      obtain ⟨⟨a,s3⟩,h3,hd'⟩ := Got.bind_ok hc
      obtain ⟨o,ho,h8⟩ := Got.bind_ok h3
      cases h8
      obtain ⟨s4,h4,he'⟩ := Got.bind_ok hd'
      rw [writeAnew_whole rfl] at h4
      have hl' : ∀ u, Same s1 (s1.loses u) := fun _ => same_loses
      have ho : ρ.lookup y = some o := by unfold Env.obj at ho; split at ho <;> cases ho; assumption
      have c := (Calm.same h (hl' _)).trans (write_calm (h.same (hl' _)) (high y o ho) hu h4)
      obtain ⟨c2,hv⟩ := on_calm kr hb tag c.mem (Nat.le_trans hl c.grow) high he'
      exact ⟨c.trans c2,hv⟩
  case swap old p x =>
    match p,hd with
    | ⟨.var y,[]⟩,_ =>
      obtain ⟨⟨u,s1⟩,h1,ha⟩ := Got.bind_ok hs
      rw [solo] at h1
      obtain ⟨hu,rfl⟩ := hand_calm h high h1
      obtain ⟨⟨a,s3⟩,h3,hb'⟩ := Got.bind_ok ha
      obtain ⟨o,ho,h8⟩ := Got.bind_ok h3
      cases h8
      obtain ⟨was,h5,hc⟩ := Got.bind_ok hb'
      have hwas : Simple was := h.var high (x := y) (by simp only [St.var,bind,ho,Got.bind]; exact h5)
      dsimp only at hc
      split at hc
      · cases hc
      · obtain ⟨s4,h4,hd'⟩ := Got.bind_ok hc
        rw [writeAnew_whole rfl] at h4
        have ho : ρ.lookup y = some o := by unfold Env.obj at ho; split at ho <;> cases ho; assumption
        have c := write_calm h (high y o ho) hu h4
        obtain ⟨⟨s5,ρ5⟩,h6,he'⟩ := Got.bind_ok hd'
        obtain ⟨c2,high2⟩ := set_calm c.mem (Nat.le_trans hl c.grow) high hwas h6
        exact after (c.trans c2) high2 he'
  case call x w args =>
    match w,hd with
    | .fn j,hd =>
      obtain ⟨⟨vs,s1⟩,h1,ha⟩ := Got.bind_ok hs
      obtain ⟨rfl,hvs,hlen⟩ := args_calm solo args h high (by simp) h1
      obtain ⟨⟨j',vars⟩,h2,hb'⟩ := Got.bind_ok ha
      cases h2
      obtain ⟨⟨u,s2⟩,h3,hc⟩ := Got.bind_ok hb'
      cases hfj : pr.funs[j]? with
      | none => simp [intDo,hfj] at hd
      | some fj =>
        simp only [intDo,hfj,Option.map_some,beq_iff_eq,Option.some.injEq] at hd
        obtain ⟨c,hu⟩ := kr.call hfj (by rw [hlen,hd]; simp) hvs
          ⟨fun i d hi hd => by have := (List.getElem?_eq_some_iff.mp hd).1; omega,fun i d a hd ha => Nat.lt_of_lt_of_le (h.arena i d a hd ha) hl⟩ h3
        have c : Calm b s1 s2 := c.down h hl
        obtain ⟨⟨s5,ρ5⟩,h6,hd'⟩ := Got.bind_ok hc
        obtain ⟨c2,high2⟩ := set_calm c.mem (Nat.le_trans hl c.grow) high hu h6
        exact after (c.trans c2) high2 hd'
  case end_ l | turn l | fail l =>
    match l,hd with
    | [],_ =>
      rw [hg] at hs
      obtain ⟨⟨_,s2⟩,h2,hs⟩ := Got.bind_ok hs
      cases kr.none h2
      have e : Env.ends ρ st [] = st := by
        have : st.objs.mapIdx (fun i b => b) = st.objs := by
          apply List.ext_getElem? ; intro i; simp
        simp [Env.ends,St.kill,this]
      dsimp only at hs
      rw [e] at hs
      exact on_calm kr hb tag h hl high hs
  case ret x =>
    have hv : ∃ u, (match x with | some x => st.hand ρ x (pr.solo k x) | _ => .ok (.int 0,st)) = .ok (u,st) ∧ Simple u ∧
        (do let (_, st) ← r (.vars e.gone ρ) st; .ok (u, ρ.ends st ((pr.funs[k]?).elim [] (·.mine)))) = Got.ok (v,s) := by
      cases x with
      | none => exact ⟨.int 0,rfl,.inr (.inr ⟨0,rfl⟩),hs⟩
      | some y =>
        obtain ⟨⟨u,s1⟩,h1,ha⟩ := Got.bind_ok hs
        have h1' := h1
        rw [solo] at h1'
        obtain ⟨hu,rfl⟩ := hand_calm h high h1'
        exact ⟨u,h1,hu,ha⟩
    obtain ⟨u,_,hu,hs⟩ := hv
    rw [hg] at hs
    obtain ⟨⟨_,s2⟩,h2,h3⟩ := Got.bind_ok hs
    cases kr.none h2
    cases h3
    exact ⟨ends_calm h high,hu⟩

/-- The machine keeps it, one step. -/
theorem step_keeps {pr : Prog} {r : Rest} (ip : IntPr pr) (kr : Keeps pr r) (n : Nat) : Keeps pr (step pr r n) where
  none := fun h => by cases h; rfl
  ev := fun h hl high hs => step_ev_calm ip kr h hl high hs
  call := by
    intro j vs st v s f hf hlen hv h hs
    have prim := (ip.ku j f hf).1
    have any : (f.mine.any fun x => ([] : Env).any (·.1 == x)) = false := by simp
    simp only [step,hf,prim,any,Bool.false_eq_true,ite_false] at hs
    obtain ⟨⟨u,s1⟩,h1,h2⟩ := Got.bind_ok hs
    cases h2
    have start : Calm st.objs.length st (params f.params vs st []).1 ∧ High st.objs.length (params f.params vs st []).2 :=
      params_calm f.params vs hv h (Nat.le_refl _) fun _ _ h => by cases h
    obtain ⟨c,high⟩ := start
    have mem : Above st.objs.length {(params f.params vs st []).1 with asked := none} := ⟨c.mem.obj,c.mem.arena⟩
    obtain ⟨c2,hu⟩ := kr.ev mem c.grow high h1
    exact ⟨⟨⟨c2.mem.obj,c2.mem.arena⟩,Nat.le_trans c.grow c2.grow,
      fun o ho => (c2.low o ho).trans (c.low o ho),c.asked,c2.last.trans c.last,c2.small.trans c.small⟩,hu⟩

theorem run_keeps {pr : Prog} (ip : IntPr pr) : ∀ n, Keeps pr (Base.run pr n)
  | 0 => ⟨(fun h => by cases h),(fun _ _ _ _ h => by cases h),(fun _ _ _ h => by cases h)⟩
  | n+1 => step_keeps ip (run_keeps ip n) n

end Ku.Event.Revised
