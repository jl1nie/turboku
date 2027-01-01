import Ku.EventPastControl
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-! # Where a program begins

The boundary of F at the first event of a function without parameters, called by nobody: memory holds only what the program was
loaded with. Here for a program without global variables. -/

/-- Nothing in memory leads anywhere, is a function, or has to be cleaned up. -/
def PlainSt (st : St) : Prop :=
  ∀ (o : Nat) (b : Obj), st.objs[o]? = some b → refs b.val = [] ∧ codesOf b.val = [] ∧ b.val.owned = []

theorem val_get_plain {v u : Val} {w : List Sel} (h : refs v = []) (hg : v.get w = .ok u) : refs u = [] := by
  cases e : refs u with
  | nil => rfl
  | cons r l =>
    have := get_refs hg (r := r) (by rw [e]; simp)
    rw [h] at this; cases this

theorem PlainSt.lies {st : St} (hp : PlainSt st) {g : Call} {ρ : Env} {l : Loc} {v : Val}
    (h : Lies g ρ st l v) : refs v = [] := by
  cases l with
  | out x d =>
    obtain ⟨k,b,_,hb,_,hg⟩ := h
    exact val_get_plain (hp _ b hb).1 hg
  | _ =>
    obtain ⟨o,b,_,hb,_,rfl⟩ := h
    exact (hp o b hb).1

/-- The named slots of plain memory agree with what the judge knows of them. -/
structure PlainVars (ρ : Env) (st : St) (f : Fact) : Prop where
  size : ∀ x o, ρ.lookup x = some o → x < f.vs.size
  there : ∀ x, (f.vs.getD x {}).has = .full → ∃ o b, ρ.lookup x = some o ∧ st.objs[o]? = some b ∧ b.live = true
  empty : ∀ x o b, ρ.lookup x = some o → st.objs[o]? = some b → b.live = true → (f.vs.getD x {}).has = .none → b.val = .none
  full : ∀ x o b, ρ.lookup x = some o → st.objs[o]? = some b → b.live = true → (f.vs.getD x {}).has = .full → b.val ≠ .none

theorem plain_cov {g : Call} {ρ : Env} {st : St} {f : Fact}
    (hp : PlainSt st) (hv : PlainVars ρ st f)
    (made : ∃ m ∈ f.marks, m.var = START) (flags : f.flags = []) (last : f.last = []) (asked : f.asked = none)
    (own : ∀ x d k b v, g.outs x d k → st.objs[k.o]? = some b → b.val.get k.way = .ok v → v.owned = [])
    (nums : ∃ ν, numOf ρ st ν ∧ Num.Holds f.nums ν) (since : Since g ρ st f.outs) : Cov g ρ st f := by
  have hl : ∀ {l v}, Lies g ρ st l v → refs v = [] := fun h => hp.lies h
  refine ⟨hv.size,hv.there,?_,?_,?_,?_,?_,?_,?_,nums,.inl last,?_,since⟩
  · intro x o b ho hb hli
    obtain ⟨h1,h2,_⟩ := hp o b hb
    refine ⟨hv.empty x o b ho hb hli,hv.full x o b ho hb hli,?_,?_,?_⟩
    · intro _ r hr; rw [h1] at hr; cases hr
    · intro k hk; rw [h2] at hk; cases hk
    · intro _ r hr; rw [h1] at hr; cases hr
  · intro x d v _ h r hr; rw [hl h] at hr; cases hr
  · intro l n v k a s hm h ho
    have e : v.owned = [] := by
      cases l with
      | out x d => obtain ⟨k,b,h1,hb,_,hg⟩ := h; exact own x d k b v h1 hb hg
      | _ => obtain ⟨o,b,_,hb,_,rfl⟩ := h; exact (hp o b hb).2.2
    rw [e] at ho; cases ho
  · obtain ⟨m,hm,e⟩ := made
    exact ⟨m,hm,e,fun l v _ _ h r hr => by (rw [hl h] at hr; cases hr),fun l x v _ h _ r hr => by (rw [hl h] at hr; cases hr)⟩
  · intro l v a _ _ h r hr; rw [hl h] at hr; cases hr
  · intro x l h; rw [flags] at h; cases h
  · intro l v n _ h _ _ r hr; rw [hl h] at hr; cases hr
  · rw [asked]; trivial

theorem plain_tab {c : Cx} {g : Call} {ρ : Env} {st : St} (hp : PlainSt st)
    (only : ∀ n l, l ∈ (c.t.globs.getD n {}).loans → Still l.loc)
    (onlyN : ∀ l, l ∈ c.t.nodes.loans → Still l.loc)
    (far : ∀ x d k a, g.firm x d k → InT c k a → g.near x (min (d + 1) 3) a) : Ku.Cover.Tab c g ρ st :=
  ⟨fun _ _ h r hr => by (rw [hp.lies h] at hr; cases hr),fun _ h r hr => by (rw [hp.lies h] at hr; cases hr),only,onlyN,far⟩

/-- object 0 of a loaded program (`BaseRead`): the raw memory in front of the globals -/
def rawObj : Val := .tup (List.replicate 256 .junk)

def rawTy : Ty := .arr 256 .u8

/-- Memory when the program begins. -/
def mainSt (orc : List Nat) : St := {objs := [{val := rawObj}],orc}

/-- The call that nobody made. -/
def mainCall (S : World) (c : Cx) : Call :=
  {start := 1,globs := 1,outs := fun _ _ _ => False,near := fun _ _ _ => False,mine := fun x => c.f.mine.getD x true,
    hot := fun _ => True,asks := fun _ => True,inner := [],S,T := {n := 1,of := fun _ => ⟨rawTy,false,false⟩}}

theorem main_obj {orc : List Nat} {o : Nat} {b : Obj} (h : (mainSt orc).objs[o]? = some b) : o = 0 ∧ b = {val := rawObj} := by
  cases o with
  | zero => simp [mainSt] at h; exact ⟨rfl,h.symm⟩
  | succ o => simp [mainSt] at h

theorem raw_plain : refs rawObj = [] ∧ codesOf rawObj = [] ∧ rawObj.owned = [] := by decide +kernel

theorem main_plain (orc : List Nat) : PlainSt (mainSt orc) := by
  intro o b h; obtain ⟨_,rfl⟩ := main_obj h; exact raw_plain

theorem raw_fits (S : World) (H : Bool) (T : Objs) : Fits S H T rawObj rawTy :=
  .arr List.length_replicate fun v hv => by rw [(List.mem_replicate.mp hv).2]; exact .junk (.inl rfl)

/-- What the judge has to begin with. -/
abbrev MainFact (S : World) (c : Cx) (f : Fact) : Prop :=
  (∀ v ∈ f.vs.toList, v.has = .none) ∧ (∃ m ∈ f.marks, m.var = START) ∧ f.flags = [] ∧ f.last = [] ∧ f.asked = none ∧
  f.more = none ∧ f.nums.span = [] ∧ f.nums.gap = [] ∧ c.said.inner = [] ∧ (S.globs = 1 ∧ c.D.globals.size = 0) ∧
  (∀ v ∈ c.t.globs.toList, v.loans = []) ∧ c.t.nodes.loans = []

theorem main_entry {S : World} {c : Cx} {f : Fact} (h : MainFact S c f) (hD : S.D = c.D) (hT : S.glob 0 = rawTy)
    (k : Nat) (orc : List Nat) (d : List Nat) :
    AtCore c (mainCall S c) [] (mainSt orc) f ∧ Live S (mainCall S c) k [] (mainSt orc) d := by
  obtain ⟨vs,made,flags,last,asked,more,span,gap,inner,⟨globs,gsize⟩,tab,nodes⟩ := h
  have none_ : ∀ x, (f.vs.getD x {}).has = .none := by
    intro x
    rw [Array.getD_eq_getD_getElem?]
    cases e : f.vs[x]? with
    | none => rfl
    | some v => exact vs v (by simpa using Array.mem_of_getElem? e)
  have typed : Typed S (mainCall S c).T (mainSt orc) := by
    refine ⟨?_,?_,?_⟩
    · intro o b h; obtain ⟨rfl,rfl⟩ := main_obj h; exact .inr (raw_fits _ _ _)
    · intro o b h; obtain ⟨rfl,rfl⟩ := main_obj h; simp [mainCall]
    · intro o b _ h; cases h
  have mem : Mem S (mainCall S c).T (mainSt orc) := by
    refine ⟨rfl,Nat.one_pos,rfl,?_,typed.node,?_,fun _ _ _ => rfl⟩
    · intro o b h; obtain ⟨rfl,rfl⟩ := main_obj h; exact raw_fits _ _ _
    · intro o b _ h; cases h
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · refine plain_cov (main_plain orc) ⟨?_,?_,?_,?_⟩ made flags last asked (fun _ _ _ _ _ h => h.elim) ?_ ⟨fun _ _ h => by simp [mainCall] at h,fun _ h => h.elim,Nat.zero_le _⟩
    · intro x o h; cases h
    · intro x h; rw [none_] at h; cases h
    · intro x o b h; cases h
    · intro x o b h; cases h
    · refine ⟨fun _ => 0,⟨?_,?_⟩,?_,?_⟩
      · intro x n h; obtain ⟨o,b,ho,_⟩ := Ku.Cover.var_ok [] (mainSt orc) h; cases ho
      · intro x o w wr i n b node h; obtain ⟨o',b',ho,_⟩ := Ku.Cover.var_ok [] (mainSt orc) h; cases ho
      · intro p hp; rw [span] at hp; cases hp
      · intro p hp; rw [gap] at hp; cases hp
  · refine ⟨fun _ => rfl,inner.symm,fun _ _ => trivial,fun _ _ => trivial,hD,typed,?_,?_,?_,?_,(by rw [gsize]; exact Nat.one_pos),?_,?_,?_⟩
    · intro x o h; cases h
    · intro n hn
      have : n = 0 := by simp only [mainCall] at hn; omega
      subst this; exact ⟨_,rfl,rfl,fun h => by cases h⟩
    · exact ⟨_,rfl,rfl⟩
    · intro n h0 hn; simp only [mainCall] at hn; omega
    · intro _ h; cases h
    · intro n _; rfl
    · intro _ _ _ _ h; exact h.elim
  · refine plain_tab (main_plain orc) ?_ ?_ fun _ _ _ _ ⟨_, h, _⟩ => h.elim
    · intro n l h
      rw [Array.getD_eq_getD_getElem?] at h
      cases e : c.t.globs[n]? with
      | none => rw [e] at h; cases h
      | some v => rw [e] at h; rw [show (some v).getD {} = v from rfl,tab v (by simpa using Array.mem_of_getElem? e)] at h; cases h
    · intro l h; rw [nodes] at h; cases h
  · intro p h; rw [more] at h; cases h
  · refine ⟨⟨⟨mem,?_,?_,?_⟩,Nat.le_refl 1,Nat.le_refl 1,Nat.one_pos,?_,?_,?_,rfl,?_,rfl,?_⟩,?_,?_⟩
    · intro x o h; cases h
    · intro n hn
      have hn : n < S.globs := hn
      have : n = 0 := by omega
      subst this; exact ⟨Nat.one_pos,hT.symm,rfl⟩
    · intro p a h; cases h
    · intro _ _ _ h; exact h.elim
    · intro x o h; cases h
    · intro p a h; cases h
    · intro x o h; cases h
    · refine ⟨?_,.inl (Nat.zero_div 256)⟩
      intro i b a h ha; obtain ⟨_,rfl⟩ := main_obj h; cases ha
    · intro _ _ _ h; cases h
    · intro _ _ _ _ h; cases h

end Ku.Event.Revised
