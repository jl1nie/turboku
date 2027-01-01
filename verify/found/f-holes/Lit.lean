import Plain
import Ku.EventMineApart
import Ku.EventEndFrame
import Ku.EventEnds
import Ku.EventPutWholeRest
namespace Ku.Event.Revised.HoleLit
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false
set_option maxHeartbeats 2000000

def D : Defs := {structs := #[], enums := #[], globals := #[], sigs := #[]}
def mkF (types : Array Ty) (params : List Nat) (evs : List Ev) : FunI :=
  { name := "main", evs := evs.toArray.map (fun e => {what := e.what,to := e.to,by_ := e.by_}),
    types, mine := types.map fun _ => true, params, names := #["x"], gone := some (evs.toArray.map (·.gone)) }
def mkC (f : FunI) : Cx :=
  {D, fs := #[f],code := id,t := {sums := #[{}],globs := #[{}],gets := #[[]]},me := 0,f,o := {atUse := true},nums := true}
def mkS (types : Array Ty) (globs : Nat) : World :=
  {D,ty := fun _ x => types.getD x .void,params := fun _ => [],ret := fun _ => .void,globs,glob := fun _ => .i32}
def objsT (l : List Ty) : Objs := {n := l.length,of := fun o => ⟨l.getD o .void,false,false⟩}

/-! ## 6. The literal that was put into a temporary just now -/
def evA : List Ev :=
  [{what := .begin_ 0 .none, to := [1]}, {what := .def_ 1 .same [.num (.lit 1)], to := [2]},
   {what := .put ⟨.var 0,[]⟩ 1, to := [3]}, {what := .ret none, to := []}]
def cA : Cx := mkC (mkF #[.bool,.bool] [] evA)
def w0 : W := {f := begins cA}
def w1 : W := { (goes cA 0 w0).1 with f := ((goes cA 0 w0).2.head!).2 }
def w2 : W := { (goes cA 1 w1).1 with f := ((goes cA 1 w1).2.head!).2 }
theorem w2_errs : w2.errs = [] := by decide +kernel
theorem w2_vs : w2.f.vs = #[{},{has := .full}] := by decide +kernel
theorem w2_marks : w2.f.marks = [⟨START,[],[],[],[]⟩] := by decide +kernel
theorem w2_flags : w2.f.flags = [] := by decide +kernel
theorem w2_last : w2.f.last = [] := by decide +kernel
theorem w2_asked : w2.f.asked = none := by decide +kernel
theorem w2_more : w2.f.more = none := by decide +kernel
theorem w2_span : w2.f.nums.span = [] := by decide +kernel
theorem w2_gap : w2.f.nums.gap = [] := by decide +kernel

/-- The temporary is false, where the judge has just seen that `true` went into it. -/
def stA : St := {objs := [{val := .int 0},{val := .int 0}],orc := []}
def envA : Env := [(1,1)]
def gA (S : World) (l : List Ty) (globs start : Nat) : Call :=
  {start,globs,outs := fun _ _ _ => False,firm := fun _ => False,mine := fun _ => true,hot := fun _ => True,inner := [],S,T := objsT l}
abbrev SA := mkS #[.bool,.bool] 0
abbrev GA := gA SA [.bool,.bool] 0 1

theorem objA {o : Nat} {b : Obj} (h : stA.objs[o]? = some b) :
    (o = 0 ∧ b = {val := .int 0}) ∨ (o = 1 ∧ b = {val := .int 0}) := by
  match o,h with
  | 0,h => exact .inl ⟨rfl,(Option.some.inj h).symm⟩
  | 1,h => exact .inr ⟨rfl,(Option.some.inj h).symm⟩
  | n+2,h => simp [stA] at h
theorem envA_look {x o : Nat} (h : envA.lookup x = some o) : x = 1 ∧ o = 1 := by
  simp only [envA,List.lookup] at h
  split at h
  · rename_i e; cases h; exact ⟨by simpa using e,rfl⟩
  · cases h
theorem plainA : PlainSt stA := by
  intro o b h; rcases objA h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact ⟨rfl,rfl,rfl⟩

theorem covA : Cov GA envA stA w2.f := by
  refine plain_cov plainA ⟨?_,?_,?_,?_⟩ (by rw [w2_marks]; exact ⟨_,List.mem_singleton.mpr rfl,rfl⟩) w2_flags w2_last w2_asked ?_ ?_
  · intro x o h; obtain ⟨rfl,_⟩ := envA_look h; rw [w2_vs]; decide
  · intro x h
    rw [w2_vs] at h
    match x,h with
    | 0,h => cases h
    | 1,_ => exact ⟨1,_,rfl,rfl,rfl⟩
    | n+2,h => simp at h
  · intro x o b ho _ _ h; obtain ⟨rfl,_⟩ := envA_look ho; rw [w2_vs] at h; cases h
  · intro x o b ho hb _ _; obtain ⟨_,rfl⟩ := envA_look ho; rcases objA hb with ⟨h,_⟩ | ⟨_,rfl⟩
    · cases h
    · simp
  · intro x d k b v h; exact h.elim
  · refine ⟨fun _ => 0,⟨?_,?_⟩,?_,?_⟩
    · intro x n h
      obtain ⟨o,b,ho,hb,_,hv⟩ := Ku.Cover.var_ok envA stA h
      obtain ⟨rfl,rfl⟩ := envA_look ho
      rcases objA hb with ⟨h,_⟩ | ⟨_,rfl⟩
      · cases h
      · cases hv; rfl
    · intro x o w wr i n b s h
      obtain ⟨o,b,ho,hb,_,hv⟩ := Ku.Cover.var_ok envA stA h
      rcases objA hb with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases hv
    · rw [w2_span]; intro p hp
      cases hp
    · rw [w2_gap]; intro p hp; cases hp

theorem typA : TypCore cA GA envA stA := by
  refine ⟨?_,rfl,fun _ _ => trivial,rfl,⟨?_,?_,?_⟩,?_,fun n h => absurd h (Nat.not_lt_zero n),⟨_,rfl,rfl⟩,fun n h => absurd h (Nat.not_lt_zero n),?_,fun n h => absurd h (Nat.not_lt_zero n),fun _ _ _ _ h => h.elim⟩
  · intro x
    have e : cA.f.mine = #[true,true] := by decide +kernel
    rw [e]; match x with
    | 0 => rfl
    | 1 => rfl
    | n+2 => simp; rfl
  · intro o b h; rcases objA h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact .inr (.int (.inr (.inl rfl)))
  · intro o b h; rcases objA h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · intro o b _ h; cases h
  · intro x o h; obtain ⟨rfl,rfl⟩ := envA_look h; exact ⟨rfl,rfl⟩
  · intro o h; cases h

theorem atA : AtCore cA GA envA stA w2.f :=
  ⟨covA,typA,plain_tab plainA (by intro n l h; cases n <;> simp [cA,mkC] at h) (by intro l h; simp [cA,mkC] at h),.none w2_more⟩

theorem liveA : Live SA GA 0 envA stA [] := by
  refine ⟨⟨⟨⟨rfl,by decide,rfl,?_,typA.typed.node,(fun o b _ h => nomatch h)⟩,?_,(fun n h => absurd h (Nat.not_lt_zero n)),(fun p a h => nomatch h)⟩,
    by decide,by decide,(fun _ _ _ h => h.elim),?_,(fun p a h => nomatch h),rfl,?_,rfl⟩,?_,?_⟩
  · intro o b h; rcases objA h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact .int (.inr (.inl rfl))
  · intro x o h; obtain ⟨rfl,rfl⟩ := envA_look h; exact ⟨by decide,rfl,rfl⟩
  · intro x o h; obtain ⟨rfl,rfl⟩ := envA_look h; decide
  · intro x o h _ hv
    obtain ⟨o,b,ho,hb,_,hv⟩ := Ku.Cover.var_ok envA stA hv
    rcases objA hb with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases hv
  · intro x y o _ _ h h'; exact (envA_look h).1.trans (envA_look h').1.symm
  · intro x o _ _ h; obtain ⟨rfl,rfl⟩ := envA_look h; exact ⟨_,rfl,rfl⟩

theorem w2_lit : w2.f.lit = some (1,1) := by decide +kernel

/-- **`Fact.lit` is backed by nothing.** The judge's fact is the real one before `done = true`, `AtCore` and `Live` hold, and yet
the value on its way is `false`: so `PutWholeSide.literal`, which asks for `v = .int 1` here, cannot be shown. For a whole number
the bounds in `Fact.nums` would say it; nothing is counted of a truth value. -/
theorem literal_false : AtCore cA GA envA stA w2.f ∧ Live SA GA 0 envA stA [] ∧ putLit w2 1 = some 1 ∧
    stA.var envA 1 = .ok (.int 0) ∧ (Val.int 0) ≠ .int 1 :=
  ⟨atA,liveA,by simp [putLit,w2_lit],rfl,fun h => by cases h⟩
#print axioms literal_false
end Ku.Event.Revised.HoleLit
