import Plain
import Ku.EventMineApart
import Ku.EventEndFrame
import Ku.EventEnds
namespace Ku.Event.Revised.HoleJunk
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

/-! ## 7. A number that nobody set, and a condition -/
def evA : List Ev :=
  [{what := .begin_ 0 .none, to := [1]}, {what := .def_ 1 .same [.num (.lit 1)], to := [2]},
   {what := .either, to := [3,3], by_ := .when [] false (.at_ ⟨.var 1,[]⟩)}, {what := .ret none, to := []}]
def cA : Cx := mkC (mkF #[.i32,.i32] [] evA)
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
theorem w2_span : w2.f.nums.span = [(.var 1,1,1),(.var 0,-2147483648,2147483647)] := by decide +kernel
theorem w2_gap : w2.f.nums.gap = [] := by decide +kernel

/-- Variable 1 is of a number type and was never set. -/
def stA : St := {objs := [{val := .int 0},{val := .junk}],orc := []}
def envA : Env := [(1,1)]
def gA (S : World) (l : List Ty) (globs start : Nat) : Call :=
  {start,globs,outs := fun _ _ _ => False,firm := fun _ => False,mine := fun _ => true,hot := fun _ => True,inner := [],S,T := objsT l}
abbrev SA := mkS #[.i32,.i32] 0
abbrev GA := gA SA [.i32,.i32] 0 1

theorem objA {o : Nat} {b : Obj} (h : stA.objs[o]? = some b) :
    (o = 0 ∧ b = {val := .int 0}) ∨ (o = 1 ∧ b = {val := .junk}) := by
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
  · refine ⟨fun | .var 1 => 1 | _ => 0,⟨?_,?_⟩,?_,?_⟩
    · intro x n h
      obtain ⟨o,b,ho,hb,_,hv⟩ := Ku.Cover.var_ok envA stA h
      obtain ⟨rfl,rfl⟩ := envA_look ho
      rcases objA hb with ⟨h,_⟩ | ⟨_,rfl⟩
      · cases h
      · cases hv
    · intro x o w wr i n b s h
      obtain ⟨o,b,ho,hb,_,hv⟩ := Ku.Cover.var_ok envA stA h
      rcases objA hb with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases hv
    · rw [w2_span]; intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl <;> decide
    · rw [w2_gap]; intro p hp; cases hp

theorem typA : TypCore cA GA envA stA := by
  refine ⟨?_,rfl,fun _ _ => trivial,rfl,⟨?_,?_,?_⟩,?_,fun n h => absurd h (Nat.not_lt_zero n),⟨_,rfl,rfl⟩,fun n h => absurd h (Nat.not_lt_zero n),?_,fun n h => absurd h (Nat.not_lt_zero n),fun _ _ _ _ h => h.elim⟩
  · intro x
    have e : cA.f.mine = #[true,true] := by decide +kernel
    rw [e]; match x with
    | 0 => rfl
    | 1 => rfl
    | n+2 => simp; rfl
  · intro o b h; rcases objA h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inr (.int (.inl rfl))
    · exact .inr (.junk (.inl rfl))
  · intro o b h; rcases objA h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · intro o b _ h; cases h
  · intro x o h; obtain ⟨rfl,rfl⟩ := envA_look h; exact ⟨rfl,rfl⟩
  · intro o h; cases h

theorem atA : AtCore cA GA envA stA w2.f :=
  ⟨covA,typA,plain_tab plainA (by intro n l h; cases n <;> simp [cA,mkC] at h) (by intro l h; simp [cA,mkC] at h),.none w2_more⟩

deriving instance DecidableEq for Fact
theorem after : (judgeAfter cA 2 w2).f = w2.f := by decide +kernel

/-- **`CoreGuardRule` is false for the real facts**: it asks that the condition comes out as the judge reckons in every state of
`AtCore`, and there the variable may be `junk`, which gives any number. `Settled`, which `Live` has, rules that out; the rule did
not ask for it. -/
theorem guard_false : ¬ CoreGuardRule cA envA {what := .either, to := [3,3], by_ := .when [] false (.at_ ⟨.var 1,[]⟩)} (judgeAfter cA 2 w2).f := by
  rw [after]
  intro h
  rcases h GA stA atA [] false _ rfl with h | ⟨n,s,_,he,hn⟩
  · cases h
  · have h1 := hn (fun _ => 5) ⟨?_,?_⟩ ?_
    · have h2 := hn (fun _ => 6) ⟨?_,?_⟩ ?_
      · have h1 : n = 5 := h1
        have h2 : n = 6 := h2
        omega
      all_goals first | exact num1 _ | exact num2 _ | exact cnt _
    all_goals first | exact num1 _ | exact num2 _ | exact cnt _
where
  num1 (m : Int) : ∀ x n, stA.var envA x = .ok (.int n) → m = n := by
    intro x n h
    obtain ⟨o,b,ho,hb,_,hv⟩ := Ku.Cover.var_ok envA stA h
    obtain ⟨_,rfl⟩ := envA_look ho
    rcases objA hb with ⟨h,_⟩ | ⟨_,rfl⟩
    · cases h
    · cases hv
  num2 (m : Int) : ∀ x o w wr i n b s, stA.var envA x = .ok (.ref o w wr (some (i,n)) b s) → m = (n : Int) := by
    intro x o w wr i n b s h
    obtain ⟨o,b,ho,hb,_,hv⟩ := Ku.Cover.var_ok envA stA h
    rcases objA hb with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases hv
  cnt (ν : Num.Key → Int) : Counts envA stA ν := by
    intro x v k h hc
    obtain ⟨o,b,ho,hb,_,rfl⟩ := Ku.Cover.var_ok envA stA h
    rcases objA hb with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases hc
#print axioms guard_false
end Ku.Event.Revised.HoleJunk
