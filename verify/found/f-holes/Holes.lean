import Plain
import Ku.EventMineApart
import Ku.EventEndFrame
import Ku.EventEnds
namespace Ku.Event.Revised.Holes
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

/-! ## 1. A whole `put` into a variable that has no value yet -/
def evA : List Ev :=
  [{what := .begin_ 0 .none, to := [1]}, {what := .def_ 1 .same [.num (.lit 1)], to := [2]},
   {what := .put ⟨.var 0,[]⟩ 1, to := [3]}, {what := .ret none, to := []}]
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

/-- The value to be put has a slot, the variable it goes to has none. -/
def stA : St := {objs := [{val := .int 0},{val := .int 1}],orc := []}
def envA : Env := [(1,1)]
def gA (S : World) (l : List Ty) (globs start : Nat) : Call :=
  {start,globs,outs := fun _ _ _ => False,firm := fun _ => False,mine := fun _ => true,hot := fun _ => True,inner := [],S,T := objsT l}
abbrev SA := mkS #[.i32,.i32] 0
abbrev GA := gA SA [.i32,.i32] 0 1

theorem objA {o : Nat} {b : Obj} (h : stA.objs[o]? = some b) :
    (o = 0 ∧ b = {val := .int 0}) ∨ (o = 1 ∧ b = {val := .int 1}) := by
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
      · cases hv; rfl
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
  · intro o b h; rcases objA h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact .inr (.int (.inl rfl))
  · intro o b h; rcases objA h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · intro o b _ h; cases h
  · intro x o h; obtain ⟨rfl,rfl⟩ := envA_look h; exact ⟨rfl,rfl⟩
  · intro o h; cases h

theorem atA : AtCore cA GA envA stA w2.f :=
  ⟨covA,typA,plain_tab plainA (by intro n l h; cases n <;> simp [cA,mkC] at h) (by intro l h; simp [cA,mkC] at h),.none w2_more⟩

theorem liveA : Live SA GA 0 envA stA [] := by
  refine ⟨⟨⟨⟨rfl,by decide,rfl,?_,typA.typed.node,(fun o b _ h => nomatch h)⟩,?_,(fun n h => absurd h (Nat.not_lt_zero n)),(fun p a h => nomatch h)⟩,
    by decide,by decide,(fun _ _ _ h => h.elim),?_,(fun p a h => nomatch h),rfl,?_,rfl⟩,?_,?_⟩
  · intro o b h; rcases objA h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact .int (.inl rfl)
  · intro x o h; obtain ⟨rfl,rfl⟩ := envA_look h; exact ⟨by decide,rfl,rfl⟩
  · intro x o h; obtain ⟨rfl,rfl⟩ := envA_look h; decide
  · intro x o h _ hv
    obtain ⟨o,b,ho,hb,_,hv⟩ := Ku.Cover.var_ok envA stA hv
    rcases objA hb with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases hv
  · intro x y o _ _ h h'; exact (envA_look h).1.trans (envA_look h').1.symm
  · intro x o _ _ h; obtain ⟨rfl,rfl⟩ := envA_look h; exact ⟨_,rfl,rfl⟩

def prA : Prog := {funs := [{params := [],evs := evA}],globs := [.int 0]}
/-- Cleaning up nothing does nothing; all else is not asked. -/
def restA : Rest := fun | .vars [] _,st => .ok (.int 0,st) | _,_ => .stop

/-- **The abstract entry lets a state through in which the machine itself breaks.** The judge's fact is the real one before
`put`, and `AtCore` and `Live` hold, but the variable has no slot: the event goes `bad .gone`. So no local contract at all
can be given for this event. -/
theorem put_breaks : step prA restA 1 (.ev 0 2 envA) stA = .bad .gone := by rfl
#print axioms put_breaks
#print axioms atA
#print axioms liveA

/-! ## 2. The first global of a program is not object 1 but object 0 in `globTy` -/
/-- In the real programs object 0 is the 256 bytes of raw memory in front of the globals (`Case.read`). -/
def rawObj : Val := .tup (List.replicate 256 .junk)
theorem no_entry {c : Cx} {g : Call} {ρ : Env} {orc : List Nat} {vs : List Val} {f : Fact}
    (first : (c.D.globals.getD 0 default).ty = .u16) (some_ : 0 < g.globs) :
    ¬ AtCore c g ρ {objs := (rawObj :: vs).map fun v => {val := v},orc} f := by
  intro h
  have t := h.typ.globTy 0 some_
  rcases h.typ.typed.fits 0 {val := rawObj} rfl with e | e
  · cases e
  · rw [t] at e; simp only [Nat.zero_sub,first] at e; cases e

/-! ## 3. Object 0 as a slot: the local condition of `end` -/
def stC : St := {objs := [{val := .int 0}],orc := []}
def envC : Env := [(0,0)]
theorem end_local_false {g : Call} : ¬ EndLocal g envC [0] := by
  intro h; exact (h 0 (by simp) 0 rfl).2 rfl

/-! ## 4. One parameter, two places: `ApartEntry.one` is not in the entry -/
def evP : List Ev := [{what := .def_ 1 .same [.num (.lit 1)], to := [1]}, {what := .ret none, to := []}]
def cP : Cx := mkC (mkF #[.lent .i32 true,.i32] [0] evP)
def fP : Fact := begins cP
def refP (o : Nat) : Ref := ⟨o,[],true,none,0,false⟩
def stP : St := {objs := [{val := .int 0},{val := .int 5},{val := .int 6},{val := .ref 1 [] true none 0 false}],orc := []}
def envP : Env := [(0,3)]
abbrev SP := mkS #[.lent .i32 true,.i32] 0
def GP : Call :=
  {start := 3,globs := 0,outs := fun x d k => x = 0 ∧ d = 1 ∧ (k = refP 1 ∨ k = refP 2),firm := fun _ => False,
   mine := fun _ => true,hot := fun _ => True,inner := [],S := SP,T := objsT [.i32,.i32,.i32,.lent .i32 true]}
theorem fP_vs : fP.vs = #[{has := .full,loans := [loan (.out 0 1) true]},{}] := by decide +kernel
theorem fP_marks : fP.marks = [⟨START,[],[],[],[]⟩] := by decide +kernel
theorem fP_rest : fP.outs = [] ∧ fP.flags = [] ∧ fP.last = [] ∧ fP.asked = none ∧ fP.more = none ∧ fP.nums.span = [] ∧ fP.nums.gap = [] ∧ fP.old = false ∧ fP.stale = [] := by decide +kernel
theorem objP {o : Nat} {b : Obj} (h : stP.objs[o]? = some b) :
    (o < 3 ∧ ∃ n, b = {val := .int n}) ∨ (o = 3 ∧ b = {val := .ref 1 [] true none 0 false}) := by
  match o,h with
  | 0,h => exact .inl ⟨by omega,_,(Option.some.inj h).symm⟩
  | 1,h => exact .inl ⟨by omega,_,(Option.some.inj h).symm⟩
  | 2,h => exact .inl ⟨by omega,_,(Option.some.inj h).symm⟩
  | 3,h => exact .inr ⟨rfl,(Option.some.inj h).symm⟩
  | n+4,h => simp [stP] at h
theorem envP_look {x o : Nat} (h : envP.lookup x = some o) : x = 0 ∧ o = 3 := by
  simp only [envP,List.lookup] at h
  split at h
  · rename_i e; cases h; exact ⟨by simpa using e,rfl⟩
  · cases h
theorem noArenaP {o : Nat} {b : Obj} (h : stP.objs[o]? = some b) : b.arena = none := by
  rcases objP h with ⟨_,_,rfl⟩ | ⟨_,rfl⟩ <;> rfl
theorem ownedP {o : Nat} {b : Obj} (h : stP.objs[o]? = some b) : b.val.owned = [] := by
  rcases objP h with ⟨_,_,rfl⟩ | ⟨_,rfl⟩ <;> rfl
theorem nonodeP {r : Ref} : ¬ OfNode stP r := by
  rintro ⟨b,h,e⟩; rw [noArenaP h] at e; cases e
theorem outP {x d : Nat} {k : Ref} (h : GP.outs x d k) : ∃ n, stP.objs[k.o]? = some {val := .int n} ∧ k.way = [] := by
  obtain ⟨_,_,rfl | rfl⟩ := h
  · exact ⟨5,rfl,rfl⟩
  · exact ⟨6,rfl,rfl⟩
/-- What lies anywhere is a number, or the reference in the parameter. -/
theorem liesP {l : Loc} {v : Val} (h : Lies GP envP stP l v) : v.owned = [] ∧ ∀ r ∈ refs v, l = .var 0 ∧ r = refP 1 := by
  cases l with
  | out x d =>
    obtain ⟨k,b,h1,hb,_,hg⟩ := h
    obtain ⟨n,h2,h3⟩ := outP h1
    rw [hb] at h2; cases h2; rw [h3] at hg; cases hg
    exact ⟨rfl,fun r hr => nomatch hr⟩
  | var x =>
    obtain ⟨o,b,h1,hb,_,rfl⟩ := h
    obtain ⟨rfl,rfl⟩ := envP_look h1
    cases hb
    exact ⟨rfl,fun r hr => ⟨rfl,List.mem_singleton.mp hr⟩⟩
  | glob n => obtain ⟨o,b,h1,_⟩ := h; exact absurd h1.2 (Nat.not_lt_zero n)
  | node => obtain ⟨o,b,⟨b',h1,h2⟩,_⟩ := h; rw [noArenaP h1] at h2; cases h2
  | text => obtain ⟨o,b,h1,_⟩ := h; cases h1
  | raw => obtain ⟨o,b,h1,_⟩ := h; exact h1.elim
theorem toldP : Tells GP envP (loan (.out 0 1) true) (refP 1) := by
  refine ⟨⟨refP 1,.i32,[],.inl ⟨rfl,rfl,.inl rfl⟩,rfl,rfl,(fun h => nomatch h),⟨.i32,rfl,rfl⟩,rfl⟩,fun h => h.elim,fun _ m h => nomatch h⟩
theorem thereP : There stP (refP 1) := by
  intro k h
  have hk : k = refP 1 := by
    generalize e : refP 1 = r at h
    cases h with
    | here => rfl
    | on h1 h2 h3 h4 => subst e; rw [noArenaP h2] at h3; cases h3
  subst hk
  exact ⟨.int 5,rfl,by simp,fun i n h => nomatch h⟩
theorem covP : Cov GP envP stP fP := by
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8,r9⟩ := fP_rest
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,.inl r3,?_⟩
  · intro x o h; obtain ⟨rfl,_⟩ := envP_look h; rw [fP_vs]; decide
  · intro x h; rw [fP_vs] at h
    match x,h with
    | 0,_ => exact ⟨3,_,rfl,rfl,rfl⟩
    | 1,h => cases h
    | n+2,h => simp at h
  · intro x o b ho hb _
    obtain ⟨rfl,rfl⟩ := envP_look ho
    cases hb
    rw [fP_vs]
    have one : ∀ r ∈ refs (Val.ref 1 [] true none 0 false), r = refP 1 := fun r hr => List.mem_singleton.mp hr
    exact ⟨(fun h => nomatch h),(fun _ h => nomatch h),fun _ r hr => ⟨_,List.mem_singleton.mpr rfl,one r hr ▸ toldP⟩,
      (fun k hk => nomatch hk),fun _ r hr => ⟨_,List.mem_singleton.mpr rfl,one r hr ▸ toldP,fun _ => one r hr ▸ thereP⟩⟩
  · intro x d v _ h r hr; obtain ⟨h,_⟩ := (liesP h).2 r hr; cases h
  · intro l n v k a s _ h ho; rw [(liesP h).1] at ho; cases ho
  · exact ⟨_,by rw [fP_marks]; exact List.mem_singleton.mpr rfl,rfl,fun _ _ _ _ _ _ _ h => (nonodeP h).elim,fun _ _ _ _ _ _ _ _ h => (nonodeP h).elim⟩
  · rintro l v a _ _ _ r _ ⟨_,b,h1,h2⟩; rw [noArenaP h1] at h2; cases h2
  · intro x l h; rw [r2] at h; cases h
  · intro l v n _ h _ _ r hr; obtain ⟨h,_⟩ := (liesP h).2 r hr; cases h
  · refine ⟨fun _ => 0,⟨?_,?_⟩,?_,?_⟩
    · intro x n h
      obtain ⟨o,b,ho,hb,_,hv⟩ := Ku.Cover.var_ok envP stP h
      obtain ⟨rfl,rfl⟩ := envP_look ho; cases hb; cases hv
    · intro x o w wr i n b s h
      obtain ⟨o,b,ho,hb,_,hv⟩ := Ku.Cover.var_ok envP stP h
      obtain ⟨rfl,rfl⟩ := envP_look ho; cases hb; cases hv
    · rw [r6]; intro p hp; cases hp
    · rw [r7]; intro p hp; cases hp
  · rw [r4]; trivial
theorem fitsP : Fits SP false (objsT [.i32,.i32,.i32,.lent .i32 true]) (.ref 1 [] true none 0 false) (.lent .i32 true) :=
  .lent (by decide) rfl (fun _ => rfl) (fun h => nomatch h)
theorem typP : TypCore cP GP envP stP := by
  refine ⟨?_,rfl,fun _ _ => trivial,rfl,⟨?_,?_,?_⟩,?_,fun n h => absurd h (Nat.not_lt_zero n),⟨_,rfl,rfl⟩,fun n h => absurd h (Nat.not_lt_zero n),(fun o h => nomatch h),fun n h => absurd h (Nat.not_lt_zero n),(fun _ _ _ h => nomatch h)⟩
  · intro x
    have e : cP.f.mine = #[true,true] := by decide +kernel
    rw [e]; match x with
    | 0 => rfl
    | 1 => rfl
    | n+2 => simp; rfl
  · intro o b h; rcases objP h with ⟨h,n,rfl⟩ | ⟨rfl,rfl⟩
    · match o,h with
      | 0,_ => exact .inr (.int (.inl rfl))
      | 1,_ => exact .inr (.int (.inl rfl))
      | 2,_ => exact .inr (.int (.inl rfl))
    · exact .inr fitsP
  · intro o b h; rw [noArenaP h]; exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
  · exact fun o b _ h => nomatch h
  · intro x o h; obtain ⟨rfl,rfl⟩ := envP_look h; exact ⟨rfl,rfl⟩
theorem atP : AtCore cP GP envP stP fP := by
  refine ⟨covP,typP,⟨?_,?_,?_,?_⟩,.none fP_rest.2.2.2.2.1⟩
  · intro n v h r hr; cases ((liesP h).2 r hr).1
  · intro v h r hr; cases ((liesP h).2 r hr).1
  · intro n l h; cases n <;> simp [cP,mkC] at h
  · intro l h; simp [cP,mkC] at h
theorem liveP : Live SP GP 0 envP stP [] := by
  refine ⟨⟨⟨⟨rfl,by decide,rfl,?_,typP.typed.node,(fun o b _ h => nomatch h)⟩,?_,fun n h => absurd h (Nat.not_lt_zero n),(fun p a h => nomatch h)⟩,
    by decide,by decide,?_,?_,(fun p a h => nomatch h),rfl,?_,rfl⟩,?_,?_⟩
  · intro o b h
    rcases typP.typed.fits o b h with e | e
    · rw [e]; exact .none rfl
    · exact fits_relax e
  · intro x o h; obtain ⟨rfl,rfl⟩ := envP_look h; exact ⟨by decide,rfl,rfl⟩
  · rintro x d r ⟨_,_,rfl | rfl⟩ <;> decide
  · intro x o h; obtain ⟨rfl,rfl⟩ := envP_look h; decide
  · intro x o h _ hv
    obtain ⟨o,b,ho,hb,_,hv⟩ := Ku.Cover.var_ok envP stP hv
    obtain ⟨rfl,rfl⟩ := envP_look ho; cases hb; cases hv
  · intro x y o _ _ h h'; exact (envP_look h).1.trans (envP_look h').1.symm
  · intro x o _ _ h; obtain ⟨rfl,rfl⟩ := envP_look h; exact ⟨_,rfl,rfl⟩
/-- **Every assignment in a function with one plain reference parameter** asks for this, and it is false here: `outs` of a
call is not tied to what the parameter really leads to. -/
theorem entry_false : ¬ ApartEntry cP GP := by
  intro h
  have := (h.one 0 1 (refP 1) (refP 2) (by decide +kernel) ⟨rfl,rfl,.inl rfl⟩ ⟨rfl,rfl,.inr rfl⟩).1
  cases this
#print axioms no_entry
#print axioms atP
#print axioms liveP
#print axioms entry_false
end Ku.Event.Revised.Holes
