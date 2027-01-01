import Ku.EventIntSite
import Ku.EventMainEntry
/-! # The conditions of F can be met

A program of one function, `let mut x = 1; x = 2;`, with all that `FLocalContracts` asks for, so that `Right` follows from
`f_scoped_right` with no hypothesis left. What is checked by `decide` are the facts that the judge itself computes. -/
namespace Ku.Event.Revised.WitnessMain
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

def D : Defs := {structs := #[], enums := #[], globals := #[], sigs := #[]}
/-- `x` is variable 0, the value on its way is variable 1 -/
def mainEvents : List Base.Ev :=
  [{what := .def_ 0 .same [.num (.lit 1)], to := [1]},
   {what := .def_ 1 .same [.num (.lit 2)], to := [2]},
   {what := .put ⟨.var 0,[]⟩ 1, to := [3]},
   {what := .ret none, to := []}]
def ev (i : Nat) : Base.Ev := (mainEvents[i]?).getD {what := .join,to := []}
def mainFun : Base.Fun := {params := [], evs := mainEvents}
def pr : Prog := {funs := [mainFun], globs := [rawObj]}

def judgeFun : FunI :=
  { name := "main", evs := mainEvents.toArray.map (fun e => {what := e.what,to := e.to,by_ := e.by_}),
    types := #[.i32,.i32], mine := #[true,true], params := [], names := #["x"], gone := some #[[],[],[],[]] }
def cx : Cx :=
  {D, fs := #[judgeFun],code := id,t := {sums := #[{}],globs := #[{}],gets := #[[]]},
   me := 0,f := judgeFun,o := {atUse := true},nums := true}
/-- the facts as the judge finds them, one after the other -/
def found : Nat → Fact
  | 0 => begins cx
  | i+1 => ((goes cx i {f := found i}).2.headD (0,default)).2
def facts (i : Nat) : Fact := if i < 4 then found i else {vs := #[]}
def S : World :=
  {D,ty := fun _ x => judgeFun.types.getD x .void,params := fun _ => [],ret := fun _ => .void,
   globs := 1,glob := fun _ => rawTy}
def M : MaskForm :=
  {S, cx := fun _ => cx, F := fun _ i => facts i, dead := fun _ _ => [], Ret := fun _ _ _ _ => True,
    ret := fun _ _ => trivial, pending := fun _ _ => none}
def other : Theorems.Inv where
  Pre := fun todo st => match todo with | .call 0 [] [] => ∃ orc, st = mainSt orc | .vars [] _ => True | _ => False
  Post := fun todo st _ s => match todo with | .vars [] _ => s = st | _ => True
def B : ScopedBoundary where
  M; scope := [0]; other
  entry := fun _ g _ => ApartEntry cx g
  grow := by rintro k g g' ρ ⟨T,rfl,_⟩ h; exact ⟨h.one,h.noin⟩
  bound := fun _ i => if i = 0 then [] else [0]
  lit := fun _ i => if i = 2 then some (1,2) else none

theorem quiet : Quiet B := ⟨fun _ _ => trivial,fun _ _ _ _ h => h⟩
theorem steady : Steady B pr where
  env := fun _ _ h => h
  bound := by
    intro k i fn e t x hk hf he ht hx
    simp only [B,List.mem_singleton] at hk; subst hk
    cases hf
    rcases i with _|_|_|_|i <;> simp [mainFun,mainEvents] at he <;> subst he <;> simp at ht <;> subst ht <;> revert hx <;> simp +contextual [B,binds]
  lit := by
    intro k i fn e t x n hk hf he ht hx
    simp only [B,List.mem_singleton] at hk; subst hk
    cases hf
    rcases i with _|_|_|_|i <;> simp [mainFun,mainEvents] at he <;> subst he <;> simp at ht <;> subst ht <;> revert hx <;> simp [B]
  quiet := quiet

theorem i0 : DefInt B mainFun 0 0 (ev 0) {f := facts 0} 0 1 := by decide +kernel
theorem i1 : DefInt B mainFun 0 1 (ev 1) {f := facts 1} 1 2 := by decide +kernel
theorem i2 : PutInt B pr mainFun 0 2 {f := facts 2} 0 1 := by decide +kernel
theorem i3 : RetInt B pr 0 3 {f := facts 3} none := by decide +kernel
theorem n0 : PlainNext B 0 0 (ev 0) {f := facts 0} := by decide +kernel
theorem n1 : PlainNext B 0 1 (ev 1) {f := facts 1} := by decide +kernel
theorem n2 : PlainNext B 0 2 (ev 2) {f := facts 2} := by decide +kernel

theorem apart : ∀ g ρ, B.entry 0 g ρ → ApartEntry (B.M.cx 0) g := fun _ _ h => h

/-- The sites of one name, from those of its events. -/
theorem sites_of {m : Theorems.Name} {Site : Rest → Nat → Nat → Env → St → Call → W → Type}
    (h : ∀ i, Theorems.what pr 0 i = some m → ∀ rest, B.inv.does rest → ∀ ρ st g,
      LiveMaskedCore B.M.S (B.M.cx 0) g 0 ρ st (B.M.F 0 i) (B.M.pending 0 i) (B.M.dead 0 i) → B.entry 0 g ρ →
      B.Names 0 i ρ st → ∃ w, Nonempty (Site rest 0 i ρ st g w)) : EventSites B pr m Site := by
  intro rest ih k i ρ st g hk hm live ent names
  simp only [B,List.mem_singleton] at hk; subst hk
  exact h i hm rest ih ρ st g live ent names

theorem names_of {i : Nat} {m : Theorems.Name} (h : Theorems.what pr 0 i = some m) :
    (i = 0 ∧ m = .def_) ∨ (i = 1 ∧ m = .def_) ∨ (i = 2 ∧ m = .put) ∨ (i = 3 ∧ m = .ret) := by
  rcases i with _|_|_|_|i <;>
    simp [Theorems.what,pr,mainFun,mainEvents,Theorems.Do.name] at h <;> subst h <;> simp

theorem entry (orc : List Nat) : B.inv.Pre (.ev 0 0 []) (mainSt orc) := by
  have h : MainFact S cx (facts 0) := by decide +kernel
  obtain ⟨h1,h2⟩ := main_entry h rfl rfl 0 orc []
  exact ⟨by simp [B],⟨fun x hx => by simp [B] at hx,fun x n hx => by simp [B] at hx⟩,mainCall S cx,⟨h1,h2,fun _ h => by cases h⟩,
    ⟨fun _ _ _ _ _ h => h.elim,fun _ _ _ h => h.elim⟩⟩

theorem callStep : Theorems.call pr B.inv := by
  intro rest n ih k args vars st hp
  match k,args,vars,hp with
  | 0,[],[],hp =>
    obtain ⟨orc,rfl⟩ := hp
    have h := ih (.ev 0 0 []) (mainSt orc) (entry orc)
    change (match (rest (.ev 0 0 []) (mainSt orc)).bind (fun (v,s) => .ok (v,{s with asked := none})) with
      | .bad _ => False | .stop => True | .ok (v,s) => True)
    cases he : rest (.ev 0 0 []) (mainSt orc) with
    | bad why => rw [he] at h; exact h
    | stop => trivial
    | ok pair => cases pair; trivial

theorem cleanStep : Theorems.clean pr B.inv := by
  intro rest n ih st
  refine ⟨fun l hp => hp.elim,fun l ρ hp => ?_⟩
  cases l with
  | nil => rfl
  | cons x r => exact hp.elim

theorem there : Theorems.there pr B.inv := by
  intro k i ρ st hp
  obtain ⟨hk,_,g,h,_⟩ := hp
  simp only [B,List.mem_singleton] at hk; subst hk
  by_cases hi : i < 4
  · rcases i with _|_|_|_|i <;> first | decide | omega
  · have a : AtCore cx g ρ st (facts i) := h.1
    obtain ⟨m,hm,_⟩ := a.cov.made
    simp [facts,hi] at hm

theorem contracts : FLocalContracts B pr where
  steady := steady
  sites := by
    intro rest ih k i ρ st g m hk hm hc
    simp only [B,List.mem_singleton] at hk; subst hk
    rcases names_of hm with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases hc
  ends := by
    intro rest ih k i ρ st g m hk hm hc
    simp only [B,List.mem_singleton] at hk; subst hk
    rcases names_of hm with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases hc
  def_ := sites_of fun i hm rest ih ρ st g live ent names => by
    rcases names_of hm with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact ⟨_,def_int_site quiet apart rfl rfl rfl (by with_unfolding_all rfl) rfl n0 i0 rest ih ρ st g live ent⟩
    · exact ⟨_,def_int_site quiet apart rfl rfl rfl (by with_unfolding_all rfl) rfl n1 i1 rest ih ρ st g live ent⟩
    · cases h
    · cases h
  put := sites_of fun i hm rest ih ρ st g live ent names => by
    rcases names_of hm with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,_⟩ | ⟨rfl,h⟩
    · cases h
    · cases h
    · exact ⟨_,put_int_site quiet apart rfl rfl rfl rfl (by with_unfolding_all rfl) rfl n2 i2 rest ih ρ st g live ent names⟩
    · cases h
  ret := sites_of fun i hm rest ih ρ st g live ent names => by
    rcases names_of hm with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,_⟩
    · cases h
    · cases h
    · cases h
    · exact ⟨_,ret_int_site quiet rfl rfl rfl rfl (by with_unfolding_all rfl) rfl i3 (fun _ _ _ _ _ _ => trivial) rest ih live⟩
  there := there
  callStep := callStep
  cleanStep := cleanStep
  begin_ := none_ (by decide)
  swap := none_ (by decide)
  fill := none_ (by decide)
  look := none_ (by decide)
  aim := none_ (by decide)
  tag := none_ (by decide)
  change := none_ (by decide)
  check := none_ (by decide)
  size := none_ (by decide)
  open_ := none_ (by decide)
  call := none_ (by decide)
  drop := none_ (by decide)
where
  none_ {m : Theorems.Name} {Site : Rest → Nat → Nat → Env → St → Call → W → Type} (h : m ≠ .def_ ∧ m ≠ .put ∧ m ≠ .ret) :
      EventSites B pr m Site := sites_of fun i hm _ _ _ _ _ _ _ _ => by
    rcases names_of hm with ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩
    · exact absurd e h.1
    · exact absurd e h.1
    · exact absurd e h.2.1
    · exact absurd e h.2.2

/-- **The program does not break**, whatever comes in. No hypothesis is left. -/
theorem right : Right pr 0 := f_scoped_right contracts fun orc => ⟨orc,rfl⟩

/-- And it does run to its end: the theorem is not about a machine that always stops. -/
theorem runs : ∃ s, pr.go 10 0 [] = .ok (.int 0,s) ∧ s.objs.map (·.val) = [rawObj,.int 2,.int 2] := ⟨_,rfl,rfl⟩

#print axioms right
#print axioms runs
end Ku.Event.Revised.WitnessMain
