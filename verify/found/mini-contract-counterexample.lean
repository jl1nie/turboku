-- 直す前の定義への反例
import Ku.EventFInductionAll
namespace Ku.Event.Revised.Witness
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option maxHeartbeats 3000000
set_option autoImplicit false

def D : Defs := {structs := #[], enums := #[], globals := #[], sigs := #[]}
def mainEvents : List Ev :=
  [{what := .def_ 0 .same [.num (.lit 1)], to := [1]},
   {what := .put ⟨.var 0,[]⟩ 0, to := [2]},
   {what := .ret none, to := []}]
def mainFun : Fun := {params := [], evs := mainEvents}
def pr : Prog := {funs := [mainFun], globs := [.int 0]}

def judgeFun : FunI :=
  { name := "main", evs := mainEvents.toArray.map (fun e => {what := e.what,to := e.to,by_ := e.by_}),
    types := #[.i32], mine := #[true], params := [], names := #["x"], gone := some #[[],[],[]] }
def cx : Cx :=
  {D, fs := #[judgeFun],code := id,t := {sums := #[{}],globs := #[{}],gets := #[[]]},
   me := 0,f := judgeFun,o := {atUse := true},nums := true}
def w0 : W := {f := begins cx}
def w1 : W := { (goes cx 0 w0).1 with f := ((goes cx 0 w0).2.head!).2 }
def w2 : W := { (goes cx 1 w1).1 with f := ((goes cx 1 w1).2.head!).2 }
def F (_ : Nat) (i : Nat) : Fact := if i = 0 then w0.f else if i = 1 then w1.f else if i = 2 then w2.f else {vs := #[]}

def S : World :=
  {D,ty := fun _ _ => .i32,params := fun _ => [],ret := fun _ => .void,
   globs := 0,glob := fun _ => .void}
def M : MaskForm :=
  {S, cx := fun _ => cx, F, dead := fun _ _ => [], Ret := fun _ _ _ _ => True,
    ret := fun _ _ => trivial, pending := fun _ _ => none}

def entrySt (orc : List Nat) : St := {objs := [{val := .int 0}],orc}

def other : Theorems.Inv where
  Pre := fun todo st => match todo with | .call 0 [] [] => ∃ orc, st = entrySt orc | .vars [] _ => True | _ => False
  Post := fun todo st _ s => match todo with | .vars [] _ => st = s | _ => True
def B : ScopedBoundary := {M,scope := [0],other}

def altSt : St := {objs := [{val := .int 0},{val := .none},{val := .none,arena := some 256}],orc := []}
def altEnv : Env := [(0,1)]
def entryT : Objs := {n := 1,of := fun _ => ⟨.i32,false,false⟩}
def altT : Objs := {n := 3,of := fun o => ⟨.i32,o == 2,false⟩}
def G (T : Objs) : Call :=
  {start := 1,globs := 0,outs := fun _ _ _ => False, firm := fun _ => False,
    mine := fun _ => true,hot := fun _ => True,inner := [],S,T}

theorem entry_initial (orc : List Nat) : B.inv.Pre (.call 0 [] []) (entrySt orc) := ⟨orc,rfl⟩
theorem main_machine : pr.funs[0]? = some mainFun := rfl

theorem w0_fact : w0.f = {vs := #[{}], marks := [⟨START,[],[],[],[]⟩]} := rfl
 
theorem alt_obj_cases {o : Nat} {b : Obj} (h : altSt.objs[o]? = some b) :
    (o = 0 ∧ b = {val := .int 0}) ∨ (o = 1 ∧ b = {val := .none}) ∨
    (o = 2 ∧ b = {val := .none,arena := some 256}) := by
  cases o with
  | zero => simp [altSt] at h; exact Or.inl ⟨rfl,h.symm⟩
  | succ o =>
    cases o with
    | zero => simp [altSt] at h; exact Or.inr (Or.inl ⟨rfl,h.symm⟩)
    | succ o =>
      cases o with
      | zero => simp [altSt] at h; exact Or.inr (Or.inr ⟨rfl,h.symm⟩)
      | succ o => simp [altSt,List.getElem?_cons] at h

theorem alt_lookup {x o : Nat} (h : altEnv.lookup x = some o) : x = 0 ∧ o = 1 := by
  simp [altEnv,List.lookup] at h
  exact ⟨h.1,h.2.symm⟩

theorem alt_lies_simple {l : Loc} {v : Val} (h : Lies (G altT) altEnv altSt l v) :
    v = .none ∨ v = .int 0 := by
  cases l with
  | out x d => simp [Lies,G] at h
  | _ =>
    obtain ⟨o,b,_,hb,_,rfl⟩ := h
    rcases alt_obj_cases hb with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp

theorem alt_cov : Cov (G altT) altEnv altSt w0.f := by
  rw [w0_fact]
  constructor
  · intro x o h; obtain ⟨rfl,rfl⟩ := alt_lookup h; decide
  · intro x h
    cases x <;> simp at h
  · intro x o b ho hb hl
    obtain ⟨rfl,rfl⟩ := alt_lookup ho
    have eq : b = {val := .none} := by simp [altSt] at hb; exact hb.symm
    subst b
    constructor <;> intros <;> simp_all [refs,codesOf]
  · intro x d v hot lies
    simp [Lies,G] at lies
  · intro l n v k a s hlo hp hm
    rcases alt_lies_simple hp with rfl | rfl <;> simp [Val.owned] at hm
  · refine ⟨⟨START,[],[],[],[]⟩,by simp,rfl,?_,?_⟩
    · intro l v _ _ h r hr
      rcases alt_lies_simple h with rfl | rfl <;> simp [refs] at hr
    · intro l x v _ h _ r hr
      rcases alt_lies_simple h with rfl | rfl <;> simp [refs] at hr
  · intro l v a _ _ h r hr
    rcases alt_lies_simple h with rfl | rfl <;> simp [refs] at hr
  · simp
  · intro l v n _ h _ _ r hr
    rcases alt_lies_simple h with rfl | rfl <;> simp [refs] at hr
  · refine ⟨fun _ => 0,?_,?_⟩
    · constructor
      · intro x n h
        obtain ⟨o,b,ho,hb,_,hv⟩ := Ku.Cover.var_ok altEnv altSt h
        obtain ⟨rfl,rfl⟩ := alt_lookup ho
        simp [altSt] at hb
        subst b
        cases hv
      · intro x o w wr i n born node h
        obtain ⟨o',b,ho,hb,_,hv⟩ := Ku.Cover.var_ok altEnv altSt h
        obtain ⟨rfl,rfl⟩ := alt_lookup ho
        simp [altSt] at hb
        subst b
        cases hv
    · simp [Num.Holds]
  · exact Or.inl rfl
  · trivial

#print axioms alt_cov
theorem alt_typed : Typed S altT altSt := by
  constructor
  · intro o b h
    rcases alt_obj_cases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inr (Fits.int (.inl rfl))
    · exact Or.inl rfl
    · exact Or.inl rfl
  · intro o b h
    rcases alt_obj_cases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · intro o b h ht
    change false = true at ht
    contradiction

theorem alt_typ : TypCore cx (G altT) altEnv altSt := by
  constructor
  · intro x; cases x <;> rfl
  · rfl
  · intros; trivial
  · rfl
  · exact alt_typed
  · intro x o h; obtain ⟨rfl,rfl⟩ := alt_lookup h; exact ⟨rfl,rfl⟩
  · intro n hn; simp [G] at hn
  · exact ⟨{val := .int 0},rfl,rfl⟩
  · intro n hn; simp [G] at hn
  · intro o ht; contradiction
  · intro n hn; simp [G] at hn
  · intro x d r hp h; exact h.elim

theorem alt_tab : Tab cx (G altT) altEnv altSt := by
  constructor
  · intro n v h r hr; rcases alt_lies_simple h with rfl | rfl <;> simp [refs] at hr
  · intro v h r hr; rcases alt_lies_simple h with rfl | rfl <;> simp [refs] at hr
  · intro n l h
    cases n <;> simp [cx] at h
  · intro l h; simp [cx] at h
 
theorem alt_at : AtCore cx (G altT) altEnv altSt w0.f :=
  ⟨alt_cov,alt_typ,alt_tab,by rw [w0_fact]; exact More.none rfl⟩

theorem alt_mem : Mem S altT altSt := by
  constructor
  · rfl
  · decide
  · rfl
  · intro o b h
    rcases alt_obj_cases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Fits.int (.inl rfl)
    · exact Fits.none rfl
    · exact Fits.none rfl
  · exact alt_typed.node
  · intro o b h ht; contradiction

theorem alt_live : Live S (G altT) 0 altEnv altSt [] := by
  refine ⟨?_,?_,?_⟩
  · constructor
    · refine ⟨alt_mem,?_,?_,?_⟩
      · intro x o h
        obtain ⟨rfl,rfl⟩ := alt_lookup h
        exact ⟨by decide,rfl,rfl⟩
      · intro n h; change n < 0 at h; omega
      · intro p a h; contradiction
    · decide
    · decide
    · intro x d r h; exact h.elim
    · intro x o h; obtain ⟨rfl,rfl⟩ := alt_lookup h; decide
    · intro p a h; contradiction
    · rfl
    · intro x o h ty
      obtain ⟨rfl,rfl⟩ := alt_lookup h
      change (Got.ok Val.none : Got Val) ≠ Got.ok Val.junk; intro bad; cases bad
    · rfl
  · intro x y o _ _ hx hy
    obtain ⟨rfl,rfl⟩ := alt_lookup hx
    obtain ⟨rfl,_⟩ := alt_lookup hy
    rfl
  · intro x o _ _ h
    obtain ⟨rfl,rfl⟩ := alt_lookup h
    exact ⟨{val := .none},rfl,rfl⟩

theorem alt_masked : LiveMaskedCore B.M.S (B.M.cx 0) (G altT) 0 altEnv altSt (B.M.F 0 0)
    (B.M.pending 0 0) (B.M.dead 0 0) :=
  ⟨alt_at,alt_live,fun _ h => by cases h⟩

#print axioms alt_typed
#print axioms alt_at
#print axioms alt_live
#print axioms alt_masked
theorem alt_arena : ¬ NoLiveArenaAt altSt 1 := by
  intro h
  have e := h 2 {val := .none,arena := some 256} rfl rfl
  cases e

def stopRest : Rest := fun _ _ => .stop

theorem stop_ok : B.inv.does stopRest := by intro t st h; exact True.intro

theorem literal_prepare_fact (w : W) :
    (defPrepare cx 0 false [.num (.lit 1)] cx (reset w 0)).2.f = w.f := by
  rfl

theorem def_site_impossible (w : W) (site : OrdinaryDefSite B pr stopRest 0 0 altEnv altSt (G altT) w) :
    False := by
  have hf : site.fn = mainFun := Option.some.inj (site.hf.symm.trans main_machine)
  have he : site.e = mainEvents[0] := by
    have h := site.he
    rw [hf] at h
    exact (Option.some.inj h).symm
  have hw := site.hw
  rw [he] at hw
  change Do.def_ 0 .same [.num (.lit 1)] = Do.def_ site.x site.how site.ps at hw
  injection hw with hx how ps
  have assign := site.assign
  rw [← hx, ← how, ← ps] at assign
  have hf' : (defPrepare (B.M.cx 0) 0 ((B.M.cx 0).f.evs.getD 0 default).extra
      [.num (.lit 1)] (B.M.cx 0) (reset w 0)).2.f = w0.f := by
    change (defPrepare cx 0 false [.num (.lit 1)] cx (reset w 0)).2.f = w0.f
    rw [literal_prepare_fact]
    exact site.fact
  have at' : AtCore (B.M.cx 0) (G altT) altEnv altSt
      (defPrepare (B.M.cx 0) 0 ((B.M.cx 0).f.evs.getD 0 default).extra
        [.num (.lit 1)] (B.M.cx 0) (reset w 0)).2.f := hf'.symm ▸ alt_at
  have contract := assign (G altT) [.int 1] (.int 1) altSt (Grown.refl _) rfl rfl at' alt_live
  exact alt_arena (contract.arena 1 rfl)

theorem mini_contracts_not_inhabited : ¬ FLocalContracts B pr := by
  intro h
  obtain ⟨w,⟨site⟩⟩ := h.def_ stopRest stop_ok 0 0 altEnv altSt (G altT) (by simp [B]) rfl alt_masked
  cases site with
  | ordinaryDef s => exact def_site_impossible w s
  | closureDef s =>
    have hf : s.fn = mainFun := Option.some.inj (s.hf.symm.trans main_machine)
    have he := s.he
    rw [hf] at he
    have ee : s.e = mainEvents[0] := (Option.some.inj he).symm
    have hw := s.hw
    rw [ee] at hw
    simp [mainEvents] at hw
  | markDef s =>
    have hf : s.fn = mainFun := Option.some.inj (s.hf.symm.trans main_machine)
    have he := s.he
    rw [hf] at he
    have ee : s.e = mainEvents[0] := (Option.some.inj he).symm
    have hw := s.hw
    rw [ee] at hw
    simp [mainEvents] at hw
  | freshNodeDef s =>
    have hf : s.fn = mainFun := Option.some.inj (s.hf.symm.trans main_machine)
    have he := s.he
    rw [hf] at he
    have ee : s.e = mainEvents[0] := (Option.some.inj he).symm
    have hw := s.hw
    rw [ee] at hw
    simp [mainEvents] at hw
  | existingNodeDef s =>
    have hf : s.fn = mainFun := Option.some.inj (s.hf.symm.trans main_machine)
    have he := s.he
    rw [hf] at he
    have ee : s.e = mainEvents[0] := (Option.some.inj he).symm
    have hw := s.hw
    rw [ee] at hw
    simp [mainEvents] at hw

#print axioms literal_prepare_fact
#print axioms def_site_impossible
#print axioms mini_contracts_not_inhabited
theorem entry_obj {orc : List Nat} {o : Nat} {b : Obj} (h : (entrySt orc).objs[o]? = some b) :
    o = 0 ∧ b = {val := .int 0} := by
  cases o with
  | zero => simp [entrySt] at h; exact ⟨rfl,h.symm⟩
  | succ o => simp [entrySt] at h

theorem entry_lies {orc : List Nat} {l : Loc} {v : Val}
    (h : Lies (G entryT) [] (entrySt orc) l v) : v = .int 0 := by
  cases l with
  | out x d => simp [Lies,G] at h
  | _ =>
    obtain ⟨o,b,_,hb,_,rfl⟩ := h
    obtain ⟨rfl,rfl⟩ := entry_obj hb
    rfl

theorem entry_cov (orc : List Nat) : Cov (G entryT) [] (entrySt orc) w0.f := by
  rw [w0_fact]
  constructor
  · intro x o h; simp at h
  · intro x h; cases x <;> simp at h
  · intro x o b ho; simp at ho
  · intro x d v hot lies; simp [Lies,G] at lies
  · intro l n v k a s hlo hp hm
    rw [entry_lies hp] at hm
    simp [Val.owned] at hm
  · refine ⟨⟨START,[],[],[],[]⟩,by simp,rfl,?_,?_⟩
    · intro l v _ _ h r hr; rw [entry_lies h] at hr; simp [refs] at hr
    · intro l x v _ h _ r hr; rw [entry_lies h] at hr; simp [refs] at hr
  · intro l v a _ _ h r hr; rw [entry_lies h] at hr; simp [refs] at hr
  · simp
  · intro l v n _ h _ _ r hr; rw [entry_lies h] at hr; simp [refs] at hr
  · refine ⟨fun _ => 0,?_,by simp [Num.Holds]⟩
    constructor
    · intro x n h
      obtain ⟨o,b,ho,_⟩ := Ku.Cover.var_ok [] (entrySt orc) h
      simp at ho
    · intro x o w wr i n b node h
      obtain ⟨o',b',ho,_⟩ := Ku.Cover.var_ok [] (entrySt orc) h
      simp at ho
  · exact Or.inl rfl
  · trivial

theorem entry_typed (orc : List Nat) : Typed S entryT (entrySt orc) := by
  constructor
  · intro o b h; obtain ⟨rfl,rfl⟩ := entry_obj h; exact Or.inr (Fits.int (.inl rfl))
  · intro o b h; obtain ⟨rfl,rfl⟩ := entry_obj h; decide
  · intro o b h ht; contradiction

theorem entry_typ (orc : List Nat) : TypCore cx (G entryT) [] (entrySt orc) := by
  constructor
  · intro x; cases x <;> rfl
  · rfl
  · intros; trivial
  · rfl
  · exact entry_typed orc
  · intro x o h; simp at h
  · intro n hn; simp [G] at hn
  · exact ⟨{val := .int 0},rfl,rfl⟩
  · intro n hn; simp [G] at hn
  · intro o h; contradiction
  · intro n hn; simp [G] at hn
  · intro x d r hp h; exact h.elim

theorem entry_tab (orc : List Nat) : Tab cx (G entryT) [] (entrySt orc) := by
  constructor
  · intro n v h r hr; rw [entry_lies h] at hr; simp [refs] at hr
  · intro v h r hr; rw [entry_lies h] at hr; simp [refs] at hr
  · intro n l h; cases n <;> simp [cx] at h
  · intro l h; simp [cx] at h

theorem entry_at (orc : List Nat) : AtCore cx (G entryT) [] (entrySt orc) w0.f :=
  ⟨entry_cov orc,entry_typ orc,entry_tab orc,by rw [w0_fact]; exact More.none rfl⟩

theorem entry_mem (orc : List Nat) : Mem S entryT (entrySt orc) := by
  constructor
  · rfl
  · decide
  · rfl
  · intro o b h; obtain ⟨rfl,rfl⟩ := entry_obj h; exact Fits.int (.inl rfl)
  · exact (entry_typed orc).node
  · intro o b h ht; contradiction

theorem entry_live (orc : List Nat) : Live S (G entryT) 0 [] (entrySt orc) [] := by
  refine ⟨?_,?_,?_⟩
  · constructor
    · refine ⟨entry_mem orc,?_,?_,?_⟩
      · intro x o h; simp at h
      · intro n h; change n < 0 at h; omega
      · intro p a h; contradiction
    · decide
    · decide
    · intro x d r h; exact h.elim
    · intro x o h; simp at h
    · intro p a h; contradiction
    · rfl
    · intro x o h; simp at h
    · rfl
  · intro x y o _ _ hx hy; simp at hx
  · intro x o _ _ h; simp at h

theorem entry_masked (orc : List Nat) :
    LiveMaskedCore B.M.S (B.M.cx 0) (G entryT) 0 [] (entrySt orc) (B.M.F 0 0)
    (B.M.pending 0 0) (B.M.dead 0 0) :=
  ⟨entry_at orc,entry_live orc,fun _ h => by cases h⟩

theorem entry_event_pre (orc : List Nat) : B.inv.Pre (.ev 0 0 []) (entrySt orc) :=
  ⟨by simp [B],G entryT,entry_masked orc⟩

theorem mini_callStep : Theorems.call pr B.inv := by
  intro rest n ih k args vars st hp
  cases k with
  | zero =>
    cases args with
    | nil =>
      cases vars with
      | nil =>
        obtain ⟨orc,rfl⟩ := hp
        have h := ih (.ev 0 0 []) (entrySt orc) (entry_event_pre orc)
        change (match (rest (.ev 0 0 []) (entrySt orc)).bind (fun (v,s) => .ok (v,{s with asked := none})) with
          | .bad _ => False | .stop => True | .ok (v,s) => True)
        cases he : rest (.ev 0 0 []) (entrySt orc) with
        | bad why =>
          rw [he] at h
          exact h
        | stop => trivial
        | ok pair => cases pair; trivial
      | cons a r => exact hp.elim
    | cons a r => exact hp.elim
  | succ k => exact hp.elim

theorem mini_cleanStep : Theorems.clean pr B.inv := by
  intro rest n ih st
  constructor
  · intro l hp; exact hp.elim
  · intro l ρ hp
    cases l with
    | nil => rfl
    | cons x r => exact hp.elim

theorem mini_there : Theorems.there pr B.inv := by
  intro k i ρ st hp
  obtain ⟨hk,g,h⟩ := hp
  have hk0 : k = 0 := by simpa [B] using hk
  subst k
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
    by_cases e0 : i = 0
    · exact .inl e0
    by_cases e1 : i = 1
    · exact .inr (.inl e1)
    by_cases e2 : i = 2
    · exact .inr (.inr e2)
    have a : AtCore cx g ρ st (F 0 i) := h.1
    have eq : F 0 i = {vs := #[]} := by simp [F,e0,e1,e2]
    obtain ⟨m,hm,_⟩ := a.cov.made
    rw [eq] at hm
    simp at hm
  rcases hi with rfl | rfl | rfl <;> decide

#print axioms mini_there
#print axioms entry_masked
#print axioms entry_event_pre
#print axioms mini_callStep
#print axioms mini_cleanStep
#eval (w0.f.vs.map (·.has), w1.f.vs.map (·.has), w2.f.vs.map (·.has))
#eval (w0.f.nums, w1.f.nums, w2.f.nums)
#eval (goes cx 2 w2).1.errs
#print axioms entry_initial

end Ku.Event.Revised.Witness
