import Ku.EventPastMask
import Ku.EventPastEnds
import Ku.EventPastDrop
import Ku.EventPastRet
import Ku.EventPastBegin
import Ku.EventScopeCall
import Ku.EventPastHead
import Ku.EventPastOut
import Ku.EventPastPoint
import Ku.EventGuard
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

/-- F uses the same masked boundary at every reachable event. G/H supply
the other Todo interfaces separately. Scope is a checked overapproximation
of functions reachable from the entry, not all library functions. -/
structure ScopedBoundary where
  M : MaskForm
  scope : List Nat
  other : Theorems.Inv
  /-- What is true of a call from its first event to its last: of its `Call` and of the names of others that it was given. G shows
  it once, where the function is entered (`ApartEntry` is such a one). -/
  entry : Nat → Call → Env → Prop
  grow : ∀ {k g g' ρ}, Grown g g' → entry k g ρ → entry k g' ρ
  /-- the names that stand for something at event `i`, whether or not there is a value in them -/
  bound : Nat → Nat → List Nat
  /-- the variable that the event before put this literal into (`Fact.lit`) -/
  lit : Nat → Nat → Option (Nat × Int)
  /-- What is known of every run of this program from a proof of its own (`Steady.also` and `FLocalContracts.runs`): that a call
  leaves the variables of its caller alone, for one. What a call returns to (`MaskForm.Ret`) speaks of the end of the call only
  and cannot say what was there when it began. -/
  also : Rest → Prop

/-- Cleaning up nothing does nothing, by the invariant that was chosen for it (of the machine this is true by definition). -/
structure Quiet (B : ScopedBoundary) : Prop where
  pre : ∀ ρ st, B.other.Pre (.vars [] ρ) st
  post : ∀ ρ st v s, B.other.Post (.vars [] ρ) st v s → s = st

/-- Why `entry`, `bound` and `lit` stay true from one event to the next. The last two are checks on the program alone. -/
structure Steady (B : ScopedBoundary) (pr : Prog) : Prop where
  env : ∀ {k fn g ρ ρ'}, pr.funs[k]? = some fn → (∀ x, x ∉ fn.mine → ρ'.lookup x = ρ.lookup x) → B.entry k g ρ → B.entry k g ρ'
  bound : ∀ {k i : Nat} {fn : Fun} {e : Base.Ev} {t x}, k ∈ B.scope → pr.funs[k]? = some fn → fn.evs[i]? = some e → t ∈ e.to → x ∈ B.bound k t →
    x ∈ B.bound k i ∨ x ∈ binds e.what
  lit : ∀ {k i : Nat} {fn : Fun} {e : Base.Ev} {t x n}, k ∈ B.scope → pr.funs[k]? = some fn → fn.evs[i]? = some e → t ∈ e.to → B.lit k t = some (x,n) →
    e.what = .def_ x .same [.num (.lit n)] ∧ e.gone = [] ∧ e.by_ = .any
  quiet : Quiet B
  /-- it speaks of calls and of cleaning up, not of where an event goes on -/
  also : ∀ {r r' : Rest}, (∀ t s, (∀ k i ρ, t ≠ .ev k i ρ) → r t s = r' t s) → B.also r → B.also r'

/-- What `bound` and `lit` say, here and now. -/
structure ScopedBoundary.Names (B : ScopedBoundary) (k i : Nat) (ρ : Env) (st : St) : Prop where
  bound : ∀ x, x ∈ B.bound k i → ∃ o, ρ.lookup x = some o
  lit : ∀ x n, B.lit k i = some (x,n) → ∀ v, st.var ρ x = .ok v → v = .int n

def ScopedBoundary.inv (B : ScopedBoundary) : Theorems.Inv where
  Pre := fun todo st => match todo with
    | .ev k i ρ => k ∈ B.scope ∧ B.Names k i ρ st ∧
        ∃ g, LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i) ∧ B.entry k g ρ
    | t => B.other.Pre t st
  Post := fun todo st v s => match todo with
    | .ev k i ρ => ∀ g, LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i) → B.entry k g ρ →
        B.M.Ret k g v s
    | t => B.other.Post t st v s

/-- The same inside one event that began with the names `ρ0`: what `bound` and `entry` say is settled by `EnvStep` and not
looked at again. -/
def ScopedBoundary.near (B : ScopedBoundary) (ρ0 : Env) : Theorems.Inv where
  Pre := fun todo st => match todo with
    | .ev k i ρ => k ∈ B.scope ∧
        ∃ g, LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i) ∧ B.entry k g ρ0
    | t => B.other.Pre t st
  Post := fun todo st v s => match todo with
    | .ev k i ρ => ∀ g, LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i) → B.entry k g ρ0 →
        B.M.Ret k g v s
    | t => B.other.Post t st v s

open Classical in
/-- The continuation of event `e` of function `k`, cut down to where `e` can go. -/
noncomputable def guard (rest : Rest) (k : Nat) (e : Base.Ev) (ρ : Env) : Rest := fun t st => match t with
  | .ev k' i' ρ' => if k' = k ∧ (∃ j : Nat, e.to[j]? = some i') ∧ EnvStep (binds e.what) ρ ρ' ∧ Fresh e ρ' st then rest (.ev k' i' ρ') st else .stop
  | t => rest t st

theorem Quiet.same {B : ScopedBoundary} (q : Quiet B) (ih : B.inv.does rest) (h : rest (.vars [] ρ) st = .ok (v,s)) : s = st := by
  have := ih (.vars [] ρ) st (q.pre ρ st)
  rw [h] at this
  exact q.post ρ st v s this

theorem guard_same {B : ScopedBoundary} (q : Quiet B) (ih : B.inv.does rest) (k : Nat) (e : Base.Ev) (ρ : Env) :
    SameNext rest (guard rest k e ρ) k e ρ := by
  refine ⟨fun t s h => ?_,fun _ _ _ _ h => q.same ih h,fun j t ρ' s hj he hn => ?_⟩
  · cases t with
    | ev k i ρ => exact absurd rfl (h k i ρ)
    | _ => rfl
  · simp only [guard]
    rw [ite_eq_left ⟨rfl,⟨j,hj⟩,he,hn⟩]

theorem guard_does {I : Theorems.Inv} (ih : I.does rest) (k : Nat) (e : Base.Ev) (ρ : Env) : I.does (guard rest k e ρ) := by
  intro t st h
  cases t with
  | ev k' i' ρ' =>
    by_cases hg : k' = k ∧ (∃ j : Nat, e.to[j]? = some i') ∧ EnvStep (binds e.what) ρ ρ' ∧ Fresh e ρ' st
    · obtain ⟨rfl,hg⟩ := hg; simp only [guard,hg,and_self,ite_true]; exact ih _ _ h
    · simp only [guard,hg,ite_false]
  | _ => exact ih _ _ h

theorem binds_mine {fn : Fun} {e : Base.Ev} {i : Nat} (he : fn.evs[i]? = some e) (hx : x ∈ binds e.what) : x ∈ fn.mine := by
  refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨e,List.mem_of_getElem? he,?_⟩))
  unfold binds at hx
  cases hw : e.what <;> rw [hw] at hx <;> first | exact hx | cases hx

theorem guard_near {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr) (ih : B.inv.does rest) (scope : k ∈ B.scope)
    {fn : Fun} {e : Base.Ev} (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e) (names : B.Names k i ρ st0) :
    (B.near ρ).does (guard rest k e ρ) := by
  intro t st h
  cases t with
  | ev k' i' ρ' =>
    by_cases hg : k' = k ∧ (∃ j : Nat, e.to[j]? = some i') ∧ EnvStep (binds e.what) ρ ρ' ∧ Fresh e ρ' st
    · simp only [guard,hg,and_self,ite_true]
      obtain ⟨rfl,⟨j,hj⟩,step,new⟩ := hg
      have back : ∀ g, B.entry k' g ρ → B.entry k' g ρ' := fun g =>
        steady.env hf fun x hx => step.same x fun hb => hx (binds_mine he hb)
      obtain ⟨_,g,live,ent⟩ := h
      have hh := ih (.ev k' i' ρ') st ⟨scope,⟨fun x hx => by
        rcases steady.bound scope hf he (List.mem_of_getElem? hj) hx with hx | hx
        · obtain ⟨o,ho⟩ := names.bound x hx; exact step.keep x o ho
        · exact step.bound x hx,
        fun x n hx => by
          obtain ⟨h1,h2,h3⟩ := steady.lit scope hf he (List.mem_of_getElem? hj) hx
          exact new x n h1 h2 h3⟩,g,live,back g ent⟩
      split at hh
      · exact hh
      · trivial
      · exact fun g h e => hh g h (back g e)
    · simp only [guard,hg,ite_false]
  | _ => exact ih _ _ h

/-- The actual Judge edge, not the next-state result, provides the fact
weakening. The smaller-fuel induction hypothesis supplies execution. -/
theorem scoped_mask_edge {B : ScopedBoundary} {rest : Rest} {k i : Nat} {w : W}
    {g : Call} {ρ : Env} (ih : (B.near ρ0).does rest) (ent : B.entry k g ρ0) (scope : k ∈ B.scope)
    (facts : MaskEdgeFacts B.M k i w) : MaskCoreEdgeRule B.M rest k i w g ρ := by
  intro g' s t f grown actual ⟨h,live,fresh⟩
  obtain ⟨size,weak,full⟩ := facts t f actual
  have ready : MaskedCore (B.M.cx k) g' ρ s (B.M.F k t) (B.M.pending k t) := by
    cases hm : B.M.pending k t with
    | none =>
      rw [hm] at h weak full
      exact masked_core_has (f' := B.M.F k t) h weak size full
    | some x =>
      rw [hm] at h weak full
      exact masked_core_has (f' := B.M.F k t) h weak size full
  have hready : LiveMaskedCore B.M.S (B.M.cx k) g' k ρ s (B.M.F k t) (B.M.pending k t) (B.M.dead k t) :=
    ⟨ready,live,fresh⟩
  have hp : (B.near ρ0).Pre (.ev k t ρ) s := ⟨scope,g',hready,B.grow grown ent⟩
  have hh := ih (.ev k t ρ) s hp
  unfold Safe
  split at hh <;> simp_all
  exact B.M.ret grown (hh g' hready (B.grow grown ent))

/-- Ordinary events can only use ordinary successor boundaries. A pending
edge must instead use the masked new/fill branch. -/
theorem scoped_core_edge {B : ScopedBoundary} {rest : Rest} {k i : Nat} {w : W}
    {g : Call} {ρ : Env} (ih : (B.near ρ0).does rest) (ent : B.entry k g ρ0) (scope : k ∈ B.scope)
    (facts : MaskEdgeFacts B.M k i w)
    (plan : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none) :
    CoreEdgeRule B.M.toForm rest k i w g ρ := by
  intro g' s t f grown actual h live
  apply scoped_mask_edge ih ent scope facts g' s t f grown actual
  rw [plan t f actual]
  exact ⟨h,live,fun _ h => by cases h⟩

/-- `Theorems.event`, for the runs that `also` is true of. -/
def ScopedBoundary.Keeps (B : ScopedBoundary) (pr : Prog) (m : Theorems.Name) : Prop :=
  ∀ f n, B.inv.does f → B.also f → ∀ k i ρ st, Theorems.what pr k i = some m → B.inv.Pre (.ev k i ρ) st →
    match step pr f n (.ev k i ρ) st with | .bad _ => False | .stop => True | .ok (v, st') => B.inv.Post (.ev k i ρ) st v st'

/-- `Theorems.call` and `Theorems.clean`, in the same way. -/
def ScopedBoundary.KeepsCall (B : ScopedBoundary) (pr : Prog) : Prop :=
  ∀ f n, B.inv.does f → B.also f → ∀ k args vars st, B.inv.Pre (.call k args vars) st →
    match step pr f n (.call k args vars) st with | .bad _ => False | .stop => True | .ok (v, st') => B.inv.Post (.call k args vars) st v st'
def ScopedBoundary.KeepsClean (B : ScopedBoundary) (pr : Prog) : Prop :=
  ∀ f n, B.inv.does f → B.also f → ∀ st, (∀ l, B.inv.Pre (.clean l) st →
      match step pr f n (.clean l) st with | .bad _ => False | .stop => True | .ok (v, st') => B.inv.Post (.clean l) st v st') ∧
    ∀ l ρ, B.inv.Pre (.vars l ρ) st → match step pr f n (.vars l ρ) st with | .bad _ => False | .stop => True | .ok (v, st') => B.inv.Post (.vars l ρ) st v st'

/-- What one event may take for granted: the boundary with the judge's fact, what is true of the call from its entry on, and
that the names of `bound` and `lit` stand for what they say. `g` is any call that fits, so that no world is chosen here. -/
def EventSites (B : ScopedBoundary) (pr : Prog) (m : Theorems.Name)
    (Site : Rest → Nat → Nat → Env → St → Call → W → Type) : Prop :=
  ∀ rest, B.inv.does rest → B.also rest → ∀ k i ρ st g,
    k ∈ B.scope → Theorems.what pr k i = some m →
    LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i) →
    B.entry k g ρ → B.Names k i ρ st →
    ∃ w, Nonempty (Site rest k i ρ st g w)

/-- A local theorem with named premises is lifted to Theorems.event.
This adapter handles all initial worlds separately and only wraps the
actual machine result; it does not assume the resulting Ret. -/
theorem site_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr) {m : Theorems.Name}
    {Site : Rest → Nat → Nat → Env → St → Call → W → Type}
    (sites : EventSites B pr m Site)
    (local_ : ∀ rest n k i ρ st g w, (B.near ρ).does rest → B.entry k g ρ → k ∈ B.scope →
      LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i) →
      Site rest k i ρ st g w →
      Safe (step pr rest n (.ev k i ρ) st) (fun (v,s) => B.M.Ret k g v s)) :
    B.Keeps pr m := by
  intro rest n ih also k i ρ st hm pre
  obtain ⟨scope,names,g,h,ent⟩ := pre
  obtain ⟨fn,e,hf,he⟩ : ∃ fn e, pr.funs[k]? = some fn ∧ fn.evs[i]? = some e := by
    unfold Theorems.what at hm
    cases hf : pr.funs[k]? with
    | none => simp [hf] at hm
    | some fn => cases he : fn.evs[i]? with
      | none => simp [hf,he] at hm
      | some e => exact ⟨fn,e,rfl,he⟩
  have safeFor : ∀ g, LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i)
      (B.M.pending k i) (B.M.dead k i) → B.entry k g ρ →
      Safe (step pr rest n (.ev k i ρ) st) (fun (v,s) => B.M.Ret k g v s) := by
    intro g h ent
    rw [step_same hf he (guard_same steady.quiet ih k e ρ)]
    obtain ⟨w,⟨site⟩⟩ := sites (guard rest k e ρ) (guard_does ih k e ρ)
      (steady.also (guard_same steady.quiet ih k e ρ).other also) k i ρ st g scope hm h ent names
    exact local_ _ n k i ρ st g w (guard_near steady ih scope hf he names) ent scope h site
  cases hs : step pr rest n (.ev k i ρ) st with
  | bad bad =>
    have hf := safeFor g h ent
    rw [hs] at hf
    exact hf
  | stop => trivial
  | ok out =>
    obtain ⟨v,s⟩ := out
    intro g h ent
    have hf := safeFor g h ent
    rw [hs] at hf
    exact hf

def plainControl : Do → Bool
  | .join | .either | .head | .out | .point => true
  | _ => false

/-- Actual machine row and actual Judge row, with I's local checks.
No hypothesis claiming the operational safety of this entire event. -/
structure ControlSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  control : plainControl e.what = true
  matching : ((B.M.cx k).f.evs.getD i default).what = e.what
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  ok : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k)) (reset w i)).2
  clean : CoreCleanRule B.M.S (B.M.cx k) k rest g ρ st (reset w i) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem control_event_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : ControlSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  have hc := site.control
  cases hw : site.e.what <;> simp [plainControl,hw] at hc
  case join =>
    exact event_join_core site.hf site.he hw (site.matching.trans hw) site.gone ha h.2.1
      site.ok site.clean site.dead site.guard site.selected edge
  case either =>
    exact event_either_core site.hf site.he hw (site.matching.trans hw) site.gone ha h.2.1
      site.ok site.clean site.dead site.guard site.selected edge
  case head =>
    exact event_head_core site.hf site.he hw (site.matching.trans hw) site.gone ha h.2.1
      site.ok site.clean site.dead site.guard site.selected edge
  case out =>
    exact event_out_core site.hf site.he hw (site.matching.trans hw) site.gone ha h.2.1
      site.ok site.clean site.dead site.guard site.selected edge
  case point =>
    exact event_point_core site.hf site.he hw (site.matching.trans hw) site.gone ha h.2.1
      site.ok site.clean site.dead site.guard site.selected edge

/-- The five control events are routed through their verified local
bodies. I/G/H provide individual site checks, not the final Safe result. -/
def controlName : Theorems.Name → Bool
  | .join | .either | .head | .out | .point => true
  | _ => false

def ControlSites (B : ScopedBoundary) (pr : Prog) : Prop :=
  ∀ rest, B.inv.does rest → B.also rest → ∀ k i ρ st g m,
    k ∈ B.scope → Theorems.what pr k i = some m → controlName m = true →
    LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i) →
    B.entry k g ρ → B.Names k i ρ st →
    ∃ w, Nonempty (ControlSite B pr rest k i ρ st g w)

theorem control_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : ControlSites B pr) {m : Theorems.Name} (control : controlName m = true) :
    B.Keeps pr m :=
  site_name_event steady (Site := ControlSite B pr)
    (fun rest ih also k i ρ st g scope hm h ent names => sites rest ih also k i ρ st g m scope hm control h ent names)
    fun _ _ _ _ _ _ _ _ ih ent scope h site => control_event_induction ih ent scope h site

def endName : Theorems.Name → Bool
  | .end_ | .turn | .fail => true
  | _ => false

structure EndSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  l : List Nat
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  matching : (e.what = .end_ l ∧ ((B.M.cx k).f.evs.getD i default).what = .end_ l) ∨
    (e.what = .turn l ∧ ((B.M.cx k).f.evs.getD i default).what = .turn l) ∨
    (e.what = .fail l ∧ ((B.M.cx k).f.evs.getD i default).what = .fail l)
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  ok : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k)) (reset w i)).2
  okEnd : Ok (B.M.cx k) (judgeAfter (B.M.cx k) i w)
  clean : CoreCleanRule B.M.S (B.M.cx k) k rest g ρ st (reset w i) e.gone (B.M.dead k i)
  rules : ∀ g' v s, Grown g g' → rest (.vars e.gone ρ) st = .ok (v,s) → AtCore (B.M.cx k) g' ρ s ((cleanJ e.gone (B.M.cx k)) (reset w i)).2.f → Live B.M.S g' k ρ s (B.M.dead k i) →
    EndRules (B.M.cx k) g' ρ l s ((cleanJ e.gone (B.M.cx k)) (reset w i)).2
  local_ : ∀ g', Grown g g' → EndLocal g' ρ l
  dead : DeadEdges B.M.toForm k e (B.M.dead k i ++ l)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem end_event_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : EndSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact event_ends_core site.hf site.he site.matching site.gone ha h.2.1 site.ok site.okEnd
    site.clean site.rules site.local_ site.dead site.guard site.selected edge

def EndSites (B : ScopedBoundary) (pr : Prog) : Prop :=
  ∀ rest, B.inv.does rest → B.also rest → ∀ k i ρ st g m,
    k ∈ B.scope → Theorems.what pr k i = some m → endName m = true →
    LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i) →
    B.entry k g ρ → B.Names k i ρ st →
    ∃ w, Nonempty (EndSite B pr rest k i ρ st g w)

theorem end_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EndSites B pr) {m : Theorems.Name} (end_ : endName m = true) :
    B.Keeps pr m :=
  site_name_event steady (Site := EndSite B pr)
    (fun rest ih also k i ρ st g scope hm h ent names => sites rest ih also k i ρ st g m scope hm end_ h ent names)
    fun _ _ _ _ _ _ _ _ ih ent scope h site => end_event_induction ih ent scope h site

structure DropSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .drop x
  hjNode : ((B.M.cx k).f.evs.getD i default).what = .drop x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  ok : Ok (B.M.cx k) ((Ku.Judge.clean x true (B.M.cx k)) (reset w i)).2
  hj : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k)) ((Ku.Judge.clean x true (B.M.cx k)) (reset w i)).2).2
  one : DropCoreRule B.M.S (B.M.cx k) k rest g ρ st (reset w i) x (B.M.dead k i)
  clean : ∀ g' s, CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ s ((Ku.Judge.clean x true (B.M.cx k)) (reset w i)).2 e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem drop_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .drop (DropSite B pr)) : B.Keeps pr .drop := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact event_drop_core (w := w) (w0 := reset w i) site.hf site.he site.hw ha h.2.1 rfl rfl site.hjNode site.gone
    site.ok site.hj site.one site.clean site.dead site.guard site.selected edge

structure RetSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Option Nat
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .ret x
  hj : ((B.M.cx k).f.evs.getD i default).what = .ret x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  handRule : ∀ y, x = some y → RetHandRule pr k (B.M.cx k) g ρ st (reset w i) y
  okClean : Ok (B.M.cx k) (retCleanW (B.M.cx k) (reset w i) x e.gone)
  okTail : Ok (B.M.cx k) (judgeAfter (B.M.cx k) i w)
  clean : ∀ v s, retHand pr k ρ st x = .ok (v,s) → RetCoreCleanRule B.M.S (B.M.cx k) k rest g ρ s (reset w i) x e.gone v (B.M.dead k i)
  post : ∀ g' v s0 z s, Grown g g' → retHand pr k ρ st x = .ok (v,s0) → rest (.vars e.gone ρ) s0 = .ok (z,s) → RetCoreFrameRule B.M.toForm k g' ρ s (reset w i) x e.gone fn.mine (B.M.dead k i) v

theorem ret_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .ret (RetSite B pr)) : B.Keeps pr .ret := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  exact event_ret_core site.hf site.he site.hw site.hj site.gone ha h.2.1
    site.handRule site.okClean site.okTail site.clean site.post

structure BeginSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  v : Val
  x : Nat
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .begin_ x v
  hj : ((B.M.cx k).f.evs.getD i default).what = .begin_ x v
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  init : v = beginValue g.S.D (g.S.ty k x)
  zeroCheck : (Mean.hasArray g.S.D (g.S.ty k x) && !Mean.unmade g.S.D Defs.deep (g.S.ty k x)) = true → zeroReady g.S.D Defs.deep (g.S.ty k x) = true
  world : g.S.ty k x = handTy (B.M.cx k) x
  mine : g.mine x = true
  hx : x < w.f.vs.size
  outs : NoVarOuts w.f
  oldAside : Aside (newVarG g k x) ρ st w.f
  ok : Ok (B.M.cx k) ((beginJ x v (B.M.cx k)) (reset w i)).2
  aside : Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) ((beginJ x v (B.M.cx k)) (reset w i)).2.f
  okClean : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k)) ((beginJ x v (B.M.cx k)) (reset w i)).2).2
  clean : CoreCleanRule B.M.S (B.M.cx k) k rest (newVarG g k x) (newEnv ρ st x) (newSt st v)
        ((beginJ x v (B.M.cx k)) (reset w i)).2 e.gone ((B.M.dead k i).filter (· != x))
  dead : DeadEdges B.M.toForm k e ((B.M.dead k i).filter (· != x))
  guard : CoreGuardRule (B.M.cx k) (newEnv ρ st x) e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w (newEnv ρ st x) e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem begin_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .begin_ (BeginSite B pr)) : B.Keeps pr .begin_ := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := newEnv ρ st site.x)
  exact event_begin_core site.hf site.he site.hw site.hj site.gone ha h.2.1
    site.init site.zeroCheck site.world site.mine site.hx site.outs site.oldAside site.ok site.aside
    site.okClean site.clean site.dead site.guard site.selected edge

structure CallSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  r : Nat
  f : Who
  args : List Nat
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .call r f args
  hj : ((B.M.cx k).f.evs.getD i default).what = .call r f args
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  world : g.S.ty k r = handTy (B.M.cx k) r
  okArgs : Ok (B.M.cx k) (argsRun (B.M.cx k) args (reset w i)).2
  argRules : ArgsLiveRules (B.M.cx k) g ρ (pr.solo k) args st (reset w i) []
  whoType : WhoReady (B.M.cx k) (argsRun (B.M.cx k) args (reset w i)).2 f
  callRule : ScopedCallCoreRule B.scope B.M.S (B.M.cx k) g k ρ st (reset w i) rest (pr.solo k) f args r (B.M.dead k i)
  scopeCheck : whoScopeCheck B.scope (argsRun (B.M.cx k) args (reset w i)).2 f = true
  frame : ∀ vs s j vars, args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s) →
        whoE s ρ f = .ok (j,vars) → CallFrameRule rest g ρ s j vs vars
  assign : ∀ g' vs s0 j vars v s, Grown g g' →
        args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s0) →
        whoE s0 ρ f = .ok (j,vars) → rest (.call j vs vars) s0 = .ok (v,s) →
        AtCore (B.M.cx k) g' ρ s (callCleared (B.M.cx k) (reset w i) f args).f →
        Live B.M.S g' k ρ s (B.M.dead k i) → Called (B.M.cx k) g' ρ s (reset w i) f args r v →
        AssignAfterContracts (B.M.cx k) g' k ρ s (callCleared (B.M.cx k) (reset w i) f args) r v
          (callG (B.M.cx k) (reset w i) f args)
  check : assignSiteCheck (B.M.cx k).f fn e (B.M.dead k i)
        (callCleared (B.M.cx k) (reset w i) f args).f = true ∧
        arenaNamesCheck (callCleared (B.M.cx k) (reset w i) f args).f = true
  ready : ∀ g' vs s0 j vars v s, Grown g g' →
        args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s0) →
        whoE s0 ρ f = .ok (j,vars) → rest (.call j vs vars) s0 = .ok (v,s) →
        AtCore (B.M.cx k) g' ρ s (callCleared (B.M.cx k) (reset w i) f args).f →
        Live B.M.S g' k ρ s (B.M.dead k i) → Called (B.M.cx k) g' ρ s (reset w i) f args r v →
        ScalarReady (g'.S.ty k r) v
  okGets : callComes (B.M.cx k) (reset w i) f args = true → Ok (B.M.cx k) (callStored (B.M.cx k) (reset w i) f args r)
  okClean : callComes (B.M.cx k) (reset w i) f args = true →
        Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (callStored (B.M.cx k) (reset w i) f args r)).2
  clean : ∀ g' s ρ', CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ' s
        (callStored (B.M.cx k) (reset w i) f args r) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : ∀ ρ', CoreGuardRule (B.M.cx k) ρ' e (judgeAfter (B.M.cx k) i w).f
  selected : ∀ ρ', CoreSelectedRule (B.M.cx k) i w ρ' e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem call_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .call (CallSite B pr)) : B.Keeps pr .call := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge : ∀ ρ', CoreEdgeRule B.M.toForm rest k i w g ρ' :=
    fun _ => scoped_core_edge ih ent scope site.facts site.next
  exact event_call_scoped_core site.hf site.he site.hw site.hj site.gone ha h.2.1
    site.world site.okArgs site.argRules site.whoType site.callRule site.scopeCheck site.frame
    site.assign site.check site.ready site.okGets site.okClean site.clean site.dead
    site.guard site.selected edge

#print axioms call_name_event
#print axioms begin_name_event
#print axioms site_name_event
#print axioms drop_name_event
#print axioms ret_name_event
#print axioms end_event_induction
#print axioms end_name_event
#print axioms control_name_event
#print axioms scoped_mask_edge
#print axioms scoped_core_edge
#print axioms control_event_induction
end Ku.Event.Revised
