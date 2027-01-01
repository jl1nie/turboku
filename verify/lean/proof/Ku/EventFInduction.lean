import Ku.EventGuard
import Ku.EventPastMask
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

/-! What the sites of all events have the same is in the structures here. `SiteBase`: which event it is. `SiteStep`: what I shows of the fact
of the next event, where neither has a node in the making. `SiteOn` and `SiteBind`: of the edge that is taken, with the names as they were, or after
some lead elsewhere. What a site says itself is about its own event. -/

/-- Event `i` of function `k`, in the program and in the form that the judge has of it. -/
structure SiteBase (B : ScopedBoundary) (pr : Prog) (k i : Nat) (w : W) where
  fn : Fun
  e : Ev
  fact : w.f = B.M.F k i
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone

/-- An event before and after which no node is in the making. -/
structure SiteStep (B : ScopedBoundary) (pr : Prog) (k i : Nat) (w : W) extends SiteBase B pr k i w where
  pending : B.M.pending k i = none
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

/-- An event after which the names lead where they led. -/
structure SiteOn (B : ScopedBoundary) (pr : Prog) (k i : Nat) (ρ : Env) (w : W) extends SiteStep B pr k i w where
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e

/-- An event after which some name may lead elsewhere. -/
structure SiteBind (B : ScopedBoundary) (pr : Prog) (k i : Nat) (w : W) extends SiteStep B pr k i w where
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : ∀ ρ, CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : ∀ ρ, CoreSelectedRule (B.M.cx k) i w ρ e

theorem SiteBase.at_of {B : ScopedBoundary} {pr : Prog} {k i : Nat} {w : W} {g : Call} {ρ : Env} {st : St} (site : SiteBase B pr k i w)
    (pending : B.M.pending k i = none)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i)) : AtCore (B.M.cx k) g ρ st w.f := by
  rw [site.fact]
  have ha := h.1
  rw [pending] at ha
  exact ha

theorem SiteStep.at_ {B : ScopedBoundary} {pr : Prog} {k i : Nat} {w : W} {g : Call} {ρ : Env} {st : St} (site : SiteStep B pr k i w)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i)) : AtCore (B.M.cx k) g ρ st w.f :=
  site.at_of site.pending h

theorem SiteStep.edge {B : ScopedBoundary} {pr : Prog} {rest : Rest} {k i : Nat} {w : W} {g : Call} {ρ0 ρ : Env} (site : SiteStep B pr k i w)
    (ih : (B.near ρ0).does rest) (ent : B.entry k g ρ0) (scope : k ∈ B.scope) : CoreEdgeRule B.M.toForm rest k i w g ρ :=
  scoped_core_edge ih ent scope site.facts site.next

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

end Ku.Event.Revised
