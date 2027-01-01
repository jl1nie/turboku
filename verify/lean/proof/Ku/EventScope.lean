import Ku.EventShapeMakeExtended
import Ku.Load
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- This is exactly the seed set of Judge.solve's local runs computation:
main/tests and codes in the initial global values. -/
def scopeRoots (p : Loaded) : List Nat :=
  (List.range p.fs.size).filter (fun k =>
    let f := p.fs.getD k default
    f.name == "main" || f.name.startsWith "t_") ++ p.globs.toList.flatMap (·.codes)

/-- Same syntactic successors as Judge.solve: calls, closures, owner
destructors, and functions named by parts of a def. -/
def scopeNames (p : Loaded) (k : Nat) : List Nat :=
  let f := p.fs.getD k default
  Judge.names p.D p.code f ++ f.evs.toList.flatMap fun e =>
    match e.what with
    | .def_ _ _ l => l.filterMap fun | .fn j => some j | _ => none
    | _ => []

/-- Finite saturation; an executable closedness check below guarantees
that we have not silently truncated the search. Only existing indices
are inserted, like Judge.solve. -/
def scopeGrow (n : Nat) (next : Nat → List Nat) (xs : List Nat) : List Nat :=
  (xs ++ xs.flatMap next).filter (· < n) |>.eraseDups

def scopeClose (n : Nat) (next : Nat → List Nat) : Nat → List Nat → List Nat
  | 0, xs => xs
  | fuel+1, xs => let ys := scopeGrow n next xs
    if ys == xs then xs else scopeClose n next fuel ys

def functionScope (p : Loaded) : List Nat :=
  scopeClose p.fs.size (scopeNames p) p.fs.size ((scopeRoots p).filter (· < p.fs.size) |>.eraseDups)

def eventScope (f : FunI) : List Nat :=
  scopeClose f.evs.size (fun i => (f.evs.getD i default).to) f.evs.size
    (if f.evs.isEmpty then [] else [0])

def closedScope (n : Nat) (roots : List Nat) (next : Nat → List Nat) (xs : List Nat) : Bool :=
  roots.all xs.contains && xs.all (fun i => i < n && (next i).all xs.contains)

theorem scope_root {n : Nat} {roots xs : List Nat} {next : Nat → List Nat}
    (h : closedScope n roots next xs = true) (hi : i ∈ roots) : i ∈ xs := by
  simp only [closedScope,Bool.and_eq_true,List.all_eq_true] at h
  simpa using h.1 i hi

theorem scope_edge {n : Nat} {roots xs : List Nat} {next : Nat → List Nat}
    (h : closedScope n roots next xs = true) (hi : i ∈ xs) (hj : j ∈ next i) : j ∈ xs := by
  simp only [closedScope,Bool.and_eq_true,List.all_eq_true] at h
  simpa using (h.2 i hi).2 j hj

theorem scope_bound {n : Nat} {roots xs : List Nat} {next : Nat → List Nat}
    (h : closedScope n roots next xs = true) (hi : i ∈ xs) : i < n := by
  simp only [closedScope,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact (h.2 i hi).1

inductive ScopeReach (roots : List Nat) (next : Nat → List Nat) : Nat → Prop where
  | root : i ∈ roots → ScopeReach roots next i
  | edge : ScopeReach roots next i → j ∈ next i → ScopeReach roots next j

theorem scope_reachable {n : Nat} {roots xs : List Nat} {next : Nat → List Nat}
    (h : closedScope n roots next xs = true) (hr : ScopeReach roots next i) : i ∈ xs := by
  induction hr with
  | root hm => exact scope_root h hm
  | edge _ hj ih => exact scope_edge h ih hj

theorem scopeGrow_reachable {n : Nat} {roots xs : List Nat} {next : Nat → List Nat}
    (h : ∀ i ∈ xs, ScopeReach roots next i) : ∀ i ∈ scopeGrow n next xs, ScopeReach roots next i := by
  intro i hi
  simp only [scopeGrow,List.mem_eraseDups,List.mem_filter,List.mem_append,List.mem_flatMap] at hi
  rcases hi.1 with hm | ⟨j,hj,hm⟩
  · exact h i hm
  · exact .edge (h j hj) hm

theorem scopeClose_reachable {n fuel : Nat} {roots xs : List Nat} {next : Nat → List Nat}
    (h : ∀ i ∈ xs, ScopeReach roots next i) : ∀ i ∈ scopeClose n next fuel xs, ScopeReach roots next i := by
  induction fuel generalizing xs with
  | zero => exact h
  | succ fuel ih =>
    rw [scopeClose]
    dsimp only
    intro i hi
    split at hi
    · exact h i hi
    · exact ih (scopeGrow_reachable h) i hi

/-- When closedness is checked, the computed set is exactly the least
set closed under the judge's syntactic graph (not a dynamic call
reachability claim; that requires G's provenance invariants). -/
theorem functionScope_exact {p : Loaded}
    (check : closedScope p.fs.size (scopeRoots p) (scopeNames p) (functionScope p) = true) :
    i ∈ functionScope p ↔ ScopeReach (scopeRoots p) (scopeNames p) i := by
  constructor
  · unfold functionScope
    apply scopeClose_reachable
    intro j hj
    exact .root (List.mem_filter.mp (List.mem_eraseDups.mp hj)).1
  · exact scope_reachable check

/-- An additional explicit machine-translation check: unlike the original
Judge set, this includes code parts in open and direct own destructor
identifiers. Failure is reported, never repaired by ignoring an edge. -/
def machineNamed : Do → List Nat
  | .call _ (.fn j) _ => [j]
  | .def_ _ how ps =>
    (match how with | .own j | .clo j _ => [j] | _ => []) ++
      ps.filterMap (fun | .fn j => some j | _ => none)
  | .open_ _ ns _ => ns.filterMap (fun (_,q) => match q with | .fn j => some j | _ => none)
  | _ => []

def scopeMachineNamed (p : Loaded) (k : Nat) : List Nat :=
  (p.fs.getD k default).evs.toList.flatMap fun e => machineNamed e.what

def functionScopeCheck (p : Loaded) (xs : List Nat) : Bool :=
  closedScope p.fs.size (scopeRoots p) (scopeNames p) xs &&
    xs.all (fun k => (scopeMachineNamed p k).all xs.contains)

theorem machine_named_in_scope {p : Loaded} {xs : List Nat} {k j : Nat} {e : Mean.Node}
    (check : functionScopeCheck p xs = true) (hk : k ∈ xs)
    (he : e ∈ (p.fs.getD k default).evs.toList) (hj : j ∈ machineNamed e.what) : j ∈ xs := by
  simp only [functionScopeCheck,Bool.and_eq_true,List.all_eq_true] at check
  have hm : j ∈ scopeMachineNamed p k := List.mem_flatMap.mpr ⟨e,he,hj⟩
  simpa using check.2 k hk j hm

/-- External bodies are *named* using the existing Library promises.
No predicate based on a pointer type or a module prefix exempts a
function. A body with prim=no is not thereby proved: the separate
actual-step contract is an explicit theorem hypothesis. -/
def scopePromise (f : FunI) : Option Promise :=
  (promises ++ rooms ++ through).find? (fun p => p.name == f.name)

def isExternalScope (f : FunI) : Bool := (scopePromise f).isSome

def ExternalStepContract (pr : Prog) (I : Theorems.Inv) (k : Nat) : Prop :=
  ∀ rest fuel args vars st, I.does rest → I.Pre (.call k args vars) st →
    Safe (step pr rest fuel (.call k args vars) st) (fun (v,s) => I.Post (.call k args vars) st v s)

/-- A reachable call must be checked, or discharge the named external
contract on the *actual machine step*, not merely on Promise.run.
Indirect calls and cleanup call reachability remain G obligations. -/
def ScopedCalls (p : Loaded) (pr : Prog) (I : Theorems.Inv)
    (xs : List Nat) : Prop :=
  ∀ k ∈ xs, isExternalScope (p.fs.getD k default) = true →
    ∃ promise, scopePromise (p.fs.getD k default) = some promise ∧ ExternalStepContract pr I k

def eventScopeCheck (f : FunI) : Bool :=
  closedScope f.evs.size (if f.evs.isEmpty then [] else [0])
    (fun i => (f.evs.getD i default).to) (eventScope f)

def scopedShapeCheck (p : Loaded) (S : World) (xs : List Nat) : Bool :=
  functionScopeCheck p xs && xs.all (fun k =>
    let f := p.fs.getD k default
    if isExternalScope f then true else
      f.prim == .no && !f.evs.isEmpty && eventScopeCheck f &&
        (eventScope f).all (fun i =>
          (evShapeExtended S k (Mean.machineWhat p.D f.types (f.evs.getD i default).what)).isNone))

theorem scoped_shape_event {p : Loaded} {S : World} {xs : List Nat} {k i : Nat}
    (check : scopedShapeCheck p S xs = true) (hk : k ∈ xs)
    (inside : isExternalScope (p.fs.getD k default) = false)
    (hi : i ∈ eventScope (p.fs.getD k default)) :
    evShapeExtended S k (Mean.machineWhat p.D (p.fs.getD k default).types
      ((p.fs.getD k default).evs.getD i default).what) = none := by
  simp only [scopedShapeCheck,Bool.and_eq_true,List.all_eq_true] at check
  have h := check.2 k hk
  simp only [inside,Bool.false_eq_true,ite_false,Bool.and_eq_true,List.all_eq_true] at h
  simpa using h.2 i hi

theorem event_scope_edge {f : FunI} {i j : Nat}
    (check : eventScopeCheck f = true) (hi : i ∈ eventScope f)
    (hj : j ∈ (f.evs.getD i default).to) : j ∈ eventScope f :=
  scope_edge check hi hj

-- The first external policy exempts only the ordinary-body arena.mark
-- by exact name. Existing primitive calls still require known Library
-- contracts and are not silently treated as verified ordinary bodies.
def externalByPolicy (bodyNames : List String) (f : FunI) : Bool :=
  isExternalScope f && (f.prim != .no || bodyNames.contains f.name)

def arenaMarkScope (f : FunI) : Bool := externalByPolicy ["arena.mark"] f

def scopedPolicyCheck (p : Loaded) (S : World) (xs : List Nat) (bodyNames : List String) : Bool :=
  functionScopeCheck p xs && xs.all (fun k =>
    let f := p.fs.getD k default
    if externalByPolicy bodyNames f then true else
      f.prim == .no && !f.evs.isEmpty && eventScopeCheck f &&
        (eventScope f).all (fun i =>
          (evShapeExtended S k (Mean.machineWhat p.D f.types (f.evs.getD i default).what)).isNone))

def ScopedPolicyCalls (p : Loaded) (pr : Prog) (I : Theorems.Inv)
    (xs : List Nat) (bodyNames : List String) : Prop :=
  ∀ k ∈ xs, externalByPolicy bodyNames (p.fs.getD k default) = true →
    ∃ promise, scopePromise (p.fs.getD k default) = some promise ∧ ExternalStepContract pr I k

theorem scoped_policy_event {p : Loaded} {S : World} {xs : List Nat} {k i : Nat}
    {bodyNames : List String}
    (check : scopedPolicyCheck p S xs bodyNames = true) (hk : k ∈ xs)
    (inside : externalByPolicy bodyNames (p.fs.getD k default) = false)
    (hi : i ∈ eventScope (p.fs.getD k default)) :
    evShapeExtended S k (Mean.machineWhat p.D (p.fs.getD k default).types
      ((p.fs.getD k default).evs.getD i default).what) = none := by
  simp only [scopedPolicyCheck,Bool.and_eq_true,List.all_eq_true] at check
  have h := check.2 k hk
  simp only [inside,Bool.false_eq_true,ite_false,Bool.and_eq_true,List.all_eq_true] at h
  simpa using h.2 i hi

/-- The named arena.mark call is a precise contract on the actual step
at its loaded function index. No general unsafe exemption is implied. -/
theorem scoped_arena_mark_contract {p : Loaded} {pr : Prog} {I : Theorems.Inv}
    {xs : List Nat} {k : Nat}
    (h : ScopedPolicyCalls p pr I xs ["arena.mark"]) (hk : k ∈ xs)
    (name : (p.fs.getD k default).name = "arena.mark") :
    ∃ promise, scopePromise (p.fs.getD k default) = some promise ∧
      promise.name = "arena.mark" ∧ ExternalStepContract pr I k := by
  have ext : externalByPolicy ["arena.mark"] (p.fs.getD k default) = true := by
    unfold externalByPolicy isExternalScope scopePromise
    rw [name]
    simp [promises]
  obtain ⟨promise,hp,hstep⟩ := h k hk ext
  have hname : promise.name = "arena.mark" := by
    simp only [scopePromise,name] at hp
    have some_ := List.find?_some hp
    simpa using some_
  exact ⟨promise,hp,hname,hstep⟩

def arenaMarkSpec : Promise :=
  { name := "arena.mark", sig := "pub unsafe fn mark(a: &mut Arena) -> Mark",
    bare := true, pre := [.outlives 0], out := .mark 0 }

theorem arena_mark_exact_spec {f : FunI} (h : f.name = "arena.mark") :
    scopePromise f = some arenaMarkSpec := by
  unfold scopePromise
  rw [h]
  rfl

-- This is the one named contract that permits the ordinary body of
-- arena.mark to be left outside F's checked Shape scope. G/H must put
-- the outlives/mark facts into the chosen I.Pre/I.Post. Neither the
-- definition nor the name is proof of the actual-body contract.
def ArenaMarkContract (p : Loaded) (pr : Prog) (I : Theorems.Inv) (k : Nat) : Prop :=
  scopePromise (p.fs.getD k default) = some arenaMarkSpec ∧ ExternalStepContract pr I k

theorem scoped_policy_arena_mark {p : Loaded} {pr : Prog} {I : Theorems.Inv}
    {xs : List Nat} {k : Nat}
    (h : ScopedPolicyCalls p pr I xs ["arena.mark"]) (hk : k ∈ xs)
    (name : (p.fs.getD k default).name = "arena.mark") :
    ArenaMarkContract p pr I k := by
  obtain ⟨_,_,_,step⟩ := scoped_arena_mark_contract h hk name
  exact ⟨arena_mark_exact_spec name,step⟩

#print axioms arena_mark_exact_spec
#print axioms scoped_policy_arena_mark
#print axioms scoped_policy_event
#print axioms scoped_arena_mark_contract
#print axioms scoped_shape_event
#print axioms event_scope_edge
#print axioms scopeGrow_reachable
#print axioms scopeClose_reachable
#print axioms functionScope_exact
#print axioms scope_root
#print axioms scope_edge
#print axioms scope_bound
#print axioms scope_reachable
#print axioms machine_named_in_scope
end Ku.Event.Revised
