import Ku.GCallUse
/-! # G 5: what the judge knows where a function begins

`Judge.begins`, as a fold (`begins_eq`), and what it says of each variable. -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Where a parameter of this type leads. -/
def startLoans (D : Defs) (t : Ty) (x : Nat) : List Loan := (if views D t then [loan (.out x 1) (writes D t)] else []) ++ (if shares D t then [loan .node true] else [])
def startVF (c : Cx) (x : Nat) : VF := { has := .full, loans := startLoans c.D (c.f.types.getD x .void) x, codes := ((c.t.gets.getD c.me []).lookup x).getD [] }
/-- Behind it there may be a mark that one who is called changes. -/
def roomy (c : Cx) (x : Nat) : Bool := c.D.some_ (fun | .lent u true | .slice u true => marky c.D u | _ => false) Defs.deep (c.f.types.getD x .void)
def behindMark (c : Cx) (f : Fact) (x : Nat) : Fact :=
  let t := c.f.types.getD x .void
  if fns c.D t then { f with marks := ⟨BEHIND x, [], [], [], [x]⟩ :: f.marks }
  else if roomy c x then { f with marks := ⟨BEHIND x, [], [], [], [x]⟩ :: f.marks } else f
def ownMark (c : Cx) (f : Fact) (x : Nat) : Fact :=
  let t := c.f.types.getD x .void
  if marky c.D t && (deref t).isNone then { f with marks := ⟨x, [], [], [], [x]⟩ :: f.marks } else f
def startStep (c : Cx) (f : Fact) (x : Nat) : Fact := ownMark c (behindMark c { f with vs := f.vs.setIfInBounds x (startVF c x) } x) x
def startNum (c : Cx) (f : Fact) (x : Nat) : Fact :=
  let full := fullOf c.f.types
  let given := match c.t.given.getD c.me none with | some l => (l.lookup x).getD none | none => none
  [Num.Key.var x, .len x].foldl (fun f k => match full k with | some a => { f with nums := { f.nums with span := (k, given.getD a) :: f.nums.span } } | none => f) f
def start0 (c : Cx) : Fact := { vs := Array.replicate c.f.types.size {}, marks := [⟨START, [], [], [], []⟩] }
theorem id_for {α β : Type} {g : α → β → Id (ForInStep β)} {f : β → α → β} (h : ∀ a b, g a b = ForInStep.yield (f b a)) : ∀ (l : List α) (b : β), (forIn l b g : Id β) = l.foldl f b
  | [], _ => rfl
  | a :: l, b => by
    rw [List.forIn_cons, h]
    exact id_for h l _
theorem id_for2 {α β : Type} {g k : α → β → Id (ForInStep β)} {f f' : β → α → β} (h : ∀ a b, g a b = ForInStep.yield (f b a)) (h' : ∀ a b, k a b = ForInStep.yield (f' b a)) (l l' : List α) (b : β) :
    (forIn l (forIn l' b k : Id β) g : Id β) = l.foldl f (l'.foldl f' b) := by
  rw [id_for h' l' b]; exact id_for h l _
theorem begins_eq (c : Cx) : begins c = (c.f.params ++ c.f.caught).foldl (startStep c) (if c.nums then c.f.params.foldl (startNum c) (start0 c) else start0 c) := by
  have one : ∀ (f : Fact) x, (if fns c.D (c.f.types.getD x .void) then
        (if marky c.D (c.f.types.getD x .void) && (deref (c.f.types.getD x .void)).isNone then pure (ForInStep.yield { f with vs := f.vs.setIfInBounds x (startVF c x), marks := ⟨x, [], [], [], [x]⟩ :: ⟨BEHIND x, [], [], [], [x]⟩ :: f.marks })
          else pure (ForInStep.yield { f with vs := f.vs.setIfInBounds x (startVF c x), marks := ⟨BEHIND x, [], [], [], [x]⟩ :: f.marks }))
      else if roomy c x then
        (if marky c.D (c.f.types.getD x .void) && (deref (c.f.types.getD x .void)).isNone then pure (ForInStep.yield { f with vs := f.vs.setIfInBounds x (startVF c x), marks := ⟨x, [], [], [], [x]⟩ :: ⟨BEHIND x, [], [], [], [x]⟩ :: f.marks })
          else pure (ForInStep.yield { f with vs := f.vs.setIfInBounds x (startVF c x), marks := ⟨BEHIND x, [], [], [], [x]⟩ :: f.marks }))
      else
        (if marky c.D (c.f.types.getD x .void) && (deref (c.f.types.getD x .void)).isNone then pure (ForInStep.yield { f with vs := f.vs.setIfInBounds x (startVF c x), marks := ⟨x, [], [], [], [x]⟩ :: f.marks })
          else pure (ForInStep.yield { f with vs := f.vs.setIfInBounds x (startVF c x) })) : Id (ForInStep Fact)) = ForInStep.yield (startStep c f x) := by
    intro f x
    unfold startStep behindMark ownMark
    dsimp only
    cases fns c.D (c.f.types.getD x .void) <;> cases roomy c x <;> cases marky c.D (c.f.types.getD x .void) && (deref (c.f.types.getD x .void)).isNone <;> rfl
  unfold begins
  cases h : c.nums
  · exact id_for (f := startStep c) (fun x f => one f x) _ _
  · refine id_for2 (f := startStep c) (f' := startNum c) (fun x f => one f x) (fun x f => ?_) _ _ _
    · unfold startNum
      simp only [List.forIn_cons, List.forIn_nil, List.foldl]
      cases fullOf c.f.types (Num.Key.var x) <;> cases fullOf c.f.types (Num.Key.len x) <;> rfl
/-- What it says of variables: of those that it gets, and of no other. -/
structure Starts (c : Cx) (l : List Nat) (f : Fact) : Prop where
  size : f.vs.size = c.f.types.size
  vs : ∀ x, f.vs.getD x {} = if x ∈ l ∧ x < c.f.types.size then startVF c x else {}
  rest : f.outs = [] ∧ f.flags = [] ∧ f.stale = [] ∧ f.more = none ∧ f.old = false ∧ f.renew = [] ∧ f.fresh = [] ∧ f.asked = none
  start : ⟨START, [], [], [], []⟩ ∈ f.marks
  marks : ∀ m ∈ f.marks, m.arenas = [] ∧ m.young = [] ∧ m.sure = []
theorem start0_starts (c : Cx) : Starts c [] (start0 c) := by
  refine ⟨by simp [start0], fun x => ?_, by simp [start0], by simp [start0], by simp [start0]⟩
  simp only [start0, List.not_mem_nil, false_and, ite_false, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl
theorem Starts.num (h : Starts c l f) (x : Nat) : Starts c l (startNum c f x) := by
  unfold startNum
  dsimp only [List.foldl]
  cases fullOf c.f.types (Num.Key.var x) <;> cases fullOf c.f.types (Num.Key.len x) <;> exact ⟨h.size, h.vs, h.rest, h.start, h.marks⟩
theorem Starts.step (h : Starts c l f) (x : Nat) : Starts c (l ++ [x]) (startStep c f x) := by
  have vs : ∀ y, (f.vs.setIfInBounds x (startVF c x)).getD y {} = if y ∈ l ++ [x] ∧ y < c.f.types.size then startVF c y else {} := by
    intro y
    have h1 := h.vs y
    simp only [Array.getD_eq_getD_getElem?] at h1 ⊢
    rw [Array.getElem?_setIfInBounds]
    by_cases e : x = y
    · subst e
      by_cases lt : x < c.f.types.size
      · simp [h.size, lt]
      · simp [h.size, lt]
    · simp only [e, ite_false, h1]
      have : y ≠ x := fun h => e h.symm
      simp [this]
  have base : Starts c (l ++ [x]) { f with vs := f.vs.setIfInBounds x (startVF c x) } := ⟨by simp [h.size], vs, h.rest, h.start, h.marks⟩
  have more : ∀ {f' : Fact} v o, Starts c (l ++ [x]) f' → Starts c (l ++ [x]) { f' with marks := ⟨v, [], [], [], o⟩ :: f'.marks } := fun v o k => ⟨k.size, k.vs, k.rest, List.mem_cons_of_mem _ k.start, fun m hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨rfl, rfl, rfl⟩
    · exact k.marks m hm⟩
  have mid : Starts c (l ++ [x]) (behindMark c { f with vs := f.vs.setIfInBounds x (startVF c x) } x) := by
    unfold behindMark
    dsimp only
    split
    · exact more _ _ base
    · split
      · exact more _ _ base
      · exact base
  unfold startStep ownMark
  dsimp only
  split
  · exact more _ _ mid
  · exact mid
/-- **What the judge knows where a function begins.** -/
theorem begins_starts (c : Cx) : Starts c (c.f.params ++ c.f.caught) (begins c) := by
  rw [begins_eq]
  have num : ∀ (l : List Nat) f, Starts c [] f → Starts c [] (l.foldl (startNum c) f) := by
    intro l; induction l with
    | nil => exact fun _ h => h
    | cons x l ih => exact fun f h => ih _ (h.num x)
  have all : ∀ (l k : List Nat) f, Starts c k f → Starts c (k ++ l) (l.foldl (startStep c) f) := by
    intro l; induction l with
    | nil => exact fun k f h => by simpa using h
    | cons x l ih => exact fun k f h => by simpa using ih (k ++ [x]) _ (h.step x)
  have := all (c.f.params ++ c.f.caught) [] (if c.nums then c.f.params.foldl (startNum c) (start0 c) else start0 c) (by split; exact num _ _ (start0_starts c); exact start0_starts c)
  simpa using this
#print axioms begins_starts
end Ku.G
