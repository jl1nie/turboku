import Ku.First
import Ku.EventFInductionAll

/-! # `first_right`, and what it still takes for granted

`Calls` is what G chooses: what is true of a call from its first event to its last, and what comes back from it. `Left` is the list of the
work that is left: each field says who shows it. What is shown here already is not in it. -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

/-- What G chooses. -/
structure Calls where
  /-- what is so when a call of function `k` is over -/
  Ret : Nat → Call → Val → St → Prop
  ret : ∀ {k g g' v st}, Grown g g' → Ret k g' v st → Ret k g v st
  /-- what is so before and after a call, and before and after something is cleaned up -/
  other : Theorems.Inv
  /-- what is so of a call from its first event on -/
  entry : Nat → Call → Env → Prop
  grow : ∀ {k g g' ρ}, Grown g g' → entry k g ρ → entry k g' ρ
  /-- what is so of every run, by a proof of its own -/
  also : Rest → Prop

section
variable (p : Loaded) (C : Cert) (G : Calls)

def M : MaskForm :=
  { S := S p, cx := cx p C, F := fact C, dead := dead C, Ret := G.Ret, ret := G.ret, pending := fun _ _ => none }

/-- The boundary of F for this program: every event is looked at with what the judge found there. -/
def B : ScopedBoundary where
  M := M p C G
  scope := functionScope p
  other := G.other
  entry := G.entry
  grow := G.grow
  bound := bound C
  lit := lit C
  also := G.also

/-- Somebody gets to event `i` of function `k`, in this program. -/
structure Reached (k i : Nat) : Prop where
  fun_ : k ∈ functionScope p
  lt : i < (fn p k).evs.size
  known : ((fc C k).facts.getD i none).isSome = true

/-- What the judge knows behind the event. -/
def after (k i : Nat) : W := judgeAfter (cx p C k) i (at_ C k i)

/-- **What is left to show**, for a program in the scope that the judge takes. -/
structure Left : Prop where
  -- **G: calls and cleaning up**
  /-- cleaning up nothing does nothing, by what was chosen for it -/
  quiet : Quiet (B p C G)
  /-- what is so from the first event on speaks of the names of others only -/
  env : ∀ {k f g ρ ρ'}, (pr p C).funs[k]? = some f → (∀ x, x ∉ f.mine → ρ'.lookup x = ρ.lookup x) → G.entry k g ρ → G.entry k g ρ'
  /-- `also` speaks of calls and of cleaning up, not of where an event goes on -/
  alsoSame : ∀ {r r' : Rest}, (∀ t s, (∀ k i ρ, t ≠ .ev k i ρ) → r t s = r' t s) → G.also r → G.also r'
  runs : ∀ n, G.also (Base.run (pr p C) n)
  /-- `main` can begin -/
  start : ∀ orc, G.other.Pre (.call (main p) [] []) { objs := (pr p C).globs.map fun v => { val := v }, orc := orc }
  callStep : (B p C G).KeepsCall (pr p C)
  cleanStep : (B p C G).KeepsClean (pr p C)
  /-- what the judge has cleaned up behind an event is cleaned up as it says -/
  clean : ∀ rest, (B p C G).inv.does rest → G.also rest → ∀ k i ρ st g w, Reached p C k i → G.entry k g ρ →
    CoreCleanRule (S p) (cx p C k) k rest g ρ st w (mev p C k i).gone (dead C k i)
  -- **I: numbers and ways**
  /-- each number that a condition asks for is there -/
  guard : ∀ k i, Reached p C k i → ∀ ρ, CoreGuardRule (cx p C k) ρ (mev p C k i) (after p C k i).f
  /-- the way that is taken is one that the judge goes on with, and what it knows there is so -/
  selected : ∀ k i, Reached p C k i → (∀ q, (mev p C k i).what ≠ .tag q) → ∀ ρ, CoreSelectedRule (cx p C k) i (at_ C k i) ρ (mev p C k i)
  -- **The events: what their sites ask for beside that (F has a theorem for each of them)**
  begin_ : EventSites (B p C G) (pr p C) .begin_ (BeginSite (B p C G) (pr p C))
  def_ : EventSites (B p C G) (pr p C) .def_ (DefSite (B p C G) (pr p C))
  put : EventSites (B p C G) (pr p C) .put (PutSite (B p C G) (pr p C))
  swap : EventSites (B p C G) (pr p C) .swap (SwapSite (B p C G) (pr p C))
  fill : EventSites (B p C G) (pr p C) .fill (FillSite (B p C G) (pr p C))
  look : EventSites (B p C G) (pr p C) .look (LookSite (B p C G) (pr p C))
  aim : EventSites (B p C G) (pr p C) .aim (AimSite (B p C G) (pr p C))
  tag : EventSites (B p C G) (pr p C) .tag (TagSite (B p C G) (pr p C))
  change : EventSites (B p C G) (pr p C) .change (ChangeSite (B p C G) (pr p C))
  check : EventSites (B p C G) (pr p C) .check (CheckSite (B p C G) (pr p C))
  size : EventSites (B p C G) (pr p C) .size (SizeSite (B p C G) (pr p C))
  open_ : EventSites (B p C G) (pr p C) .open_ (OpenSite (B p C G) (pr p C))
  call : EventSites (B p C G) (pr p C) .call (CallSite (B p C G) (pr p C))
  drop : EventSites (B p C G) (pr p C) .drop (DropSite (B p C G) (pr p C))
  ends : EndSites (B p C G) (pr p C)
  ret : EventSites (B p C G) (pr p C) .ret (RetSite (B p C G) (pr p C))

end

/-! ## What `accepts` says -/
section
variable {p : Loaded} {C : Cert} {G : Calls}

theorem fun_ok (h : accepts p C = true) {k : Nat} (hk : k ∈ functionScope p) : k < p.fs.size ∧ funOk p C k = true := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact h.2 k hk

theorem main_in (h : accepts p C = true) : main p ∈ functionScope p ∧ (fn p (main p)).params = [] := by
  simp only [accepts,Bool.and_eq_true,List.contains_iff_mem,List.isEmpty_iff,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.2,h.1.1.2⟩

theorem pr_fn {k : Nat} (h : k < p.fs.size) : (pr p C).funs[k]? = some (mfun p C k) := by
  simp [pr,h]

theorem ev_at {k i : Nat} (h : i < (fn p k).evs.size) : (mfun p C k).evs[i]? = some (mev p C k i) := by
  simp [mfun,h]

theorem ev_lt {k i : Nat} {e : Base.Ev} (h : (mfun p C k).evs[i]? = some e) : i < (fn p k).evs.size ∧ e = mev p C k i := by
  have hi : i < (fn p k).evs.size := by have := (List.getElem?_eq_some_iff.mp h).1; simpa [mfun] using this
  rw [ev_at hi] at h; cases h; exact ⟨hi,rfl⟩

theorem event_ok (h : accepts p C = true) {k i : Nat} (r : Reached p C k i) :
    Ok (cx p C k) (goes (cx p C k) i (at_ C k i)).1 ∧ waysOk p C k i = true ∧ tablesOk p C k i = true ∧
      evShapeExtended (S p) k (mev p C k i).what = none := by
  have f := (fun_ok h r.fun_).2
  simp only [funOk,Bool.and_eq_true,List.all_eq_true,List.mem_range] at f
  have e := f.2 i r.lt
  simp only [eventOk,r.known,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at e
  exact ⟨e.2.1.1.1,e.2.1.1.2,e.2.1.2,e.2.2⟩

/-- `goes` ends with what is known behind the event. -/
theorem goes_after (c : Cx) (i : Nat) (w : W) : (goes c i w).1 = judgeAfter c i w := by
  unfold goes judgeAfter; dsimp only; split <;> rfl

theorem after_ok (h : accepts p C = true) {k i : Nat} (r : Reached p C k i) : Ok (cx p C k) (after p C k i) := by
  have := (event_ok h r).1; rwa [goes_after] at this

/-- An event is reached if what was found there is true of somebody. -/
theorem reached (h : accepts p C = true) {k i : Nat} {g : Call} {ρ : Env} {st : St} (hk : k ∈ functionScope p)
    (live : LiveMaskedCore (B p C G).M.S ((B p C G).M.cx k) g k ρ st ((B p C G).M.F k i) ((B p C G).M.pending k i) ((B p C G).M.dead k i)) :
    Reached p C k i := by
  have a : AtCore (cx p C k) g ρ st (fact C k i) := live.1
  obtain ⟨m,hm,_⟩ := a.cov.made
  have f := (fun_ok h hk).2
  simp only [funOk,Bool.and_eq_true,beq_iff_eq] at f
  cases e : (fc C k).facts.getD i none with
  | none => simp [fact,e] at hm
  | some f0 =>
    refine ⟨hk,?_,by rw [e]; rfl⟩
    have : i < (fc C k).facts.size := by
      by_cases hi : i < (fc C k).facts.size
      · exact hi
      · simp [Array.getD,hi] at e
    rw [f.1.1.2] at this; exact this

theorem names_ok (h : accepts p C = true) {k i t : Nat} (hk : k ∈ functionScope p) (hi : i < (fn p k).evs.size) (ht : t ∈ (mev p C k i).to) :
    (∀ x ∈ deadAfter (mev p C k i).what (dead C k i), x ∈ dead C k t) ∧
    (∀ x ∈ bound C k t, x ∈ bound C k i ∨ x ∈ Ku.Event.Revised.binds (mev p C k i).what) ∧
    ∀ x n, lit C k t = some (x,n) → (mev p C k i).what = .def_ x .same [.num (.lit n)] ∧ (mev p C k i).gone = [] ∧ (mev p C k i).by_ = .any := by
  have f := (fun_ok h hk).2
  simp only [funOk,Bool.and_eq_true,List.all_eq_true,List.mem_range] at f
  have n := f.2 i hi
  simp only [eventOk,Bool.and_eq_true] at n
  have n := n.1
  simp only [namesOk,List.all_eq_true] at n
  have n := n t ht
  simp only [Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at n
  refine ⟨n.1.1,n.1.2,fun x m hl => ?_⟩
  have q := n.2
  rw [hl] at q
  simp only [Bool.and_eq_true,List.isEmpty_iff] at q
  obtain ⟨⟨q1,q2⟩,q3⟩ := q
  split at q3
  · rename_i hw
    simp only [Bool.and_eq_true,beq_iff_eq] at q3
    obtain ⟨rfl,rfl⟩ := q3
    exact ⟨hw,q1,isAny_eq q2⟩
  · cases q3

/-! ## What all sites have the same -/

/-- The judge's fact at the next event is no more than what it knows behind this one. -/
theorem facts_ok (h : accepts p C = true) {k i : Nat} (r : Reached p C k i) : MaskEdgeFacts (B p C G).M k i (at_ C k i) := by
  intro t f hm
  have w := (event_ok h r).2.1
  simp only [waysOk,List.all_eq_true] at w
  have w := w (t,f) hm
  simp only [Bool.and_eq_true,beq_iff_eq] at w
  exact ⟨w.1.2,w.2,fun _ hx => by cases hx⟩

def siteBase (h : accepts p C = true) {k i : Nat} (r : Reached p C k i) : SiteBase (B p C G) (pr p C) k i (at_ C k i) where
  fn := mfun p C k
  e := mev p C k i
  fact := rfl
  hf := pr_fn (fun_ok h r.fun_).1
  he := ev_at r.lt
  gone := rfl

def siteStep (h : accepts p C = true) {k i : Nat} (r : Reached p C k i) : SiteStep (B p C G) (pr p C) k i (at_ C k i) where
  toSiteBase := siteBase h r
  pending := rfl
  facts := facts_ok h r
  next := fun _ _ _ => rfl

theorem dead_edges (h : accepts p C = true) {k i : Nat} (r : Reached p C k i) :
    DeadEdges (B p C G).M.toForm k (mev p C k i) (deadAfter (mev p C k i).what (dead C k i)) :=
  fun _ ht x hx => (names_ok h r.fun_ r.lt ht).1 x hx

/-- Nothing begins there. -/
def noBegin : Do → Bool | .begin_ .. => false | _ => true

theorem dead_edges' (h : accepts p C = true) {k i : Nat} (r : Reached p C k i) (nb : noBegin (mev p C k i).what = true) :
    DeadEdges (B p C G).M.toForm k (mev p C k i) (dead C k i) :=
  fun t ht x hx => dead_edges (G := G) h r t ht x (by
    unfold deadAfter
    refine List.mem_append_left _ ?_
    split
    · rename_i e; rw [e] at nb; cases nb
    · exact hx)

def siteOn (h : accepts p C = true) (l : Left p C G) {k i : Nat} (r : Reached p C k i) (no : ∀ q, (mev p C k i).what ≠ .tag q) (nb : noBegin (mev p C k i).what = true) (ρ : Env) :
    SiteOn (B p C G) (pr p C) k i ρ (at_ C k i) where
  toSiteStep := siteStep h r
  dead := dead_edges' h r nb
  guard := l.guard k i r ρ
  selected := l.selected k i r no ρ

def siteBind (h : accepts p C = true) (l : Left p C G) {k i : Nat} (r : Reached p C k i) (no : ∀ q, (mev p C k i).what ≠ .tag q) (nb : noBegin (mev p C k i).what = true) :
    SiteBind (B p C G) (pr p C) k i (at_ C k i) where
  toSiteStep := siteStep h r
  dead := dead_edges' h r nb
  guard := l.guard k i r
  selected := l.selected k i r no

/-! ## Steps that are shown -/

theorem steady (h : accepts p C = true)
    (env : ∀ {k f g ρ ρ'}, (pr p C).funs[k]? = some f → (∀ x, x ∉ f.mine → ρ'.lookup x = ρ.lookup x) → G.entry k g ρ → G.entry k g ρ') (quiet : Quiet (B p C G))
    (same : ∀ {r r' : Rest}, (∀ t s, (∀ k i ρ, t ≠ .ev k i ρ) → r t s = r' t s) → G.also r → G.also r') : Steady (B p C G) (pr p C) where
  env := env
  bound := by
    intro k i f e t x hk hf he ht hx
    rw [pr_fn (fun_ok h hk).1] at hf; cases hf
    obtain ⟨hi,rfl⟩ := ev_lt he
    exact (names_ok h hk hi ht).2.1 x hx
  lit := by
    intro k i f e t x n hk hf he ht hx
    rw [pr_fn (fun_ok h hk).1] at hf; cases hf
    obtain ⟨hi,rfl⟩ := ev_lt he
    exact (names_ok h hk hi ht).2.2 x n hx
  quiet := quiet
  also := same

theorem there (h : accepts p C = true) : Theorems.there (pr p C) (B p C G).inv := by
  intro k i ρ st hp
  obtain ⟨hk,_,g,live,_⟩ := hp
  have r := reached h hk live
  unfold Theorems.what
  rw [pr_fn (fun_ok h hk).1]
  simp [ev_at r.lt]

/-- The event that has this name. -/
theorem what_ev (h : accepts p C = true) {k i : Nat} {m : Theorems.Name} (hk : k ∈ functionScope p) (hm : Theorems.what (pr p C) k i = some m) :
    Theorems.Do.name (mev p C k i).what = m := by
  unfold Theorems.what at hm
  rw [pr_fn (fun_ok h hk).1] at hm
  cases he : (mfun p C k).evs[i]? with
  | none => simp [he] at hm
  | some e => obtain ⟨_,rfl⟩ := ev_lt he; simpa [he] using hm

theorem control_after {k i : Nat} (c : plainControl (mev p C k i).what = true) :
    after p C k i = ((cleanJ (mev p C k i).gone (cx p C k)) (reset (at_ C k i) i)).2 := by
  have j : ∀ d, (mev p C k i).what = d → ((cx p C k).f.evs.getD i default).what = d := fun _ h => h
  cases hw : (mev p C k i).what <;> simp [plainControl,hw] at c
  · exact join_after (j _ hw) rfl
  · exact either_after (j _ hw) rfl
  · exact head_after (j _ hw) rfl
  · exact out_after (j _ hw) rfl
  · exact point_after (j _ hw) rfl

theorem control_sites (h : accepts p C = true) (l : Left p C G) : ControlSites (B p C G) (pr p C) := by
  intro rest ih also k i ρ st g m hk hm hc live ent names
  have r := reached h hk live
  have hn := what_ev h hk hm
  have c : plainControl (mev p C k i).what = true := by
    subst hn; cases hw : (mev p C k i).what <;> rw [hw] at hc <;> first | rfl | cases hc
  exact ⟨_,⟨{
    toSiteOn := siteOn h l r (fun q hq => by rw [hq] at c; cases c) (by revert c; generalize (mev p C k i).what = e; cases e <;> intro c <;> first | rfl | cases c) ρ
    control := c
    matching := rfl
    ok := by have := after_ok h r; rwa [control_after c] at this
    clean := l.clean rest ih also k i ρ st g _ r ent }⟩⟩

theorem contracts (h : accepts p C = true) (l : Left p C G) : FLocalContracts (B p C G) (pr p C) where
  steady := steady h l.env l.quiet l.alsoSame
  runs := l.runs
  sites := control_sites h l
  there := there h
  callStep := l.callStep
  cleanStep := l.cleanStep
  begin_ := l.begin_
  def_ := l.def_
  put := l.put
  swap := l.swap
  fill := l.fill
  look := l.look
  aim := l.aim
  tag := l.tag
  change := l.change
  check := l.check
  size := l.size
  open_ := l.open_
  call := l.call
  drop := l.drop
  ends := l.ends
  ret := l.ret

end

/-- **A program in the scope that the judge takes does not break**: whatever numbers nobody knows turn out to be, and for every number of steps. -/
theorem first_right {p : Loaded} {C : Cert} (takes : accepts p C = true) (scope : Scope p = true) {G : Calls}
    (left : Scope p = true → accepts p C = true → Left p C G) : Right (pr p C) (main p) :=
  f_scoped_right (contracts takes (left scope takes)) (left scope takes).start

#print axioms first_right

end Ku.First
