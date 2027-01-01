import Ku.Logic
import Ku.Keep

namespace Ku.Cover
open Ku.Base Ku.Judge

/-- A proposed invariant over *every* From witness would rule out
arbitrary unrelated nodes whenever a deep firm out is in past.
From's firm branch does not describe a particular actual reference.
This is why the caller contract must distinguish actual reachability
or refine the firm branch; the theorem assumes neither is already done. -/
theorem past_all_from_firm_conflict {c : Cx} {g : Call} {ρ : Env} {x d o : Nat}
    (recorded : Loc.out x d ∈ c.said.past)
    (firm : g.firm x) (depth : 2 ≤ d)
    (node : (g.T o).node = true)
    (contract : ∀ y e r, Loc.out y e ∈ c.said.past →
      From g ρ (.out y e) r → (g.T r.o).node = false) : False := by
  let q : Ref := ⟨o, [], false, none, 0, false⟩
  have qplain : Plain g.S.D (g.T o).ty q := by
    intro e he
    rcases he with h | h
    · subst e; simp [q, marksOf]
    · simp [q] at h
  have qfirm : Firm g q := ⟨Or.inr (Or.inr node), qplain⟩
  have qfrom : From g ρ (.out x d) q := Or.inr ⟨firm, depth, qfirm⟩
  have no := contract x d q recorded qfrom
  simp [q, node] at no

/-- The fixed call-entry obligation for references explicitly represented
by outs. It talks about object identity, not the current contents. No ban
on storing a newly allocated node through an out is imposed here. The
firm fallback needs its own actual-entry reachability witness in G. -/
def EntryPast (c : Cx) (g : Call) : Prop :=
  ∀ x d r, Loc.out x d ∈ c.said.past → g.outs x d r →
    (g.T r.o).node = false

theorem EntryPast.nonnode {c : Cx} {g : Call} {st : St}
    (h : EntryPast c g) (typed : Typed g.S g.T st)
    (hp : Loc.out x d ∈ c.said.past) (ho : g.outs x d r) :
    ¬ OfNode st r := by
  rintro ⟨b,hb,hn⟩
  have e := (typed.node _ _ hb).mpr hn
  rw [h x d r hp ho] at e
  contradiction

theorem EntryPast.grow {c : Cx} {g : Call} {U : Objs}
    (h : EntryPast c g) (hl : Objs.le g.T U)
    (bound : ∀ x d r, g.outs x d r → r.o < g.T.n) :
    EntryPast c {g with T := U} := by
  intro x d r hp ho
  change (U r.o).node = false
  rw [hl.2 _ (bound x d r ho)]
  exact h x d r hp ho

/-- This is the exact body of the inner past loop in calls, after as_
has translated the callee's location to a caller loan. -/
def pastMapped (c : Cx) (a : Loan) : Prop :=
  a.loc ≠ .node ∧
    ((match a.loc with | .var x => c.f.mine.getD x true | _ => false) = false →
      a.loc ∈ c.said.past)

theorem tri_past_mapped {c : Cx} {F : Fact → Prop} (a : Loan) (name : String) :
    Tri c (fun w => F w.f) (do
      if a.loc == .node then
        err s!"R5 {name} lets an arena begin again, and then uses a node that it gets"
      else if !(← mine a.loc) then
        tell fun u => { u with past := un u.past [a.loc] })
      (fun _ w => F w.f ∧ pastMapped c a) := by
  refine tri_ite (fun h => tri_err) fun hn => ?_
  have key : a.loc ≠ .node := by simpa using hn
  have mine_eq : ∀ w : W, (mine a.loc c) w =
      ((match a.loc with | .var x => c.f.mine.getD x true | _ => false),w) := by
    cases e : a.loc <;> intro w <;> first | rfl | (simp only [m,e]; rfl)
  let b := match a.loc with | .var x => c.f.mine.getD x true | _ => false
  have H : Tri c (fun w => F w.f) (if !b then tell fun u => {u with past := un u.past [a.loc]} else pure ())
      (fun _ w => F w.f ∧ pastMapped c a) := by
    refine tri_ite (fun _ => ?_) fun h => ?_
    · exact tri_tell (fun s => past_add s a.loc) fun w hw hu =>
        ⟨hw,key,fun _ => hu.past _ (past_added _ _)⟩
    · exact tri_pure fun w hw => ⟨hw,key,fun hb => by
        change b = false at hb
        simp [hb] at h⟩
  have E (w : W) : ((do if !(← mine a.loc) then tell fun u => {u with past := un u.past [a.loc]} : J Unit) c) w =
        ((if !b then tell fun u => {u with past := un u.past [a.loc]} else pure () : J Unit) c) w := by
    show (((if !((mine a.loc c w).1) then tell fun u => {u with past := un u.past [a.loc]} else pure () : J Unit) c) (mine a.loc c w).2) = _
    rw [mine_eq]
  exact ⟨fun w he => H.mono w (by rw [E] at he; exact he),
    fun w hp he => by rw [E] at he ⊢; exact H.spec w hp he⟩

/-- The inner loop of calls checks every mapped loan, not merely one
chosen representative. -/
theorem tri_past_mapped_all {c : Cx} {F : Fact → Prop}
    (ls : List Loan) (name : String) :
    Tri c (fun w => F w.f) (do
      for a in ls do
        if a.loc == .node then
          err s!"R5 {name} lets an arena begin again, and then uses a node that it gets"
        else if !(← mine a.loc) then
          tell fun u => {u with past := un u.past [a.loc]})
      (fun _ w => F w.f ∧ ∀ a ∈ ls, pastMapped c a) := by
  apply tri_each
  intro a ha b
  refine tri_ite (fun _ => tri_bind (tri_err (Q := fun _ _ => False)) fun _ => tri_pure fun _ h => h.elim) fun hn => ?_
  have key : a.loc ≠ .node := by simpa using hn
  let m := match a.loc with | .var x => c.f.mine.getD x true | _ => false
  have mine_eq : ∀ w : W, (mine a.loc c) w = (m,w) := by
    cases e : a.loc <;> intro w <;> first | rfl | (simp only [m,e]; rfl)
  have H : Tri c (fun w => F w.f)
      (if !m then do
        tell fun u => {u with past := un u.past [a.loc]}
        pure (.yield PUnit.unit : ForInStep PUnit)
      else pure (.yield PUnit.unit)) (fun s w => F w.f ∧ pastMapped c a ∧ ∃ z, s = .yield z) := by
    refine tri_ite (fun _ => ?_) fun h => ?_
    · refine tri_bind (tri_tell (fun s => past_add s a.loc) (P := fun w => F w.f) (Q := fun _ w => F w.f ∧ pastMapped c a) fun w hw hu => ?_) fun _ => ?_
      · exact ⟨hw,key,fun _ => hu.past _ (past_added _ _)⟩
      · exact tri_pure fun _ h => ⟨h.1,h.2,_,rfl⟩
    · exact tri_pure fun w hw => ⟨hw, ⟨key,fun hb => by change m = false at hb; simp [hb] at h⟩,_,rfl⟩
  have E (w : W) : ((do
      if !(← mine a.loc) then
        tell fun u => {u with past := un u.past [a.loc]}
        pure (.yield PUnit.unit : ForInStep PUnit)
      else pure (.yield PUnit.unit) : J (ForInStep PUnit)) c) w =
      ((if !m then do
        tell fun u => {u with past := un u.past [a.loc]}
        pure (.yield PUnit.unit : ForInStep PUnit)
      else pure (.yield PUnit.unit) : J (ForInStep PUnit)) c) w := by
    show (((if !((mine a.loc c w).1) then do tell fun u => {u with past := un u.past [a.loc]}; pure (.yield PUnit.unit : ForInStep PUnit) else pure (.yield PUnit.unit) : J (ForInStep PUnit)) c) (mine a.loc c w).2) = _
    rw [mine_eq]
  exact ⟨fun w he => H.mono w (by rw [E] at he; exact he),
    fun w hp he => by rw [E] at he ⊢; exact H.spec w hp he⟩

/-- An origin actually represented in the call's entry map. This excludes
the arbitrary Firm alternative only for out; the broader From remains
available for normal post-entry writes and their abstract loans. -/
def EntryFrom (g : Call) (ρ : Env) (l : Loc) (r : Ref) : Prop :=
  match l with
  | .out x d => g.outs x d r
  | _ => From g ρ l r

/-- A path into an actual entry origin cannot change the object number.
The caller's translated past check plus ordinary non-node roots is
enough for such an origin. We explicitly do not claim this for From's
unrestricted firm alternative. -/
theorem mapped_entry_nonnode {c : Cx} {g : Call} {ρ : Env}
    {a : Loan} {r k : Ref} (h : pastMapped c a)
    (entry : EntryPast c g) (origin : EntryFrom g ρ a.loc k)
    (same : k.o = r.o)
    (vars : ∀ x o, ρ.lookup x = some o → (g.T o).node = false)
    (glob : ∀ o, o < g.globs → (g.T o).node = false)
    (text : ∀ o, (g.T o).text = true → (g.T o).node = false) :
    (g.T r.o).node = false := by
  rw [← same]
  cases e : a.loc with
  | var x =>
    rw [e] at origin
    exact vars _ _ origin.1
  | glob n =>
    rw [e] at origin
    exact glob _ (origin.1 ▸ origin.2.1)
  | out x d =>
    rw [e] at origin
    have hp : a.loc ∈ c.said.past := h.2 (by rw [e])
    rw [e] at hp
    exact entry x d k hp origin
  | node => exact (h.1 e).elim
  | text =>
    rw [e] at origin
    exact text _ origin.1
  | raw =>
    rw [e] at origin
    exact origin.elim

/-- The object-level formulation consumed by the call-path translation
lemma: Is for an out is an actual outs witness, not arbitrary Firm.
This is the implication G needs after it establishes the matching Is. -/
theorem mapped_is_nonnode {c : Cx} {g : Call} {ρ : Env} {st : St}
    {a : Loan} {o : Nat} (h : pastMapped c a)
    (entry : EntryPast c g) (origin : Is g ρ st a.loc o)
    (vars : ∀ x o, ρ.lookup x = some o → (g.T o).node = false)
    (glob : ∀ o, o < g.globs → (g.T o).node = false)
    (text : ∀ o, (g.T o).text = true → (g.T o).node = false) :
    (g.T o).node = false := by
  cases e : a.loc with
  | var x =>
    rw [e] at origin
    exact vars _ _ origin
  | glob n =>
    rw [e] at origin
    exact glob _ (origin.1 ▸ origin.2)
  | out x d =>
    rw [e] at origin
    obtain ⟨k,hk,rfl⟩ := origin
    have hp : a.loc ∈ c.said.past := h.2 (by rw [e])
    rw [e] at hp
    exact entry x d k hp hk
  | node => exact (h.1 e).elim
  | text =>
    rw [e] at origin
    exact text _ origin
  | raw =>
    rw [e] at origin
    exact origin.elim

/-- An arbitrary translated list that actually covers every callee entry
location establishes the non-node contract for those objects. This uses
the per-loan results of tri_past_mapped_all. The coverage theorem itself
is the remaining call-path translation proof. -/
theorem mapped_entry_contract {c : Cx} {g : Call} {ρ : Env} {st : St}
    {P : Nat → Prop} {ls : List Loan}
    (checks : ∀ a ∈ ls, pastMapped c a)
    (cover : ∀ o, P o → ∃ a ∈ ls, Is g ρ st a.loc o)
    (entry : EntryPast c g)
    (vars : ∀ x o, ρ.lookup x = some o → (g.T o).node = false)
    (glob : ∀ o, o < g.globs → (g.T o).node = false)
    (text : ∀ o, (g.T o).text = true → (g.T o).node = false) :
    ∀ o, P o → (g.T o).node = false := by
  intro o ho
  obtain ⟨a,ha,hi⟩ := cover o ho
  exact mapped_is_nonnode (checks a ha) entry hi vars glob text

#print axioms mapped_entry_contract
#print axioms mapped_is_nonnode
#print axioms mapped_entry_nonnode
#print axioms tri_past_mapped_all
#print axioms tri_past_mapped
#print axioms EntryPast.nonnode
#print axioms EntryPast.grow
#print axioms past_all_from_firm_conflict
end Ku.Cover
