import Ku.NumLink
import Ku.Lend
import Ku.Steps
import Ku.Theorems
import Ku.Kept
import Ku.EventSmall

/-! F: the local boundary between the judge and the machine.
The continuation is an induction hypothesis, not a proof that an arbitrary rest is safe.
Cleaning and the numerical branch/edge checks are named interfaces to the other parts. -/
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- As in Theorems.Inv.does, a stop is allowed, every bad is excluded. -/
def Safe (r : Base.Got α) (Q : α → Prop) : Prop :=
  match r with
  | .ok a => Q a
  | .stop => True
  | .bad _ => False

theorem Safe.bind {r : Base.Got α} {m : α → Base.Got β} {P : α → Prop}
    {Q : β → Prop} (h : Safe r P)
    (k : ∀ a, r = .ok a → P a → Safe (m a) Q) : Safe (r.bind m) Q := by
  cases r with
  | ok a => exact k a rfl h
  | bad w => exact h.elim
  | stop => trivial

theorem Safe.map {r : Base.Got α} {P Q : α → Prop}
    (h : Safe r P) (k : ∀ a, P a → Q a) : Safe r Q := by
  cases r with
  | ok a => exact k a h
  | bad w => exact h
  | stop => trivial

/-- A local state of the two machines. Type- and table-correctness are stated
separately because they are not consequences of Cov alone. -/
structure Before (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W) : Prop where
  cov : Cov g ρ st w.f
  typ : Typ c g ρ st
  tab : Ku.Cover.Tab c g ρ st

/-- The actual cleanup suffix of Judge.does when the event's gone list is fixed. -/
def cleanJ (l : List (Nat × Bool)) : J Unit := do
  modify fun w => { w with gone := l }
  l.forM fun (x, m) => Ku.Judge.clean x m
  modify fun w => { w with held := [] }

/-- G/H/I: the cleaning part (function calls/drop, arena and numerical facts).
This is deliberately only a statement for .vars, not for an event. -/
def CleanRule (c : Cx) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (w : W) (l : List (Nat × Bool)) : Prop :=
  Cov g ρ st w.f → Ok c ((cleanJ l c) w).2 →
    Safe (rest (.vars l ρ) st) fun (_, st') =>
      ∃ g', Cov g' ρ st' ((cleanJ l c) w).2.f

/-- I: numerical expressions used by a condition are well-formed and safe.
Only the .when selector needs this interface. -/
def GuardRule (ρ : Env) (st : St) (e : Ev) : Prop :=
  ∀ l all n, e.by_ = .when l all n → Ku.Cover.Out ρ st n

/-- The induction hypothesis for successor events, with the branch-specific
fact weakening/checks of I (cov_has at the edge). -/
def EdgeRule (rest : Rest) (k : Nat) (e : Ev) (g : Call)
    (ρ : Env) (f : Fact) (Q : Val × St → Prop) : Prop :=
  ∀ i ∈ e.to, ∀ s, Cov g ρ s f → Safe (rest (.ev k i ρ) s) Q

theorem go_cov {rest : Rest} {k i : Nat} {e : Ev} {g : Call}
    {ρ : Env} {st : St} {f : Fact} {Q : Val × St → Prop}
    (hc : Cov g ρ st f) (edge : EdgeRule rest k e g ρ f Q) :
    Safe (goE rest k ρ e st i) Q := by
  unfold goE
  split
  · rename_i j hj
    exact edge j (List.mem_of_getElem? hj) st hc
  · trivial

/-- Ordinary control-flow selection changes no memory. The tag selector is
handled separately because it reads the discriminant. -/
theorem on_cov {rest : Rest} {k : Nat} {e : Ev} {g : Call}
    {ρ : Env} {st : St} {f : Fact} {Q : Val × St → Prop}
    (hc : Cov g ρ st f) (edge : EdgeRule rest k e g ρ f Q)
    (guard : GuardRule ρ st e) (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (onE rest k e st ρ) Q := by
  have coin : ∀ i, Safe (goE rest k ρ e st.coin.2 i) Q :=
    fun _ => go_cov (same_coin.cov hc) edge
  unfold onE
  split
  · rename_i l all n hb
    dsimp only
    split
    · split
      · exact go_cov hc edge
      · split
        · exact coin _
        · have hn := guard l all n hb
          rcases hn with e0 | ⟨v, s, hs, he, _⟩
          · simp only [bind, e0, Got.bind]; trivial
          · rw [show n.eval st ρ = .ok (v, s) from he]
            exact go_cov (hs.cov hc) edge
    · exact go_cov hc edge
  · rename_i l p hb hw
    exact (notTag p hw).elim
  · split
    · trivial
    · split
      · exact go_cov hc edge
      · exact coin _

/-- The common suffix: prove the local operation, apply cleaning, and hand the
new Cov to the successor. The proof never asks the induction hypothesis about
the original event. -/
theorem done_cov {c : Cx} {rest : Rest} {k : Nat} {e : Ev} {g : Call}
    {ρ : Env} {st : St} {w : W} {Q : Val × St → Prop}
    (hc : Cov g ρ st w.f) (hj : Ok c ((cleanJ e.gone c) w).2)
    (clean : CleanRule c rest g ρ st w e.gone)
    (guard : ∀ s, GuardRule ρ s e)
    (edge : ∀ g', EdgeRule rest k e g' ρ ((cleanJ e.gone c) w).2.f Q)
    (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (doneE rest k e st ρ) Q := by
  unfold doneE
  exact Safe.bind (clean hc hj) fun (_, s) _ ⟨g', h⟩ =>
    on_cov h (edge g') (guard s) notTag

#print axioms go_cov
#print axioms on_cov
#print axioms done_cov
end Ku.Event

/-! Reviewed F interface. The preceding lemmas are retained for comparison
with the previous local proofs; new proofs use this namespace. -/
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

structure At (c : Cx) (g : Call) (ρ : Env) (st : St) (f : Fact) : Prop where
  cov : Cov g ρ st f
  typ : Typ c g ρ st
  tab : Ku.Cover.Tab c g ρ st

theorem At.has (hh : a.has b = true) (hs : a.vs.size = b.vs.size)
    (h : At c g ρ st b) : At c g ρ st a :=
  ⟨cov_has hh hs h.cov, h.typ, h.tab⟩

theorem At.same (h : At c g ρ st f) (hs : Same st s) : At c g ρ s f :=
  ⟨hs.cov h.cov, hs.typ h.typ, hs.tab h.tab⟩

def Grown (g g' : Call) : Prop := ∃ T, g' = { g with T } ∧ Objs.le g.T T

theorem Grown.refl (g : Call) : Grown g g := ⟨g.T, rfl, Objs.le_refl⟩

theorem Grown.trans (h : Grown g h') (j : Grown h' g') : Grown g g' := by
  obtain ⟨T,rfl,ht⟩ := h
  obtain ⟨U,rfl,hu⟩ := j
  exact ⟨U,rfl,Objs.le_trans ht hu⟩

/-- Object `o` may be what the number of an arena (`arena o t`) stands for: an object with an arena in it, or object 0, which
stands for the only arena there is (`St.last` begins so, and `.mark`/`.room` without an arena among the arguments give it). -/
def ArenaAt (S : World) (T : Objs) (o : Nat) : Prop := o = 0 ∨ o < T.n ∧ arenaTy S.D (T o).ty = true

/-- **Every node is of an arena that is one by its type**, dead nodes included, and so is the arena that gives memory next.
Without this a state is let through in which a plain variable is the arena of a live node, and writing it kills that node. -/
structure ArenasOk (S : World) (T : Objs) (st : St) : Prop where
  nodes : ∀ (i : Nat) (b : Obj) (a : Nat), st.objs[i]? = some b → b.arena = some a → ArenaAt S T (a / 256)
  last : ArenaAt S T (st.last / 256)

theorem ArenaAt.grow {S : World} {T U : Objs} (h : ArenaAt S T o) (le : Objs.le T U) : ArenaAt S U o :=
  h.imp id fun ⟨h1,h2⟩ => ⟨Nat.lt_of_lt_of_le h1 le.1,by rw [le.2 o h1]; exact h2⟩

/-- Each object of the new memory that is a node was one of that arena before, or is of the arena that gives memory. -/
theorem ArenasOk.frame {S : World} {T U : Objs} {st s : St} (h : ArenasOk S T st) (le : Objs.le T U)
    (nodes : ∀ (i : Nat) (b : Obj) (a : Nat), s.objs[i]? = some b → b.arena = some a →
      a = st.last ∨ ∃ (j : Nat) (b0 : Obj), st.objs[j]? = some b0 ∧ b0.arena = some a)
    (last : s.last = st.last) : ArenasOk S U s := by
  refine ⟨fun i b a hb ha => ?_,last ▸ h.last.grow le⟩
  rcases nodes i b a hb ha with rfl | ⟨j,b0,h1,h2⟩
  · exact h.last.grow le
  · exact (h.nodes j b0 a h1 h2).grow le

theorem ArenasOk.same {S : World} {T : Objs} {st s : St} (h : ArenasOk S T st) (hs : Same st s) : ArenasOk S T s :=
  h.frame Objs.le_refl (fun i b a hb ha => .inr ⟨i,b,hs.objs ▸ hb,ha⟩) hs.last

theorem ArenasOk.kill {S : World} {T : Objs} {st : St} (h : ArenasOk S T st) (p : Nat → Obj → Bool) :
    ArenasOk S T (st.kill p) := by
  refine h.frame Objs.le_refl (fun i b a hb ha => ?_) rfl
  simp only [St.kill,List.getElem?_mapIdx,Option.map_eq_some_iff] at hb
  obtain ⟨b0,hb0,rfl⟩ := hb
  refine .inr ⟨i,b0,hb0,?_⟩
  split at ha <;> exact ha

theorem ArenasOk.write {S : World} {T : Objs} {st s : St} {a : Base.At} {v : Val} (h : ArenasOk S T st)
    (hw : st.write a v = .ok s) : ArenasOk S T s := by
  refine h.frame Objs.le_refl (fun i b n hb ha => ?_) ?_
  · obtain ⟨len,keep⟩ := write_objs hw
    have bound : i < st.objs.length := by rw [← len]; exact (List.getElem?_eq_some_iff.mp hb).1
    obtain ⟨b',h1,h2,_⟩ := keep i _ (List.getElem?_eq_some_iff.mpr ⟨bound,rfl⟩)
    rw [hb] at h1; cases h1
    exact .inr ⟨i,_,List.getElem?_eq_some_iff.mpr ⟨bound,rfl⟩,h2 ▸ ha⟩
  · simp only [St.write,bind] at hw
    obtain ⟨_,_,hw⟩ := Got.bind_ok hw
    obtain ⟨_,_,hw⟩ := Got.bind_ok hw
    cases hw; rfl

/-- One more object: no node, or one of the arena that gives memory. -/
theorem ArenasOk.push {S : World} {T U : Objs} {st : St} (h : ArenasOk S T st) (le : Objs.le T U) (b : Obj)
    (hb : b.arena = none ∨ b.arena = some st.last) : ArenasOk S U {st with objs := st.objs ++ [b]} := by
  refine h.frame le (fun i b' a hi ha => ?_) rfl
  rw [List.getElem?_append] at hi
  split at hi
  · exact .inr ⟨i,b',hi,ha⟩
  · have e : b = b' := by
      cases e : i - st.objs.length with
      | zero => rw [e] at hi; exact Option.some.inj hi
      | succ n => rw [e] at hi; simp at hi
    subst e
    rcases hb with e | e <;> rw [e] at ha <;> cases ha
    exact .inl rfl

theorem ArenasOk.set {S : World} {T : Objs} {st s : St} {ρ r : Env} {x o : Nat} {v : Val} (h : ArenasOk S T st)
    (ho : ρ.lookup x = some o) (hw : Base.set st ρ x v = .ok (s,r)) : ArenasOk S T s := by
  simp only [Base.set,ho,bind] at hw
  obtain ⟨_,_,hw⟩ := Got.bind_ok hw
  obtain ⟨_,hw',e⟩ := Got.bind_ok hw
  cases e
  exact (h.same same_loses).write hw'

/-- C and G/I memory/name invariants. The call's base is g.start.
Captured variables can be below base, but never global slots. -/
structure LiveBase (S : World) (g : Call) (k : Nat) (ρ : Env) (st : St) : Prop where
  fine : Fine g.S g.T k ρ st
  base_le : g.start ≤ g.T.n
  globals_le : g.globs ≤ g.start
  /-- object 0 is the raw memory in front of the globals: no variable lies there -/
  globals_pos : 0 < g.globs
  outs_before : ∀ x d r, g.outs x d r → r.o < g.start
  locals : ∀ x o, ρ.lookup x = some o →
    if g.mine x then g.start ≤ o else g.globs ≤ o ∧ o < g.start
  asked_shape : ∀ p a, st.asked = some (p,a) → ∃ q, Shape.place g.S k p = some q
  real : st.small = false
  settled : Settled g ρ st
  world : g.S = S
  arenas : ArenasOk g.S g.T st

theorem LiveBase.var_bound {S : World} (h : LiveBase S g k ρ st) (hx : ρ.lookup x = some o) : o < st.objs.length := by
  rw [h.fine.mem.size]; exact (h.fine.env x o hx).1

theorem LiveBase.out_bound {S : World} (h : LiveBase S g k ρ st) (hx : g.outs x d r) : r.o < st.objs.length := by
  rw [h.fine.mem.size]; exact Nat.lt_of_lt_of_le (h.outs_before x d r hx) h.base_le

theorem LiveBase.glob_bound {S : World} (h : LiveBase S g k ρ st) : g.globs ≤ st.objs.length := by
  rw [h.fine.mem.size]; exact Nat.le_trans h.globals_le h.base_le

theorem LiveBase.asked_bound {S : World} (h : LiveBase S g k ρ st) (hp : st.asked = some (p,a)) : a.o < g.T.n := by
  obtain ⟨q,hq⟩ := h.asked_shape p a hp
  exact (h.fine.ask p a hp q hq).1.1

theorem LiveBase.local_bound {S : World} (h : LiveBase S g k ρ st) (hx : ρ.lookup x = some o) : g.globs ≤ o := by
  have hb := h.locals x o hx
  split at hb
  · exact Nat.le_trans h.globals_le hb
  · exact hb.1

theorem LiveBase.mine_after {S : World} (h : LiveBase S g k ρ st) (hx : ρ.lookup x = some o) (mine : g.mine x = true) : g.start ≤ o := by
  simpa [mine] using h.locals x o hx

theorem LiveBase.same {S : World} (h : LiveBase S g k ρ st) (hs : Same st s) : LiveBase S g k ρ s :=
  {h with fine := h.fine.same hs,asked_shape := fun p a hp => h.asked_shape p a (hs.asked ▸ hp), real := hs.small.trans h.real, settled := h.settled.same hs, arenas := h.arenas.same hs}

structure Form where
  S : World
  cx : Nat → Cx
  F : Nat → Nat → Fact
  dead : Nat → Nat → List Nat
  Ret : Nat → Call → Val → St → Prop
  ret : Grown g g' → Ret k g' v st → Ret k g v st

def Form.localPre (M : Form) (k i : Nat) (ρ : Env) (st : St) : Prop :=
  ∃ g, At (M.cx k) g ρ st (M.F k i)

def Form.localPost (M : Form) (k i : Nat) (ρ : Env) (st : St) (v : Val) (st' : St) : Prop :=
  ∀ g, At (M.cx k) g ρ st (M.F k i) → M.Ret k g v st'

def LocalEdgeRule (M : Form) (rest : Rest) (k i : Nat) (w : W) (g : Call) (ρ : Env) : Prop :=
  ∀ g' s t f, Grown g g' → (t,f) ∈ (goes (M.cx k) i w).2 →
    At (M.cx k) g' ρ s f → Safe (rest (.ev k t ρ) s) (fun (v,s') => M.Ret k g v s')

/-- The full induction interface carries both the semantic fact and
the C/G/I state invariant. The local proofs above remain individually
checkable while their event bodies are migrated. -/
def Form.basePre (M : Form) (k i : Nat) (ρ : Env) (st : St) : Prop :=
  ∃ g, At (M.cx k) g ρ st (M.F k i) ∧ LiveBase M.S g k ρ st

def Form.basePost (M : Form) (k i : Nat) (ρ : Env) (st : St) (v : Val) (st' : St) : Prop :=
  ∀ g, At (M.cx k) g ρ st (M.F k i) → LiveBase M.S g k ρ st → M.Ret k g v st'

def BaseEdgeRule (M : Form) (rest : Rest) (k i : Nat) (w : W) (g : Call) (ρ : Env) : Prop :=
  ∀ g' s t f, Grown g g' → (t,f) ∈ (goes (M.cx k) i w).2 →
    At (M.cx k) g' ρ s f → LiveBase M.S g' k ρ s →
    Safe (rest (.ev k t ρ) s) (fun (v,s') => M.Ret k g v s')

def BaseCleanRule (S : World) (c : Cx) (k : Nat) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (w : W) (l : List (Nat × Bool)) : Prop :=
  At c g ρ st w.f → LiveBase S g k ρ st → Ok c ((cleanJ l c) w).2 →
  Safe (rest (.vars l ρ) st) fun (_,st') =>
    ∃ g', Grown g g' ∧ At c g' ρ st' ((cleanJ l c) w).2.f ∧ LiveBase S g' k ρ st'

/-- I's flow invariant: the fact at the target weakens each actual edge. -/
def EdgeFacts (M : Form) (k i : Nat) (w : W) : Prop :=
  ∀ t f, (t,f) ∈ (goes (M.cx k) i w).2 →
    (M.F k t).vs.size = f.vs.size ∧ (M.F k t).has f = true

theorem local_edge_of {M : Form} {rest : Rest} {I : Theorems.Inv} (hI : I.does rest)
    (pre : ∀ k i ρ st, M.localPre k i ρ st → I.Pre (.ev k i ρ) st)
    (post : ∀ k i ρ st v st', I.Post (.ev k i ρ) st v st' → M.localPost k i ρ st v st')
    (flow : EdgeFacts M k i w) : LocalEdgeRule M rest k i w g ρ := by
  intro g' s t f grown mem h
  obtain ⟨hs,hh⟩ := flow t f mem
  have a := h.has hh hs
  have := hI (.ev k t ρ) s (pre k t ρ s ⟨g', a⟩)
  unfold Safe
  split at this <;> simp_all
  exact M.ret grown (post k t ρ s _ _ this g' a)

theorem base_edge_of {M : Form} {rest : Rest} {I : Theorems.Inv} (hI : I.does rest)
    (pre : ∀ k i ρ st, M.basePre k i ρ st → I.Pre (.ev k i ρ) st)
    (post : ∀ k i ρ st v st', I.Post (.ev k i ρ) st v st' → M.basePost k i ρ st v st')
    (flow : EdgeFacts M k i w) : BaseEdgeRule M rest k i w g ρ := by
  intro g' s t f grow hm h live
  obtain ⟨hs,hh⟩ := flow t f hm
  have a := h.has hh hs
  have := hI (.ev k t ρ) s (pre k t ρ s ⟨g',a,live⟩)
  unfold Safe
  split at this <;> simp_all
  exact M.ret grow (post k t ρ s _ _ this g' a live)

/-- G/H/I: cleanup may only grow the current call's object table. -/
def LocalCleanRule (c : Cx) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (w : W) (l : List (Nat × Bool)) : Prop :=
  At c g ρ st w.f → Ok c ((cleanJ l c) w).2 →
  Safe (rest (.vars l ρ) st) fun (_,st') =>
    ∃ g', Grown g g' ∧ At c g' ρ st' ((cleanJ l c) w).2.f

/-- I need only prove a guard in a reachable, typed and covered state. -/
def GuardRule (c : Cx) (ρ : Env) (e : Ev) (f : Fact) : Prop :=
  ∀ g s, At c g ρ s f → ∀ l all n, e.by_ = .when l all n → Ku.Cover.Out ρ s n

def pickAny (e : Ev) (st : St) : Base.Got (Nat × St) :=
  if e.to.length = 0 then .stop else if e.to.length = 1 then .ok (0,st)
  else let (n,s) := st.coin; .ok (n % e.to.length,s)

/-- The actual selection of a non-tag edge, factored out of onE. -/
def pick (e : Ev) (ρ : Env) (st : St) : Base.Got (Nat × St) := do
  match e.by_ with
  | .when l all n =>
    let yes := l.all fun x => match st.var ρ x.1 with
      | .ok (.int m) => (m != 0) == x.2
      | .ok .none | .bad _ | .stop => false
      | _ => x.2
    if yes then
      if all then .ok (0,st) else match n with
      | .any => let (v,s) := st.coin; .ok (v % 2,s)
      | n => do let (v,s) ← n.eval st ρ; .ok (if v = 0 then 1 else 0,s)
    else .ok (1,st)
  | _ => pickAny e st

theorem pack_bind (r : Base.Got α) (f : α → β) (g : β → Base.Got γ) :
    r.bind (fun a => g (f a)) = (r.bind fun a => .ok (f a)).bind g := by
  cases r <;> rfl

theorem on_pick {rest : Rest} {k : Nat} {ρ : Env} {e : Ev} {st : St}
    (notTag : ∀ p, e.what ≠ .tag p) :
    onE rest k e st ρ = (pick e ρ st).bind (fun (j,s) => goE rest k ρ e s j) := by
  cases hb : e.by_ with
  | any =>
    simp only [onE,pick,hb,pickAny]
    split
    · rfl
    · split <;> rfl
  | tag l =>
    cases hw : e.what <;> simp only [onE,pick,hb,hw,pickAny]
    all_goals try (exact (notTag _ hw).elim)
    all_goals split
    all_goals try rfl
    all_goals split <;> rfl
  | when l all n =>
    simp only [onE,pick,hb]
    by_cases hyes : (l.all fun x => match st.var ρ x.1 with
        | .ok (.int m) => (m != 0) == x.2
        | .ok .none | .bad _ | .stop => false
        | _ => x.2) = true
    · rw [ite_eq_left hyes]
      split <;> try contradiction
      cases all
      · simp only [Bool.false_eq_true,ite_false]
        cases n <;> first | rfl | exact pack_bind _ (fun a : Int × St => ((if a.1 = 0 then 1 else 0),a.2)) (fun a : Nat × St => goE rest k ρ e a.2 a.1)
      · rfl
    · rw [ite_eq_right hyes]
      split
      · contradiction
      · rfl

theorem pickAny_safe (e : Ev) (st : St) :
    Safe (pickAny e st) fun (_,s) => Same st s := by
  unfold pickAny
  split
  · trivial
  · split
    · exact Same.rfl_
    · exact same_coin

theorem pick_safe {c : Cx} {g : Call} {ρ : Env} {e : Ev} {st : St} {f : Fact}
    (h : At c g ρ st f) (guard : GuardRule c ρ e f) :
    Safe (pick e ρ st) fun (_,s) => Same st s := by
  unfold pick
  split
  · rename_i l all n hb
    dsimp only
    split
    · split
      · exact Same.rfl_
      · split
        · exact same_coin
        · rcases guard g st h l all n hb with h0 | ⟨v,s,hs,he,_⟩
          · simp [h0,bind,Got.bind,Safe]
          · simp [he,bind,Got.bind,Safe,hs]
    · exact Same.rfl_
  · exact pickAny_safe e st

def judgeAfter (c : Cx) (i : Nat) (w : W) : W :=
  ((does (c.f.evs.getD i default) (c.f.gone.map (·.getD i []))).run c).run
    {w with gone := [], ends := false, now := i} |>.2

theorem goes_first (c : Cx) (i : Nat) (w : W) : (goes c i w).1 = judgeAfter c i w := by
  unfold goes judgeAfter
  dsimp only
  split <;> rfl

/-- Earlier At-only local lemmas use this stronger legacy contract.
The Live interfaces below use SelectedRule, with explicit Settled. -/
def SelectedAtRule (c : Cx) (i : Nat) (w : W) (ρ : Env) (e : Ev) : Prop :=
  ∀ g st j s t, At c g ρ st (judgeAfter c i w).f →
    pick e ρ st = .ok (j,s) → e.to[j]? = some t →
    ∃ f, (t,f) ∈ (goes c i w).2 ∧ At c g ρ s f

/-- I supplies the correspondence of the actual selector and its branch facts.
The scalar readiness is supplied by Live. -/
def SelectedRule (c : Cx) (i : Nat) (w : W) (ρ : Env) (e : Ev) : Prop :=
  ∀ g st j s t, At c g ρ st (judgeAfter c i w).f →
    Settled g ρ st → pick e ρ st = .ok (j,s) → e.to[j]? = some t →
    ∃ f, (t,f) ∈ (goes c i w).2 ∧ At c g ρ s f

theorem SelectedAtRule.live (h : SelectedAtRule c i w ρ e) : SelectedRule c i w ρ e := by
  intro g st j s t ha _ hp ht
  exact h g st j s t ha hp ht

/-- For an unconditional selector, the exact judge edges all carry the
unchanged fact. No selected-edge premise is needed. -/
theorem goes_any {c : Cx} {i : Nat} {w : W}
    (hb : (c.f.evs.getD i default).by_ = .any)
    (he : (judgeAfter c i w).ends = false) :
    (goes c i w).2 = (c.f.evs.getD i default).to.map (·,(judgeAfter c i w).f) := by
  unfold goes
  dsimp only
  have h0 : (((does (c.f.evs.getD i default) (c.f.gone.map (·.getD i []))).run c).run
    {w with gone := [], ends := false, now := i} |>.2).ends = false := he
  simp only [h0,Bool.false_eq_true,ite_false,hb]
  cases (c.f.evs.getD i default).what <;> rfl

theorem selected_any_at {c : Cx} {i : Nat} {w : W} {ρ : Env} {e : Ev}
    (hb : e.by_ = .any) (hj : (c.f.evs.getD i default).by_ = .any)
    (ht : (c.f.evs.getD i default).to = e.to)
    (he : (judgeAfter c i w).ends = false) : SelectedAtRule c i w ρ e := by
  intro g st j s t h hp hm
  have hs : Same st s := by
    simp only [pick,hb] at hp
    have hh := pickAny_safe e st
    rw [hp] at hh
    exact hh
  refine ⟨_,?_,h.same hs⟩
  rw [goes_any hj he,ht]
  exact List.mem_map.mpr ⟨t,List.mem_of_getElem? hm,rfl⟩

theorem selected_any {c : Cx} {i : Nat} {w : W} {ρ : Env} {e : Ev}
    (hb : e.by_ = .any) (hj : (c.f.evs.getD i default).by_ = .any)
    (ht : (c.f.evs.getD i default).to = e.to)
    (he : (judgeAfter c i w).ends = false) : SelectedRule c i w ρ e :=
  (selected_any_at hb hj ht he).live

theorem on_cov {M : Form} {rest : Rest} {k i : Nat} {e : Ev} {g g' : Call}
    {ρ : Env} {st : St} {w : W}
    (grown : Grown g g') (h : At (M.cx k) g' ρ st (judgeAfter (M.cx k) i w).f)
    (guard : GuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedAtRule (M.cx k) i w ρ e)
    (edge : LocalEdgeRule M rest k i w g ρ) (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (onE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  rw [on_pick notTag]
  refine Safe.bind (pick_safe h guard) fun (j,s) hp _ => ?_
  cases ht : e.to[j]? with
  | none => simp [goE,ht,Safe]
  | some t =>
    simp only [goE,ht]
    obtain ⟨f,hm,hf⟩ := selected g' st j s t h hp ht
    exact edge g' s t f grown hm hf

theorem done_cov {M : Form} {rest : Rest} {k i : Nat} {e : Ev} {g : Call}
    {ρ : Env} {st : St} {w w0 : W}
    (h : At (M.cx k) g ρ st w0.f)
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) w0).2)
    (clean : LocalCleanRule (M.cx k) rest g ρ st w0 e.gone)
    (after : ((cleanJ e.gone (M.cx k)) w0).2.f = (judgeAfter (M.cx k) i w).f)
    (guard : GuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedAtRule (M.cx k) i w ρ e)
    (edge : LocalEdgeRule M rest k i w g ρ)
    (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (doneE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  unfold doneE
  exact Safe.bind (clean h ok) fun (_,s) _ ⟨g',hg,ha⟩ =>
    on_cov hg (after ▸ ha) guard selected edge notTag

#print axioms At.has
#print axioms At.same
#print axioms Grown.trans
#print axioms local_edge_of
#print axioms base_edge_of
#print axioms LiveBase.asked_bound
#print axioms on_pick
#print axioms pick_safe
#print axioms goes_first
#print axioms goes_any
#print axioms selected_any
#print axioms selected_any_at
#print axioms SelectedAtRule.live
#print axioms on_cov
#print axioms done_cov
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- I gives a may-dead set at each event point. Actual looked-up slots of
owned names outside that set must live. Captured names are checked by G. The previous memory invariant is a field,
not a replacement. A missing binding is allowed (Base.set then allocates). -/
structure Live (S : World) (g : Call) (k : Nat) (ρ : Env) (st : St) (dead : List Nat) : Prop extends LiveBase S g k ρ st where
  /-- no two names have one slot, those from outside of a closure included -/
  injective : ∀ x y o, ρ.lookup x = some o → ρ.lookup y = some o → x = y
  alive : ∀ x o, g.mine x = true → x ∉ dead → ρ.lookup x = some o → ∃ b, st.objs[o]? = some b ∧ b.live = true

theorem Live.inj {S : World} (h : Live S g k ρ st d) (x y o : Nat) (_ : g.mine x = true) (_ : g.mine y = true)
    (hx : ρ.lookup x = some o) (hy : ρ.lookup y = some o) : x = y := h.injective x y o hx hy

/-- **A slot whose type has no arena in it is the arena of no node**, dead or alive. -/
theorem LiveBase.no_arena {S : World} (h : LiveBase S g k ρ st) (hx : ρ.lookup x = some o)
    (ht : arenaTy g.S.D (g.T o).ty = false) :
    ∀ (i : Nat) (b : Obj), st.objs[i]? = some b → b.arena.any (· / 256 == o) = false := by
  intro i b hb
  cases ha : b.arena with
  | none => rfl
  | some a =>
    rw [Option.any_some]
    apply Bool.eq_false_iff.mpr
    intro e
    have e : a / 256 = o := by simpa using e
    rcases h.arenas.nodes i b a hb ha with h0 | ⟨_,h1⟩
    · have := Nat.lt_of_lt_of_le h.globals_pos (h.local_bound hx)
      omega
    · rw [e,ht] at h1; cases h1

theorem Live.same {S : World} (h : Live S g k ρ st d) (hs : Same st s) : Live S g k ρ s d :=
  ⟨h.toLiveBase.same hs,h.injective,fun x o mine hx ho => by rw [hs.objs]; exact h.alive x o mine hx ho⟩

theorem Live.weaken {S : World} (h : Live S g k ρ st d) (sub : ∀ x ∈ d, x ∈ d') : Live S g k ρ st d' :=
  ⟨h.toLiveBase,h.injective,fun x o mine hx ho => h.alive x o mine (fun hm => hx (sub x hm)) ho⟩

/-- The fact table carries the same static dead plan for every run. -/
def Form.pre (M : Form) (k i : Nat) (ρ : Env) (st : St) : Prop :=
  ∃ g, At (M.cx k) g ρ st (M.F k i) ∧ Live M.S g k ρ st (M.dead k i)

def Form.post (M : Form) (k i : Nat) (ρ : Env) (st : St) (v : Val) (st' : St) : Prop :=
  ∀ g, At (M.cx k) g ρ st (M.F k i) → Live M.S g k ρ st (M.dead k i) → M.Ret k g v st'

def EdgeRule (M : Form) (rest : Rest) (k i : Nat) (w : W) (g : Call) (ρ : Env) : Prop :=
  ∀ g' s t f, Grown g g' → (t,f) ∈ (goes (M.cx k) i w).2 →
    At (M.cx k) g' ρ s f → Live M.S g' k ρ s (M.dead k t) →
    Safe (rest (.ev k t ρ) s) (fun (v,s') => M.Ret k g v s')

def CleanRule (S : World) (c : Cx) (k : Nat) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (w : W) (l : List (Nat × Bool)) (dead : List Nat) : Prop :=
  At c g ρ st w.f → Live S g k ρ st dead → Ok c ((cleanJ l c) w).2 →
  Safe (rest (.vars l ρ) st) fun (_,st') =>
    ∃ g', Grown g g' ∧ At c g' ρ st' ((cleanJ l c) w).2.f ∧ Live S g' k ρ st' dead

/-- I: a forward edge contains every name that is possibly dead after its
local event (begin removes its new name, end/turn/fail add their list). -/
def DeadEdges (M : Form) (k : Nat) (e : Ev) (after : List Nat) : Prop :=
  ∀ t ∈ e.to, ∀ x ∈ after, x ∈ M.dead k t

theorem edge_of {M : Form} {rest : Rest} {I : Theorems.Inv} (hI : I.does rest)
    (pre : ∀ k i ρ st, M.pre k i ρ st → I.Pre (.ev k i ρ) st)
    (post : ∀ k i ρ st v st', I.Post (.ev k i ρ) st v st' → M.post k i ρ st v st')
    (flow : EdgeFacts M k i w) : EdgeRule M rest k i w g ρ := by
  intro g' s t f grow hm h live
  obtain ⟨hs,hh⟩ := flow t f hm
  have a := h.has hh hs
  have := hI (.ev k t ρ) s (pre k t ρ s ⟨g',a,live⟩)
  unfold Safe
  split at this <;> simp_all
  exact M.ret grow (post k t ρ s _ _ this g' a live)

#print axioms Live.same
#print axioms Live.weaken
#print axioms edge_of
end Ku.Event.Revised
