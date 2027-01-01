import Ku.EventPendingNode
import Ku.EventOutOff
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The judge fact remains unchanged; the proof reads just the one
initialization handle as bad until fill. This changes neither There
nor Leads nor the machine. -/
def mask (x : Nat) (f : Fact) : Fact :=
  { f with vs := f.vs.modify x fun v => { v with has := .bad "not filled yet" } }

theorem mask_size (x : Nat) (f : Fact) : (mask x f).vs.size = f.vs.size := by simp [mask]

theorem mask_get_other {x y : Nat} {f : Fact} (hy : y ≠ x) :
    (mask x f).vs.getD y {} = f.vs.getD y {} := by
  simp only [mask,Array.getD_eq_getD_getElem?,Array.getElem?_modify]
  rw [ite_eq_right (Ne.symm hy)]

theorem mask_get_self {x : Nat} {f : Fact} (hx : x < f.vs.size) :
    (mask x f).vs.getD x {} = {f.vs.getD x {} with has := .bad "not filled yet"} := by
  simp only [mask,Array.getD_eq_getD_getElem?,Array.getElem?_modify,ite_true]
  rw [Array.getElem?_eq_getElem hx]
  rfl

theorem mask_val_bad {g : Call} {ρ : Env} {st : St} {v : Val} {A : VF}
    (bad : A.has = .bad w) (hc : codesOf v = []) : Val' g ρ st v A := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e; rw [bad] at e; cases e
  · intro e; rw [bad] at e; cases e
  · intro nb; exact (nb w bad).elim
  · intro k hk; rw [hc] at hk; cases hk
  · intro e; rcases e with e | e <;> (rw [bad] at e; cases e)

theorem mask_val {g : Call} {ρ : Env} {st : St} {v : Val} {A : VF}
    (h : Val' g ρ st v A) : Val' g ρ st v {A with has := .bad "not filled yet"} := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e; cases e
  · intro e; cases e
  · intro nb; exact (nb _ rfl).elim
  · intro k hk
    exact ⟨(h.codes k hk).1,fun nb => (nb _ rfl).elim⟩
  · intro e; rcases e with e | e <;> cases e

theorem mask_cov {g : Call} {ρ : Env} {st : St} {f : Fact}
    (h : Cov g ρ st f) (x : Nat) : Cov g ρ st (mask x f) := by
  refine {h with size := ?_,there := ?_,vars := ?_}
  · rw [mask_size]; exact h.size
  · intro y hy
    by_cases he : y = x
    · subst y
      by_cases hx : x < f.vs.size
      · rw [mask_get_self hx] at hy; cases hy
      · have hm : (mask x f).vs.getD x {} = {} := by
          simp [Array.getD_eq_getD_getElem?,mask,hx]
        rw [hm] at hy; cases hy
    · rw [mask_get_other he] at hy; exact h.there y hy
  · intro y o b hy hb hl
    by_cases he : y = x
    · subst y
      rw [mask_get_self (h.size x o hy)]
      exact mask_val (h.vars x o b hy hb hl)
    · rw [mask_get_other he]; exact h.vars y o b hy hb hl

theorem mask_at {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact}
    (h : At c g ρ st f) (x : Nat) : At c g ρ st (mask x f) :=
  ⟨mask_cov h.cov x,h.typ,h.tab⟩

/-- The only extra facts needed to remove the mask are the value and
presence facts for the initialization handle itself. -/
theorem unmask_cov {g : Call} {ρ : Env} {st : St} {f : Fact} {x : Nat}
    (h : Cov g ρ st (mask x f))
    (full : (f.vs.getD x {}).has = .full → ∃ o b, ρ.lookup x = some o ∧ st.objs[o]? = some b ∧ b.live = true)
    (value : ∀ o b, ρ.lookup x = some o → st.objs[o]? = some b → b.live = true → Val' g ρ st b.val (f.vs.getD x {})) :
    Cov g ρ st f := by
  refine {h with size := ?_,there := ?_,vars := ?_}
  · rw [← mask_size x f]; exact h.size
  · intro y hy
    by_cases he : y = x
    · subst y; exact full hy
    · exact h.there y (by rwa [mask_get_other he])
  · intro y o b hy hb hl
    by_cases he : y = x
    · subst y; exact value o b hy hb hl
    · have hh := h.vars y o b hy hb hl
      rw [mask_get_other he] at hh
      exact hh

theorem unmask_at {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {x : Nat}
    (h : At c g ρ st (mask x f))
    (full : (f.vs.getD x {}).has = .full → ∃ o b, ρ.lookup x = some o ∧ st.objs[o]? = some b ∧ b.live = true)
    (value : ∀ o b, ρ.lookup x = some o → st.objs[o]? = some b → b.live = true → Val' g ρ st b.val (f.vs.getD x {})) :
    At c g ρ st f :=
  ⟨unmask_cov h.cov full value,h.typ,h.tab⟩

/-- The pending handle is real, and its pointed-to node is live but empty. -/
structure Pending (ρ : Env) (st : St) (x : Nat) : Prop where
  node : ∃ o b born, st.var ρ x = .ok (.ref o [] true none born true) ∧
    st.objs[o]? = some b ∧ b.live = true ∧ b.val = .none ∧ b.arena.isSome = true

structure PendingAt (c : Cx) (g : Call) (ρ : Env) (st : St) (f : Fact) (x : Nat) : Prop where
  at_ : At c g ρ st (mask x f)
  pending : Pending ρ st x
  full : (f.vs.getD x {}).has = .full

/-- I assigns the unique pending handle to the event points between
new and fill. The proof precondition is normal At or masked PendingAt,
according to this static plan. No exception to There is introduced. -/
def MaskedAt (c : Cx) (g : Call) (ρ : Env) (st : St) (f : Fact) : Option Nat → Prop
  | none => At c g ρ st f
  | some x => PendingAt c g ρ st f x

structure MaskForm extends Form where
  pending : Nat → Nat → Option Nat

def MaskForm.localPre (M : MaskForm) (k i : Nat) (ρ : Env) (st : St) : Prop :=
  ∃ g, MaskedAt (M.cx k) g ρ st (M.F k i) (M.pending k i)

def MaskForm.localPost (M : MaskForm) (k i : Nat) (ρ : Env) (st : St) (v : Val) (s : St) : Prop :=
  ∀ g, MaskedAt (M.cx k) g ρ st (M.F k i) (M.pending k i) → M.Ret k g v s

/-- The waiting node is allocated during the present call, unlike an
outer node reached via a captured reference. -/
def PendingFresh (g : Call) (ρ : Env) (st : St) (x : Nat) : Prop :=
  ∃ o born, st.var ρ x = .ok (.ref o [] true none born true) ∧ g.start ≤ o

def BaseLiveMaskedAt (S : World) (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St) (f : Fact) (mode : Option Nat) : Prop :=
  MaskedAt c g ρ st f mode ∧ LiveBase S g k ρ st ∧
    (∀ x, mode = some x → PendingFresh g ρ st x)

def MaskForm.basePre (M : MaskForm) (k i : Nat) (ρ : Env) (st : St) : Prop :=
  ∃ g, BaseLiveMaskedAt M.S (M.cx k) g k ρ st (M.F k i) (M.pending k i)

def MaskForm.basePost (M : MaskForm) (k i : Nat) (ρ : Env) (st : St) (v : Val) (st' : St) : Prop :=
  ∀ g, BaseLiveMaskedAt M.S (M.cx k) g k ρ st (M.F k i) (M.pending k i) → M.Ret k g v st'

def BasePendingCleanRule (S : World) (c : Cx) (k : Nat) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (w : W) (l : List (Nat × Bool)) (x : Nat) : Prop :=
  PendingAt c g ρ st w.f x → LiveBase S g k ρ st → PendingFresh g ρ st x →
  Ok c ((cleanJ l c) w).2 →
  Safe (rest (.vars l ρ) st) fun (_,s') =>
    ∃ g', Grown g g' ∧ PendingAt c g' ρ s' ((cleanJ l c) w).2.f x ∧
      LiveBase S g' k ρ s' ∧ PendingFresh g' ρ s' x

/-- The masked edge still uses precisely the actual judge edge. The
pending handle remains exactly the same through intermediate events. -/
theorem masked_has {c : Cx} {g : Call} {ρ : Env} {st : St} {f f' : Fact} {mode : Option Nat}
    (h : MaskedAt c g ρ st f mode)
    (weak : match mode with | none => f'.has f = true | some x => (mask x f').has (mask x f) = true)
    (size : f'.vs.size = f.vs.size)
    (full : ∀ x, mode = some x → (f'.vs.getD x {}).has = .full) :
    MaskedAt c g ρ st f' mode := by
  cases mode with
  | none => exact h.has weak size
  | some x =>
    exact ⟨h.at_.has weak (by rw [mask_size,mask_size,size]),h.pending,full x rfl⟩

def MaskEdgeFacts (M : MaskForm) (k i : Nat) (w : W) : Prop :=
  ∀ t f, (t,f) ∈ (goes (M.cx k) i w).2 →
    (M.F k t).vs.size = f.vs.size ∧
    (match M.pending k t with
      | none => (M.F k t).has f = true
      | some x => (mask x (M.F k t)).has (mask x f) = true) ∧
    (∀ x, M.pending k t = some x → ((M.F k t).vs.getD x {}).has = .full)

def LocalMaskEdgeRule (M : MaskForm) (rest : Rest) (k i : Nat) (w : W) (g : Call) (ρ : Env) : Prop :=
  ∀ g' s t f, Grown g g' → (t,f) ∈ (goes (M.cx k) i w).2 →
    MaskedAt (M.cx k) g' ρ s f (M.pending k t) →
    Safe (rest (.ev k t ρ) s) (fun (v,s') => M.Ret k g v s')

theorem local_masked_edge_of {M : MaskForm} {rest : Rest} {I : Theorems.Inv} (hI : I.does rest)
    (pre : ∀ k i ρ st, M.localPre k i ρ st → I.Pre (.ev k i ρ) st)
    (post : ∀ k i ρ st v st', I.Post (.ev k i ρ) st v st' → M.localPost k i ρ st v st')
    (flow : MaskEdgeFacts M k i w) : LocalMaskEdgeRule M rest k i w g ρ := by
  intro g' s t f grown actual h
  obtain ⟨size,weak,full⟩ := flow t f actual
  have ready : MaskedAt (M.cx k) g' ρ s (M.F k t) (M.pending k t) := by
    cases hm : M.pending k t with
    | none =>
      rw [hm] at h weak full
      exact masked_has (f' := M.F k t) h weak size full
    | some x =>
      rw [hm] at h weak full
      exact masked_has (f' := M.F k t) h weak size full
  have hh := hI (.ev k t ρ) s (pre k t ρ s ⟨g',ready⟩)
  unfold Safe
  split at hh <;> simp_all
  exact M.ret grown (post k t ρ s _ _ hh g' ready)

def BaseMaskEdgeRule (M : MaskForm) (rest : Rest) (k i : Nat) (w : W) (g : Call) (ρ : Env) : Prop :=
  ∀ g' s t f, Grown g g' → (t,f) ∈ (goes (M.cx k) i w).2 →
    BaseLiveMaskedAt M.S (M.cx k) g' k ρ s f (M.pending k t) →
    Safe (rest (.ev k t ρ) s) (fun (v,s') => M.Ret k g v s')

theorem base_masked_edge_of {M : MaskForm} {rest : Rest} {I : Theorems.Inv} (hI : I.does rest)
    (pre : ∀ k i ρ st, M.basePre k i ρ st → I.Pre (.ev k i ρ) st)
    (post : ∀ k i ρ st v st', I.Post (.ev k i ρ) st v st' → M.basePost k i ρ st v st')
    (flow : MaskEdgeFacts M k i w) : BaseMaskEdgeRule M rest k i w g ρ := by
  intro g' s t f grown actual ⟨h,live,fresh⟩
  obtain ⟨size,weak,full⟩ := flow t f actual
  have ready : MaskedAt (M.cx k) g' ρ s (M.F k t) (M.pending k t) := by
    cases hm : M.pending k t with
    | none =>
      rw [hm] at h weak full
      exact masked_has (f' := M.F k t) h weak size full
    | some x =>
      rw [hm] at h weak full
      exact masked_has (f' := M.F k t) h weak size full
  have hready : BaseLiveMaskedAt M.S (M.cx k) g' k ρ s (M.F k t) (M.pending k t) :=
    ⟨ready,live,fresh⟩
  have hh := hI (.ev k t ρ) s (pre k t ρ s ⟨g',hready⟩)
  unfold Safe
  split at hh <;> simp_all
  exact M.ret grown (post k t ρ s _ _ hh g' hready)

#print axioms mask_cov
#print axioms unmask_at
#print axioms mask_val_bad
#print axioms local_masked_edge_of
#print axioms base_masked_edge_of
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def LiveMaskedAt (S : World) (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St) (f : Fact)
    (mode : Option Nat) (dead : List Nat) : Prop :=
  MaskedAt c g ρ st f mode ∧ Live S g k ρ st dead ∧
    (∀ x, mode = some x → PendingFresh g ρ st x)

def MaskForm.pre (M : MaskForm) (k i : Nat) (ρ : Env) (st : St) : Prop :=
  ∃ g, LiveMaskedAt M.S (M.cx k) g k ρ st (M.F k i) (M.pending k i) (M.dead k i)

def MaskForm.post (M : MaskForm) (k i : Nat) (ρ : Env) (st : St) (v : Val) (st' : St) : Prop :=
  ∀ g, LiveMaskedAt M.S (M.cx k) g k ρ st (M.F k i) (M.pending k i) (M.dead k i) → M.Ret k g v st'

def PendingCleanRule (S : World) (c : Cx) (k : Nat) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (w : W) (l : List (Nat × Bool)) (x : Nat) (dead : List Nat) : Prop :=
  PendingAt c g ρ st w.f x → Live S g k ρ st dead → PendingFresh g ρ st x →
  Ok c ((cleanJ l c) w).2 →
  Safe (rest (.vars l ρ) st) fun (_,s') =>
    ∃ g', Grown g g' ∧ PendingAt c g' ρ s' ((cleanJ l c) w).2.f x ∧
      Live S g' k ρ s' dead ∧ PendingFresh g' ρ s' x

def MaskEdgeRule (M : MaskForm) (rest : Rest) (k i : Nat) (w : W) (g : Call) (ρ : Env) : Prop :=
  ∀ g' s t f, Grown g g' → (t,f) ∈ (goes (M.cx k) i w).2 →
    LiveMaskedAt M.S (M.cx k) g' k ρ s f (M.pending k t) (M.dead k t) →
    Safe (rest (.ev k t ρ) s) (fun (v,s') => M.Ret k g v s')

theorem masked_edge_of {M : MaskForm} {rest : Rest} {I : Theorems.Inv} (hI : I.does rest)
    (pre : ∀ k i ρ st, M.pre k i ρ st → I.Pre (.ev k i ρ) st)
    (post : ∀ k i ρ st v st', I.Post (.ev k i ρ) st v st' → M.post k i ρ st v st')
    (flow : MaskEdgeFacts M k i w) : MaskEdgeRule M rest k i w g ρ := by
  intro g' s t f grown actual ⟨h,live,fresh⟩
  obtain ⟨size,weak,full⟩ := flow t f actual
  have ready : MaskedAt (M.cx k) g' ρ s (M.F k t) (M.pending k t) := by
    cases hm : M.pending k t with
    | none =>
      rw [hm] at h weak full
      exact masked_has (f' := M.F k t) h weak size full
    | some x =>
      rw [hm] at h weak full
      exact masked_has (f' := M.F k t) h weak size full
  have hready : LiveMaskedAt M.S (M.cx k) g' k ρ s (M.F k t) (M.pending k t) (M.dead k t) :=
    ⟨ready,live,fresh⟩
  have hh := hI (.ev k t ρ) s (pre k t ρ s ⟨g',hready⟩)
  unfold Safe
  split at hh <;> simp_all
  exact M.ret grown (post k t ρ s _ _ hh g' hready)

#print axioms masked_edge_of
end Ku.Event.Revised
