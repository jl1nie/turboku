import Ku.EventPastSet
import Ku.EventNewExistingDead
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

structure PendingCore (c : Cx) (g : Call) (ρ : Env) (st : St) (f : Fact) (x : Nat) : Prop where
  at_ : AtCore c g ρ st (mask x f)
  pending : Pending ρ st x
  full : (f.vs.getD x {}).has = .full

def MaskedCore (c : Cx) (g : Call) (ρ : Env) (st : St) (f : Fact) : Option Nat → Prop
  | none => AtCore c g ρ st f
  | some x => PendingCore c g ρ st f x

def LiveMaskedCore (S : World) (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St) (f : Fact)
    (mode : Option Nat) (dead : List Nat) : Prop :=
  MaskedCore c g ρ st f mode ∧ Live S g k ρ st dead ∧
    (∀ x, mode = some x → PendingFresh g ρ st x)

def MaskForm.corePre (M : MaskForm) (k i : Nat) (ρ : Env) (st : St) : Prop :=
  ∃ g, LiveMaskedCore M.S (M.cx k) g k ρ st (M.F k i) (M.pending k i) (M.dead k i)

def MaskForm.corePost (M : MaskForm) (k i : Nat) (ρ : Env) (st : St) (v : Val) (st' : St) : Prop :=
  ∀ g, LiveMaskedCore M.S (M.cx k) g k ρ st (M.F k i) (M.pending k i) (M.dead k i) → M.Ret k g v st'

theorem PendingCore.same {c : Cx} {g : Call} {ρ : Env} {st s : St} {f : Fact} {x : Nat}
    (h : PendingCore c g ρ st f x) (hs : Same st s) : PendingCore c g ρ s f x :=
  ⟨h.at_.same hs,h.pending.same hs,h.full⟩

theorem masked_core_has {c : Cx} {g : Call} {ρ : Env} {st : St} {f f' : Fact} {mode : Option Nat}
    (h : MaskedCore c g ρ st f mode)
    (weak : match mode with | none => f'.has f = true | some x => (mask x f').has (mask x f) = true)
    (size : f'.vs.size = f.vs.size)
    (full : ∀ x, mode = some x → (f'.vs.getD x {}).has = .full) :
    MaskedCore c g ρ st f' mode := by
  cases mode with
  | none => exact h.has weak size
  | some x =>
    exact ⟨h.at_.has weak (by rw [mask_size,mask_size,size]),h.pending,full x rfl⟩

def PendingCoreCleanRule (S : World) (c : Cx) (k : Nat) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (w : W) (l : List (Nat × Bool)) (x : Nat) (dead : List Nat) : Prop :=
  PendingCore c g ρ st w.f x → Live S g k ρ st dead → PendingFresh g ρ st x →
  Ok c ((cleanJ l c) w).2 →
  Safe (rest (.vars l ρ) st) fun (_,s') =>
    ∃ g', Grown g g' ∧ PendingCore c g' ρ s' ((cleanJ l c) w).2.f x ∧
      Live S g' k ρ s' dead ∧ PendingFresh g' ρ s' x

def MaskCoreEdgeRule (M : MaskForm) (rest : Rest) (k i : Nat) (w : W) (g : Call) (ρ : Env) : Prop :=
  ∀ g' s t f, Grown g g' → (t,f) ∈ (goes (M.cx k) i w).2 →
    LiveMaskedCore M.S (M.cx k) g' k ρ s f (M.pending k t) (M.dead k t) →
    Safe (rest (.ev k t ρ) s) (fun (v,s') => M.Ret k g v s')

theorem masked_core_edge_of {M : MaskForm} {rest : Rest} {I : Theorems.Inv} (hI : I.does rest)
    (pre : ∀ k i ρ st, M.corePre k i ρ st → I.Pre (.ev k i ρ) st)
    (post : ∀ k i ρ st v st', I.Post (.ev k i ρ) st v st' → M.corePost k i ρ st v st')
    (flow : MaskEdgeFacts M k i w) : MaskCoreEdgeRule M rest k i w g ρ := by
  intro g' s t f grown actual ⟨h,live,fresh⟩
  obtain ⟨size,weak,full⟩ := flow t f actual
  have ready : MaskedCore (M.cx k) g' ρ s (M.F k t) (M.pending k t) := by
    cases hm : M.pending k t with
    | none =>
      rw [hm] at h weak full
      exact masked_core_has (f' := M.F k t) h weak size full
    | some x =>
      rw [hm] at h weak full
      exact masked_core_has (f' := M.F k t) h weak size full
  have hready : LiveMaskedCore M.S (M.cx k) g' k ρ s (M.F k t) (M.pending k t) (M.dead k t) :=
    ⟨ready,live,fresh⟩
  have hh := hI (.ev k t ρ) s (pre k t ρ s ⟨g',hready⟩)
  unfold Safe
  split at hh <;> simp_all
  exact M.ret grown (post k t ρ s _ _ hh g' hready)

theorem pending_done_core_any_dead {M : MaskForm} {rest : Rest} {k i x : Nat} {e : Ev}
    {g g' : Call} {ρ : Env} {st : St} {w mid : W} {d : List Nat}
    (grown : Grown g g') (h : PendingCore (M.cx k) g' ρ st mid.f x)
    (live : Live M.S g' k ρ st d) (fresh : PendingFresh g' ρ st x)
    (eq : judgeAfter (M.cx k) i w = (cleanJ e.gone (M.cx k) mid).2)
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k) mid).2))
    (clean : PendingCoreCleanRule M.S (M.cx k) k rest g' ρ st mid e.gone x d)
    (dead : DeadEdges M.toForm k e d)
    (hb : e.by_ = .any) (hj : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ t ∈ e.to, M.pending k t = some x)
    (edge : MaskCoreEdgeRule M rest k i w g ρ)
    (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (doneE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  unfold doneE
  refine Safe.bind (clean h live fresh ok) fun (_,s) _ ⟨g'',gr,hp,hl,hf⟩ => ?_
  rw [on_pick notTag]
  simp only [pick,hb]
  refine Safe.bind (pickAny_safe e s) fun (j,s') _ hs => ?_
  unfold goE
  split
  · rename_i t hm
    have mem : (t,(judgeAfter (M.cx k) i w).f) ∈ (goes (M.cx k) i w).2 := by
      rw [goes_any hj ends,ht]
      exact List.mem_map.mpr ⟨t,List.mem_of_getElem? hm,rfl⟩
    refine edge g'' s' t _ (grown.trans gr) mem ?_
    rw [plan t (List.mem_of_getElem? hm),eq]
    exact ⟨hp.same hs,(hl.same hs).weaken (dead t (List.mem_of_getElem? hm)),fun _ eq => by cases eq; exact hf.same hs⟩
  · trivial

#print axioms PendingCore.same
#print axioms masked_core_has
#print axioms masked_core_edge_of
#print axioms pending_done_core_any_dead
end Ku.Event.Revised
