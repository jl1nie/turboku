import Ku.EventInLocDeferred
import Ku.EventPastControl
import Ku.EventSwapWas
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

def SwapGatherReady (g : Call) (ρ : Env) (st : St) (f : Fact)
    (r : Found) (a : Base.At) (v : Val) : Prop :=
  ∀ q ∈ r.at_, Way g ρ q false a.o a.way → ∀ k ∈ refs v, OutRenewReady st f q.loc k

theorem swap_gather_before_reset {g : Call} {ρ : Env} {st : St} {f : Fact}
    {r : Found} {a : Base.At} {v : Val} (old : f.old = false) :
    SwapGatherReady g ρ st f r a v :=
  fun _ _ _ _ _ => out_ready_before_reset old

theorem tri_swap_gather_core {c : Cx} {g : Call} {ρ : Env} {st : St} {v : Val}
    {a : Base.At} {r : Found} {t : Ty} {f : Fact}
    (at_ : AtCore c g ρ st f)
    (found : Found' g ρ st a r t false)
    (read : st.read a = .ok v) (ready : SwapGatherReady g ρ st f r a v) :
    Tri c (fun w => w.f = f) (gatherJ r.at_ ([],[])) fun b w =>
      w.f = f ∧ RefCovered g ρ st v b.1 := by
  obtain ⟨q,hq,way⟩ := found.loan
  unfold St.read at read
  obtain ⟨obj,ho,hv⟩ := Got.bind_ok read
  have hobj : st.objs[a.o]? = some obj ∧ obj.live = true := by
    unfold St.obj at ho
    split at ho
    · rename_i b hb
      split at ho
      · rename_i hl
        cases ho
        exact ⟨hb,hl⟩
      · cases ho
    · cases ho
  refine tri_gather_refs hq ?_
  refine (tri_inLoc_deferred at_.typ at_.tab at_.cov ⟨q,rfl,way⟩ hobj.1 hobj.2 hv (found.good obj hobj.1)).post fun res w h => ⟨h.1,?_⟩
  intro k hk
  obtain ⟨l,hl,ht,here⟩ := h.2 k hk
  exact ⟨l,hl,ht,here (ready q hq way k hk)⟩

theorem swapWas_other_said_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {v : Val} {a : Base.At} {r : Found} {t : Ty} {w : W}
    (at_ : AtCore c g ρ st w.f)
    (found : Found' g ρ st a r t false)
    (hr : st.read a = .ok v) (hn : v ≠ .none)
    (hf : Fits g.S false g.T v t)
    (codes : SwapOldCodes g ρ st v (gatherJ r.at_ ([],[]) c w).1)
    (ready : SwapGatherReady g ρ st w.f r a v)
    (ok : Ok c (swapWasOtherJ r c w).2) :
    (swapWasOtherJ r c w).2.f = w.f ∧
      Said g ρ st v t (swapWasOtherJ r c w).1.v ∧
      (swapWasOtherJ r c w).1.v.has = .full := by
  let b := gatherJ r.at_ ([],[]) c w
  have he : swapWasOtherJ r c w =
      (fitG c.D r.ty (swapWasRaw c r b.1 ((ages r.via c b.2).1)), b.2) := rfl
  rw [he] at ok ⊢
  obtain ⟨hfact,hrefs⟩ := (tri_swap_gather_core at_ found hr ready).spec w rfl ok
  have hraw := swapWas_raw_said (r := r) (young := (ages r.via c b.2).1) at_.typ.D hn hrefs codes
  have ht := found.ty
  rw [ht] at hraw ⊢
  obtain ⟨hs,hfull⟩ := said_fit at_.typ.D hf hraw
  exact ⟨hfact,hs,hfull⟩

end Ku.Event.Revised
