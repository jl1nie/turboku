import Ku.EventGrowAt
import Ku.EventLiveState
import Ku.EventNewComplete
import Ku.EventRebind
import Ku.EventSetFresh
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem grown_said {g : Call} {U : Objs} {ρ : Env} {st : St} {v : Val} {A : VF} {t : Ty}
    (le : Objs.le g.T U) (fit : Fits g.S false g.T v t) (h : Said g ρ st v t A) :
    Said {g with T := U} ρ st v t A :=
  ⟨grown_val le (fits_relax fit) h.val,h.node⟩

theorem fresh_set_at_live {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Judge.Got}
    (h : At c g ρ st w.f) (live : LiveBase S g k ρ st)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v)
    (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (fresh : ρ.lookup x = none) (mine : g.mine x = true) (hx : x < w.f.vs.size)
    (ok : Ok c (gets x G c w).2)
    (asideOld : Aside (newVarG g k x) ρ st w.f)
    (asideSet : Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) (gets x G c w).2.f) :
    Grown g (newVarG g k x) ∧ LiveBase S (newVarG g k x) k (newEnv ρ st x) (newSt st v) ∧
      At c (newVarG g k x) (newEnv ρ st x) (newSt st v) (gets x G c w).2.f := by
  let U := g.T.push ⟨g.S.ty k x,false,false⟩
  have le : Objs.le g.T U := Objs.le_push
  have old := grown_at le live.fine.mem h live.boundary (fun p a h => live.asked_bound h)
    (push_kinds h.typ _ (by simp)) asideOld
  have bound' : NewBoundary (newVarG g k x) ρ st :=
    ⟨live.boundary.vars,live.boundary.outs,live.boundary.globs⟩
  have fit' : Fits g.S false U v (handTy c x) := world ▸ fits_le le fit
  have said' := grown_said le (world ▸ fit) said
  have cov := set_fresh_cov old.cov old.typ.D fresh hx bound' fit' said' full ok asideSet
  simp only [Base.set,fresh] at cov
  have kind : U st.objs.length = ⟨g.S.ty k x,false,false⟩ := by
    rw [live.fine.mem.size]; simp [U,Objs.push]
  have slot : NewSlot c (newVarG g k x) st x v := by
    refine ⟨?_,?_,?_,?_⟩
    · change (U st.objs.length).ty = handTy c x; rw [kind,world]
    · change (U st.objs.length).node = false; rw [kind]
    · change (U st.objs.length).text = false; rw [kind]
    · intro _
      change Fits g.S false U v (U st.objs.length).ty
      rw [kind]; exact fits_le le fit
  have typ := new_typ old.typ bound' slot
  have tab := new_tab (x := x) (v := v) old.tab bound'
  have grow : Grown g (newVarG g k x) := ⟨U,rfl,le⟩
  exact ⟨grow,live.grown_new_env grow (fresh_set_fine_push live.fine fit fresh) mine ready,⟨cov,typ,tab⟩⟩

end Ku.Event.Revised
