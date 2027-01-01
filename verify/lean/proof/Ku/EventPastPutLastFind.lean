import Ku.EventPastPutLast
import Ku.EventPastFillNested
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

theorem put_last_find_core {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {room : Nat} {t : Ty}
    (h : AtCore c g ρ st w.f)
    (shape : MorePlace p) (ty : ReadType c g ρ p (.list room t) false)
    (ready : FindReady w.f p)
    (rootFull : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (ok : Ok c (find (lastPlace p) false c w).2) :
    Safe (st.place ρ (lastPlace p) true) fun (b,s) =>
      s = st ∧ ∃ a l k, st.place ρ p = .ok (a,st) ∧
      st.read a = .ok (.list l k) ∧ k < l.length ∧
      tyAt g.S.D (g.T a.o).ty a.way = some (.list room t) ∧
      b = {a with way := a.way ++ [.idx k],s := none} ∧
      (find (lastPlace p) false c w).1.ty = t ∧
      ∃ q ∈ (find (lastPlace p) false c w).1.at_, Way g ρ q false b.o b.way := by
  have eq := find_last_eq (c := c) (w := w) shape rootFull
  have okPrefix : Ok c (find p false c w).2 := by rwa [eq] at ok
  obtain ⟨_,hfind⟩ := (tri_find_core_ready h.tab h.typ h.cov ty ready rootFull).spec w rfl okPrefix
  rw [show st.place ρ (lastPlace p) true = _ from place_last_append shape]
  rcases hfind with stop | ⟨a,s,hs,hplace,found⟩
  · simp [stop,Got.bind,Safe]
  · rcases found with hfound | ⟨bad,_⟩
    · have es := (more_place_replay shape rfl hplace).2
      subst s
      obtain ⟨v,hv,hn,hhere⟩ := hfound.here
      have hty := here_ty hfound.here
      cases ha : a.s <;> simp only [ha] at hhere
      all_goals try contradiction
      have fit := hhere.2
      cases fit with
      | list hl hk hfit =>
        simp only [hplace,Got.bind]
        rename_i l k
        simp only [St.at_,bind,hv,Got.bind,ha,count,Nat.zero_add]
        by_cases bound : k < l.length
        · rw [ite_eq_left bound]
          have actual : (find (lastPlace p) false c w).1 = lastFound c (find p false c w).1 := by rw [eq]
          have rty := hfound.ty
          have bare := hfound.bare_
          refine ⟨rfl,a,l,k,rfl,hv,bound,hty,rfl,?_,?_⟩
          · simp [actual,lastFound,Found.on,Ty.elem_,bare,rty]
          · rw [actual]
            exact lastFound_way rty bare h.typ.D hty hfound.loan
        · rw [ite_eq_right bound]
          trivial
      | _ => simp_all [Ty.int]
    · cases bad

#print axioms put_last_find_core
end Ku.Event.Revised
