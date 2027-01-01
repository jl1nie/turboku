import Ku.EventLendCore
import Ku.EventDefLendSlice
import Ku.EventPastLook
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

theorem lend_slice_from_safe {K : Option (Place × Base.At)} {c : Cx} {g : Call} {ρ : Env} {st : St}
    {p : Place} {r : Found} {t : Ty} {b wr : Bool} {as : View}
    (ht : TypCore c g ρ st) (find : FindsFrom g ρ st K p r t b)
    (kind : as = .all ∨ as = .cut)
    (view : ∃ n u, t = .arr n u ∨ t = .list n u ∨ b = true) :
    Safe (Part.make st ρ K (.lend p wr as)) fun _ => True := by
  unfold Part.make
  rcases find with stop | ⟨a,s,hs,hp,fnd⟩
  · simp [stop,bind,Got.bind,Safe]
  · obtain ⟨v,hv⟩ := found_read_core (ht.same hs) fnd
    have cnt : ∃ i n, (match a.s with | some q => .ok q | none => do .ok (0, ← count v) : Base.Got (Nat × Nat)) = .ok (i,n) := by
      cases he : a.s with
      | some q => exact ⟨q.1,q.2,by cases q; rfl⟩
      | none =>
        rcases fnd with found | ⟨_,zero⟩
        · obtain ⟨u,hu,hn,hfit⟩ := found.here
          rw [hv] at hu; cases hu
          cases b with
          | true => simp [he] at hfit
          | false =>
            simp only [he] at hfit
            obtain ⟨n,u,h⟩ := view
            have ht : ∃ n u, t = .arr n u ∨ t = .list n u := ⟨n,u,h.elim Or.inl (fun e => Or.inr (e.resolve_right (by simp)))⟩
            obtain ⟨n,hn⟩ := fits_count hfit.2 ht
            exact ⟨0,n,by simp [bind,Got.bind,hn]⟩
        · unfold Ku.Cover.Zero at zero; rw [he] at zero; simp at zero
    obtain ⟨i,n,hn⟩ := cnt
    simp only [bind,Got.bind] at hn
    rcases kind with rfl | rfl
    · cases he : a.s <;> cases hc : count v <;> simp_all [bind,Got.bind,Safe]
    · cases he : a.s <;> cases hc : count v <;> simp_all [bind,Got.bind,Safe]

theorem lend_slice_machine_safe_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {p : Place} {r : Found} {t : Ty} {b wr : Bool} {as : View}
    (ht : TypCore c g ρ st) (find : Finds g ρ st p r t b)
    (kind : as = .all ∨ as = .cut)
    (view : ∃ n u, t = .arr n u ∨ t = .list n u ∨ b = true) :
    Safe (Part.make st ρ none (.lend p wr as)) fun _ => True :=
  lend_slice_from_safe (K := none) ht find kind view

end Ku.Event.Revised
