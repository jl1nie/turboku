import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem fits_refs_bounds {S : World} {H : Bool} {T : Objs} {v : Val} {t : Ty} {r : Ref}
    (h : Fits S H T v t) (hr : r ∈ refs v) : r.o < T.n := by
  induction h with
  | tup h1 _ ih =>
    obtain ⟨n,v,t,g1,g2,_,g4⟩ := refsL_at h1 (by simpa only [refs] using hr)
    exact ih n v t g1 g2 g4
  | own _ h1 _ ih =>
    obtain ⟨n,v,t,g1,g2,_,g4⟩ := refsL_at h1 (by simpa only [refs] using hr)
    exact ih n v t g1 g2 g4
  | alt _ h1 _ ih =>
    obtain ⟨n,v,t,g1,g2,_,g4⟩ := refsL_at h1 (by simpa only [refs] using hr)
    exact ih n v t g1 g2 g4
  | arr _ _ ih =>
    obtain ⟨v,hv,hr⟩ := refsL_mem.mp (by simpa only [refs] using hr)
    exact ih v hv hr
  | list _ _ _ ih =>
    obtain ⟨v,hv,hr⟩ := refsL_mem.mp (by simpa only [refs] using hr)
    obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp hv
    exact ih n v (.inl (by rintro rfl; cases hr)) hn hr
  | lent ho => rw [refs_ref (by simp)] at hr; cases List.mem_singleton.mp hr; exact ho
  | raw ho => rw [refs_ref (by simp)] at hr; cases List.mem_singleton.mp hr; exact ho
  | shared ho => rw [refs_ref (by simp)] at hr; cases List.mem_singleton.mp hr; exact ho
  | @slice o w n t m wr s b ho _ _ _ =>
    by_cases hz : o = 0 ∧ w = [] ∧ some s = some (0,0)
    · obtain ⟨rfl,rfl,hs⟩ := hz
      cases Option.some.inj hs
      cases hr
    · rw [refs_ref hz] at hr
      cases List.mem_singleton.mp hr
      exact ho
  | _ => simp [refs] at hr

end Ku.Event.Revised
