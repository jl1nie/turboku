import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem fits_relax {S : World} {T : Objs} {H : Bool} {v : Val} {t : Ty}
    (h : Fits S H T v t) : Fit_ S T v t := by
  induction h with
  | none => exact .none rfl
  | int h => exact .int h
  | junk h => exact .junk h
  | tup hl _ ih => exact .tup hl ih
  | own hk hl _ ih => exact .own hk hl ih
  | mark h nb => exact .mark h nb
  | arr hl _ ih => exact .arr hl ih
  | list hl hn _ ih => exact .list hl hn ih
  | alt ht hl _ ih => exact .alt ht hl ih
  | lent ho ht hw hx => exact .lent ho ht hw hx
  | shared ho ht hn nb => exact .shared ho ht hn nb
  | slice ho ht hw hx => exact .slice ho ht hw hx
  | zero => exact .zero
  | raw ho ht nb => exact .raw ho ht nb
  | code ht hp hr hc hcl nb => exact .code ht hp hr hc hcl nb

theorem root_write_typed {S : World} {T : Objs} {st st' : St} {o : Nat} {v : Val}
    (old : Typed S T st) (mem : Mem S T st)
    (fit : Fits S false T v (T o).ty)
    (write : st.write {o := o} v = .ok st') : Typed S T st' := by
  have newMem := mem_write mem (a := {o := o}) (fun _ => rfl) (fits_relax fit) write
  refine ⟨?_,newMem.node,fun i b hb ht => (newMem.text i b hb ht).1⟩
  intro i b' hb'
  have bound : i < st.objs.length := by
    rw [← (write_objs write).1]
    exact (List.getElem?_eq_some_iff.mp hb').1
  have hb := List.getElem?_eq_getElem bound
  obtain ⟨b'',hb'',_,he⟩ := (write_objs write).2 i st.objs[i] hb
  rw [hb'] at hb''; cases hb''
  rcases he with ⟨_,eq⟩ | ⟨rfl,_,eq⟩
  · rw [eq]; exact old.fits i _ hb
  · simp only [Val.set,Got.ok.injEq] at eq
    rw [← eq]; exact .inr fit

end Ku.Event.Revised
