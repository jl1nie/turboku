import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The machine really uses the cached root for a single following step. -/
theorem cached_root_find (st : St) (ρ : Env) (r : Root) (a : Base.At) (s : Step) :
    st.find ρ (some (⟨r,[]⟩,a)) ⟨r,[s]⟩ = st.at_ ρ false a [s] := by
  simp [St.find]

theorem tri_there_asked {c : Cx} {p : Place} {m : Option (Place × List Nat × List Loc)} :
    Tri c (fun w => w.f.asked = m) (there p false) fun _ w => w.f.asked = m := by
  have findKeep : Tri c (fun w => w.f.asked = m) (find p false) fun _ w => w.f.asked = m :=
    tri_fix (F := fun f => f.asked = m) (find_f (f := default)) fun f h =>
      find_f.post (fun _ w hw => by rwa [hw])
  unfold there
  refine by_seq findKeep fun r => ?_
  refine by_seq ((tri_forM (c := c) (P := fun w => w.f.asked = m) (Z := fun _ => True) (l := r.at_)
    (fun q _ => by_seq (usableAt_f (F := fun f => f.asked = m)) fun _ => ?_)).post fun _ _ h => h.1)
    fun _ => tri_pure fun _ h => h
  have h : Tri c (fun w => w.f.asked = m) (act q .read r.by_) fun _ w => w.f.asked = m := by
    apply (tri_act (c := c) (how := .read) (a := q) (by_ := r.by_)
      (F := fun f => f.asked = m) (G := fun f => f.asked = m))
    intro now f hf
    simp [Cx.actOn,hf]
  exact h.post fun _ _ h => ⟨h,trivial⟩

theorem open_named_num_part_ok {c : Cx} {w : W} {p : Place} {lo hi : Int}
    (ok : Ok c (part (.num (.cut lo hi (.at_ p))) true c w).2) :
    Ok c (there p true c w).2 := by
  have eq : (part (.num (.cut lo hi (.at_ p))) true c w).2 = (there p true c w).2 := by
    unfold part
    simp [discard,Functor.mapConst,StateT.map,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
    cases there p true c w <;> rfl
  rwa [eq] at ok

end Ku.Event.Revised
