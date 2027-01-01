import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem tri_read_more {c : Cx} {m : Option Place} {q : Loan}
    {by_ : List Nat} {busy : Option (List Loc)} :
    Tri c (fun w => w.f.more = m) (act q .read by_ busy) fun _ w => w.f.more = m := by
  apply (tri_act (c := c) (a := q) (how := .read) (by_ := by_) (busy := busy) (F := fun f => f.more = m) (G := fun f => f.more = m))
  intro now f h
  cases hb : busy.all (·.contains q.loc) <;> simpa [Cx.actOn,hb] using h

theorem tri_there_more {c : Cx} {m : Option Place} {p : Place} :
    Tri c (fun w => w.f.more = m) (there p) fun _ w => w.f.more = m := by
  have findMore : Tri c (fun w => w.f.more = m) (find p false) fun _ w => w.f.more = m := by
    exact tri_fix (F := fun f => f.more = m) (find_f (f := default)) fun f h =>
      find_f.post (fun _ w hw => by rwa [hw])
  unfold there
  refine by_seq findMore fun r => ?_
  refine by_seq ((tri_forM (c := c) (P := fun w => w.f.more = m) (Z := fun _ => True) (l := r.at_)
    (fun q _ => by_seq (usableAt_f (F := fun f => f.more = m)) fun _ => (tri_read_more (m := m) (q := q) (by_ := r.by_)).post fun _ _ h => ⟨h,trivial⟩)).post fun _ _ h => h.1) fun _ => ?_
  exact tri_pure fun _ h => h

theorem tri_num_more {c : Cx} {m : Option Place} {e : NumE} :
    Tri c (fun w => w.f.more = m) (num e) fun _ w => w.f.more = m := by
  induction e with
  | any => exact tri_pure fun _ h => h
  | lit => exact tri_pure fun _ h => h
  | at_ p => exact by_seq tri_there_more fun _ => tri_pure fun _ h => h
  | len p => exact by_seq tri_there_more fun _ => tri_pure fun _ h => h
  | bin op a b iha ihb => exact by_seq iha fun _ => ihb
  | cut lo hi a ih => exact ih

end Ku.Event.Revised
