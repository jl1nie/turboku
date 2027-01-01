import Ku.After
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true

/-- The same inLoc action produces the new read-side condition and
the origin is declared as touched. -/
theorem tri_inLoc_clean {c : Cx} {f : Fact} {l : Loc} :
    Tri c (fun w => w.f = f) (inLoc l) fun _ w =>
      w.f = f ∧ Clean c f l ∧ Seen c l := by
  unfold inLoc
  refine tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks' fun _ => ?_
  cases l with
  | var x =>
    exact by_seq (tri_usable.post fun _ _ h => h.1) fun _ =>
      by_vf fun _ => tri_pure fun _ hw => hw.2
  | glob n => exact by_read (tri_pure fun _ h => h)
  | out x d =>
    refine by_get fun k0 => by_seq
      ((tri_forM (Z := fun _ => True) fun a _ => ?_).post fun _ _ h => h.1) fun _ =>
      by_behind (tri_pure fun _ hw => hw.2)
    split
    · exact tri_err
    · exact tri_pure fun _ h => ⟨h,trivial⟩
  | node => exact by_read (tri_pure fun _ h => h)
  | text => exact tri_pure fun _ h => h
  | raw => exact tri_pure fun _ h => h

/-- The actual inLoc also records the current origin, including the
case where the location itself was renewed. Clean alone would permit
renew without that recorded evidence. -/
theorem tri_looks_recorded {c : Cx} {f : Fact} {l : Loc} :
    Tri c (fun w => w.f = f) (looks l) fun _ w =>
      w.f = f ∧ PastRecorded c f l := by
  unfold looks
  rw [stales_split]
  -- The bind of stales is nested inside looks; preserve the recorded
  -- proposition through the subsequent static test and global needs.
  have h : Tri c (fun w => w.f = f) (passed l) (fun _ w =>
      w.f = f ∧ PastRecorded c f l) :=
    (tri_passed (· = f)).post fun _ w h => ⟨h.1,by rw [← h.1]; exact h.2⟩
  have h1 : Tri c (fun w => w.f = f) (passed l >>= fun _ => stalesCheck l)
      (fun _ w => w.f = f ∧ PastRecorded c f l) := by
    refine tri_bind h fun _ => tri_pull (tri_stales_check (c := c) (f := f) (l := l)) fun pr => ?_
    exact tri_stales_check.post fun _ _ h => ⟨h.1,pr⟩
  refine tri_bind h1 fun _ => ?_
  cases l with
  | glob n =>
    refine by_get fun k => ?_
    exact tri_ite (fun _ => tri_tell (fun _ => ⟨fun _ h => h,fun _ h => h,fun _ h => h,fun _ h => h,fun _ h => h, fun _ h => by first | exact h | exact mem_un.mpr (.inl h) | cases h⟩) fun w h _ => h.2) fun _ => tri_pure fun _ h => h.2
  | _ => exact tri_pure fun _ h => h

theorem tri_inLoc_recorded {c : Cx} {f : Fact} {l : Loc} :
    Tri c (fun w => w.f = f) (inLoc l) fun _ w =>
      w.f = f ∧ PastRecorded c f l := by
  unfold inLoc
  refine by_seq (tri_touch' (· = f)) fun _ => tri_bind tri_looks_recorded fun _ => ?_
  cases l with
  | var x =>
    exact by_seq (tri_usable.post fun _ _ h => h.1) fun _ =>
      by_vf fun _ => tri_pure fun _ hw => hw.2
  | glob n => exact by_read (tri_pure fun _ h => h)
  | out x d =>
    refine by_get fun k0 => by_seq
      ((tri_forM (Z := fun _ => True) fun a _ => ?_).post fun _ _ h => h.1) fun _ =>
      by_behind (tri_pure fun _ hw => hw.2)
    split
    · exact tri_err
    · exact tri_pure fun _ h => ⟨h,trivial⟩
  | node => exact by_read (tri_pure fun _ h => h)
  | text => exact tri_pure fun _ h => h
  | raw => exact tri_pure fun _ h => h

end Ku.Cover
