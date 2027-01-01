import Ku.EventOpenScheduleActual
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A read cannot spoil a variable through a loan which points
elsewhere, or is a read-only loan. -/
theorem hits_read_off (c : Cx) (a l : Loan) (quiet : Bool)
    (h : l.loc ≠ a.loc ∨ l.w = false) :
    c.hits a .read quiet l = none := by
  rcases h with h | h
  · simp [Cx.hits,h]
  · simp [Cx.hits,h]

theorem left_read_off (c : Cx) (now x : Nat) (a : Loan) (by_ : List Nat) (v : VF)
    (off : ∀ l ∈ v.loans, l.loc ≠ a.loc ∨ l.w = false) :
    c.left now a .read by_ x v = v := by
  have hnone : ∀ q : Loan → Bool, v.loans.findSome? (fun l => c.hits a .read (q l) l) = .none := by
    intro q
    apply List.findSome?_eq_none_iff.mpr
    intro l in_
    exact hits_read_off _ _ _ _ (off l in_)
  unfold Cx.left
  dsimp only
  rw [hnone]
  simp [VF.spoilt]

/-- Root cannot be invalidated by reading one of its own fields
if its outgoing loans contain no mutable reference back to itself. -/
def RootNoWriteBack (r : Root) (w : W) : Prop :=
  match r with
  | .glob _ => True
  | .var x => ∀ l ∈ (w.f.vs.getD x {}).loans, l.loc ≠ .var x ∨ l.w = false

theorem variant_read_root_vf {c : Cx} {w : W} {x tag field : Nat}
    (off : RootNoWriteBack (.var x) w) :
    ((variantReadState c (.var x) tag field w).f.vs.getD x {}) = w.f.vs.getD x {} := by
  change ((c.actOn w.now (variantRootLoan c (.var x) tag field) .read [] true w.f).vs.getD x {}) = _
  simp only [Cx.actOn,beq_self_eq_true,ite_true,getD_mapIdx_eq]
  by_cases hx : x < w.f.vs.size
  · rw [if_pos hx]
    exact left_read_off _ _ _ _ _ _ off
  · have h := Nat.le_of_not_gt hx
    simp [hx,Array.getD_eq_getD_getElem?]

theorem variant_read_preserves_root {c : Cx} {w : W} {r : Root} {tag field : Nat}
    (root : RootUsable r w) (off : RootNoWriteBack r w) :
    RootUsable r (variantReadState c r tag field w) ∧ RootNoWriteBack r (variantReadState c r tag field w) := by
  cases r with
  | glob x => exact ⟨trivial,trivial⟩
  | var x =>
    have eq := variant_read_root_vf (c := c) (tag := tag) (field := field) off
    exact ⟨by simpa only [RootUsable,eq] using root,by simpa only [RootNoWriteBack,eq] using off⟩

/-- Derive readiness at every delayed read from its starting root
condition and cache. Read-only field accesses preserve this cache. -/
theorem variant_read_ready_of_off {c : Cx} {w : W} {r : Root} {tag : Nat} {ls : List Loc}
    {l : List (Nat × Nat)} (root : RootUsable r w) (off : RootNoWriteBack r w)
    (asked : w.f.asked = some (⟨r,[]⟩,[tag],ls)) (held : w.held = []) :
    VariantReadReady c r tag ls l w := by
  induction l generalizing w with
  | nil => trivial
  | cons a tl ih =>
    obtain ⟨x,f⟩ := a
    refine ⟨root,asked,held,?_⟩
    obtain ⟨hr,ho⟩ := variant_read_preserves_root (c := c) (tag := tag) (field := f) root off
    exact ih hr ho (by simpa [variantReadState,Cx.actOn] using asked) held


/-- The actual post-event W is the serial read/get schedule followed
by the actual Judge cleanup, with no per-prefix readiness conditions.
The conditions concern only the state right after the source read. -/
theorem open_variant_numeric_judge_serial {c : Cx} {i : Nat} {w : W} {e : Ev}
    {r : Root} {tag : Nat} {ls : List Loc} {l : List (Nat × Nat)} (lo hi : Nat → Int)
    (hj : (c.f.evs.getD i default).what = .open_ ⟨r,[]⟩ (numOpenNames (variantNames r tag lo hi l)) false)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (plain : ∀ p ∈ variantNames r tag lo hi l, marky c.D (c.f.types.getD p.1 .void) = false)
    (root : RootUsable r (there ⟨r,[]⟩ false c (reset w i)).2)
    (off : RootNoWriteBack r (there ⟨r,[]⟩ false c (reset w i)).2)
    (asked : (there ⟨r,[]⟩ false c (reset w i)).2.f.asked = some (⟨r,[]⟩,[tag],ls))
    (held : (there ⟨r,[]⟩ false c (reset w i)).2.held = [])
    (distinct : (l.map Prod.fst).Nodup)
    (empty : ∀ p ∈ l, ((there ⟨r,[]⟩ false c (reset w i)).2.f.vs.getD p.1 {}).has = .none)
    (scalar : ∀ p ∈ l, (shares c.D (handTy c p.1) || views c.D (handTy c p.1)) = false) :
    judgeAfter c i w =
      (cleanJ e.gone c (variantSerial c r tag l (there ⟨r,[]⟩ false c (reset w i)).2)).2 := by
  rw [open_numeric_judge hj gone plain]
  unfold numOpenStored numOpenMid
  dsimp only
  rw [asked,actual_variant_delayed_serial lo hi
    (variant_read_ready_of_off root off asked held)
    (variant_get_ready_after_reads distinct empty scalar)]

#print axioms open_variant_numeric_judge_serial

#print axioms hits_read_off
#print axioms left_read_off
#print axioms variant_read_root_vf
#print axioms variant_read_preserves_root
#print axioms variant_read_ready_of_off
end Ku.Event.Revised
