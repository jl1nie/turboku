import Ku.EventOpenReadReady
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem variantReadSum_up (c : Cx) (r : Root) (s : Sum) :
    Up s (variantReadSum c r s) := by
  unfold variantReadSum
  split
  · exact Up.refl
  · exact ⟨fun _ h => mem_un.mpr (.inl h),fun _ h => h,fun _ h => h,fun _ h => h, fun _ h => h⟩

theorem variant_read_ok_back (c : Cx) (r : Root) (tag field : Nat) (w : W)
    (ok : Ok c (variantReadState c r tag field w)) : Ok c w :=
  ⟨ok.1,(variantReadSum_up c r w.sum).trans ok.2.1,ok.2.2⟩

theorem num_get_ok_iff (c : Cx) (x : Nat) (w : W) :
    Ok c (numGetState c x w) ↔ Ok c w := Iff.rfl

theorem variant_serial_ok_back {c : Cx} {r : Root} {tag : Nat} {l : List (Nat × Nat)} {w : W}
    (ok : Ok c (variantSerial c r tag l w)) : Ok c w := by
  induction l generalizing w with
  | nil => exact ok
  | cons a tl ih =>
    exact variant_read_ok_back c r tag a.2 w ((num_get_ok_iff c a.1 _).mp (ih ok))

theorem numGet_preserves_root_off {c : Cx} {w : W} {r : Root} {x : Nat}
    (off : RootNoWriteBack r w) (distinct : r ≠ .var x) :
    RootNoWriteBack r (numGetState c x w) := by
  cases r with
  | glob g => trivial
  | var y =>
    unfold RootNoWriteBack numGetState plainNumGet
    dsimp only
    rw [getD_set]
    have h : x ≠ y := fun he => distinct (by rw [he])
    simpa [h,RootNoWriteBack] using off

def VariantSerialReady (c : Cx) (r : Root) (tag : Nat) (ls : List Loc) :
    List (Nat × Nat) → W → Prop
  | [],_ => True
  | (x,f)::tl,w =>
    RootUsable r w ∧ RootNoWriteBack r w ∧
    w.f.asked = some (⟨r,[]⟩,[tag],ls) ∧ w.held = [] ∧
    (w.f.vs.getD x {}).has = .none ∧
    (shares c.D (handTy c x) || views c.D (handTy c x)) = false ∧
    VariantSerialReady c r tag ls tl (numGetState c x (variantReadState c r tag f w))

/-- A list of numeric names needs just the initial judge facts, with
distinct empty destinations which are separate from Asked and its root.
The serial schedule preserves the necessary properties at each prefix. -/
theorem variant_serial_ready {c : Cx} {r : Root} {tag : Nat} {ls : List Loc}
    {l : List (Nat × Nat)} {w : W}
    (root : RootUsable r w) (off : RootNoWriteBack r w)
    (asked : w.f.asked = some (⟨r,[]⟩,[tag],ls)) (held : w.held = [])
    (distinct : (l.map Prod.fst).Nodup)
    (empty : ∀ p ∈ l, (w.f.vs.getD p.1 {}).has = .none)
    (scalar : ∀ p ∈ l, (shares c.D (handTy c p.1) || views c.D (handTy c p.1)) = false)
    (separate : ∀ p ∈ l, r ≠ .var p.1 ∧ .var p.1 ∉ ls) :
    VariantSerialReady c r tag ls l w := by
  induction l generalizing w with
  | nil => trivial
  | cons a tl ih =>
    obtain ⟨x,f⟩ := a
    have hx := empty (x,f) (by simp)
    have hs := scalar (x,f) (by simp)
    obtain ⟨ne,nmem⟩ := separate (x,f) (by simp)
    refine ⟨root,off,asked,held,hx,hs,?_⟩
    obtain ⟨r1,o1⟩ := variant_read_preserves_root (c := c) (field := f) (tag := tag) root off
    have a1 : (variantReadState c r tag f w).f.asked = some (⟨r,[]⟩,[tag],ls) := by
      simpa [variantReadState,Cx.actOn] using asked
    have a2 : (numGetState c x (variantReadState c r tag f w)).f.asked = some (⟨r,[]⟩,[tag],ls) :=
      (plainNumGet_asked_same (c := c) (x := x) a1 nmem).trans a1
    simp only [List.map_cons,List.nodup_cons] at distinct
    apply ih (plainNumGet_root_usable r1 ne) (numGet_preserves_root_off o1 ne) a2 held distinct.2
    · intro p hp
      have diff : x ≠ p.1 := fun he => distinct.1 (he ▸ List.mem_map_of_mem hp)
      exact numGet_preserves_other_empty diff (read_keeps_empty (empty p (List.mem_cons_of_mem _ hp)))
    · intro p hp; exact scalar p (List.mem_cons_of_mem _ hp)
    · intro p hp; exact separate p (List.mem_cons_of_mem _ hp)

#print axioms variantReadSum_up
#print axioms variant_read_ok_back
#print axioms variant_serial_ok_back
#print axioms numGet_preserves_root_off
#print axioms variant_serial_ready
end Ku.Event.Revised
