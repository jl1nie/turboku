import Ku.EventDefTake
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem find_bare_var (c : Cx) (w : W) (x : Nat) :
    (find ⟨.var x,[]⟩ false c w).1 = bareVar c x := by
  unfold find begun stepsOn
  simp [bind, ReaderT.bind, StateT.bind, read, pure, rootLoc, rootTy,
    readThe, MonadReaderOf.read, ReaderT.read, bareVar]
  generalize h : (touch (.var x) c w) = z
  cases z
  rfl

theorem there_bare_full {c : Cx} {w : W} {x : Nat}
    (ok : Ok c (there ⟨.var x,[]⟩ false c w).2) : (w.f.vs.getD x {}).has = .full := by
  have hf := find_bare_var c w x
  unfold there at ok
  simp only [bind,ReaderT.bind,StateT.bind] at ok
  generalize he : find ⟨.var x,[]⟩ false c w = z at hf ok
  obtain ⟨r,s⟩ := z
  dsimp only at hf ok
  subst r
  change Ok c (act {loc := .var x,w := true} .read [] none c (usable x c s).2).2 at ok
  have actMono := tri_act (c := c) (a := {loc := .var x,w := true}) (by_ := []) (busy := none) (how := .read)
    (F := fun _ => True) (G := fun _ => True) (fun _ _ _ => trivial)
  have okUse := actMono.mono _ ok
  have okFind := (tri_usable (c := c) (x := x) (P := fun _ => True)).mono s okUse
  have eq := (find_f (c := c) (f := w.f) (p := ⟨.var x,[]⟩) (names := false)).spec w rfl (by rw [he]; exact okFind)
  rw [he] at eq
  have hfull := (tri_usable (c := c) (x := x) (P := fun u => u.f = w.f)).spec s eq okUse
  rw [hfull.1] at hfull
  exact hfull.2

theorem hand_full_ok {c : Cx} {w : W} {x : Nat} (ok : Ok c (hand x c w).2) :
    (w.f.vs.getD x {}).has = .full := by
  have h := handMeta_ok ok
  unfold handMeta at h
  split at h
  · exact there_bare_full ((tri_inLoc_f (c := c) (f := default) (l := .var x)).mono _ h)
  · exact there_bare_full h

#print axioms find_bare_var
#print axioms there_bare_full
#print axioms hand_full_ok
end Ku.Event.Revised
