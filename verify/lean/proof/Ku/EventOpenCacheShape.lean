import Ku.EventOpenCached
import Ku.EventLiveTag
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Only a root-shaped cached discriminator is asserted here.
Its object number is derived separately from Cov.asked. -/
def RootCacheShape (st : St) : Prop :=
  ∀ r a, st.asked = some (⟨r,[]⟩,a) → a.way = [] ∧ a.s = none ∧ a.since = none

theorem RootCacheShape.of_asked {st s : St} (h : RootCacheShape st)
    (eq : s.asked = st.asked) : RootCacheShape s := by
  intro r a ha
  exact h r a (eq ▸ ha)

theorem RootCacheShape.same {st s : St} (h : RootCacheShape st)
    (hs : Same st s) : RootCacheShape s := h.of_asked hs.asked

theorem RootCacheShape.none {st : St} (h : st.asked = none) : RootCacheShape st := by
  intro r a ha
  rw [h] at ha
  cases ha

theorem root_place_shape {st s : St} {ρ : Env} {r : Root} {a : Base.At}
    (h : st.place ρ ⟨r,[]⟩ = .ok (a,s)) :
    a.way = [] ∧ a.s = none ∧ a.since = none := by
  cases r with
  | var x =>
    unfold St.place at h
    simp only [bind] at h
    obtain ⟨o,_,ho⟩ := Got.bind_ok h
    simp [St.at_] at ho
    obtain ⟨rfl,rfl⟩ := ho
    exact ⟨rfl,rfl,rfl⟩
  | glob n =>
    change Got.ok ({o := n},st) = .ok (a,s) at h
    cases h
    exact ⟨rfl,rfl,rfl⟩

/-- Tag records the actual place it just read. If that place is a root,
the cache is root-shaped, regardless of earlier cache contents. -/
theorem RootCacheShape.tag {st s : St} {ρ : Env} {p : Place} {a : Base.At}
    (place : st.place ρ p = .ok (a,s)) :
    RootCacheShape {s with asked := some (p,a)} := by
  intro r b eq
  simp only [Option.some.injEq,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact root_place_shape place

theorem RootCacheShape.tag_clean {st s s' : St} {ρ : Env} {p : Place} {a : Base.At}
    (read : readP st ρ p = .ok (a,s,v)) (keep : s'.asked = some (p,a)) :
    RootCacheShape s' := by
  have h := RootCacheShape.tag (readP_place read)
  exact h.of_asked keep

theorem RootCacheShape.write {st s : St} (h : RootCacheShape st)
    (write : st.write a v = .ok s) : RootCacheShape s :=
  h.of_asked (write_asked write)

theorem RootCacheShape.set {st s : St} {ρ r : Env} (h : RootCacheShape st)
    (write : Base.set st ρ x v = .ok (s,r)) : RootCacheShape s :=
  h.of_asked (set_asked_same write)

theorem hand_asked_same {st s : St} (h : st.hand ρ x own = .ok (v,s)) : s.asked = st.asked := by
  simp only [St.hand,bind] at h
  obtain ⟨_,_,h⟩ := Got.bind_ok h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · obtain ⟨_,_,h⟩ := Got.bind_ok h
      obtain ⟨s',hs,h⟩ := Got.bind_ok h
      cases h
      exact write_asked hs

theorem RootCacheShape.hand {st s : St} (h : RootCacheShape st)
    (hand : st.hand ρ x own = .ok (v,s)) : RootCacheShape s :=
  h.of_asked (hand_asked_same hand)

#print axioms RootCacheShape.tag
#print axioms RootCacheShape.tag_clean
#print axioms RootCacheShape.write
#print axioms RootCacheShape.set
#print axioms RootCacheShape.hand
end Ku.Event.Revised
