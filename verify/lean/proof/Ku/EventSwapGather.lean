import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def Gathered := List Loan × List Nat

def gatherStep (a : Loan) (b : Gathered) : J (ForInStep Gathered) := do
  let (l,k) ← inLoc a.loc
  pure (.yield (un b.1 l, un b.2 k))

def gatherJ (l : List Loan) (b : Gathered) : J Gathered :=
  forIn l b gatherStep

def RefCovered (g : Call) (ρ : Env) (st : St) (v : Val) (l : List Loan) : Prop :=
  ∀ k ∈ refs v, ∃ a ∈ l, Tells g ρ a k ∧ (g.hot a.loc ∨ Firm g k → There st k)

theorem RefCovered.un_left (h : RefCovered g ρ st v a) : RefCovered g ρ st v (un a b) := by
  intro k hk
  obtain ⟨q,hq,ht,hl⟩ := h k hk
  exact ⟨q,mem_un.mpr (.inl hq),ht,hl⟩

theorem RefCovered.un_right (h : RefCovered g ρ st v b) : RefCovered g ρ st v (un a b) := by
  intro k hk
  obtain ⟨q,hq,ht,hl⟩ := h k hk
  exact ⟨q,mem_un.mpr (.inr hq),ht,hl⟩

theorem tri_gather_keeps {c : Cx} {l : List Loan} {b : Gathered} {f : Fact} :
    Tri c (fun w => w.f = f) (gatherJ l b) fun r w =>
      w.f = f ∧ (∀ q ∈ b.1, q ∈ r.1) ∧ (∀ k ∈ b.2, k ∈ r.2) := by
  unfold gatherJ
  induction l generalizing b with
  | nil => simp only [List.forIn_nil]; exact tri_pure fun w h => ⟨h,fun _ h => h,fun _ h => h⟩
  | cons q qs ih =>
    simp only [List.forIn_cons]
    unfold gatherStep
    simp only [bind_assoc]
    refine tri_bind (tri_inLoc_f (c := c) (f := f) (l := q.loc)) fun res => ?_
    rcases res with ⟨ls,ks⟩
    refine by_pure ((ih (b := (un b.1 ls, un b.2 ks))).weak (fun w h => h.1) ?_)
    intro r w h
    exact ⟨h.1,fun q hq => h.2.1 q (mem_un.mpr (.inl hq)),fun k hk => h.2.2 k (mem_un.mpr (.inl hk))⟩

theorem tri_gather_refs {c : Cx} {g : Call} {ρ : Env} {st : St}
    {v : Val} {f : Fact} {l : List Loan} {q : Loan} {b : Gathered}
    (hq : q ∈ l)
    (hit : Tri c (fun w => w.f = f) (inLoc q.loc) fun r w =>
        w.f = f ∧ RefCovered g ρ st v r.1) :
    Tri c (fun w => w.f = f) (gatherJ l b) fun r w =>
      w.f = f ∧ RefCovered g ρ st v r.1 := by
  unfold gatherJ
  induction l generalizing b with
  | nil => simp at hq
  | cons a l ih =>
    simp only [List.forIn_cons]
    unfold gatherStep
    simp only [bind_assoc]
    rcases List.mem_cons.mp hq with rfl | hq
    · refine tri_bind hit fun res => ?_
      rcases res with ⟨ls,ks⟩
      refine by_pure ⟨(tri_gather_keeps (c := c) (l := l) (b := (un b.1 ls,un b.2 ks)) (f := f)).mono,?_⟩
      intro w hw he
      have hh := (tri_gather_keeps (c := c) (l := l) (b := (un b.1 ls,un b.2 ks)) (f := f)).spec w hw.1 he
      refine ⟨hh.1,?_⟩
      intro k hk
      obtain ⟨p,hp,ht,hl⟩ := hw.2 k hk
      exact ⟨p,hh.2.1 p (mem_un.mpr (.inr hp)),ht,hl⟩
    · refine tri_bind (tri_inLoc_f (c := c) (f := f) (l := a.loc)) fun res => ?_
      rcases res with ⟨ls,ks⟩
      exact by_pure ((ih hq (b := (un b.1 ls,un b.2 ks))).pre fun w h => h.1)

end Ku.Event.Revised
