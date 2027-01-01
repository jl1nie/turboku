import Ku.EventDefLendFull
import Ku.EventTypCore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2500000

/-- The judge's some_ view uses the same loan paths as the normal
element projection; the found type itself need not be the same. -/
theorem viewed_some_at (D : Defs) (r : Found) :
    (viewed D .some_ r).at_ = (r.on (Ty.elem_ D r.bare r.ty).1 (Ty.elem_ D r.bare r.ty).2).at_ := by
  unfold viewed Found.on Ty.elem_
  cases hb : r.bare <;> cases ht : r.ty <;> simp_all

/-- A successful actual .elem .any selects an element that is present,
typed and reached by the corresponding judge loan. Empty windows stop. -/
theorem some_elem_found {c : Cx} {g : Call} {ρ : Env} {st : St} {a : Base.At}
    {r : Found} {t u : Ty} {b : Bool}
    (ht : TypCore c g ρ st) (h : Found' g ρ st a r t b)
    (ty : stepTy g.S.D (t,b) (.elem .any) = some (u,false)) :
    Safe (st.at_ ρ false a [.elem .any]) fun (a',s) =>
      Same st s ∧ a'.s = none ∧
      Found' g ρ s a' (r.on (Ty.elem_ c.D r.bare r.ty).1 (Ty.elem_ c.D r.bare r.ty).2) u false := by
  have go := goes_elem (ρ := ρ) (r := []) h.here ty (by trivial) (by decide)
  rcases go with stop | ⟨a',s,same,eq,⟨j,rfl⟩,hf⟩
  · rw [stop]; trivial
  · change st.at_ ρ false a [.elem .any] = .ok ({a with way := a.way ++ [.idx j], s := none},s) at eq
    rw [eq]
    refine ⟨same,rfl,?_⟩
    rw [h.ty,h.bare_,← ht.D]
    cases b with
    | true =>
      have hu : u = t := by simpa [stepTy] using ty.symm
      subst u
      obtain ⟨v,n,hv,hv'⟩ := here_bare h.here
      exact found_on h same ⟨rfl,rfl⟩ hf hv ⟨rfl,⟨j,rfl⟩,n,t,hv'⟩
        (by rcases hv' with rfl | rfl <;> rfl)
    | false =>
      have hu : ∃ n, t = .arr n u ∨ t = .list n u := by cases t <;> simp_all [stepTy]
      obtain ⟨n,rfl | rfl⟩ := hu
      · exact found_on h same ⟨rfl,rfl⟩ hf (here_ty h.here) (by simp [OneStep,Stp,Ty.elem_]) rfl
      · exact found_on h same ⟨rfl,rfl⟩ hf (here_ty h.here) (by simp [OneStep,Stp,Ty.elem_,cellOf]) rfl

/-- The selected projected reference is covered by an actual loan of
Judge.lend .some_, and its referent is live, using E's There theorem. -/
theorem some_selected_said {c : Cx} {g : Call} {ρ : Env} {st : St} {a : Base.At}
    {r : Found} {u : Ty} {wr : Bool} {G : Judge.Got}
    (h : Found' g ρ st a (r.on (Ty.elem_ c.D r.bare r.ty).1 (Ty.elem_ c.D r.bare r.ty).2) u false)
    (bare : a.s = none)
    (hh : G.v.has = .full)
    (inner : g.inner = c.said.inner)
    (mine : ∀ x, g.mine x = c.f.mine.getD x true)
    (firm : ∀ l ∈ (viewed c.D .some_ r).at_, Firmly c l)
    (loans : ∀ l ∈ (viewed c.D .some_ r).at_, ∃ l' ∈ G.v.loans, l'.loc = l.loc ∧ l'.way = l.way) :
    Val' g ρ st (.ref a.o a.way wr none (match a.since with | some t => t | none => st.now) false) G.v := by
  obtain ⟨l,mem,way⟩ := h.loan
  have mem' : l ∈ (viewed c.D .some_ r).at_ := by rw [viewed_some_at]; exact mem
  have ⟨l',ml',loc,wayeq⟩ := loans l mem'
  have tell : Tells g ρ l' ⟨a.o,a.way,wr,none,(match a.since with | some t => t | none => st.now),false⟩ := by
    unfold Tells Way at *
    rw [loc,wayeq]
    refine ⟨way,(firm l mem').1,?_⟩
    intro hm
    rw [inner]
    apply (firm l mem').2
    rw [← hm]
    cases l.loc <;> simp [mineOf,mineB,mine]
  have there : There st ⟨a.o,a.way,wr,none,(match a.since with | some t => t | none => st.now),false⟩ :=
    shows_there h Shows.one (.inl rfl)
  refine ⟨?_,by simp,?_,by simp [codesOf],?_⟩
  · intro e; rw [hh] at e; cases e
  · intro _ q hq
    rw [refs_one hq]; exact ⟨l',ml',tell⟩
  · intro _ q hq
    rw [refs_one hq]; exact ⟨l',ml',tell,fun _ => there⟩

theorem lend_some_split (p : Place) (wr : Bool) (as : View)
    (kind : as = .some_) :
    lend p wr false as false = (find p false >>= fun r => do
      let c ← read
      lendOneTail p wr (viewed c.D as r)) := by
  subst as; cases wr <;> rfl

theorem viewed_some_bare_loan {c : Cx} {x : Nat} {as : View}
    (kind : as = .some_) :
    ∃ q, (viewed c.D as (bareVar c x)).at_ = [q] ∧ q.loc = .var x := by
  subst as
  unfold viewed bareVar
  dsimp only
  all_goals split <;> try split <;> exact ⟨_,rfl,rfl⟩
  all_goals exact ⟨_,rfl,rfl⟩

theorem lend_some_root_full {c : Cx} {p : Place} {w : W} {wr : Bool} {x : Nat} {as : View}
    (root : p.root = .var x) (kind : as = .some_)
    (ok : Ok c (lend p wr false as false c w).2) :
    (w.f.vs.getD x {}).has = .full := by
  rw [lend_some_split p wr as kind] at ok
  have t (r : Found) : Tri c (fun _ => False)
      (do let c ← read; lendOneTail p wr (viewed c.D as r)) (fun _ _ => False) :=
    by_read lendOneTail_mono
  have findOk : Ok c (find p false c w).2 := (t _).mono _ ok
  by_cases hway : p.way = []
  · obtain ⟨pr,pw⟩ := p
    dsimp only at root hway
    subst pr; subst pw
    have he := find_bare_var c w x
    have hFact := (find_f (c := c) (f := w.f) (p := ⟨.var x,[]⟩) (names := false)).spec w rfl findOk
    let r := viewed c.D as (bareVar c x)
    have tailOk : Ok c (lendOneTail ⟨.var x,[]⟩ wr r c (find ⟨.var x,[]⟩ false c w).2).2 := by
      change Ok c (lendOneTail ⟨.var x,[]⟩ wr (viewed c.D as (bareVar c x)) c (find ⟨.var x,[]⟩ false c w).2).2
      rw [← he]; exact ok
    have firstOk := (lendOneRest_mono (c := c) (p := ⟨.var x,[]⟩) (wr := wr) (r := r)).mono _ tailOk
    obtain ⟨q,hq,loc⟩ := viewed_some_bare_loan (c := c) (x := x) kind
    change r.at_ = [q] at hq
    change Ok c (r.at_.forM (lendAt (if wr then .value else .read) r.by_) c _).2 at firstOk
    rw [hq] at firstOk
    change Ok c (lendAt (if wr then .value else .read) r.by_ q c (find ⟨.var x,[]⟩ false c w).2).2 at firstOk
    have actMono := tri_act (c := c) (a := q) (by_ := r.by_) (busy := none)
      (how := if wr then .value else .read) (F := fun _ => True) (G := fun _ => True) (fun _ _ _ => trivial)
    have actOk : Ok c (act q (if wr then .value else .read) r.by_ none c
      (usable x c (find ⟨.var x,[]⟩ false c w).2).2).2 := by
      simp only [lendAt,loc,usableAt,lone,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure] at firstOk
      generalize hu : usable x c (find ⟨.var x,[]⟩ false c w).2 = u at firstOk ⊢
      obtain ⟨_,s⟩ := u
      dsimp only at firstOk ⊢
      generalize ha : act q (if wr then .value else .read) r.by_ none c s = a at firstOk ⊢
      cases a; exact firstOk
    have h := (tri_usable (c := c) (x := x) (P := fun u => u.f = w.f)).spec _ hFact (actMono.mono _ actOk)
    rw [h.1] at h; exact h.2
  · have okBegun := find_begun_ok findOk
    unfold begun at okBegun
    rw [root] at okBegun
    have hNE : p.way.isEmpty = false := by cases e : p.way <;> simp_all
    simp only [hNE,Bool.false_eq_true,ite_false] at okBegun
    have h := (tri_usable (c := c) (x := x) (P := fun u => u.f = w.f)).spec w rfl okBegun
    rw [h.1] at h; exact h.2

end Ku.Event.Revised
