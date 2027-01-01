import Ku.EventFillRootEventDead
import Ku.EventDefPartsDead
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Array/list values accepted by Fits have a concrete count. -/
theorem fits_count {S : World} {T : Objs} {v : Val} {t : Ty}
    (fit : Fits S false T v t)
    (ht : ∃ n u, t = .arr n u ∨ t = .list n u) :
    ∃ n, count v = .ok n := by
  obtain ⟨n,u,h⟩ := ht
  rcases h with rfl | rfl
  · cases fit with
    | arr => exact ⟨_,rfl⟩
    | none h => cases h
    | int h => rcases h with h | h | h <;> simp [Ty.int] at h
    | junk h => rcases h with h | h | h <;> simp [Ty.int] at h
    | code h => rcases h with h | h <;> cases h
  · cases fit with
    | list => exact ⟨_,rfl⟩
    | none h => cases h
    | int h => rcases h with h | h | h <;> simp [Ty.int] at h
    | junk h => rcases h with h | h | h <;> simp [Ty.int] at h
    | code h => rcases h with h | h <;> cases h

/-- Actual .all/.cut borrow neither fails on a valid count nor changes
the memory. A bare/zero slice has its already known count. -/
theorem lend_slice_machine_safe {c : Cx} {g : Call} {ρ : Env} {st : St}
    {p : Place} {r : Found} {t : Ty} {b wr : Bool} {as : View}
    (ht : Typ c g ρ st) (find : Finds g ρ st p r t b)
    (kind : as = .all ∨ as = .cut)
    (view : ∃ n u, t = .arr n u ∨ t = .list n u ∨ b = true) :
    Safe (Part.make st ρ none (.lend p wr as)) fun _ => True := by
  unfold Part.make
  simp only [St.find]
  rcases find with stop | ⟨a,s,hs,hp,fnd⟩
  · simp [stop,bind,Got.bind,Safe]
  · obtain ⟨v,hv⟩ := found_read (hs.typ ht) fnd
    have cnt : ∃ i n, (match a.s with | some q => .ok q | none => do .ok (0, ← count v) : Base.Got (Nat × Nat)) = .ok (i,n) := by
      cases he : a.s with
      | some q => exact ⟨q.1,q.2,by cases q; rfl⟩
      | none =>
        rcases fnd with found | ⟨_,zero⟩
        · obtain ⟨u,hu,hn,hfit⟩ := found.here
          rw [hv] at hu; cases hu
          cases b with
          | true => simp [he] at hfit
          | false =>
            simp only [he] at hfit
            obtain ⟨n,u,h⟩ := view
            have ht : ∃ n u, t = .arr n u ∨ t = .list n u := ⟨n,u,h.elim Or.inl (fun e => Or.inr (e.resolve_right (by simp)))⟩
            obtain ⟨n,hn⟩ := fits_count hfit.2 ht
            exact ⟨0,n,by simp [bind,Got.bind,hn]⟩
        · unfold Ku.Cover.Zero at zero; rw [he] at zero; simp at zero
    obtain ⟨i,n,hn⟩ := cnt
    simp only [bind,Got.bind] at hn
    rcases kind with rfl | rfl
    · cases he : a.s <;> cases hc : count v <;> simp_all [bind,Got.bind,Safe]
    · cases he : a.s <;> cases hc : count v <;> simp_all [bind,Got.bind,Safe]

theorem part_lend_slice_live {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {d : List Nat} {p : Place} {wr b : Bool} {u t : Ty} {l : List (Val × Ty × VF)} {as : View}
    (h : At c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (ty : ReadType c g ρ p u b) (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (kind : as = .all ∨ as = .cut)
    (see : ∃ n t, u = .arr n t ∨ u = .list n t ∨ b = true)
    (shape : Shape.part g.S k t (.lend p wr as) = true)
    (view : views g.S.D t = true)
    (ok : Ok c (defPartJ false false (.lend p wr as) c w).2)
    (numbers : ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr as) c w).2.f.nums ν) :
    Safe (Part.make st ρ none (.lend p wr as)) fun (v,s) =>
      At c g ρ s (defPartJ false false (.lend p wr as) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,t,(defPartJ false false (.lend p wr as) c w).1.v)]) := by
  have jEq : defPartJ false false (.lend p wr as) = lend p wr false as := rfl
  rw [jEq] at ok numbers ⊢
  obtain ⟨hr,ht,hi⟩ := ty
  obtain ⟨lent,r,find,firm,hfull,_,loans⟩ := (tri_lend h.tab h.typ h.cov hr ht hi full (w := wr) (as := as)).spec w rfl ok
  have cov := lent.cov h.cov numbers
  have safe := lend_slice_machine_safe (wr := wr) h.typ find kind see
  cases made : Part.make st ρ none (.lend p wr as) with
  | stop => trivial
  | bad why => rw [made] at safe; exact safe.elim
  | ok vs =>
    obtain ⟨v,s⟩ := vs
    obtain ⟨same,hn,val⟩ := lend_val h.typ find (.inr ⟨kind,see⟩) firm hfull loans made
    obtain ⟨U,le,mem,_,fit⟩ := part_keeps live.fine.mem live.fine.env live.fine.glob (by simp [AskT]) shape made
    have size : U.n = g.T.n := by rw [← mem.size,same.objs,live.fine.mem.size]
    have ul : Objs.le U g.T := ⟨by omega,fun n hn => (le.2 n (by rwa [← size])).symm⟩
    have ref : ∃ o way wr sl born node, v = .ref o way wr sl born node := by
      -- Both views return a reference, never a non-reference value.
      unfold Part.make at made
      obtain ⟨⟨a,s'⟩,ha,made⟩ := Got.bind_ok made
      obtain ⟨u,hu,made⟩ := Got.bind_ok made
      rcases kind with rfl | rfl
      · obtain ⟨sl,hs,made⟩ := Got.bind_ok made
        cases made; exact ⟨_,_,_,_,_,_,rfl⟩
      · obtain ⟨sl,hs,made⟩ := Got.bind_ok made
        cases made; exact ⟨_,_,_,_,_,_,rfl⟩
    obtain ⟨o,way,wr',sl,born,node,rfl⟩ := ref
    have fit' := ref_fit_strict (fits_le ul fit)
    have got : Said g ρ st (.ref o way wr' sl born node) t (lend p wr false as false c w).1.v :=
      ⟨val,by intro _ hv; rw [view] at hv; cases hv⟩
    exact ⟨⟨same.cov cov,same.typ h.typ,same.tab h.tab⟩,live.same same,
      carried_append (carry.same same) fit' (Ku.Event.same_said same got) hfull⟩

theorem lend_slice_split (p : Place) (wr : Bool) (as : View)
    (kind : as = .all ∨ as = .cut) :
    lend p wr false as false = (find p false >>= fun r => do
      let c ← read
      lendOneTail p wr (viewed c.D as r)) := by
  rcases kind with rfl | rfl <;> cases wr <;> rfl

theorem viewed_bare_loan {c : Cx} {x : Nat} {as : View}
    (kind : as = .all ∨ as = .cut) :
    ∃ q, (viewed c.D as (bareVar c x)).at_ = [q] ∧ q.loc = .var x := by
  rcases kind with rfl | rfl <;> unfold viewed bareVar <;> dsimp only
  all_goals split <;> try split <;> exact ⟨_,rfl,rfl⟩
  all_goals exact ⟨_,rfl,rfl⟩

theorem lend_slice_root_full {c : Cx} {p : Place} {w : W} {wr : Bool} {x : Nat} {as : View}
    (root : p.root = .var x) (kind : as = .all ∨ as = .cut)
    (ok : Ok c (lend p wr false as false c w).2) :
    (w.f.vs.getD x {}).has = .full := by
  rw [lend_slice_split p wr as kind] at ok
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
    obtain ⟨q,hq,loc⟩ := viewed_bare_loan (c := c) (x := x) kind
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

theorem dead_part_lend_slice_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr b : Bool} {u t : Ty} {w : W} {prior : List Judge.Got} {as : View}
    (kind : as = .all ∨ as = .cut)
    (see : ∃ n t, u = .arr n t ∨ u = .list n t ∨ b = true)
    (shape : Shape.part S k t (.lend p wr as) = true) (view : views S.D t = true)
    (rules : ∀ (g : Call) (st : St), At c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p u b ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr as) c w).2.f.nums ν) :
    DeadPartRule S c k false false ρ (.lend p wr as) t d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ty,num⟩ := rules g st h live
  have shape' : Shape.part g.S k t (.lend p wr as) = true := by rw [live.world]; exact shape
  have view' : views g.S.D t = true := by rw [live.world]; exact view
  have full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full :=
    fun _ root => lend_slice_root_full root kind ok
  exact (part_lend_slice_live h live carry ty full kind see shape' view' ok num).map fun (v,s) ⟨ha,hl,hc⟩ =>
    ⟨g,Grown.refl _,ha,hl,hc⟩

#print axioms lend_slice_split
#print axioms lend_slice_root_full
#print axioms dead_part_lend_slice_rule
#print axioms fits_count
#print axioms lend_slice_machine_safe
#print axioms part_lend_slice_live
end Ku.Event.Revised
