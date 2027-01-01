import Ku.EventDefLend
import Ku.EventLendCore
import Ku.EventLendCoreExact
import Ku.EventLendSomeMachine
import Ku.EventOtherSelected
import Ku.EventPastAroundOther
import Ku.EventPastDefLendSlice
import Ku.EventPastDefLendSome
import Ku.EventRestReady
import Ku.FChangeMore
import Ku.FDefMore
import Ku.FOpenMore
import Ku.FSwap

/-! # Parts of a `def_` that lend, and an `open_` of what is known: not used yet by `f_scoped_right`, for G, H and I -/

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem Carried.write {c : Cx} {g : Call} {ρ : Env} {st s : St}
    {a : Base.At} {v : Val} {tw : Ty} {q : Loan} {l : List (Val × Ty × VF)}
    (wr : Wr c g ρ st a v s q tw) (h : Carried g ρ st l)
    (free : ∀ u t A, (u,t,A) ∈ l → Free c q (turns g.S.D tw) A.loans) :
    Carried g ρ s l := by
  intro u t A hm
  obtain ⟨fit,said,full⟩ := h u t A hm
  exact ⟨fit,said_after_write wr fit said (free u t A hm),full⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

theorem dead_core_part_num_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {extra ptr : Bool} {d : List Nat} {e : NumE} {t : Ty} {w : W} {prior : List Judge.Got}
    (types : ∀ (g : Call) (st : St), AtCore c g ρ st w.f → Live S g k ρ st d → NumTy c g ρ e)
    (places : NumPlaces (fun p => .to ∉ p.way) e)
    (ty : t.int = true ∨ t = .bool ∨ t = .void) : DeadCorePartRule S c k extra ptr ρ (.num e) t d w prior := by
  intro g st l plan h live carry ok
  have numTy := types g st h live
  exact (part_num_core h live carry there_core_no_to places live.settled numTy ty ok).map fun (v,s) ⟨ha,hl,hc⟩ =>
    ⟨g,Grown.refl _,ha,hl,hc⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

theorem part_lend_one_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {d : List Nat} {p : Place} {wr b : Bool} {u t : Ty} {l : List (Val × Ty × VF)}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (ty : ReadType c g ρ p u b) (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (path : .to ∉ p.way ∨ w.f.old = false)
    (shape : Shape.part g.S k t (.lend p wr .one) = true)
    (view : views g.S.D t = true)
    (ok : Ok c (defPartJ false false (.lend p wr .one) c w).2)
    (numbers : ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .one) c w).2.f.nums ν) :
    Safe (Part.make st ρ none (.lend p wr .one)) fun (v,s) =>
      AtCore c g ρ s (defPartJ false false (.lend p wr .one) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,t,(defPartJ false false (.lend p wr .one) c w).1.v)]) := by
  have jEq : defPartJ false false (.lend p wr .one) = lend p wr false .one := rfl
  rw [jEq] at ok numbers ⊢
  obtain ⟨hr,ht,hi⟩ := ty
  obtain ⟨lent,r,find,firm,hfull,_,loans⟩ := (tri_lend_core h.tab h.typ h.cov hr ht path hi full (w := wr) (as := .one)).spec w rfl ok
  have cov := lent.cov h.cov numbers
  rw [lend_one_machine]
  refine Safe.bind (readP_safe_core h.typ find) fun (a,s,v) he hs => ?_
  have made : Part.make st ρ none (.lend p wr .one) = .ok (lentVal a s wr,s) := by
    rw [lend_one_machine,he]; rfl
  obtain ⟨_,_,val⟩ := lend_val_core h.typ find (.inl rfl) firm hfull loans made
  obtain ⟨U,le,mem,_,fit⟩ := part_keeps live.fine.mem live.fine.env live.fine.glob (by simp [AskT]) shape made
  have size : U.n = g.T.n := by rw [← mem.size,hs.objs,live.fine.mem.size]
  have ul : Objs.le U g.T := ⟨by omega,fun n hn => (le.2 n (by rwa [← size])).symm⟩
  have fit' : Fits g.S false g.T (lentVal a s wr) t := ref_fit_strict (fits_le ul fit)
  have got : Said g ρ st (lentVal a s wr) t (lend p wr false .one false c w).1.v :=
    ⟨val,by intro _ hv; rw [view] at hv; cases hv⟩
  have hm := (tri_lend_more (c := c) (m := w.f.more) (p := p) (wr := wr) (as := .one)).spec w (.inl rfl) ok
  have more : More g ρ st (lend p wr false .one false c w).2.f := by
    intro q hq
    rcases hm with e | e
    · exact h.more q (e.symm.trans hq)
    · rw [e] at hq; cases hq
  exact ⟨⟨hs.cov cov,h.typ.same hs,hs.tab h.tab,more.same hs⟩,live.same hs,
    carried_append (carry.same hs) fit' (same_said hs got) hfull⟩

theorem dead_core_part_lend_one_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat} {p : Place} {wr b : Bool} {u t : Ty} {w : W} {prior : List Judge.Got}
    (path : .to ∉ p.way ∨ w.f.old = false)
    (shape : Shape.part S k t (.lend p wr .one) = true) (view : views S.D t = true)
    (rules : ∀ (g : Call) (st : St), AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p u b ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .one) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr .one) t d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ty,num⟩ := rules g st h live
  have shape' : Shape.part g.S k t (.lend p wr .one) = true := by rw [live.world]; exact shape
  have view' : views g.S.D t = true := by rw [live.world]; exact view
  have full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full :=
    fun _ root => lend_one_root_full root ok
  exact (part_lend_one_core h live carry ty full path shape' view' ok num).map fun (v,s) ⟨ha,hl,hc⟩ =>
    ⟨g,Grown.refl _,ha,hl,hc⟩

theorem part_lend_slice_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {d : List Nat} {p : Place} {wr b : Bool} {u t : Ty} {l : List (Val × Ty × VF)} {as : View}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (ty : ReadType c g ρ p u b) (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (path : .to ∉ p.way ∨ w.f.old = false)
    (kind : as = .all ∨ as = .cut)
    (see : ∃ n t, u = .arr n t ∨ u = .list n t ∨ b = true)
    (shape : Shape.part g.S k t (.lend p wr as) = true)
    (view : views g.S.D t = true)
    (ok : Ok c (defPartJ false false (.lend p wr as) c w).2)
    (numbers : ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr as) c w).2.f.nums ν) :
    Safe (Part.make st ρ none (.lend p wr as)) fun (v,s) =>
      AtCore c g ρ s (defPartJ false false (.lend p wr as) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,t,(defPartJ false false (.lend p wr as) c w).1.v)]) := by
  have jEq : defPartJ false false (.lend p wr as) = lend p wr false as := rfl
  rw [jEq] at ok numbers ⊢
  obtain ⟨hr,ht,hi⟩ := ty
  obtain ⟨lent,r,find,firm,hfull,_,loans⟩ := (tri_lend_core h.tab h.typ h.cov hr ht path hi full (w := wr) (as := as)).spec w rfl ok
  have cov := lent.cov h.cov numbers
  have safe := lend_slice_machine_safe_core (wr := wr) h.typ find kind see
  cases made : Part.make st ρ none (.lend p wr as) with
  | stop => trivial
  | bad why => rw [made] at safe; exact safe.elim
  | ok vs =>
    obtain ⟨v,s⟩ := vs
    obtain ⟨same,hn,val⟩ := lend_val_core h.typ find (.inr ⟨kind,see⟩) firm hfull loans made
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
    have hm := (tri_lend_more (c := c) (m := w.f.more) (p := p) (wr := wr) (as := as)).spec w (.inl rfl) ok
    have more : More g ρ st (lend p wr false as false c w).2.f := by
      intro q hq
      rcases hm with e | e
      · exact h.more q (e.symm.trans hq)
      · rw [e] at hq; cases hq
    exact ⟨⟨same.cov cov,h.typ.same same,same.tab h.tab,more.same same⟩,live.same same,
      carried_append (carry.same same) fit' (Ku.Event.same_said same got) hfull⟩

theorem dead_core_part_lend_slice_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr b : Bool} {u t : Ty} {w : W} {prior : List Judge.Got} {as : View}
    (path : .to ∉ p.way ∨ w.f.old = false) (kind : as = .all ∨ as = .cut)
    (see : ∃ n t, u = .arr n t ∨ u = .list n t ∨ b = true)
    (shape : Shape.part S k t (.lend p wr as) = true) (view : views S.D t = true)
    (rules : ∀ (g : Call) (st : St), AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p u b ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr as) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr as) t d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ty,num⟩ := rules g st h live
  have shape' : Shape.part g.S k t (.lend p wr as) = true := by rw [live.world]; exact shape
  have view' : views g.S.D t = true := by rw [live.world]; exact view
  have full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full :=
    fun _ root => lend_slice_root_full root kind ok
  exact (part_lend_slice_core h live carry ty full path kind see shape' view' ok num).map fun (v,s) ⟨ha,hl,hc⟩ =>
    ⟨g,Grown.refl _,ha,hl,hc⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2500000

/-- Full local .some_ part under its actual typed source/element
conditions. This does not use Shape.part, which presently excludes
the three iterator-specific views. The typed projection uses C. -/
theorem part_lend_some_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {d : List Nat} {p : Place} {wr b m : Bool} {t u : Ty} {l : List (Val × Ty × VF)}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (ty : ReadType c g ρ p t b)
    (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (path : .to ∉ p.way ∨ w.f.old = false)
    (source : Shape.place g.S k p = some (t,b,m))
    (element : stepTy g.S.D (t,b) (.elem .any) = some (u,false))
    (writable : (m || !wr) = true)
    (views_ : views g.S.D (.lent u wr) = true)
    (ok : Ok c (defPartJ false false (.lend p wr .some_) c w).2)
    (numbers : ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .some_) c w).2.f.nums ν) :
    Safe (Part.make st ρ none (.lend p wr .some_)) fun (v,s) =>
      AtCore c g ρ s (defPartJ false false (.lend p wr .some_) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,.lent u wr,(defPartJ false false (.lend p wr .some_) c w).1.v)]) := by
  have jEq : defPartJ false false (.lend p wr .some_) = lend p wr false .some_ := rfl
  rw [jEq] at ok numbers ⊢
  obtain ⟨hr,ht,hi⟩ := ty
  obtain ⟨lent,r,find,firm,hfull,_,loans⟩ := (tri_lend_core h.tab h.typ h.cov hr ht path hi full (w := wr) (as := .some_)).spec w rfl ok
  have cov := lent.cov h.cov numbers
  rw [some_make_at_elem]
  rcases find with stop | ⟨a,s,same,place,fnd⟩
  · simp [St.find,stop,bind,Got.bind,Safe]
  · have findEq : st.find ρ none p = .ok (a,s) := place
    simp only [findEq,bind,Got.bind]
    rcases fnd with found | ⟨hb,zero⟩
    · refine Safe.bind (some_elem_found (h.typ.same same) found element) fun (a',s') hsel ⟨same',bare,hf⟩ => ?_
      have shapeWay : wayM g.S.D (t,b,m) [.elem .any] = some (u,false,m) := by simp [wayM,element,mutOn]
      have adr := find_adr live.fine.mem live.fine.env live.fine.glob (by simp [AskT]) source findEq
      obtain ⟨_,a0,tx⟩ := at_typed (same.mem live.fine.mem) adr.1 adr.2 shapeWay hsel
      have fit := ref_fit_strict (lent_fits ⟨a0,tx⟩ writable rfl (born := (match a'.since with | some t => t | none => s'.now)))
      rw [bare] at fit
      have val := some_selected_said (wr := wr) hf bare hfull h.typ.inner h.typ.mine firm loans
      have said : Said g ρ s' (.ref a'.o a'.way wr none (match a'.since with | some t => t | none => s'.now) false)
          (.lent u wr) (lend p wr false .some_ false c w).1.v :=
        ⟨val,by intro _ hv; rw [views_] at hv; cases hv⟩
      have sameAll := same.trans same'
      have hm := (tri_lend_more (c := c) (m := w.f.more) (p := p) (wr := wr) (as := .some_)).spec w (.inl rfl) ok
      have more : More g ρ st (lend p wr false .some_ false c w).2.f := by
        intro q hq
        rcases hm with e | e
        · exact h.more q (e.symm.trans hq)
        · rw [e] at hq; cases hq
      exact ⟨⟨sameAll.cov cov,h.typ.same sameAll,sameAll.tab h.tab,more.same sameAll⟩,live.same sameAll,
        carried_append (carry.same sameAll) fit said hfull⟩
    · have read := found_read_core (h.typ.same same) (Or.inr ⟨hb,zero⟩ : FoundZ g ρ s a r t b)
      obtain ⟨v,hv⟩ := read
      obtain ⟨_,_,hs⟩ := zero
      simp [St.at_,hv,hs,bind,Got.bind,Safe]

/-- The element iterator borrowing rule is stated using the static source
and element types; Shape.part's general iterator coverage is an I task. -/
theorem dead_core_part_lend_some_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr b m : Bool} {t u : Ty} {w : W} {prior : List Judge.Got}
    (path : .to ∉ p.way ∨ w.f.old = false)
    (source : Shape.place S k p = some (t,b,m))
    (element : stepTy S.D (t,b) (.elem .any) = some (u,false))
    (writable : (m || !wr) = true) (view : views S.D (.lent u wr) = true)
    (rules : ∀ (g : Call) (st : St), AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p t b ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .some_) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr .some_) (.lent u wr) d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ty,nums⟩ := rules g st h live
  have source' : Shape.place g.S k p = some (t,b,m) := by rw [live.world]; exact source
  have element' : stepTy g.S.D (t,b) (.elem .any) = some (u,false) := by rw [live.world]; exact element
  have view' : views g.S.D (.lent u wr) = true := by rw [live.world]; exact view
  have full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full := fun _ root => lend_some_root_full root rfl ok
  exact (part_lend_some_core h live carry ty full path source' element' writable view' ok nums).map fun (v,s) ⟨ha,hl,hc⟩ =>
    ⟨g,Grown.refl _,ha,hl,hc⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

theorem part_lend_rest_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {d : List Nat} {p : Place} {wr b : Bool} {t u : Ty} {l : List (Val × Ty × VF)}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (ty : ReadType c g ρ p t b)
    (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (path : .to ∉ p.way ∨ w.f.old = false)
    (ready : RestParentReady c g ρ st p (find p false c w).1 u wr)
    (ok : Ok c (defPartJ false false (.lend p wr .rest) c w).2)
    (numbers : ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .rest) c w).2.f.nums ν) :
    Safe (Part.make st ρ none (.lend p wr .rest)) fun (v,s) =>
      AtCore c g ρ s (defPartJ false false (.lend p wr .rest) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,.slice u wr,(defPartJ false false (.lend p wr .rest) c w).1.v)]) := by
  have jEq : defPartJ false false (.lend p wr .rest) = lend p wr false .rest := rfl
  rw [jEq] at ok numbers ⊢
  obtain ⟨hr,ht,hi⟩ := ty
  let r := (find p false c w).1
  obtain ⟨lent,found,firm,hfull,_,loans⟩ := lend_core_exact h.tab h.typ h.cov hr ht path hi full (w := wr) (as := .rest) ok
  have cov := lent.cov h.cov numbers
  rcases found with stop | ⟨a,s,same,place,fnd⟩
  · simp [Part.make,St.find,stop,bind,Got.bind,Safe]
  · obtain ⟨v,read⟩ := found_read_core (h.typ.same same) fnd
    obtain ⟨par,parR,parTy,value,n,object,around,parent,kind,readP,counted,text,paths⟩ := ready a s v place read
    let i := s.coin.1 % (n+1)
    let len := s.coin.2.coin.1 % (n-i+1)
    let born := match a.since with | some n => n | _ => s.now
    have bound : i + len ≤ n := rest_interval_bound _ _ _
    have paths' : (viewed c.D .cut parR).at_ = (viewed c.D .rest r).at_ := by
      exact paths
    have ⟨fit,said⟩ := rest_parent_said (wr := wr) (born := born) h.typ.D h.typ.inner h.typ.mine
      (same.mem live.fine.mem) parent kind readP counted bound text paths' firm hfull loans
    have actual : Part.make st ρ none (.lend p wr .rest) = .ok (.ref par.o par.way wr (some (i,len)) born false,s.coin.2.coin.2) := by
      simp only [Part.make,St.find,place,read,bind,Got.bind]
      change (actualAround s a).bind (fun q => .ok (match q with
        | some (w,n) => Val.ref a.o w wr (some (s.coin.1 % (n+1),s.coin.2.coin.1 % (n-s.coin.1 % (n+1)+1))) born false
        | none => Val.ref a.o a.way wr a.s born false,s.coin.2.coin.2)) = _
      rw [around,object]
      rfl
    rw [actual]
    have frame : Same st s.coin.2.coin.2 := (same.trans same_coin).trans same_coin
    have hm := (tri_lend_more (c := c) (m := w.f.more) (p := p) (wr := wr) (as := .rest)).spec w (.inl rfl) ok
    have more : More g ρ st (lend p wr false .rest false c w).2.f := by
      intro q hq
      rcases hm with e | e
      · exact h.more q (e.symm.trans hq)
      · rw [e] at hq; cases hq
    exact ⟨⟨frame.cov cov,h.typ.same frame,frame.tab h.tab,more.same frame⟩,live.same frame,
      carried_append (carry.same frame) fit (Ku.Event.same_said (same_coin.trans same_coin) said) hfull⟩

theorem dead_core_part_lend_rest_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr b : Bool} {t u : Ty} {w : W} {prior : List Judge.Got}
    (path : .to ∉ p.way ∨ w.f.old = false)
    (rules : ∀ g st, AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p t b ∧ RestParentReady c g ρ st p (find p false c w).1 u wr ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .rest) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr .rest) (.slice u wr) d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ty,ready,num⟩ := rules g st h live
  have full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full := fun _ root => lend_rest_root_full root rfl ok
  exact (part_lend_rest_core h live carry ty full path ready ok num).map fun (v,s) ⟨ha,hl,hc⟩ => ⟨g,Grown.refl _,ha,hl,hc⟩

theorem part_lend_other_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {d : List Nat} {p : Place} {wr : Bool} {u : Ty} {l : List (Val × Ty × VF)}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (ty : ReadType c g ρ p u false)
    (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (path : .to ∉ p.way ∨ w.f.old = false)
    (ready : OtherParentReady c g ρ st p (find p false c w).1 u)
    (text : ∀ a s, st.place ρ p = .ok (a,s) → (g.T a.o).text = true → wr = false ∧ u = .u8)
    (views_ : views g.S.D (.lent u wr) = true)
    (ok : Ok c (defPartJ false false (.lend p wr .other) c w).2)
    (numbers : ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .other) c w).2.f.nums ν) :
    Safe (Part.make st ρ none (.lend p wr .other)) fun (v,s) =>
      AtCore c g ρ s (defPartJ false false (.lend p wr .other) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,.lent u wr,(defPartJ false false (.lend p wr .other) c w).1.v)]) := by
  have jEq : defPartJ false false (.lend p wr .other) = lend p wr false .other := rfl
  rw [jEq] at ok numbers ⊢
  obtain ⟨hr,ht,hi⟩ := ty
  let r := (find p false c w).1
  let G := (lend p wr false .other false c w).1
  obtain ⟨lent,found,firm,hfull,_,loans⟩ := lend_core_exact h.tab h.typ h.cov hr ht path hi full (w := wr) (as := .other) ok
  have cov := lent.cov h.cov numbers
  have hm := (tri_lend_more (c := c) (m := w.f.more) (p := p) (wr := wr) (as := .other)).spec w (.inl rfl) ok
  have more : More g ρ st (lend p wr false .other false c w).2.f := by
    intro q hq
    rcases hm with e | e
    · exact h.more q (e.symm.trans hq)
    · rw [e] at hq; cases hq
  have finish (a' : Base.At) (s' : St) (born : Nat) (r' : Found)
      (frame : Same st s') (selected : Found' g ρ s' a' r' u false)
      (paths : r'.at_ = (viewed c.D .other r).at_)
      (txt : (g.T a'.o).text = true → wr = false ∧ u = .u8) :
      AtCore c g ρ s' (lend p wr false .other false c w).2.f ∧ Live S g k ρ s' d ∧
        Carried g ρ s' (l ++ [(.ref a'.o a'.way wr none born false,.lent u wr,G.v)]) := by
    have ⟨fit,val⟩ := other_selected_fit_said (born := born) (G := G) (h.typ.same frame) (frame.mem live.fine.mem) selected paths txt hfull firm loans
    have said : Said g ρ s' (.ref a'.o a'.way wr none born false) (.lent u wr) G.v :=
      ⟨val,by intro _ hv; rw [views_] at hv; cases hv⟩
    exact ⟨⟨frame.cov cov,h.typ.same frame,frame.tab h.tab,more.same frame⟩,live.same frame,carried_append (carry.same frame) fit said hfull⟩
  rcases found with stop | ⟨a,s,same,place,fnd⟩
  · simp [Part.make,St.find,stop,bind,Got.bind,Safe]
  · have source : Found' g ρ s a r u false := by rcases fnd with f | ⟨f,_⟩; exact f; cases f
    obtain ⟨v,read⟩ := found_read_core (h.typ.same same) (.inl source)
    obtain ⟨z,hz⟩ := around_exists read
    let born := match a.since with | some n => n | _ => s.now
    have frame : Same st s.coin.2 := same.trans same_coin
    have source' : Found' g ρ s.coin.2 a r u false := found_same_other source same_coin
    have fallback := finish a s.coin.2 born r frame source' rfl (text a s place)
    simp only [Part.make,St.find,place,read,bind,Got.bind]
    change Safe ((actualAround s a).bind fun z => match z with
      | some (w,n) => if n = 0 then .ok (Val.ref a.o a.way wr none born false,s.coin.2) else .ok (Val.ref a.o (w ++ [.idx (s.coin.1 % n)]) wr none born false,s.coin.2)
      | none => .ok (Val.ref a.o a.way wr none born false,s.coin.2)) _
    rw [hz]
    cases z with
    | none => exact fallback
    | some q =>
      obtain ⟨w',n⟩ := q
      simp only [Got.bind]
      by_cases empty : n = 0
      · rw [if_pos empty]; exact fallback
      · rw [if_neg empty]
        obtain ⟨b,par,ty,value,obj,way,parent,kind,readP,countP,paths⟩ := ready a s v w' n place read hz (Nat.pos_of_ne_zero empty)
        have selected := other_parent_pick (h.typ.same same) parent kind readP countP (Nat.pos_of_ne_zero empty)
        have result := finish {b with way := b.way ++ [.idx (s.coin.1 % n)], s := none} s.coin.2 born _ frame selected paths (by simpa [obj] using text a s place)
        simpa only [Safe,obj,way,G] using result

theorem dead_core_part_lend_other_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr : Bool} {u : Ty} {w : W} {prior : List Judge.Got}
    (path : .to ∉ p.way ∨ w.f.old = false)
    (rules : ∀ g st, AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p u false ∧ OtherParentReady c g ρ st p (find p false c w).1 u ∧
      (∀ a s, st.place ρ p = .ok (a,s) → (g.T a.o).text = true → wr = false ∧ u = .u8) ∧
      views g.S.D (.lent u wr) = true ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .other) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr .other) (.lent u wr) d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ty,ready,text,views_,num⟩ := rules g st h live
  have full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full := fun _ root => lend_other_root_full root rfl ok
  exact (part_lend_other_core h live carry ty full path ready text views_ ok num).map fun (v,s) ⟨ha,hl,hc⟩ => ⟨g,Grown.refl _,ha,hl,hc⟩

theorem part_lend_rest_fallback_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {d : List Nat} {p : Place} {wr b : Bool} {t u : Ty} {l : List (Val × Ty × VF)}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (ty : ReadType c g ρ p t b)
    (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (path : .to ∉ p.way ∨ w.f.old = false)
    (ready : RestFallbackReady c g ρ st p (find p false c w).1 u wr)
    (ok : Ok c (defPartJ false false (.lend p wr .rest) c w).2)
    (numbers : ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .rest) c w).2.f.nums ν) :
    Safe (Part.make st ρ none (.lend p wr .rest)) fun (v,s) =>
      AtCore c g ρ s (defPartJ false false (.lend p wr .rest) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,.slice u wr,(defPartJ false false (.lend p wr .rest) c w).1.v)]) := by
  have jEq : defPartJ false false (.lend p wr .rest) = lend p wr false .rest := rfl
  rw [jEq] at ok numbers ⊢
  obtain ⟨hr,ht,hi⟩ := ty
  let r := (find p false c w).1
  obtain ⟨lent,found,firm,hfull,_,loans⟩ := lend_core_exact h.tab h.typ h.cov hr ht path hi full (w := wr) (as := .rest) ok
  have cov := lent.cov h.cov numbers
  rcases found with stop | ⟨a,s,same,place,fnd⟩
  · simp [Part.make,St.find,stop,bind,Got.bind,Safe]
  · obtain ⟨v,read⟩ := found_read_core (h.typ.same same) fnd
    obtain ⟨i,n,around,window,source,text,paths⟩ := ready a s v place read
    let born := match a.since with | some n => n | _ => s.now
    have ⟨fit,said⟩ := rest_fallback_said (born := born) (h.typ.same same) (same.mem live.fine.mem) source window text paths firm hfull loans
    have actual : Part.make st ρ none (.lend p wr .rest) = .ok (.ref a.o a.way wr (some (i,n)) born false,s.coin.2.coin.2) := by
      simp only [Part.make,St.find,place,read,bind,Got.bind]
      change (actualAround s a).bind (fun q => .ok (match q with
        | some (w,n) => Val.ref a.o w wr (some (s.coin.1 % (n+1),s.coin.2.coin.1 % (n-s.coin.1 % (n+1)+1))) born false
        | none => Val.ref a.o a.way wr a.s born false,s.coin.2.coin.2)) = _
      rw [around,window]
      rfl
    rw [actual]
    have frame : Same st s.coin.2.coin.2 := (same.trans same_coin).trans same_coin
    have hm := (tri_lend_more (c := c) (m := w.f.more) (p := p) (wr := wr) (as := .rest)).spec w (.inl rfl) ok
    have more : More g ρ st (lend p wr false .rest false c w).2.f := by
      intro q hq
      rcases hm with e | e
      · exact h.more q (e.symm.trans hq)
      · rw [e] at hq; cases hq
    exact ⟨⟨frame.cov cov,h.typ.same frame,frame.tab h.tab,more.same frame⟩,live.same frame,
      carried_append (carry.same frame) fit (Ku.Event.same_said (same_coin.trans same_coin) said) hfull⟩

theorem dead_core_part_lend_rest_fallback_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr b : Bool} {t u : Ty} {w : W} {prior : List Judge.Got}
    (path : .to ∉ p.way ∨ w.f.old = false)
    (rules : ∀ g st, AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p t b ∧ RestFallbackReady c g ρ st p (find p false c w).1 u wr ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .rest) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr .rest) (.slice u wr) d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ty,ready,num⟩ := rules g st h live
  have full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full := fun _ root => lend_rest_root_full root rfl ok
  exact (part_lend_rest_fallback_core h live carry ty full path ready ok num).map fun (v,s) ⟨ha,hl,hc⟩ => ⟨g,Grown.refl _,ha,hl,hc⟩

theorem dead_core_part_lend_rest_ready_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr b : Bool} {t u : Ty} {w : W} {prior : List Judge.Got}
    (path : .to ∉ p.way ∨ w.f.old = false)
    (rules : ∀ g st, AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p t b ∧ RestReady c g ρ st p (find p false c w).1 u wr ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .rest) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr .rest) (.slice u wr) d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ty,ready,num⟩ := rules g st h live
  have full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full := fun _ root => lend_rest_root_full root rfl ok
  rcases rest_ready_cases ready with parent | fallback
  · exact (part_lend_rest_core h live carry ty full path parent ok num).map fun (v,s) ⟨ha,hl,hc⟩ => ⟨g,Grown.refl _,ha,hl,hc⟩
  · exact (part_lend_rest_fallback_core h live carry ty full path fallback ok num).map fun (v,s) ⟨ha,hl,hc⟩ => ⟨g,Grown.refl _,ha,hl,hc⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

/-- The new executable some_ clause supplies the actual element type
and mutability premises to the previously proved E/F part. -/
theorem dead_core_part_some_checked {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr : Bool} {t : Ty} {w : W} {prior : List Judge.Got}
    (path : .to ∉ p.way ∨ w.f.old = false)
    (check : iteratorPartShape S k t p wr .some_ = true)
    (rules : ∀ (g : Call) (st : St) u b m, Shape.place S k p = some (u,b,m) →
      AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p u b ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .some_) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr .some_) t d w prior := by
  obtain ⟨u,b,m,v,source,element,writable,rfl⟩ := iterator_some_shape check
  exact dead_core_part_lend_some_rule path source element writable (by rfl)
    (fun g st h live => rules g st u b m source h live)

theorem dead_core_part_other_checked {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr : Bool} {t : Ty} {w : W} {prior : List Judge.Got}
    (path : .to ∉ p.way ∨ w.f.old = false)
    (check : iteratorPartShape S k t p wr .other = true)
    (rules : ∀ g st u m, Shape.place S k p = some (u,false,m) →
      AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p u false ∧ OtherParentReady c g ρ st p (find p false c w).1 u ∧
      (∀ a s, st.place ρ p = .ok (a,s) → (g.T a.o).text = true → wr = false ∧ u = .u8) ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .other) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr .other) t d w prior := by
  obtain ⟨u,m,source,_,rfl⟩ := iterator_other_shape check
  refine dead_core_part_lend_other_rule path (fun g st h live => ?_)
  obtain ⟨ty,ready,text,nums⟩ := rules g st u m source h live
  exact ⟨ty,ready,text,by rfl,nums⟩

theorem dead_core_part_rest_checked {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr : Bool} {t : Ty} {w : W} {prior : List Judge.Got}
    (path : .to ∉ p.way ∨ w.f.old = false)
    (check : iteratorPartShape S k t p wr .rest = true)
    (rules : ∀ g st u m i, Shape.place S k p = some (u,false,m) →
      p.way.getLast? = some (.elem i) →
      AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p u false ∧ RestReady c g ρ st p (find p false c w).1 u wr ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .rest) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr .rest) t d w prior := by
  obtain ⟨u,m,i,source,_,last,rfl⟩ := iterator_rest_shape check
  exact dead_core_part_lend_rest_ready_rule path (fun g st h live => rules g st u m i source last h live)

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

theorem cached_variant_preconditions_core {M : Form} {pr : Prog} {k i : Nat}
    {ρ : Env} {st : St} {g : Call} {w : W} {r : Root} {a : Base.At}
    {tag field : Nat} {source : Ty} {lo hi : Int}
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (ty : ReadType (M.cx k) g ρ ⟨r,[]⟩ (rootTy (M.cx k) r) false)
    (fieldTy : stepTy g.S.D (rootTy (M.cx k) r,false) (.in_ tag field none) = some (source,false))
    (fact : w.f.asked = some (⟨r,[]⟩,[tag],[rootLoc r]))
    (cache : st.asked = some (⟨r,[]⟩,a))
    (shape : a.way = [] ∧ a.s = none ∧ a.since = none)
    (okThere : Ok (M.cx k) (there ⟨r,[]⟩ false (M.cx k) (reset w i)).2)
    (okPart : Ok (M.cx k) (openSinglePart (M.cx k) (reset w i) ⟨r,[]⟩
      (.num (.cut lo hi (.at_ ⟨r,[.in_ tag field none]⟩)))).2) :
    OpenStartReady pr g k ρ st ⟨r,[]⟩ (there ⟨r,[]⟩ false (M.cx k) (reset w i)).1 (rootTy (M.cx k) r) false ∧
      ∀ b s, st.find ρ (knownE st ⟨r,[]⟩) ⟨r,[]⟩ = .ok (b,s) →
        OpenKnownRead g ρ s ⟨r,[]⟩ b ⟨r,[.in_ tag field none]⟩
          (there ⟨r,[.in_ tag field none]⟩ true (M.cx k) (there ⟨r,[]⟩ false (M.cx k) (reset w i)).2).1 source := by
  have h0 : AtCore (M.cx k) g ρ st (reset w i).f := h
  have start := open_start_ready_cached_root_core (pr := pr) (k := k) h0 ty okThere fact cache shape
  refine ⟨start,?_⟩
  intro b s read
  have known : st.find ρ (knownE st ⟨r,[]⟩) ⟨r,[]⟩ = .ok (a,st) := by
    simp [knownE,cache,St.find,St.at_]
  rw [known] at read
  cases read
  have after := open_start_core_live (w := reset w i) h live there_core_no_to (by simp) ty okThere start
  rw [known] at after
  obtain ⟨ha,_,found,_⟩ := after
  have hr : (there ⟨r,[]⟩ false (M.cx k) (reset w i)).1 = rootFound (M.cx k) r := root_there_found okThere
  rw [hr] at found
  rcases found with root | impossible
  · have asked := (tri_there_asked (c := M.cx k) (p := ⟨r,[]⟩) (m := some (⟨r,[]⟩,[tag],[rootLoc r]))).spec
        (reset w i) fact okThere
    exact open_known_root_variant_core ha root fieldTy asked cache (open_named_num_part_ok (lo := lo) (hi := hi) okPart)
  · exact False.elim (by simp at impossible)

theorem event_open_cached_variant_num_core {M : Form} {pr : Prog} {rest : Rest} {n k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W}
    {r : Root} {a : Base.At} {tag field : Nat} {lo hi : Int} {source : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .open_ ⟨r,[]⟩ [(x,.num (.cut lo hi (.at_ ⟨r,[.in_ tag field none]⟩)))] false)
    (hj : ((M.cx k).f.evs.getD i default).what = .open_ ⟨r,[]⟩ [(x,.num (.cut lo hi (.at_ ⟨r,[.in_ tag field none]⟩)))] false)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x)
    (scalar : (g.S.ty k x).int = true ∨ g.S.ty k x = .bool)
    (plain : marky (M.cx k).D ((M.cx k).f.types.getD x .void) = false)
    (type : ReadType (M.cx k) g ρ ⟨r,[]⟩ (rootTy (M.cx k) r) false)
    (fieldTy : stepTy g.S.D (rootTy (M.cx k) r,false) (.in_ tag field none) = some (source,false))
    (fact : w.f.asked = some (⟨r,[]⟩,[tag],[rootLoc r]))
    (cache : st.asked = some (⟨r,[]⟩,a))
    (shape : a.way = [] ∧ a.s = none ∧ a.since = none)
    (okThere : Ok (M.cx k) (there ⟨r,[]⟩ false (M.cx k) (reset w i)).2)
    (numTy : source.int = true)
    (okPart : Ok (M.cx k) (openSinglePart (M.cx k) (reset w i) ⟨r,[]⟩ (.num (.cut lo hi (.at_ ⟨r,[.in_ tag field none]⟩)))).2)
    (assign : ∀ a s v s', st.find ρ (knownE st ⟨r,[]⟩) ⟨r,[]⟩ = .ok (a,s) →
      (Part.num (.cut lo hi (.at_ ⟨r,[.in_ tag field none]⟩))).make s ρ (some (⟨r,[]⟩,a)) = .ok (v,s') →
      AssignDeadRule (M.cx k) g k ρ s' (openSinglePart (M.cx k) (reset w i) ⟨r,[]⟩ (.num (.cut lo hi (.at_ ⟨r,[.in_ tag field none]⟩)))).2
        x v {} (M.dead k i))
    (okGets : Ok (M.cx k) (openSingleStored (M.cx k) (reset w i) ⟨r,[]⟩ x (.num (.cut lo hi (.at_ ⟨r,[.in_ tag field none]⟩)))))
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (openSingleStored (M.cx k) (reset w i) ⟨r,[]⟩ x (.num (.cut lo hi (.at_ ⟨r,[.in_ tag field none]⟩))))).2)
    (clean : ∀ g' s ρ', CoreCleanRule M.S (M.cx k) k rest g' ρ' s
      (openSingleStored (M.cx k) (reset w i) ⟨r,[]⟩ x (.num (.cut lo hi (.at_ ⟨r,[.in_ tag field none]⟩)))) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  obtain ⟨start,known⟩ := cached_variant_preconditions_core (pr := pr) (lo := lo) (hi := hi)
    h live type fieldTy fact cache shape okThere okPart
  exact event_open_single_num_core hf he hw hj gone h live world scalar plain there_core_no_to (by simp) type
    okThere start known numTy okPart assign okGets okClean clean dead guard selected edge

end Ku.Event.Revised
