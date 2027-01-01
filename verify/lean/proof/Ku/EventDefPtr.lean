import Ku.FAllMore

/-! ## Lent to a pointer of the source

`*T`: its value says nothing of what lies there (`Fits.raw`), so nothing is asked about what is lent being a `T` or being one that may be
written. That it is lent is told as of any other; only, the place is looked at and not written (`still`). -/
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

/-- What is known after it is what is known after lending it to look at. -/
theorem lend_still_fact {c : Cx} {w : W} {p : Place} {wr : Bool} {as : View} :
    (lend p wr false as true c w).2 = (lend p false false as false c w).2 := by
  simp only [lend,Bool.not_true,Bool.and_false,Bool.false_and,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,read,get,
    getThe,MonadStateOf.get,readThe,MonadReaderOf.read,ReaderT.read,StateT.get,liftM,monadLift,MonadLift.monadLift,StateT.lift]
  rfl

/-- The address of a place of a type, without one of its elements, is one of any pointer. -/
theorem ptr_fits {S : World} {T : Objs} {a : Base.At} {u v : Ty} {wr : Bool} {born : Nat}
    (ho : a.o < T.n) (ht : tyAt S.D (T a.o).ty a.way = some u) (nb : S.bare = false) :
    Fits S false T (.ref a.o a.way wr none born false) (.ptr v) := .raw ho ht nb

theorem part_lend_ptr_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {d : List Nat} {p : Place} {wr b m : Bool} {t v : Ty} {as : View} {l : List (Val × Ty × VF)}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l) (nb : g.S.bare = false)
    (ty : ReadType c g ρ p t b)
    (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (path : FindReady c g ρ st w.f p)
    (source : Shape.place g.S k p = some (t,b,m)) (kind : PtrView g.S.D t b as)
    (ok : Ok c (defPartJ false true (.lend p wr as) c w).2)
    (numbers : ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false true (.lend p wr as) c w).2.f.nums ν) :
    Safe (Part.make st ρ none (.lend p wr as)) fun (x,s) =>
      AtCore c g ρ s (defPartJ false true (.lend p wr as) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(x,.ptr v,(defPartJ false true (.lend p wr as) c w).1.v)]) := by
  have jEq : defPartJ false true (.lend p wr as) = lend p wr false as true := rfl
  rw [jEq] at ok numbers ⊢
  obtain ⟨hr,ht,hi⟩ := ty
  obtain ⟨lent,r,find,firm,hfull,_,loans⟩ := (tri_lend_core h.tab h.typ h.cov hr ht path hi full (w := wr) (as := as) (still := true)).spec w rfl ok
  have cov := lent.cov h.cov numbers
  have hm := (tri_lend_more (still := true) (c := c) (m := w.f.more) (p := p) (wr := wr) (as := as)).spec w (.inl rfl) ok
  have more : More g ρ st (lend p wr false as true c w).2.f := by
    intro q hq
    rcases hm with e | e
    · exact h.more q (e.symm.trans hq)
    · rw [e] at hq; cases hq
  rcases kind with ⟨rfl,rfl⟩ | ⟨rfl,u,element⟩
  · rw [lend_one_machine]
    refine Safe.bind (readP_safe_core h.typ find) fun (a,s,x) he hs => ?_
    have made : Part.make st ρ none (.lend p wr .one) = .ok (lentVal a s wr,s) := by
      rw [lend_one_machine,he]; rfl
    obtain ⟨_,_,val⟩ := lend_val_core h.typ find (.inl rfl) firm hfull loans made
    have findEq : st.find ρ none p = .ok (a,s) := by
      unfold readP at he
      obtain ⟨⟨a',s'⟩,h1,he⟩ := Got.bind_ok he
      obtain ⟨_,_,he⟩ := Got.bind_ok he
      cases he; exact h1
    have adr := find_adr live.fine.mem live.fine.env live.fine.glob (by simp [AskT]) source findEq
    have bare : a.s = none := by
      have z := adr.1.2
      cases e : a.s with
      | none => rfl
      | some _ => simp only [e] at z
    have fit : Fits g.S false g.T (lentVal a s wr) (.ptr v) := by
      have z := adr.1.2
      unfold lentVal; simp only [bare] at z ⊢
      exact ptr_fits adr.1.1 z nb
    have got : Said g ρ st (lentVal a s wr) (.ptr v) (lend p wr false .one true c w).1.v :=
      ⟨val,by intro _ hv; exact absurd hv (by simp [views,Defs.some_,Defs.deep])⟩
    exact ⟨⟨hs.cov cov,h.typ.same hs,hs.tab h.tab,more.same hs⟩,live.same hs,
      carried_append (carry.same hs) fit (same_said hs got) hfull⟩
  · rw [some_make_at_elem]
    rcases find with stop | ⟨a,s,same,place,fnd⟩
    · simp [St.find,stop,bind,Got.bind,Safe]
    · have findEq : st.find ρ none p = .ok (a,s) := place
      simp only [findEq,bind,Got.bind]
      rcases fnd with found | ⟨hb,zero⟩
      · refine Safe.bind (some_elem_found (h.typ.same same) found element) fun (a',s') hsel ⟨same',bare,hf⟩ => ?_
        have shapeWay : wayM g.S.D (t,b,m) [.elem .any] = some (u,false,m) := by simp [wayM,element,mutOn]
        have adr := find_adr live.fine.mem live.fine.env live.fine.glob (by simp [AskT]) source findEq
        obtain ⟨_,a0,tx⟩ := at_typed (same.mem live.fine.mem) adr.1 adr.2 shapeWay hsel
        have fit : Fits g.S false g.T (.ref a'.o a'.way wr none (match a'.since with | some t => t | none => s'.now) false) (.ptr v) := by
          have z := a0.2
          simp only [bare] at z
          exact ptr_fits a0.1 z nb
        have val := some_selected_said (wr := wr) hf bare hfull h.typ.inner h.typ.mine firm loans
        have said : Said g ρ s' (.ref a'.o a'.way wr none (match a'.since with | some t => t | none => s'.now) false)
            (.ptr v) (lend p wr false .some_ true c w).1.v :=
          ⟨val,by intro _ hv; exact absurd hv (by simp [views,Defs.some_,Defs.deep])⟩
        have sameAll := same.trans same'
        exact ⟨⟨sameAll.cov cov,h.typ.same sameAll,sameAll.tab h.tab,more.same sameAll⟩,live.same sameAll,
          carried_append (carry.same sameAll) fit said hfull⟩
      · have read := found_read_core (h.typ.same same) (Or.inr ⟨hb,zero⟩ : FoundZ g ρ s a r t b)
        obtain ⟨v,hv⟩ := read
        obtain ⟨_,_,hs⟩ := zero
        simp [St.at_,hv,hs,bind,Got.bind,Safe]

theorem dead_core_part_lend_ptr_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr b m : Bool} {t v : Ty} {as : View} {w : W} {prior : List Judge.Got}
    (path : ∀ (g : Call) (st : St), AtCore c g ρ st w.f → Live S g k ρ st d → FindReady c g ρ st w.f p)
    (source : Shape.place S k p = some (t,b,m)) (kind : PtrView S.D t b as) (nb : S.bare = false)
    (rules : ∀ (g : Call) (st : St), AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p t b ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false true (.lend p wr as) c w).2.f.nums ν) :
    DeadCorePartRule S c k false true ρ (.lend p wr as) (.ptr v) d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ty,nums⟩ := rules g st h live
  have source' : Shape.place g.S k p = some (t,b,m) := by rw [live.world]; exact source
  have kind' : PtrView g.S.D t b as := by rw [live.world]; exact kind
  have full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full := fun _ root => by
    have ok' : Ok c (lend p false false as false c w).2 := by rw [← lend_still_fact (wr := wr)]; exact ok
    rcases kind with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact lend_one_root_full root ok'
    · exact lend_some_root_full root rfl ok'
  exact (part_lend_ptr_core h live carry (live.world ▸ nb) ty full (path g st h live) source' kind' ok nums).map fun (v,s) ⟨ha,hl,hc⟩ =>
    ⟨g,Grown.refl _,ha,hl,hc⟩

/-- The check of the program alone (`scopedShapeCheck`) gives the types. -/
theorem dead_core_part_ptr_checked {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr : Bool} {t : Ty} {as : View} {w : W} {prior : List Judge.Got}
    (path : ∀ (g : Call) (st : St), AtCore c g ρ st w.f → Live S g k ρ st d → FindReady c g ρ st w.f p)
    (check : pointerPartShape S k t p as = true)
    (rules : ∀ (g : Call) (st : St) u b m, Shape.place S k p = some (u,b,m) → AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p u b ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false true (.lend p wr as) c w).2.f.nums ν) :
    DeadCorePartRule S c k false true ρ (.lend p wr as) t d w prior := by
  obtain ⟨u,b,m,v,source,kind,rfl,nb⟩ := pointer_shape check
  exact dead_core_part_lend_ptr_rule path source kind nb fun g st h live => rules g st u b m source h live

end Ku.Event.Revised
