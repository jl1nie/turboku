import Ku.EventDefNum
import Ku.EventRead
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def lentVal (a : Base.At) (s : St) (wr : Bool) : Val :=
  .ref a.o a.way wr a.s (match a.since with | some t => t | _ => s.now) false

theorem lend_one_machine (st : St) (ρ : Env) (p : Place) (wr : Bool) :
    Part.make st ρ none (.lend p wr .one) =
      (readP st ρ p).bind fun (a,s,_) => .ok (lentVal a s wr,s) := by
  unfold readP lentVal
  simp only [Part.make,St.find,bind,Got.bind]
  split <;> try rfl
  split <;> try rfl

theorem ref_fit_strict {S : World} {T : Objs} {o : Nat} {way : List Sel} {wr : Bool}
    {slice : Option (Nat × Nat)} {born : Nat} {node : Bool} {t : Ty}
    (h : Fit_ S T (.ref o way wr slice born node) t) : Fits S false T (.ref o way wr slice born node) t := by
  cases h with
  | lent ho ht hw hx => exact .lent ho ht hw hx
  | shared ho ht hn => exact .shared ho ht hn
  | slice ho ht hw hx => exact .slice ho ht hw hx
  | zero => exact .zero

/-- One reference, where the actual judge uses its normal (non-extra,
non-pointer) lending rule. C gives the strict type, E its meaning, and
I supplies the numeric part of Lent.cov. -/
theorem part_lend_one_live {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {d : List Nat} {p : Place} {wr b : Bool} {u t : Ty} {l : List (Val × Ty × VF)}
    (h : At c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (ty : ReadType c g ρ p u b) (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (shape : Shape.part g.S k t (.lend p wr .one) = true)
    (view : views g.S.D t = true)
    (ok : Ok c (defPartJ false false (.lend p wr .one) c w).2)
    (numbers : ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .one) c w).2.f.nums ν) :
    Safe (Part.make st ρ none (.lend p wr .one)) fun (v,s) =>
      At c g ρ s (defPartJ false false (.lend p wr .one) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,t,(defPartJ false false (.lend p wr .one) c w).1.v)]) := by
  have jEq : defPartJ false false (.lend p wr .one) = lend p wr false .one := rfl
  rw [jEq] at ok numbers ⊢
  obtain ⟨hr,ht,hi⟩ := ty
  obtain ⟨lent,r,find,firm,hfull,_,loans⟩ := (tri_lend h.tab h.typ h.cov hr ht hi full (w := wr) (as := .one)).spec w rfl ok
  have cov := lent.cov h.cov numbers
  rw [lend_one_machine]
  refine Safe.bind (readP_safe h.typ find) fun (a,s,v) he hs => ?_
  have made : Part.make st ρ none (.lend p wr .one) = .ok (lentVal a s wr,s) := by
    rw [lend_one_machine,he]; rfl
  obtain ⟨_,_,val⟩ := lend_val h.typ find (.inl rfl) firm hfull loans made
  obtain ⟨U,le,mem,_,fit⟩ := part_keeps live.fine.mem live.fine.env live.fine.glob (by simp [AskT]) shape made
  have size : U.n = g.T.n := by rw [← mem.size,hs.objs,live.fine.mem.size]
  have ul : Objs.le U g.T := ⟨by omega,fun n hn => (le.2 n (by rwa [← size])).symm⟩
  have fit' : Fits g.S false g.T (lentVal a s wr) t := ref_fit_strict (fits_le ul fit)
  have got : Said g ρ st (lentVal a s wr) t (lend p wr false .one false c w).1.v :=
    ⟨val,by intro _ hv; rw [view] at hv; cases hv⟩
  exact ⟨⟨hs.cov cov,hs.typ h.typ,hs.tab h.tab⟩,live.same hs,
    carried_append (carry.same hs) fit' (same_said hs got) hfull⟩

#print axioms lend_one_machine
#print axioms ref_fit_strict
#print axioms part_lend_one_live
end Ku.Event.Revised
