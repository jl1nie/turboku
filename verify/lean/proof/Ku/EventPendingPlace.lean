import Ku.EventMaskedHand
import Ku.EventLiveNew
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def pendingPlace (x : Nat) : Place := ⟨.var x,[.to]⟩

theorem pending_place_machine {ρ : Env} {st : St} {x o born : Nat}
    (h : st.var ρ x = .ok (.ref o [] true none born true)) :
    st.place ρ (pendingPlace x) = .ok (⟨o,[],none,none⟩,st) := by
  obtain ⟨d,b,hd,hb,hl,hv⟩ := var_ok ρ st h
  simp [pendingPlace,St.place,Env.obj,hd,St.at_,St.read,St.obj,hb,hl,bind,Got.bind,Val.get,← hv]

theorem pending_place_judge {c : Cx} {w : W} {x : Nat} {t : Ty}
    (ty : handTy c x = .ref t) :
    (find (pendingPlace x) false c w).1.ty = t ∧
    loan .node true ∈ (find (pendingPlace x) false c w).1.at_ ∧
    (∀ l ∈ (find (pendingPlace x) false c w).1.at_, l.loc = .node ∨ l.loc = .raw) := by
  unfold pendingPlace find begun stepsOn
  simp [bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure]
  generalize h0 : usable x c w = w0
  obtain ⟨_,w0⟩ := w0
  simp only
  unfold stepOn
  simp [rootTy,rootLoc,ty,bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,
    pure,ReaderT.pure,StateT.pure,deref,Ty.isRef]
  generalize hh : inLoc (.var x) c w0 = z
  obtain ⟨⟨ls,cs⟩,s⟩ := z
  simp only [stepsOn]
  simp only [pure,ReaderT.pure,StateT.pure]
  split <;> try simp
  all_goals split <;> try simp
  all_goals split <;> simp [loan]

#print axioms pending_place_machine
#print axioms pending_place_judge
end Ku.Event.Revised
