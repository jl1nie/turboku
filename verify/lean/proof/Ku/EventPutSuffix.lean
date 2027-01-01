import Ku.EventPutTables
import Ku.EventLiveAssign
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The write suffix of put-last, after hand and the pre-write cleanup.
The actual count is the destination, even if the old slot is .none.
The E relations belong to the actual Judge write/store sequence; this
lemma does not yet extract them from Judge.does. -/
theorem put_last_suffix {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {a : Base.At} {p : Place} {d : List Nat}
    {l : List Val} {n room : Nat} {t : Ty} {v : Val} {q : Loan} {L : List Loan}
    {A : VF} {f f1 f2 : Fact}
    (at_ : At c g ρ st f) (live : Live S g k ρ st d)
    (place : st.place ρ p = .ok (a,st)) (shape : MorePlace p)
    (read : st.read a = .ok (.list l n)) (bound : n < l.length)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some (.list room t))
    (fit : Fits g.S false g.T v t) (nonnull : v ≠ .none)
    (way : Way g ρ q false a.o (a.way ++ [.idx n]))
    (apart : Apart c g ρ q (turns g.S.D t))
    (node : (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r)
    (rely : Rely c g ρ) (hq : q ∈ L) (said : Said g ρ st v t A)
    (full : A.has = .full) (act : Acts c L (turns g.S.D t) f f1)
    (free : Free c q (turns g.S.D t) A.loans) (store : Sto c L A false f1 f2)
    (kept : Kept c q A)
    (outSafe : WriteOutSafe c g st {a with way := a.way ++ [.idx n],s := none} v)
    (aside : ∀ s, st.write {a with way := a.way ++ [.idx n],s := none} v = .ok s → Aside g ρ s f2) :
    ∃ s, st.write {a with way := a.way ++ [.idx n],s := none} v = .ok s ∧
      AtMore c g ρ s {f2 with more := some p} ∧ Live S g k ρ s d := by
  let b : Base.At := {a with way := a.way ++ [.idx n],s := none}
  have hread : st.read b = .ok l[n] := by
    have hz : (.list l n : Val).get [.idx n] = .ok l[n] := by
      simp [Val.get,Val.sel,nth,List.getElem?_eq_getElem bound,Got.bind]
    exact read_app (by simpa using read) hz
  have nested : b.way ≠ [] := by simp [b]
  have bty : tyAt g.S.D (g.T b.o).ty b.way = some t := by
    simp only [b,tyAt_app,ty]; rfl
  obtain ⟨s,hw,wr⟩ := Ku.Event.nested_write_wr hread nested live.fine.mem bty fit way at_.tab apart node
  have cov := put_cov_nested at_.cov wr rely hq (by simp) said full act free store kept (.inl nested) (aside s hw)
  have typed := list_slot_write_typed at_.typ.typed live.fine.mem read bound ty fit hw
  have typ := nested_write_typ wr at_.typ typed nested outSafe
  have tab := nested_write_tab wr at_.tab rely said full kept
  have live' := live.write at_ (live.fine.write bty (fits_relax fit) hw) hw (fun _ _ he => (nested he).elim)
  have more := more_of_put_last place shape read bound hw typ live' ty nonnull (f := {f2 with more := some p}) rfl
  have cov' : Cov g ρ s {f2 with more := some p} := {cov with}
  exact ⟨s,hw,⟨⟨cov',typ,tab⟩,more⟩,live'⟩

#print axioms put_last_suffix
end Ku.Event.Revised
