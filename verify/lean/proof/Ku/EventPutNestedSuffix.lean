import Ku.EventFillCov
import Ku.EventLiveAssign
import Ku.EventMore
import Ku.EventNestedTyped
import Ku.EventPutGeneralStores
import Ku.EventPutTables
import Ku.EventWrite
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The ordinary put write suffix, for a nonempty real object path.
The existing value may be .none; strong/weak store is determined by
the actual Judge loan list, and no post-Typ/Tab/Live is assumed. -/
theorem put_nested_suffix {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {a : Base.At} {d : List Nat} {t : Ty} {v u : Val} {q : Loan} {r : Found}
    {A : VF} {f f1 f2 : Fact}
    (at_ : At c g ρ st f) (live : Live S g k ρ st d)
    (read : st.read a = .ok u) (nested : a.way ≠ [])
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some t)
    (fit : Fits g.S false g.T v t) (way : Way g ρ q false a.o a.way)
    (apart : Apart c g ρ q (turns g.S.D t))
    (node : (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r)
    (rely : Rely c g ρ) (hq : q ∈ r.at_) (said : Said g ρ st v t A)
    (full : A.has = .full) (act : Acts c r.at_ (turns g.S.D t) f f1)
    (free : Free c q (turns g.S.D t) A.loans)
    (store : Sto c r.at_ A (putStrong r) f1 f2) (kept : Kept c q A)
    (outSafe : WriteOutSafe c g st a v)
    (aside : ∀ s, st.write a v = .ok s → Aside g ρ s f2)
    (more : f2.more = none) :
    ∃ s, st.write a v = .ok s ∧ AtMore c g ρ s f2 ∧ Live S g k ρ s d := by
  obtain ⟨s,hw,wr⟩ := Ku.Event.nested_write_wr read nested live.fine.mem ty fit way at_.tab apart node
  have cov := put_cov_nested at_.cov wr rely hq (put_strong_spec hq) said full act free store kept (.inl nested) (aside s hw)
  have typed := nested_write_typed at_.typ.typed live.fine.mem nested ty fit hw
  have typ := nested_write_typ wr at_.typ typed nested outSafe
  have tab := nested_write_tab wr at_.tab rely said full kept
  have live' := live.write at_ (live.fine.write ty (fits_relax fit) hw) hw (fun _ _ he => (nested he).elim)
  exact ⟨s,hw,AtMore.no_more ⟨cov,typ,tab⟩ more,live'⟩

end Ku.Event.Revised
