import Ku.EventArenaCommute
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem put_root_suffix_dead {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {a : Base.At} {d : List Nat} {t : Ty} {v u : Val} {q : Loan} {r : Found}
    {A : VF} {f f1 f2 : Fact}
    (at_ : At c g ρ st f) (live : Live S g k ρ st d)
    (read : st.read a = .ok u) (root : a.way = []) (oldNonempty : u ≠ .none) (noArena : NoLiveArenaAt st a.o)
    (ready : ∀ x, ρ.lookup x = some a.o → ScalarReady (g.T a.o).ty v)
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
  obtain ⟨s,hw⟩ := read_write_exists read v
  have hw0 : st.write {o := a.o} v = .ok s := by
    cases a with
    | mk o path sl since =>
      change path = [] at root
      subst path
      exact hw
  have wr : Wr c g ρ st a v s q t := by
    refine ⟨live.fine.mem,hw,?_,ty,fit,way,at_.tab,apart,node⟩
    exact whole_write_lasts_dead hw0 noArena
  have cov := put_cov_nested at_.cov wr rely hq (put_strong_spec hq) said full act free store kept (.inr ⟨u,read,oldNonempty⟩) (aside s hw)
  have fty : (g.T a.o).ty = t := by simpa [root,tyAt] using ty
  have typed := root_write_typed at_.typ.typed live.fine.mem (fty.symm ▸ fit) hw0
  have typ := root_write_typ wr at_.typ typed root outSafe
  have tab := nested_write_tab wr at_.tab rely said full kept
  have live' := live.write at_ (live.fine.write ty (fits_relax fit) hw) hw (fun x hx _ => ready x hx)
  exact ⟨s,hw,AtMore.no_more ⟨cov,typ,tab⟩ more,live'⟩

/-- H reset contract: actual Judge.anew is the abstract effect of
resetting these nodes, not the whole put or its poststate. -/
def ArenaResetRule (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W)
    (o : Nat) (v : Val) (t : Ty) (A : VF) : Prop :=
  At c g ρ st w.f → Said g ρ st v t A → Ok c (anew c w).2 →
    At c g ρ (resetArena st o) (anew c w).2.f ∧
      Said g ρ (resetArena st o) v t A

#print axioms put_root_suffix_dead
end Ku.Event.Revised
