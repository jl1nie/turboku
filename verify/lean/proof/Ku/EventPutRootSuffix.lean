import Ku.EventFillCov
import Ku.EventLiveAssign
import Ku.EventMore
import Ku.EventPutGeneralStores
import Ku.EventPutTables
import Ku.EventSet
import Ku.EventWrite
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem root_write_typ {c : Cx} {g : Call} {ρ : Env} {st s : St}
    {a : Base.At} {v : Val} {q : Loan} {t : Ty}
    (wr : Wr c g ρ st a v s q t) (h : Typ c g ρ st)
    (typed : Typed g.S g.T s) (root : a.way = [])
    (safe : WriteOutSafe c g st a v) : Typ c g ρ s := by
  refine {h with typed := typed, full := ?_, first := ?_, outs := ?_}
  · intro n hn
    obtain ⟨b,hb,hl,hv⟩ := h.full n hn
    obtain ⟨b',hb',_,he⟩ := (write_objs wr.ok).2 n b hb
    have live := wr.lasts n b b' hb hb'
    rcases he with ⟨_,eq⟩ | ⟨_,_,hs⟩
    · exact ⟨b',hb',live.trans hl,eq ▸ hv⟩
    · exact ⟨b',hb',live.trans hl,by rw [root] at hs; simp only [Val.set,Got.ok.injEq] at hs; rw [← hs]; exact wr.new.some⟩
  · obtain ⟨b,hb,hl⟩ := h.first
    obtain ⟨b',hb',_,_⟩ := (write_objs wr.ok).2 0 b hb
    exact ⟨b',hb',(wr.lasts 0 b b' hb hb').trans hl⟩
  · intro x d u hu ht r hr hn
    have hn0 := wr.ofNode.mp hn
    rcases hu with ⟨k,b,hk,hb,hl,hv⟩ | ⟨x',d',n,e,hf,hg⟩
    · obtain ⟨b0,hb0,_,hbl,he⟩ := wr.back hb
      rcases he with ⟨_,eq⟩ | ⟨e,_,hs⟩
      · exact h.outs x d u (.inl ⟨k,b0,hk,hb0,hbl ▸ hl,eq ▸ hv⟩) ht r hr hn0
      · rcases coll_refs.get_set hs hv hr with ⟨u0,hget,href⟩ | ⟨over,href⟩
        · exact h.outs x d u0 (.inl ⟨k,b0,hk,hb0,hbl ▸ hl,hget⟩) ht r href hn0
        · exact safe.direct x d k hk e over ht r href hn0
    · obtain ⟨j,b,hi,hb,hl,hv⟩ := hg
      obtain ⟨b0,hb0,_,hbl,he⟩ := wr.back hb
      have old : Lies' g ρ st (.out x d) b0.val :=
        .inr ⟨x',d',n,e,hf,⟨j,b0,wr.is.mp hi,hb0,hbl ▸ hl,rfl⟩⟩
      rw [hv] at hr
      rcases he with ⟨_,eq⟩ | ⟨ej,_,hs⟩
      · exact h.outs x d _ old ht r (eq ▸ hr) hn0
      · rcases refs_set hs hr with hr | hr
        · exact h.outs x d _ old ht r hr hn0
        · obtain ⟨rfl,hj⟩ := hi
          cases e
          exact safe.firm x ⟨_,_,hf⟩ (ej ▸ hj) ht r hr hn0

theorem put_root_suffix {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {a : Base.At} {d : List Nat} {t : Ty} {v u : Val} {q : Loan} {r : Found}
    {A : VF} {f f1 f2 : Fact}
    (at_ : At c g ρ st f) (live : Live S g k ρ st d)
    (read : st.read a = .ok u) (root : a.way = []) (oldNonempty : u ≠ .none) (noArena : NoArenaAt st a.o)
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
    exact whole_write_lasts hw0 noArena
  have cov := put_cov_nested at_.cov wr rely hq (put_strong_spec hq) said full act free store kept (.inr ⟨u,read,oldNonempty⟩) (aside s hw)
  have fty : (g.T a.o).ty = t := by simpa [root,tyAt] using ty
  have typed := root_write_typed at_.typ.typed live.fine.mem (fty.symm ▸ fit) hw0
  have typ := root_write_typ wr at_.typ typed root outSafe
  have tab := nested_write_tab wr at_.tab rely said full kept
  have live' := live.write at_ (live.fine.write ty (fits_relax fit) hw) hw (fun x hx _ => ready x hx)
  exact ⟨s,hw,AtMore.no_more ⟨cov,typ,tab⟩ more,live'⟩

end Ku.Event.Revised
