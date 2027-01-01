import Ku.EventPastWrites
import Ku.EventPutSuffix
import Ku.EventPutArenaSuffix
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000
theorem list_slot_write_fit_core {c : Cx} {g : Call} {ρ : Env} {st s : St} {a : Base.At}
    {l : List Val} {k room : Nat} {x : Val} {t : Ty}
    (read : st.read a = .ok (.list l k)) (bound : k < l.length)
    (write : st.write {a with way := a.way ++ [.idx k], s := none} x = .ok s)
    (typ : TypCore c g ρ s)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some (.list room t))
    (notNone : x ≠ .none) :
    s.read a = .ok (.list (l.set k x) k) ∧ (l.set k x)[k]? = some x ∧ Fits g.S false g.T x t := by
  obtain ⟨hr,hk⟩ := list_slot_write read bound write
  obtain ⟨obj,hobj,hl,hget⟩ := read_get hr
  have notRootNone : obj.val ≠ .none := by
    intro e
    rw [e] at hget
    cases aa : a.way with
    | nil => simp [aa,Val.get] at hget
    | cons y ys => cases y <;> simp [aa,Val.get,Val.sel,Got.bind] at hget
  have hf := get_fits ((typ.typed.fits _ _ hobj).resolve_left notRootNone) ty hget (by intro e; cases e)
  cases hf with
  | list h1 h2 h3 => exact ⟨hr,hk,h3 _ _ (.inl notNone) hk⟩

theorem more_of_list_slot_write_core {c : Cx} {g : Call} {ρ : Env}
    {st s : St} {a : Base.At} {p : Place} {f : Fact}
    {l : List Val} {n room : Nat} {t : Ty} {x : Val}
    (read : st.read a = .ok (.list l n)) (bound : n < l.length)
    (write : st.write {a with way := a.way ++ [.idx n],s := none} x = .ok s)
    (typ : TypCore c g ρ s)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some (.list room t))
    (notNone : x ≠ .none) (hm : f.more = some p)
    (stable : MorePlace p)
    (replay : s.place ρ p = .ok (a,s)) : More g ρ s f := by
  obtain ⟨hr,hx,hfit⟩ := list_slot_write_fit_core read bound write typ ty notNone
  intro q eq
  rw [hm] at eq; cases eq
  refine ⟨stable,fun s' hs => ⟨a,l.set n x,n,room,t,x,?_,?_,ty,?_,hx,notNone,hfit⟩⟩
  · exact (place_stable_replay (by exact ⟨stable.no_random,fun i sure hi _ => (stable.no_index (.var i sure) hi).elim⟩) hs replay).1
  · simpa only [St.read,St.obj,hs] using hr
  · simpa using bound

theorem more_of_put_last_core {c : Cx} {g : Call} {ρ : Env}
    {st s : St} {a : Base.At} {p : Place} {f : Fact}
    {l : List Val} {n room : Nat} {t : Ty} {x : Val}
    (place : st.place ρ p = .ok (a,st)) (shape : MorePlace p)
    (read : st.read a = .ok (.list l n)) (bound : n < l.length)
    (write : st.write {a with way := a.way ++ [.idx n],s := none} x = .ok s)
    (typ : TypCore c g ρ s)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some (.list room t))
    (notNone : x ≠ .none) (hm : f.more = some p) : More g ρ s f :=
  more_of_list_slot_write_core read bound write typ ty notNone hm shape (place_more_after shape place read write)

theorem put_last_suffix_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {a : Base.At} {p : Place} {d : List Nat}
    {l : List Val} {n room : Nat} {t : Ty} {v : Val} {q : Loan} {L : List Loan}
    {A : VF} {f f1 f2 : Fact}
    (at_ : AtCore c g ρ st f) (live : Live S g k ρ st d)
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
    (aside : ∀ s, st.write {a with way := a.way ++ [.idx n],s := none} v = .ok s → Aside g ρ s f2) :
    ∃ s, st.write {a with way := a.way ++ [.idx n],s := none} v = .ok s ∧
      AtCore c g ρ s {f2 with more := some p} ∧ Live S g k ρ s d := by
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
  have typ := nested_write_typ_core wr at_.typ typed nested
  have tab := nested_write_tab wr at_.tab rely said full kept
  have live' := live.write_core at_ (live.fine.write bty (fits_relax fit) hw) hw (fun _ _ he => (nested he).elim)
  have more := more_of_put_last_core place shape read bound hw typ ty nonnull (f := {f2 with more := some p}) rfl
  have cov' : Cov g ρ s {f2 with more := some p} := {cov with}
  exact ⟨s,hw,⟨cov',typ,tab,more⟩,live'⟩

theorem put_root_suffix_dead_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {a : Base.At} {d : List Nat} {t : Ty} {v u : Val} {q : Loan} {r : Found}
    {A : VF} {f f1 f2 : Fact}
    (at_ : AtCore c g ρ st f) (live : Live S g k ρ st d)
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
    (aside : ∀ s, st.write a v = .ok s → Aside g ρ s f2)
    (more : f2.more = none) :
    ∃ s, st.write a v = .ok s ∧ AtCore c g ρ s f2 ∧ Live S g k ρ s d := by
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
  have typ := root_write_typ_core wr at_.typ root
  have tab := nested_write_tab wr at_.tab rely said full kept
  have live' := live.write_core at_ (live.fine.write ty (fits_relax fit) hw) hw (fun x hx _ => ready x hx)
  exact ⟨s,hw,⟨cov,typ,tab,More.none more⟩,live'⟩


#print axioms list_slot_write_fit_core
#print axioms more_of_list_slot_write_core
#print axioms more_of_put_last_core
#print axioms put_last_suffix_core
#print axioms put_root_suffix_dead_core
end Ku.Event.Revised
