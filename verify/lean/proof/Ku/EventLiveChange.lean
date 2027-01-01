import Ku.EventChange
import Ku.EventLengthFrame
import Ku.EventCountFit
import Ku.EventLiveWrite
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Changing the count at any actual nested list location preserves the
shape-erased contents, including all loans, codes and marks. The only
possible destruction is the machine's whole-object arena invalidation. -/
theorem count_write_lasts {st s : St} {a : Base.At} {l : List Val} {n : Nat}
    (hw : st.write a (.list l n) = .ok s)
    (arena : a.way = [] → NoArenaAt st a.o) : Lasts st s := by
  by_cases h : a.way = []
  · have hw0 : st.write {o := a.o} (.list l n) = .ok s := by
      simpa only [St.write,h] using hw
    exact whole_write_lasts hw0 (arena h)
  · exact nested_write_lasts hw h

theorem count_write_frame {st s : St} {a : Base.At} {l : List Val} {old n : Nat}
    (hr : st.read a = .ok (.list l old)) (hw : st.write a (.list l n) = .ok s)
    (arena : a.way = [] → NoArenaAt st a.o) : LenFrame st s := by
  obtain ⟨b,hb,_,hg⟩ := read_get hr
  have lasts := count_write_lasts hw arena
  have objs := write_objs hw
  have forward : ∀ (i : Nat) (obj : Obj), st.objs[i]? = some obj →
      ∃ obj' : Obj, s.objs[i]? = some obj' ∧ obj'.live = obj.live ∧
        obj'.arena = obj.arena ∧ eraseCount obj.val = eraseCount obj'.val := by
    intro i obj ho
    obtain ⟨obj',ho',ha,he⟩ := objs.2 i obj ho
    refine ⟨obj',ho',lasts i obj obj' ho ho',ha,?_⟩
    rcases he with ⟨_,e⟩ | ⟨rfl,_,e⟩
    · rw [e]
    · rw [hb] at ho; cases ho
      exact (list_count_set hg e).symm
  refine ⟨?_,?_,?_,write_asked hw,?_⟩
  · intro i obj ho
    obtain ⟨obj',ho',hl,ha,he⟩ := forward i obj ho
    exact ⟨obj',ho',hl,ha,.count he⟩
  · intro i obj' ho'
    have hi := (List.getElem?_eq_some_iff.mp ho').1
    rw [objs.1] at hi
    obtain ⟨obj,ho⟩ : ∃ obj, st.objs[i]? = some obj := ⟨st.objs[i],List.getElem?_eq_getElem hi⟩
    obtain ⟨obj'',ho'',hl,ha,he⟩ := forward i obj ho
    rw [ho'] at ho''; cases ho''
    exact ⟨obj,ho,hl,ha,.count he⟩
  · intro i obj obj' ho ho' _
    obtain ⟨obj'',ho'',_,_,he⟩ := forward i obj ho
    rw [ho'] at ho''; cases ho''
    rw [← erase_refs obj'.val,← he,erase_refs]
  · unfold St.write at hw
    simp only [bind] at hw
    obtain ⟨b0,hb0,hw⟩ := Got.bind_ok hw
    obtain ⟨v0,hv0,hw⟩ := Got.bind_ok hw
    cases hw; rfl

theorem count_write_fit {c : Cx} {g : Call} {ρ : Env} {st s : St} {a : Base.At}
    {l : List Val} {old n : Nat} {t : Ty}
    (ht : Typ c g ρ st) (hr : st.read a = .ok (.list l old))
    (hw : st.write a (.list l n) = .ok s)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some t)
    (fit : Fits g.S false g.T (.list l n) t) :
    ∀ i b', s.objs[i]? = some b' → b'.val ≠ .none → Fits g.S false g.T b'.val (g.T i).ty := by
  obtain ⟨b,hb,_,hg⟩ := read_get hr
  intro i b' hb' hn
  have objs := write_objs hw
  have hi := (List.getElem?_eq_some_iff.mp hb').1
  rw [objs.1] at hi
  have ho : st.objs[i]? = some st.objs[i] := List.getElem?_eq_getElem hi
  obtain ⟨obj',ho',_,he⟩ := objs.2 i _ ho
  rw [hb'] at ho'; cases ho'
  rcases he with ⟨_,e⟩ | ⟨rfl,_,e⟩
  · rw [e] at hn ⊢
    exact (ht.typed.fits i _ ho).resolve_left hn
  · have hne : b.val ≠ .none := by
      intro eq
      rw [eq] at hg
      cases hway : a.way with
      | nil => simp [hway,Val.get] at hg
      | cons w ws => cases w <;> simp [hway,Val.get,Val.sel,Got.bind] at hg
    rw [hb] at ho
    have eq := Option.some.inj ho
    rw [← eq] at e
    exact set_count_fit ((ht.typed.fits _ _ hb).resolve_left hne) ty fit hg e

/-- The list count edit itself preserves Live, rather than assuming a Live
poststate. Types of newly active slots are established separately. -/
theorem Live.count_write {S : World} {g : Call} {k : Nat} {ρ : Env} {st s : St}
    {d : List Nat} {a : Base.At} {l : List Val} {n : Nat} {t : Ty}
    (live : Live S g k ρ st d) (hw : st.write a (.list l n) = .ok s)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some t)
    (fit : Fits g.S false g.T (.list l n) t)
    (arena : a.way = [] → NoArenaAt st a.o) : Live S g k ρ s d := by
  have fine := live.fine.write ty (fits_relax fit) hw
  exact live.grown_same_env (Grown.refl _) fine (write_asked hw) (write_small hw)
    (Settled.write live.settled hw (fun _ _ _ _ eq => by cases eq)) (count_write_lasts hw arena) (live.arenas.write hw)

#print axioms count_write_lasts
#print axioms count_write_frame
#print axioms count_write_fit
#print axioms Live.count_write
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Only newly active slots need an extra witness. Shrinking or numeric
element types need none: the original Fits contains the needed facts. -/
theorem list_count_fit {S : World} {T : Objs} {l : List Val} {old n room : Nat} {t : Ty}
    (fit : Fits S false T (.list l old) (.list room t))
    (bound : n ≤ l.length)
    (newly : ∀ j, old ≤ j → j < n → S.D.numbers Defs.deep t = false → l[j]? ≠ some .none) :
    Fits S false T (.list l n) (.list room t) := by
  cases fit with
  | list hl hk hf =>
    refine .list hl bound fun i v hv hi => ?_
    apply hf i v _ hi
    rcases hv with h | h | h
    · exact .inl h
    · by_cases h0 : i < old
      · exact .inr (.inl h0)
      · cases en : S.D.numbers Defs.deep t
        · exact .inl (fun e => newly i (by omega) h en (e ▸ hi))
        · exact .inr (.inr rfl)
    · exact .inr (.inr h)

/-- Judge act does not add a value or a point-to edge. Its effect on the
length-only write is exactly weakening variable/outer facts, flags and
asked. Aside supplies only the mark/arena and numeric fields. -/
theorem LenFrame.acts_cov {st s : St} {c : Cx} {L : List Loan} {es : List Nat} {f f' : Fact}
    (frame : LenFrame st s) (act : Acts c L es f f') (hc : Cov g ρ st f)
    (aside : Aside g ρ s f') : Cov g ρ s f' := by
  obtain ⟨r1,r2,r3,r4⟩ := act.rest
  refine ⟨by rw [act.size]; exact hc.size,?_,?_,?_,aside.1.marks,aside.1.made,aside.1.classes,?_,?_,aside.2,aside.1.last,?_⟩
  · intro x hx
    have hx0 := (has_of_less (act.vs x).1 (.inl hx)).symm.trans hx
    obtain ⟨o,b,ho,hb,hl⟩ := hc.there x hx0
    obtain ⟨b',hb',hl',_,_⟩ := frame.forward o b hb
    exact ⟨o,b',ho,hb',hl'.trans hl⟩
  · intro x o b' ho hb' hl'
    obtain ⟨b,hb,hl,_,rel⟩ := frame.back o b' hb'
    exact (act.vs x).1.val (frame.val rel (hc.vars x o b ho hb (hl.symm.trans hl')))
  · intro x d v' hot hv' r' hr'
    obtain ⟨v,hv,rel⟩ := frame.lies hv'
    obtain ⟨r,hr,hn⟩ := rel.refs hr'
    obtain ⟨a,hm,ht,hgood⟩ := hc.outs x d v hot hv r hr
    have hm' : a = loan (.out x (min (d+1) 3)) true ∨ ∃ u, (Loc.out x d,u) ∈ f'.outs ∧ a ∈ u.loans := by
      rcases hm with h | ⟨u,hu,hh⟩
      · exact .inl h
      · obtain ⟨u',hu',hless,_⟩ := act.outs _ _ hu
        exact .inr ⟨u',hu',by rwa [hless.1]⟩
    refine ⟨a,hm',hn.tells ht,fun hs ho hf hhot => frame.there hn (hgood (by rwa [← r1]) ?_ ?_ (hhot.imp id hn.firm.mp))⟩
    · intro old node
      rw [← r3]
      exact ho (by rwa [r2]) ((frame.ofNode hn).mpr node)
    · intro u w hu hw
      obtain ⟨u',hu',hless,_⟩ := act.outs _ _ hu
      rcases hless.2.2 with h | ⟨w',h⟩
      · exact hf u' w hu' (h.trans hw)
      · exact hf u' w' hu' h
  · intro x l hx
    exact frame.flag (hc.flags x l (act.flags _ hx).1)
  · intro l v' n he hv' hot stale r' hr' old
    obtain ⟨v,hv,rel⟩ := frame.lies hv'
    obtain ⟨r,hr,hn⟩ := rel.refs hr'
    exact frame.there hn (hc.stale l v n he hv hot (by rwa [← r1]) r hr (fun o node => by rw [← r3,← r4]; exact old (by rwa [r2]) ((frame.ofNode hn).mpr node)))
  · rcases act.asked with he | ⟨he,_⟩
    · rw [he]; trivial
    · rw [he]; exact frame.asked_cov hc.asked

#print axioms list_count_fit
#print axioms LenFrame.acts_cov
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def changeAllowed (c : Cx) (p : Place) (n : NumE) (r : Found) (w : W) : Bool :=
  (match r.ty with | .list _ t => c.D.numbers Defs.deep t | _ => false) ||
  match n with
  | .lit 0 => true
  | .bin 1 (.len q) (.lit k) => q == p && k ≥ 0
  | .bin 0 (.len q) (.lit 1) => q == p && w.f.more == some p
  | _ => false

def changeGuard (c : Cx) (p : Place) (n : NumE) (r : Found) : J Unit := do
  let w ← get
  if !changeAllowed c p n r w then err "R1 more in the list than were put there"

def changeWrites (r : Found) : J PUnit :=
  forIn r.at_ PUnit.unit fun a _ => do
    act a (.of []) r.by_
    pure (.yield PUnit.unit)

def changeJ (p : Place) (n : NumE) : J Unit := do
  let c ← read
  let r ← there p
  num n
  changeGuard c p n r
  for a in r.at_ do write a .value r.by_

theorem change_judge {node : Ku.Mean.Node} {p : Place} {n : NumE}
    (h : node.what = .change p n) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = (do changeJ p n; cleanJ l) := by
  unfold Ku.Judge.does changeJ changeGuard changeAllowed cleanJ
  rw [h]
  funext c w
  simp only [bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,StateT.pure,ReaderT.pure,pure,get,getThe,MonadStateOf.get,liftM,monadLift,MonadLift.monadLift,StateT.get]
  generalize h1 : there p false c w = r
  cases r with
  | mk r mid =>
    generalize h2 : num n c mid = z
    cases z with
    | mk u mid2 =>
      dsimp only
      rw [h2]
      dsimp only
      clear h h1 h2
      generalize hb : ((match r.ty with | .list _ t => c.D.numbers Defs.deep t | _ => false) ||
          (match n with
          | .lit 0 => true
          | .bin 1 (.len q) (.lit k) => q == p && k ≥ 0
          | .bin 0 (.len q) (.lit 1) => q == p && mid2.f.more == some p
          | _ => false)) = test
      cases test <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] <;> rfl

def changeFind (c : Cx) (w : W) (p : Place) := (there p false c w)
def changeNum (c : Cx) (w : W) (p : Place) (n : NumE) := (num n c (changeFind c w p).2).2
def changeMid (c : Cx) (w : W) (p : Place) (n : NumE) :=
  (changeGuard c p n (changeFind c w p).1 c (changeNum c w p n)).2
def changeW (c : Cx) (w : W) (p : Place) (n : NumE) :=
  (changeWrites (changeFind c w p).1 c (changeMid c w p n)).2

theorem change_guard_run (p : Place) (n : NumE) (r : Found) (c : Cx) (w : W) :
    (changeGuard c p n r c w).2 =
      (if !changeAllowed c p n r w then err "R1 more in the list than were put there" c w else ((),w)).2 := by
  simp only [changeGuard,bind,ReaderT.bind,StateT.bind,get,getThe,
    MonadStateOf.get,liftM,monadLift,MonadLift.monadLift,StateT.get,pure]
  cases h : changeAllowed c p n r w <;> rfl

theorem change_guard_fact (p : Place) (n : NumE) (r : Found) (c : Cx) (w : W) :
    (changeGuard c p n r c w).2.f = w.f := by
  rw [change_guard_run]
  cases h : changeAllowed c p n r w <;> rfl


theorem change_acts {c : Cx} {w : W} {p : Place} {n : NumE}
    (ok : Ok c (changeW c w p n)) :
    Acts c (changeFind c w p).1.at_ [] (changeNum c w p n).f (changeW c w p n).f := by
  have h := (tri_writes (f := (changeMid c w p n).f)
    (H := (changeMid c w p n).held) (es := []) (L := (changeFind c w p).1.at_)
    (by_ := (changeFind c w p).1.by_) (c := c)).spec (changeMid c w p n) ⟨rfl,rfl⟩ ok
  rw [show (changeMid c w p n).f = (changeNum c w p n).f from change_guard_fact _ _ _ _ _] at h
  exact h.1

theorem change_after {c : Cx} {i : Nat} {w : W} {e : Ev} {p : Place} {n : NumE}
    (hj : (c.f.evs.getD i default).what = .change p n)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = (cleanJ e.gone c (changeW c (reset w i) p n)).2 := by
  unfold judgeAfter
  rw [gone,change_judge hj]
  rfl

#print axioms change_judge
#print axioms change_guard_fact
#print axioms change_acts
#print axioms change_after
end Ku.Event.Revised
